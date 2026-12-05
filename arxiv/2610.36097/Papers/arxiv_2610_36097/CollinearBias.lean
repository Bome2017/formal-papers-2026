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

public import Papers.arxiv_2610_36097.StandaloneTuning
public import Papers.arxiv_2610_36097.SupportCurvature

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Empirical Limits and Pathwise Collinear Bias of Algorithm 1

Formalization of `eq:standalone-temperature-growth`, `lem:empirical-limits`, and
`lem:collinear-bias` from Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear
Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`,
`olo_paper_one_clock_proofs.tex:362-472`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2610_36097

/-! ### 1. Deterministic Temperature Bounds and Empirical Limits (`lem:empirical-limits`) -/

section EmpiricalLimits

private lemma continuous_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (supportFun (d := d) p) := by
  have hr0 : 0 < dualExp p := zero_lt_one.trans (dualExp_holderConjugate hp).symm.lt
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / ((d : ℝ) ^ (1 / dualExp p) + 1), by positivity, fun z hz ↦ ?_⟩
  have hsub : ∀ a b : EuclideanSpace ℝ (Fin d),
      supportFun p a - supportFun p b ≤ supportFun p (a - b) := fun a b ↦ by
    have := supportFun_add_le hp b (a - b)
    rw [add_sub_cancel] at this; linarith
  have h1 : |supportFun p z - supportFun p y| ≤ supportFun p (z - y) :=
    abs_sub_le_iff.2 ⟨hsub z y, by rw [← supportFun_neg p (z - y), neg_sub]; exact hsub y z⟩
  have h2 : supportFun p (z - y) ≤ (d : ℝ) ^ (1 / dualExp p) * ‖z - y‖ := by
    rw [supportFun_def, Convex.lpVecNorm_def]
    have hsum : ∑ i : Fin d, |(z - y).ofLp i| ^ dualExp p ≤
        (d : ℝ) * ‖z - y‖ ^ dualExp p := by
      calc ∑ i : Fin d, |(z - y).ofLp i| ^ dualExp p
          ≤ ∑ _i : Fin d, ‖z - y‖ ^ dualExp p := Finset.sum_le_sum fun i _ ↦ by
            refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr0.le
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - y) i
        _ = (d : ℝ) * ‖z - y‖ ^ dualExp p := by simp
    calc (∑ i : Fin d, |(z - y).ofLp i| ^ dualExp p) ^ (1 / dualExp p)
        ≤ ((d : ℝ) * ‖z - y‖ ^ dualExp p) ^ (1 / dualExp p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum (one_div_nonneg.2 hr0.le)
      _ = (d : ℝ) ^ (1 / dualExp p) * ‖z - y‖ := by
          rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hlt : ((d : ℝ) ^ (1 / dualExp p) + 1) * ‖z - y‖ < ε := by
    rw [← dist_eq_norm]
    exact (lt_div_iff₀' (by positivity : 0 < (d : ℝ) ^ (1 / dualExp p) + 1)).1 hz
  have hle : (d : ℝ) ^ (1 / dualExp p) * ‖z - y‖ ≤
      ((d : ℝ) ^ (1 / dualExp p) + 1) * ‖z - y‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [Real.dist_eq]
  exact h1.trans_lt ((h2.trans hle).trans_lt hlt)

private lemma continuousAt_ftlSelect {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ContinuousAt (ftlSelect (d := d) p) a := by
  have hr : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  have hha : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  have hsup_cont : Continuous (supportFun (d := d) p) := continuous_supportFun hp
  have hgrad_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin d ↦ Convex.lpPowerDeriv (dualExp p) (y.ofLp i)) :=
    continuous_pi fun i ↦ (Convex.continuous_lpPowerDeriv hr).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hden_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      supportFun p y ^ (dualExp p - 1)) a :=
    hsup_cont.continuousAt.rpow continuousAt_const (Or.inl hha.ne')
  have hdiv_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin d ↦ Convex.lpPowerDeriv (dualExp p) (y.ofLp i) /
        supportFun p y ^ (dualExp p - 1)) a :=
    continuousAt_pi.mpr fun i ↦
      (((continuous_apply i).comp hgrad_cont).continuousAt).div hden_cont
        (Real.rpow_pos_of_pos hha _).ne'
  have hcomp : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i : Fin d ↦ Convex.lpPowerDeriv (dualExp p) (y.ofLp i) /
        supportFun p y ^ (dualExp p - 1))) a :=
    (PiLp.continuous_toLp 2 _).continuousAt.comp hdiv_cont
  refine hcomp.congr ?_
  filter_upwards with y
  ext i
  simp [ftlSelect_apply, Convex.lpVecNormGrad_apply, ← supportFun_apply]

/-- Deterministic temperature bounds `eq:standalone-temperature-growth` for Algorithm 1:
for `1 ≤ d`, `2 ≤ p`, and bounded losses `h(θ_t) ≤ 1`,
`S_n ≤ 2 * n`, `q_{n+1} ≤ √(mp p / capF2 d p) * √(2 * n + 2)`, and
`b_{n+1} ≤ B(d, p) * √(n + 1)` for a finite positive constant `B(d, p)`. -/
theorem algOneClock_temp_bounds {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t, supportFun p (θ t) ≤ 1) :
    (∀ n, (algOneClockState p θ n).shiftedSum ≤ 2 * (n : ℝ)) ∧
    (∀ n, beta2 d p (algOneClockState p θ n).shiftedSum ≤
      Real.sqrt (mp p / capF2 d p) * Real.sqrt (2 * (n : ℝ) + 2)) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ n,
      beta1 d p (algOneClockState p θ n).shiftedSum ≤ B * Real.sqrt (n + 1) := by
  have hp1 : 1 < p := by linarith
  have hsp := (algOneClock_state_spec hd hp θ).1
  have hS_le : ∀ n, (algOneClockState p θ n).shiftedSum ≤ 2 * (n : ℝ) := by
    intro n
    rw [(hsp n).2.1, shiftedLossSum_apply]
    calc ∑ i ∈ Finset.range n, shiftedLoss p (algOneClockAction p θ i) (θ i)
        ≤ ∑ _i ∈ Finset.range n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 := shiftedLoss_le_two_mul_supportFun hp1 (hsp i).2.2.2 (θ i)
          linarith [hθ i]
      _ = 2 * (n : ℝ) := by simp [mul_comm]
  have hm1 := (dStar_identities hd hp).1
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  have hq_le : ∀ n, beta2 d p (algOneClockState p θ n).shiftedSum ≤
      Real.sqrt (mp p / capF2 d p) * Real.sqrt (2 * (n : ℝ) + 2) := fun n ↦ by
    set u := (algOneClockState p θ n).shiftedSum
    rw [beta2_apply]
    split_ifs with hds
    · have hle : mp p * (u + 2) / capF2 d p ≤ (mp p / capF2 d p) * (2 * (n : ℝ) + 2) := by
        have h1 : u + 2 ≤ 2 * (n : ℝ) + 2 := by linarith [hS_le n]
        calc mp p * (u + 2) / capF2 d p = (mp p / capF2 d p) * (u + 2) := by ring
          _ ≤ (mp p / capF2 d p) * (2 * (n : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (zero_le_one.trans hm1) hF2_pos.le)
      rw [← Real.sqrt_mul (div_nonneg (zero_le_one.trans hm1) hF2_pos.le)]
      exact Real.sqrt_le_sqrt hle
    · positivity
  let B : ℝ := max (epsP p * (dStar d p + 2) ^ (1 / dualExp p))
      (Real.sqrt (2 * mp p / capF2 d p))
  have hB_pos : 0 < B := by
    have hd1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
    have := (epsP_bounds hp).1
    exact lt_max_of_lt_left (mul_pos this (Real.rpow_pos_of_pos (by linarith) _))
  refine ⟨hS_le, hq_le, B, hB_pos, fun n ↦ ?_⟩
  set u := (algOneClockState p θ n).shiftedSum
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  rw [beta1_apply]
  split_ifs with hlt
  · have hr1 := (one_lt_dualExp_le_two hp).1
    have hb_le : epsP p * (u + 2) ^ (1 / dualExp p) ≤
        epsP p * (dStar d p + 2) ^ (1 / dualExp p) := by
      gcongr
      · exact (epsP_bounds hp).1.le
      · linarith [(hsp n).2.2.1]
    exact hb_le.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hB_pos.le hsq1))
  · have hq1 := hq_le n
    have heq : Real.sqrt (mp p / capF2 d p) * Real.sqrt (2 * (n : ℝ) + 2) =
        Real.sqrt (2 * mp p / capF2 d p) * Real.sqrt ((n : ℝ) + 1) := by
      rw [show (2 * (n : ℝ) + 2 : ℝ) = 2 * ((n : ℝ) + 1) by ring, Real.sqrt_mul zero_le_two,
        ← mul_assoc, ← Real.sqrt_mul (div_nonneg (zero_le_one.trans hm1) hF2_pos.le)]
      congr 2; ring
    rw [heq] at hq1
    exact hq1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

private lemma radialAction_neg_smul {d : ℕ} {p b : ℝ} (hp : 1 < p) (_hb : 0 < b) {c : ℝ}
    (hc : 0 < c) (a : EuclideanSpace ℝ (Fin d)) :
    radialAction p b (-(c • a)) =
      -(1 - Real.exp (-(c * supportFun p a) / b)) • ftlSelect p a := by
  rw [radialAction_apply, supportFun_neg, supportFun_smul hp, abs_of_pos hc, ftlSelect_neg,
    ftlSelect_smul_pos hp hc, smul_neg, neg_smul]

/-- Lemma `lem:empirical-limits`: empirical convergence of losses and mean support norm implies
action convergence, shifted-loss rate `S_n / n → γ`, quadratic temperature growth `q_{n+1}^2 / n`,
and exponential interior damping rate `1 - ‖x_{n+1}‖_p ≤ C * exp (-c * √n)`. -/
theorem algOneClock_empirical_limits {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t, supportFun p (θ t) ≤ 1)
    (μ : EuclideanSpace ℝ (Fin d)) (hμ : μ ≠ 0) (m : ℝ)
    (hmean : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, θ t) atTop (𝓝 μ))
    (hnorm : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, supportFun p (θ t))
      atTop (𝓝 m)) :
    let γ := m - supportFun p μ
    Tendsto (fun n ↦ algOneClockAction p θ n) atTop (𝓝 (-ftlSelect p μ)) ∧
    Tendsto (fun n ↦ (algOneClockState p θ n).shiftedSum / (n : ℝ)) atTop (𝓝 γ) ∧
    Tendsto (fun n ↦ (beta2 d p (algOneClockState p θ n).shiftedSum) ^ 2 / (n : ℝ))
      atTop (𝓝 (mp p * γ / capF2 d p)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      1 - primalNorm p (algOneClockAction p θ n) ≤ C * Real.exp (-c * Real.sqrt n) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hm1 := (dStar_identities hd hp).1
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  have hsp := (algOneClock_state_spec hd hp θ).1
  obtain ⟨_, hq_le, B, hB_pos, hb_le⟩ := algOneClock_temp_bounds hd hp θ hθ
  let θbar : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, θ t
  let x := algOneClockAction p θ
  let S : ℕ → ℝ := fun n ↦ (algOneClockState p θ n).shiftedSum
  let b : ℕ → ℝ := fun n ↦ beta1 d p (S n)
  let q : ℕ → ℝ := fun n ↦ beta2 d p (S n)
  let a : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ θbar n + (q n / (n : ℝ)) • x n
  have hx_eq : ∀ n : ℕ, 1 ≤ n →
      x n = -(1 - Real.exp (-(n : ℝ) * supportFun p (a n) / b n)) • ftlSelect p (a n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hS0 : 0 ≤ S n := (hsp n).2.2.1
    obtain ⟨hb1, hq2, _⟩ := beta_pos_and_actionOf_mem hd hp hS0 (negCumLoss θ n)
    have heff := potBQ_effective_dual_point hp1 hb1 hq2 (negCumLoss θ n)
    have hx_act : x n = actionOf p (S n) (negCumLoss θ n) := by
      dsimp [x, S]; rw [algOneClockAction_apply, (hsp n).1]
    have hy_eq : negCumLoss θ n - q n • x n = -((n : ℝ) • a n) := by
      rw [negCumLoss_apply, show (n : ℝ) • a n =
          (n : ℝ) • θbar n + (n : ℝ) • ((q n / (n : ℝ)) • x n) from smul_add _ _ _]
      have h1 : (n : ℝ) • θbar n = ∑ t ∈ Finset.range n, θ t := by
        dsimp [θbar]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      have h2 : (n : ℝ) • ((q n / (n : ℝ)) • x n) = q n • x n := by
        rw [smul_smul, mul_div_cancel₀ _ hn_pos.ne']
      rw [h1, h2]; abel
    have hx_rad : x n = radialAction p (b n) (negCumLoss θ n - q n • x n) := by
      rw [hx_act, actionOf_apply]; exact heff.1
    rw [hx_rad, hy_eq, radialAction_neg_smul hp1 hb1 hn_pos (a n), neg_mul]
  have hqx_tend : Tendsto (fun n : ℕ ↦ (q n / (n : ℝ)) • x n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 + 2 / (n : ℝ)) / Real.sqrt (n : ℝ))
          atTop (𝓝 (Real.sqrt 2 * 0)) := by
        have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 2) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := (2 : ℝ))).add
              ((tendsto_const_nhds (x := (2 : ℝ))).mul
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        exact (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).mul
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsq : Real.sqrt (2 * (n : ℝ) + 2) = Real.sqrt (2 + 2 / (n : ℝ)) * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hn_pos.ne']
      have hn_eq : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
        have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
        calc Real.sqrt (n : ℝ) / (n : ℝ)
            = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [Real.mul_self_sqrt hn_pos.le]
          _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hs]
      rw [hsq, mul_div_assoc, hn_eq, div_eq_mul_inv]
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖(q n / (n : ℝ)) • x n‖) atTop (𝓝 0) := by
      have hd_nn : 0 ≤ (d : ℝ) ^ (1 / 2 - 1 / p) := by positivity
      have hup : Tendsto (fun n : ℕ ↦
          (Real.sqrt (mp p / capF2 d p) * (d : ℝ) ^ (1 / 2 - 1 / p)) *
            (Real.sqrt (2 * (n : ℝ) + 2) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := Real.sqrt (mp p / capF2 d p) *
          (d : ℝ) ^ (1 / 2 - 1 / p))).mul hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hS0 : 0 ≤ S n := (hsp n).2.2.1
        have hq0 : 0 ≤ q n := (beta_pos_and_actionOf_mem hd hp hS0 (negCumLoss θ n)).2.1
        have hx_norm : ‖x n‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) := by
          have := norm_le_dim_mul_primalNorm hp (x n)
          exact this.trans (mul_le_of_le_one_right hd_nn (mem_lpBall_iff.1 (hsp n).2.2.2))
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hq0 hn_pos.le)]
        calc (q n / (n : ℝ)) * ‖x n‖
            ≤ (Real.sqrt (mp p / capF2 d p) * Real.sqrt (2 * (n : ℝ) + 2) / (n : ℝ)) *
                (d : ℝ) ^ (1 / 2 - 1 / p) := by gcongr; exact hq_le n
          _ = (Real.sqrt (mp p / capF2 d p) * (d : ℝ) ^ (1 / 2 - 1 / p)) *
                (Real.sqrt (2 * (n : ℝ) + 2) / (n : ℝ)) := by ring
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_tend
  have ha_tend : Tendsto a atTop (𝓝 μ) := by simpa [a] using hmean.add hqx_tend
  have hsup_cont : Continuous (supportFun (d := d) p) := continuous_supportFun hp1
  have ha_h_tend : Tendsto (fun n ↦ supportFun p (a n)) atTop (𝓝 (supportFun p μ)) :=
    hsup_cont.continuousAt.tendsto.comp ha_tend
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hN_ex : ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ n ≥ N₀, a n ≠ 0 ∧ supportFun p μ / 2 ≤ supportFun p (a n) := by
    have hev1 := ha_tend.eventually (isOpen_ne.mem_nhds hμ)
    have hev2 := ha_h_tend.eventually (Ici_mem_nhds (half_lt_self hμ_pos))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
    exact ⟨max N 1, le_max_right _ _, fun n hn ↦ hN n ((le_max_left N 1).trans hn)⟩
  obtain ⟨N₀, hN₀1, hN₀⟩ := hN_ex
  let c : ℝ := supportFun p μ / (4 * B)
  have hc_pos : 0 < c := by positivity
  have hexp_bound : ∀ n ≥ N₀,
      Real.exp (-(n : ℝ) * supportFun p (a n) / b n) ≤ Real.exp (-c * Real.sqrt n) := by
    intro n hn
    have hn1 : 1 ≤ n := hN₀1.trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hS0 : 0 ≤ S n := (hsp n).2.2.1
    have hb_pos : 0 < b n := (beta_pos_and_actionOf_mem hd hp hS0 (negCumLoss θ n)).1
    have hbn : b n ≤ B * Real.sqrt ((n : ℝ) + 1) := hb_le n
    have hsq2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by linarith
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hratio : c * Real.sqrt n ≤ (n : ℝ) * supportFun p (a n) / b n := by
      have hna : supportFun p μ / 2 ≤ supportFun p (a n) := (hN₀ n hn).2
      have hsq_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      rw [le_div_iff₀ hb_pos]
      calc (c * Real.sqrt n) * b n
          ≤ (c * Real.sqrt n) * (B * (2 * Real.sqrt n)) := by
            gcongr; exact hbn.trans (mul_le_mul_of_nonneg_left hsq2 hB_pos.le)
        _ = (supportFun p μ / 2) * (Real.sqrt n * Real.sqrt n) := by
            dsimp [c]; field_simp [hB_pos.ne']; ring
        _ = (n : ℝ) * (supportFun p μ / 2) := by rw [← hsq_eq]; ring
        _ ≤ (n : ℝ) * supportFun p (a n) := by gcongr
    rw [Real.exp_le_exp]
    linarith [show -(n : ℝ) * supportFun p (a n) / b n =
      -((n : ℝ) * supportFun p (a n) / b n) by ring]
  have hdamp_tend : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ) * supportFun p (a n) / b n))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-c * Real.sqrt n)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -c * Real.sqrt n) atTop atBot := by
        rw [tendsto_atBot]
        intro r
        have hsq := (tendsto_atTop.1 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
          ((-r) / c)
        refine hsq.mono fun n hn ↦ ?_
        have := mul_le_mul_of_nonneg_left hn hc_pos.le
        rw [mul_div_cancel₀ _ hc_pos.ne'] at this
        dsimp only [Function.comp_apply] at this
        linarith
      exact Real.tendsto_exp_atBot.comp hneg
    have h_ev : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * supportFun p (a n) / b n))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (eventually_atTop.2 ⟨N₀, fun n hn ↦ hexp_bound n hn⟩)
    simpa using tendsto_const_nhds.sub h_ev
  have hx_tend : Tendsto x atTop (𝓝 (-ftlSelect p μ)) := by
    have hf_tend : Tendsto (fun n ↦ ftlSelect p (a n)) atTop (𝓝 (ftlSelect p μ)) :=
      (continuousAt_ftlSelect hp1 hμ).tendsto.comp ha_tend
    have hneg_tend := hdamp_tend.neg.smul hf_tend
    rw [show (-(1 : ℝ)) • ftlSelect p μ = -ftlSelect p μ by simp] at hneg_tend
    refine hneg_tend.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    exact (hx_eq n (hN₀1.trans hn)).symm
  have hC_damp : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      1 - primalNorm p (x n) ≤ C * Real.exp (-c * Real.sqrt n) := by
    have hfinite_max : ∀ M : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n < M,
        1 - primalNorm p (x n) ≤ C₀ * Real.exp (-c * Real.sqrt n) := fun M ↦ by
      induction M with
      | zero => exact ⟨1, le_rfl, fun n hn ↦ by simp at hn⟩
      | succ k ih =>
        obtain ⟨Ck, hCk1, hCk⟩ := ih
        set rk := (1 - primalNorm p (x k)) / Real.exp (-c * Real.sqrt k)
        refine ⟨max Ck rk, le_max_of_le_left hCk1, fun n hn ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
        · exact (hCk n hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        · have hle : rk ≤ max Ck rk := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-c * Real.sqrt n)).le
          rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
    obtain ⟨C, hC1, hC⟩ := hfinite_max N₀
    refine ⟨C, by linarith, fun n ↦ ?_⟩
    by_cases hn : n < N₀
    · exact hC n hn
    · push Not at hn
      rw [hx_eq n (hN₀1.trans hn)]
      have hS0 : 0 ≤ S n := (hsp n).2.2.1
      have hb_pos : 0 < b n := (beta_pos_and_actionOf_mem hd hp hS0 (negCumLoss θ n)).1
      have harg_le : -(n : ℝ) * supportFun p (a n) / b n ≤ 0 := by
        rw [neg_mul, neg_div, neg_nonpos]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (supportFun_nonneg p _)) hb_pos.le
      have h1e_nn : 0 ≤ 1 - Real.exp (-(n : ℝ) * supportFun p (a n) / b n) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 harg_le)
      rw [primalNorm_smul hp0, abs_neg, abs_of_nonneg h1e_nn,
        primalNorm_ftlSelect_eq_one hp1 (hN₀ n hn).1, mul_one, sub_sub_cancel]
      exact (hexp_bound n hn).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC1)
  have hS_tend : Tendsto (fun n ↦ S n / (n : ℝ)) atTop (𝓝 (m - supportFun p μ)) := by
    have hdiff_tend : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ⟪x t + ftlSelect p μ, θ t⟫_ℝ) atTop (𝓝 0) := by
      have hnorm_tend : Tendsto (fun t ↦ ‖x t + ftlSelect p μ‖) atTop (𝓝 0) := by
        have := (hx_tend.add_const (ftlSelect p μ)).norm
        simpa [add_neg_cancel] using this
      have havg_tend : Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t + ftlSelect p μ‖) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop] at hnorm_tend ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hnorm_tend (ε / 2) (by positivity)
        let K := ∑ t ∈ Finset.range N, ‖x t + ftlSelect p μ‖
        obtain ⟨M, hM⟩ := exists_nat_gt (2 * K / ε)
        refine ⟨max N (max M 1), fun n hn ↦ ?_⟩
        have hNn : N ≤ n := (le_max_left _ _).trans hn
        have hMn : M ≤ n := (le_max_left M 1).trans ((le_max_right _ _).trans hn)
        have hn1 : 1 ≤ n := (le_max_right M 1).trans ((le_max_right _ _).trans hn)
        have hn_pos : (0 : ℝ) < n := by positivity
        have hsplit : ∑ t ∈ Finset.range n, ‖x t + ftlSelect p μ‖ =
            K + ∑ t ∈ Finset.Ico N n, ‖x t + ftlSelect p μ‖ := by
          dsimp [K]
          rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) hNn,
            ← Finset.range_eq_Ico]
        have htail : ∑ t ∈ Finset.Ico N n, ‖x t + ftlSelect p μ‖ ≤ (n - N : ℕ) * (ε / 2) := by
          calc ∑ t ∈ Finset.Ico N n, ‖x t + ftlSelect p μ‖
              ≤ ∑ _t ∈ Finset.Ico N n, (ε / 2) := Finset.sum_le_sum fun t ht ↦ by
                have := hN t (Finset.mem_Ico.1 ht).1
                simpa [Real.dist_eq] using this.le
            _ = (n - N : ℕ) * (ε / 2) := by simp [Nat.card_Ico]
        have hK_bd : K / (n : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hn_pos]
          have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
          have hMlt : 2 * K / ε < n := lt_of_lt_of_le hM hMn'
          calc K = (ε / 2) * (2 * K / ε) := by field_simp [hε.ne']
            _ < (ε / 2) * n := by gcongr
        have htail_bd : (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico N n, ‖x t + ftlSelect p μ‖ ≤ ε / 2 := by
          have hsub : ((n - N : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n N
          calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico N n, ‖x t + ftlSelect p μ‖
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2)) := by
                gcongr; exact htail.trans (mul_le_mul_of_nonneg_right hsub (by positivity))
            _ = ε / 2 := by field_simp [hn_pos.ne']
        have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t + ftlSelect p μ‖ :=
          mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit, mul_add]
        linarith [show (n : ℝ)⁻¹ * K = K / n by ring]
      have h_abs : ∀ n : ℕ, ‖(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ⟪x t + ftlSelect p μ, θ t⟫_ℝ‖ ≤
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t + ftlSelect p μ‖ := fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        have h1 := abs_inner_le_primalNorm_mul_supportFun hp1 (x t + ftlSelect p μ) (θ t)
        have h2 := primalNorm_le_norm hp (x t + ftlSelect p μ)
        exact h1.trans ((mul_le_mul h2 (hθ t) (supportFun_nonneg p (θ t)) (norm_nonneg _)).trans_eq
          (mul_one _))
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds havg_tend
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall h_abs))
    have hmain_tend : Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, supportFun p (θ t)) -
          ⟪ftlSelect p μ, ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, θ t⟫_ℝ)
        atTop (𝓝 (m - supportFun p μ)) := by
      have hin := (innerSL ℝ (ftlSelect p μ)).continuous.continuousAt.tendsto.comp hmean
      have hres := hnorm.sub hin
      simpa only [innerSL_apply_apply, Function.comp_apply, inner_ftlSelect_self hp1 μ] using hres
    have hsum_tend := hdiff_tend.add hmain_tend
    rw [zero_add] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [S]
    rw [(hsp n).2.1, shiftedLossSum_apply]
    simp_rw [shiftedLoss_apply, inner_add_left, Finset.sum_add_distrib]
    rw [real_inner_smul_right, inner_sum]
    ring
  have h2n_tend : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hq2_tend : Tendsto (fun n : ℕ ↦ q n ^ 2 / (n : ℝ)) atTop
      (𝓝 (mp p * (m - supportFun p μ) / capF2 d p)) := by
    set γ := m - supportFun p μ
    have hγ_nn : 0 ≤ γ := by
      have h_ev : ∀ n : ℕ, 1 ≤ n → supportFun p (((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, θ t) ≤
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, supportFun p (θ t) := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [supportFun_smul hp1, abs_of_pos (inv_pos.2 hn_pos)]
        gcongr
        clear hn hn_pos
        induction n with
        | zero => simp [supportFun_zero hp1]
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact (supportFun_add_le hp1 _ _).trans (by gcongr)
      have ht1 := hsup_cont.continuousAt.tendsto.comp hmean
      exact sub_nonneg.2 (le_of_tendsto_of_tendsto' ht1 hnorm fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [supportFun_zero hp1]
        · exact h_ev n (Nat.pos_of_ne_zero hn))
    rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
    · have h0 : γ = 0 := hγ0.symm
      rw [h0, mul_zero, zero_div]
      have hup : Tendsto (fun n : ℕ ↦ (mp p / capF2 d p) * ((S n + 2) / (n : ℝ))) atTop (𝓝 0) := by
        have hS2 : Tendsto (fun n : ℕ ↦ (S n + 2) / (n : ℝ)) atTop (𝓝 0) := by
          have hS0 : Tendsto (fun n : ℕ ↦ S n / (n : ℝ)) atTop (𝓝 0) := by
            simpa [← h0, γ] using hS_tend
          have h1 : Tendsto (fun n : ℕ ↦ S n / (n : ℝ) + 2 / (n : ℝ)) atTop (𝓝 (0 + 0)) :=
            hS0.add h2n_tend
          rw [add_zero] at h1
          exact h1.congr fun n ↦ by ring
        simpa using (tendsto_const_nhds (x := mp p / capF2 d p)).mul hS2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun n ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hS0 : 0 ≤ S n := (hsp n).2.2.1
      have hq2_le : q n ^ 2 ≤ mp p * (S n + 2) / capF2 d p := by
        have hnum_nn : 0 ≤ mp p * (S n + 2) / capF2 d p :=
          div_nonneg (mul_nonneg (zero_le_one.trans hm1) (by linarith)) hF2_pos.le
        dsimp [q]; rw [beta2_apply]; split_ifs
        · rw [Real.sq_sqrt hnum_nn]
        · rwa [zero_pow two_ne_zero]
      calc q n ^ 2 / (n : ℝ) ≤ (mp p * (S n + 2) / capF2 d p) / (n : ℝ) := by gcongr
        _ = (mp p / capF2 d p) * ((S n + 2) / (n : ℝ)) := by ring
    · have hlim_q : Tendsto (fun n ↦ (mp p / capF2 d p) * ((S n + 2) / (n : ℝ)))
          atTop (𝓝 (mp p * γ / capF2 d p)) := by
        have hS2 : Tendsto (fun n : ℕ ↦ (S n + 2) / (n : ℝ)) atTop (𝓝 γ) := by
          have h1 : Tendsto (fun n : ℕ ↦ S n / (n : ℝ) + 2 / (n : ℝ)) atTop (𝓝 (γ + 0)) :=
            hS_tend.add h2n_tend
          rw [add_zero] at h1
          exact h1.congr fun n ↦ by ring
        have := (tendsto_const_nhds (x := mp p / capF2 d p)).mul hS2
        simpa only [mul_div_assoc, div_mul_eq_mul_div] using this
      refine hlim_q.congr' ?_
      have hev_big : ∀ᶠ n : ℕ in atTop, dStar d p / (n : ℝ) < S n / (n : ℝ) := by
        have h0 : Tendsto (fun n : ℕ ↦ dStar d p / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := dStar d p)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        exact ((hS_tend.sub h0).eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < γ - 0))).mono
          fun n hn ↦ by linarith
      filter_upwards [hev_big, eventually_ge_atTop 1] with n hbig hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hds_le : dStar d p ≤ S n := by
        rw [div_lt_div_iff_of_pos_right hn_pos] at hbig; exact hbig.le
      have hS0 : 0 ≤ S n := (hsp n).2.2.1
      dsimp [q]; rw [beta2_apply, ite_eq_left hds_le,
        Real.sq_sqrt (div_nonneg (mul_nonneg (zero_le_one.trans hm1) (by linarith)) hF2_pos.le)]
      ring
  exact ⟨hx_tend, hS_tend, hq2_tend, c, hc_pos, hC_damp⟩

end EmpiricalLimits

/-! ### 2. Pathwise Collinear Bias (`lem:collinear-bias`) -/

section CollinearBias

private lemma sum_Ico_inv_le_one_add_log (T : ℕ) (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Ico 1 T, (t : ℝ)⁻¹ ≤ 1 + Real.log (T : ℝ) := by
  have hup : ∑ t ∈ Finset.Ico 1 T, (t : ℝ)⁻¹ ≤ 1 + Real.log ((T - 1 : ℕ) : ℝ) := by
    induction T, hT using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top (Nat.one_le_of_lt hk)]
      have hk0 : (0 : ℝ) < k := by positivity
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hlog : (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
        rw [Real.log_div hk1.ne' hk0.ne'] at h1
        have hk_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(k : ℝ)⁻¹ := by
          have : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast (show k - 1 + 1 = k by omega)
          field_simp [hk0.ne']; linarith
        linarith
      have hk_eq : (k + 1 - 1 : ℕ) = k := by omega
      rw [hk_eq]
      linarith
  have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  exact hup.trans (add_le_add le_rfl (Real.log_le_log hTm1_pos (by exact_mod_cast Nat.sub_le T 1)))

private lemma harm_o1_tendsto_zero (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Ico 1 T, f t / (t : ℝ)) / Real.log T)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / 2) (by positivity)
  let K := ∑ t ∈ Finset.Ico 1 (max N 1), |f t| / (t : ℝ)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (max (4 * K / ε) 2))
  refine ⟨max (max N 2) T₀, fun T hT ↦ ?_⟩
  have hT2 : 2 ≤ T := (le_max_right N 2).trans ((le_max_left _ _).trans hT)
  have hTN : N ≤ T := (le_max_left N 2).trans ((le_max_left _ _).trans hT)
  have hT0 : T₀ ≤ T := (le_max_right _ _).trans hT
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT2)
  have hM := hT₀ T hT0
  have hM1 : 4 * K / ε < Real.log (T : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hM2 : 2 < Real.log (T : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  let N' := max N 1
  have hN'1 : 1 ≤ N' := le_max_right _ _
  have hN'T : N' ≤ T := max_le hTN (by omega)
  have hsplit : |∑ t ∈ Finset.Ico 1 T, f t / (t : ℝ)| ≤
      K + ∑ t ∈ Finset.Ico N' T, |f t| * (t : ℝ)⁻¹ := by
    rw [← Finset.sum_Ico_consecutive _ hN'1 hN'T]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
      have ht_pos : (0 : ℝ) < t := by have := (Finset.mem_Ico.1 ht).1; positivity
      rw [abs_div, abs_of_pos ht_pos]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
      have ht_pos : (0 : ℝ) < t := by
        have := hN'1.trans (Finset.mem_Ico.1 ht).1; positivity
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 ht_pos)]
  have htail : ∑ t ∈ Finset.Ico N' T, |f t| * (t : ℝ)⁻¹ ≤ (ε / 2) * (1 + Real.log (T : ℝ)) := by
    have h1 : ∀ t ∈ Finset.Ico N' T, |f t| * (t : ℝ)⁻¹ ≤ (ε / 2) * (t : ℝ)⁻¹ := fun t ht ↦ by
      have htN : N ≤ t := (le_max_left N 1).trans (Finset.mem_Ico.1 ht).1
      have hf_le : |f t| ≤ ε / 2 := by simpa [Real.dist_eq] using (hN t htN).le
      exact mul_le_mul_of_nonneg_right hf_le (inv_nonneg.2 (Nat.cast_nonneg t))
    have hharm_sub : ∑ t ∈ Finset.Ico N' T, (t : ℝ)⁻¹ ≤ ∑ t ∈ Finset.Ico 1 T, (t : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hN'1 le_rfl)
        (fun _ _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    calc ∑ t ∈ Finset.Ico N' T, |f t| * (t : ℝ)⁻¹
        ≤ ∑ t ∈ Finset.Ico N' T, (ε / 2) * (t : ℝ)⁻¹ := Finset.sum_le_sum h1
      _ = (ε / 2) * ∑ t ∈ Finset.Ico N' T, (t : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 2) * (1 + Real.log (T : ℝ)) := by
          gcongr; exact hharm_sub.trans (sum_Ico_inv_le_one_add_log T hT2)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos, div_lt_iff₀ hlog_pos]
  have hK_lt : K < (ε / 4) * Real.log (T : ℝ) := by
    have := mul_lt_mul_of_pos_left hM1 (by positivity : 0 < ε / 4)
    rwa [show (ε / 4) * (4 * K / ε) = K by field_simp [hε.ne']] at this
  have h2_lt : ε / 2 < (ε / 4) * Real.log (T : ℝ) := by nlinarith
  have hrest : K + (ε / 2) * (1 + Real.log (T : ℝ)) < ε * Real.log (T : ℝ) := by linarith
  exact hsplit.trans_lt ((add_le_add le_rfl htail).trans_lt hrest)

private lemma abel_harmonic_tendsto (ξ : ℕ → ℝ) (ρ : ℝ)
    (hmean : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, ξ t) atTop (𝓝 ρ)) :
    Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.Ico 1 T, ξ t / (t : ℝ)) / Real.log T) atTop (𝓝 ρ) := by
  let V : ℕ → ℝ := fun n ↦ ∑ t ∈ Finset.range n, ξ t
  let e : ℕ → ℝ := fun n ↦ V n - ρ * (n : ℝ)
  have he_tend : Tendsto (fun n : ℕ ↦ e n / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := hmean.sub (tendsto_const_nhds (x := ρ))
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp [e, V]; field_simp [hn_pos.ne']
  have hab_id : ∀ T : ℕ, 2 ≤ T →
      ∑ t ∈ Finset.Ico 1 T, ξ t / (t : ℝ) =
        ρ * (∑ t ∈ Finset.Ico 1 T, ((t : ℝ)⁻¹)) +
          (e T / ((T - 1 : ℕ) : ℝ) - e 1 +
            ∑ t ∈ Finset.Ico 1 (T - 1), e (t + 1) / ((t : ℝ) * ((t : ℝ) + 1))) := by
    intro T hT2
    have hsum_ξ : ∀ M : ℕ, ∑ t ∈ Finset.Ico 1 M, ξ t / (t : ℝ) =
        ∑ t ∈ Finset.Ico 1 M, (V (t + 1) - V t) / (t : ℝ) := fun M ↦
      Finset.sum_congr rfl fun t _ ↦ by dsimp [V]; rw [Finset.sum_range_succ]; ring
    have hsbp : ∑ t ∈ Finset.Ico 1 T, (V (t + 1) - V t) / (t : ℝ) =
        V T / ((T - 1 : ℕ) : ℝ) - V 1 +
          ∑ t ∈ Finset.Ico 1 (T - 1), V (t + 1) * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := by
      clear hmean he_tend hsum_ξ
      induction T, hT2 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hk1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le hk
        rw [Finset.sum_Ico_succ_top (Nat.one_le_of_lt hk), ih,
          show k + 1 - 1 = (k - 1) + 1 by omega, Finset.sum_Ico_succ_top hk1,
          show ((k - 1 : ℕ) + 1 : ℕ) = k by omega]
        have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast (show (k - 1) + 1 = k by omega)
        push_cast; rw [← hsub]; ring
    have hr_id : ρ * (∑ t ∈ Finset.Ico 1 T, ((t : ℝ)⁻¹)) =
        ρ * (T : ℝ) / ((T - 1 : ℕ) : ℝ) - ρ * (1 : ℝ) +
          ∑ t ∈ Finset.Ico 1 (T - 1),
            (ρ * ((t + 1 : ℕ) : ℝ)) * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := by
      clear hmean he_tend hsbp hsum_ξ
      induction T, hT2 using Nat.le_induction with
      | base =>
        rw [show Finset.Ico 1 2 = {1} by decide]
        simp; ring
      | succ k hk ih =>
        have hk1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le hk
        rw [Finset.sum_Ico_succ_top (Nat.one_le_of_lt hk), mul_add, ih,
          show k + 1 - 1 = (k - 1) + 1 by omega, Finset.sum_Ico_succ_top hk1,
          show ((k - 1 : ℕ) + 1 : ℕ) = k by omega]
        have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast (show (k - 1) + 1 = k by omega)
        have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hk0 : (0 : ℝ) < k := by positivity
        push_cast; rw [← hsub]; field_simp [hk_pos.ne', hk0.ne']; ring
    rw [hsum_ξ T, hsbp]
    have hterm : ∀ t ∈ Finset.Ico 1 (T - 1),
        e (t + 1) / ((t : ℝ) * ((t : ℝ) + 1)) =
          (V (t + 1) - ρ * ((t + 1 : ℕ) : ℝ)) * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := by have := (Finset.mem_Ico.1 ht).1; positivity
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      dsimp [e]; rw [hcast]; field_simp [ht_pos.ne']; ring
    rw [hr_id, Finset.sum_congr rfl hterm]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    dsimp [e]; ring
  have hharm_tend : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Ico 1 T, ((t : ℝ)⁻¹)) / Real.log T)
      atTop (𝓝 1) := by
    have hlo_all : ∀ T : ℕ, 2 ≤ T → Real.log (T : ℝ) ≤ ∑ t ∈ Finset.Ico 1 T, ((t : ℝ)⁻¹) := by
      intro T hT
      clear hmean he_tend hab_id
      induction T, hT using Nat.le_induction with
      | base =>
        rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
        norm_num
        linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top (Nat.one_le_of_lt hk)]
        have hk0 : (0 : ℝ) < k := by positivity
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
          rw [Real.log_div hk1.ne' hk0.ne'] at h1
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast] at h1 ⊢
          have : ((k : ℝ) + 1) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by field_simp [hk0.ne']; ring
          linarith
        linarith
    have hupp : Tendsto (fun T : ℕ ↦ (1 + Real.log (T : ℝ)) / Real.log T) atTop (𝓝 1) := by
      have heq : (fun T : ℕ ↦ (1 + Real.log (T : ℝ)) / Real.log T) =ᶠ[atTop]
          fun T : ℕ ↦ (Real.log T)⁻¹ + 1 := by
        filter_upwards [eventually_ge_atTop 2] with T hT
        have hl : Real.log (T : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hT)).ne'
        field_simp [hl]
      refine Tendsto.congr' heq.symm ?_
      simpa using (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.add
        tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 2] with T hT
    · exact (one_le_div (Real.log_pos (by exact_mod_cast hT))).2 (hlo_all T hT)
    · exact div_le_div_of_nonneg_right (sum_Ico_inv_le_one_add_log T hT)
        (Real.log_pos (by exact_mod_cast hT)).le
  have herr1 : Tendsto (fun T : ℕ ↦ (e T / ((T - 1 : ℕ) : ℝ)) / Real.log T) atTop (𝓝 0) := by
    have hev : (fun T : ℕ ↦ (e T / ((T - 1 : ℕ) : ℝ)) / Real.log T) =ᶠ[atTop]
        fun T : ℕ ↦ ((e T / (T : ℝ)) * ((T : ℝ) / ((T - 1 : ℕ) : ℝ))) / Real.log T := by
      filter_upwards [eventually_ge_atTop 2] with T hT
      have hT0 : (T : ℝ) ≠ 0 := by positivity
      field_simp [hT0]
    refine Tendsto.congr' hev.symm ?_
    have hratio : Tendsto (fun T : ℕ ↦ (T : ℝ) / ((T - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : (fun T : ℕ ↦ (T : ℝ) / ((T - 1 : ℕ) : ℝ)) =ᶠ[atTop]
          fun T : ℕ ↦ (1 - (T : ℝ)⁻¹)⁻¹ := by
        filter_upwards [eventually_ge_atTop 2] with T hT
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        have hsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
          have : 1 ≤ T := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        rw [hsub]; field_simp [hT0]
      refine Tendsto.congr' heq.symm ?_
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
    simpa [div_eq_mul_inv] using (he_tend.mul hratio).mul
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have herr2 : Tendsto (fun T : ℕ ↦ (-e 1) / Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := -e 1)).mul
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have herr3 : Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.Ico 1 (T - 1), e (t + 1) / ((t : ℝ) * ((t : ℝ) + 1))) / Real.log T)
      atTop (𝓝 0) := by
    have hterm_tend : Tendsto (fun t : ℕ ↦ e (t + 1) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := he_tend.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun t ↦ ?_
      simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have ho1 := harm_o1_tendsto_zero (fun t ↦ e (t + 1) / ((t : ℝ) + 1)) hterm_tend
    have hlast : Tendsto (fun T : ℕ ↦ (e T / (T : ℝ)) / (((T - 1 : ℕ) : ℝ) * Real.log T))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℕ ↦ (e T / (T : ℝ)) *
          ((((T - 1 : ℕ) : ℝ))⁻¹ * (Real.log T)⁻¹)) atTop (𝓝 (0 * (0 * 0))) := by
        have htm1 : Tendsto (fun T : ℕ ↦ (((T - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
          have : Tendsto (fun T : ℕ ↦ ((T - 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp
              (tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun _ h ↦ by omega⟩)
          exact this.inv_tendsto_atTop
        exact he_tend.mul (htm1.mul
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
      rw [mul_zero, mul_zero] at h1
      exact h1.congr fun T ↦ by ring
    have hdiff := ho1.sub hlast
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have h1 : 1 ≤ T - 1 := by omega
    have hsub : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast (show T - 1 + 1 = T by omega)
    have hT_eq : T = (T - 1) + 1 := by omega
    have heq_sub : ∑ t ∈ Finset.Ico 1 T, (e (t + 1) / ((t : ℝ) + 1)) / (t : ℝ) =
        (∑ t ∈ Finset.Ico 1 (T - 1), e (t + 1) / ((t : ℝ) * ((t : ℝ) + 1))) +
          (e T / (T : ℝ)) / ((T - 1 : ℕ) : ℝ) := by
      conv_lhs => rw [hT_eq]
      rw [Finset.sum_Ico_succ_top h1, show T - 1 + 1 = T by omega]
      have hterm_eq : ∀ t : ℕ, e (t + 1) / ((t : ℝ) + 1) / (t : ℝ) =
          e (t + 1) / ((t : ℝ) * ((t : ℝ) + 1)) := fun t ↦ by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [Finset.sum_congr rfl fun t _ ↦ hterm_eq t, hsub]
    rw [heq_sub]; ring
  have hsum_all := ((tendsto_const_nhds (x := ρ)).mul hharm_tend).add (herr1.add (herr2.add herr3))
  rw [mul_one, add_zero, add_zero, add_zero] at hsum_all
  refine hsum_all.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  rw [hab_id T hT]
  ring

/-- Lemma `lem:collinear-bias`: collinear bounded sequence `θ_t = ξ_t η` with `h(η) = 1`,
`n⁻¹ ∑ ξ_t → ρ > 0`, and `n⁻¹ ∑ |ξ_t| → m` gives
`Reg_T / log T → (m_p γ / (2 ρ \bar F_2)) ∇h(η)ᵀ ∇²h(η) ∇h(η)` for Algorithm 1. -/
theorem algOneClock_collinear_bias {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (η : EuclideanSpace ℝ (Fin d)) (hη : supportFun p η = 1)
    (hp2 : p = 2 ∨ ∀ i, η.ofLp i ≠ 0) (ξ : ℕ → ℝ) (hξ : ∀ t, |ξ t| ≤ 1) (ρ m : ℝ) (hρ : 0 < ρ)
    (hmeanξ : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, ξ t) atTop (𝓝 ρ))
    (habsξ : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, |ξ t|) atTop (𝓝 m)) :
    let θ : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ ξ t • η
    let γ := m - ρ
    Tendsto (fun T : ℕ ↦ regret p (algOneClockAction p θ) θ T / Real.log T) atTop
      (𝓝 ((mp p * γ / (2 * ρ * capF2 d p)) *
        ((ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp)))) := by
  intro θ γ
  have hp1 : 1 < p := by linarith
  have hη0 : η ≠ 0 := fun h ↦ by rw [h, supportFun_zero hp1] at hη; norm_num at hη
  have hθ_bd : ∀ t, supportFun p (θ t) ≤ 1 := fun t ↦ by
    dsimp [θ]; rw [supportFun_smul hp1, hη, mul_one]; exact hξ t
  have hmean_θ : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, θ t)
      atTop (𝓝 (ρ • η)) := by
    have h1 := hmeanξ.smul_const η
    refine h1.congr fun n ↦ ?_
    dsimp [θ]; rw [← Finset.sum_smul, smul_smul]
  have hnorm_θ : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, supportFun p (θ t))
      atTop (𝓝 m) := by
    refine habsξ.congr fun n ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [θ]; rw [supportFun_smul hp1, hη, mul_one]
  have hμ0 : ρ • η ≠ 0 := smul_ne_zero hρ.ne' hη0
  have hsup_μ : supportFun p (ρ • η) = ρ := by
    rw [supportFun_smul hp1, abs_of_pos hρ, hη, mul_one]
  obtain ⟨hx_tend, hS_tend, hq2_tend, _, _, _⟩ :=
    algOneClock_empirical_limits hd hp θ hθ_bd (ρ • η) hμ0 m hmean_θ hnorm_θ
  rw [hsup_μ] at hS_tend hq2_tend
  have hf_μ : ftlSelect p (ρ • η) = ftlSelect p η := ftlSelect_smul_pos hp1 hρ η
  rw [hf_μ] at hx_tend
  have hsp := (algOneClock_state_spec hd hp θ).1
  obtain ⟨_, _, B, hB_pos, hb_le⟩ := algOneClock_temp_bounds hd hp θ hθ_bd
  let V : ℕ → ℝ := fun n ↦ ∑ t ∈ Finset.range n, ξ t
  let x : ℕ → EuclideanSpace ℝ (Fin d) := algOneClockAction p θ
  let S : ℕ → ℝ := fun n ↦ (algOneClockState p θ n).shiftedSum
  let b : ℕ → ℝ := fun n ↦ beta1 d p (S n)
  let q : ℕ → ℝ := fun n ↦ beta2 d p (S n)
  have hV_tend : Tendsto (fun n : ℕ ↦ V n / (n : ℝ)) atTop (𝓝 ρ) :=
    hmeanξ.congr fun n ↦ by dsimp [V]; ring
  have hV_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < V n ∧ (ρ / 2) * (n : ℝ) ≤ V n := by
    have hev := hV_tend.eventually (Ici_mem_nhds (half_lt_self hρ))
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn_pos] at hn
    exact ⟨lt_of_lt_of_le (mul_pos (half_pos hρ) hn_pos) hn, hn⟩
  obtain ⟨δ, hδ_pos, Ctay, _, hTaylor⟩ :=
    supportBregman_taylor_locallyUniform hp hη0 hp2
  let a : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ η + (q n / V n) • x n
  have hqn_V_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n / V n) ^ 2) atTop
      (𝓝 (mp p * γ / (ρ ^ 2 * capF2 d p))) := by
    have hV2_inv : Tendsto (fun n : ℕ ↦ ((V n / (n : ℝ)) ^ 2)⁻¹) atTop (𝓝 (ρ ^ 2)⁻¹) :=
      (hV_tend.pow 2).inv₀ (pow_ne_zero 2 hρ.ne')
    have hprod := hq2_tend.mul hV2_inv
    rw [show (mp p * γ / capF2 d p) * (ρ ^ 2)⁻¹ = mp p * γ / (ρ ^ 2 * capF2 d p) by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [hV_pos_ev, eventually_ge_atTop 1] with n hVn hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hV0 : V n ≠ 0 := hVn.1.ne'
    have hq_eq : beta2 d p (algOneClockState p θ n).shiftedSum = q n := rfl
    rw [hq_eq]
    field_simp [hn0, hV0]
  have hqV_tend : Tendsto (fun n : ℕ ↦ (q n / V n) • x n) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n : ℕ ↦ ‖(q n / V n) • x n‖) atTop (𝓝 0) := by
      have hbd_n : Tendsto (fun n : ℕ ↦
          Real.sqrt (n : ℝ) * |q n / V n| * (d : ℝ) ^ (1 / 2 - 1 / p) / Real.sqrt (n : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * (q n / V n) ^ 2))
            atTop (𝓝 (Real.sqrt (mp p * γ / (ρ ^ 2 * capF2 d p)))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hqn_V_tend
        have h2 := (h1.mul_const ((d : ℝ) ^ (1 / 2 - 1 / p))).mul
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        rw [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        dsimp only [Function.comp_apply, Pi.inv_apply]
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_n
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsnz : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
      have hx_bd : ‖x n‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) := by
        have := norm_le_dim_mul_primalNorm hp (x n)
        exact this.trans (mul_le_of_le_one_right (by positivity) (mem_lpBall_iff.1 (hsp n).2.2.2))
      rw [norm_smul, Real.norm_eq_abs, show Real.sqrt (n : ℝ) * |q n / V n| *
          (d : ℝ) ^ (1 / 2 - 1 / p) / Real.sqrt (n : ℝ) =
          |q n / V n| * (d : ℝ) ^ (1 / 2 - 1 / p) by field_simp [hsnz]]
      gcongr
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  have ha_tend : Tendsto a atTop (𝓝 η) := by simpa [a] using tendsto_const_nhds.add hqV_tend
  have hx_eq : ∀ᶠ n : ℕ in atTop,
      x n = -(1 - Real.exp (-(V n * supportFun p (a n)) / b n)) • ftlSelect p (a n) := by
    filter_upwards [hV_pos_ev] with n hVn
    have hS0 : 0 ≤ S n := (hsp n).2.2.1
    obtain ⟨hb1, hq2, _⟩ := beta_pos_and_actionOf_mem hd hp hS0 (negCumLoss θ n)
    have heff := potBQ_effective_dual_point hp1 hb1 hq2 (negCumLoss θ n)
    have hx_y : x n = ∇ (potBQ p (b n) (q n)) (negCumLoss θ n) := by
      dsimp [x, b, q, S]
      rw [algOneClockAction_apply, actionOf_apply, (hsp n).1]
    have hx_rad : x n = radialAction p (b n) (negCumLoss θ n - q n • x n) := by
      rw [hx_y]; dsimp [b, q, S]; exact heff.1
    have hy_eq : negCumLoss θ n - q n • x n = -(V n • a n) := by
      rw [negCumLoss_apply]
      have hsum : ∑ t ∈ Finset.range n, θ t = V n • η := by
        dsimp [θ, V]; rw [Finset.sum_smul]
      have hVa : V n • a n = V n • η + V n • ((q n / V n) • x n) := smul_add _ _ _
      have hVq : V n • ((q n / V n) • x n) = q n • x n := by
        rw [smul_smul, mul_div_cancel₀ _ hVn.1.ne']
      rw [hsum, hVa, hVq]; abel
    rw [hx_rad, hy_eq, radialAction_neg_smul hp1 hb1 hVn.1 (a n), neg_div]
  let Q : ℝ := (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp)
  let Γ : ℝ := (mp p * γ / (2 * ρ ^ 2 * capF2 d p)) * Q
  let dseq : ℕ → ℝ := fun t ↦ 1 + ⟪η, x t⟫_ℝ
  have hsup_cont : Continuous (supportFun (d := d) p) := continuous_supportFun hp1
  have ha_h_tend : Tendsto (fun n ↦ supportFun p (a n)) atTop (𝓝 1) := by
    rw [← hη]; exact hsup_cont.continuousAt.tendsto.comp ha_tend
  have hev_h : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ supportFun p (a n) :=
    ha_h_tend.eventually (Ici_mem_nhds (by norm_num))
  let c' : ℝ := ρ / (8 * B)
  have hc'_pos : 0 < c' := by positivity
  have hexp_all : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(V n * supportFun p (a n)) / b n) ≤ Real.exp (-c' * Real.sqrt n) := by
    filter_upwards [hV_pos_ev, hev_h, eventually_ge_atTop 1] with n hVn hha hn1
    have hS0 : 0 ≤ S n := (hsp n).2.2.1
    have hb_pos : 0 < b n := (beta_pos_and_actionOf_mem hd hp hS0 (negCumLoss θ n)).1
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hsq2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hbd : c' * Real.sqrt n ≤ V n * supportFun p (a n) / b n := by
      rw [le_div_iff₀ hb_pos]
      have hsq_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
        (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      calc (c' * Real.sqrt n) * b n ≤ (c' * Real.sqrt n) * (B * (2 * Real.sqrt n)) := by
            gcongr; exact (hb_le n).trans (mul_le_mul_of_nonneg_left hsq2 hB_pos.le)
        _ = (ρ / 4) * (Real.sqrt n * Real.sqrt n) := by dsimp [c']; field_simp [hB_pos.ne']; ring
        _ = (ρ / 2 * (n : ℝ)) * (1 / 2) := by rw [← hsq_eq]; ring
        _ ≤ V n * supportFun p (a n) := mul_le_mul hVn.2 hha (by positivity) hVn.1.le
    rw [Real.exp_le_exp]
    linarith [show -(V n * supportFun p (a n)) / b n = -(V n * supportFun p (a n) / b n) by ring]
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-(V n * supportFun p (a n)) / b n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-c' * Real.sqrt n)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -c' * Real.sqrt n) atTop atBot := by
        rw [tendsto_atBot]
        intro r
        have hsq := (tendsto_atTop.1 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
          ((-r) / c')
        refine hsq.mono fun n hn ↦ ?_
        have := mul_le_mul_of_nonneg_left hn hc'_pos.le
        rw [mul_div_cancel₀ _ hc'_pos.ne'] at this
        dsimp only [Function.comp_apply] at this
        linarith
      exact Real.tendsto_exp_atBot.comp hneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hexp_all
  have hexp_n : Tendsto (fun n : ℕ ↦
      (n : ℝ) * Real.exp (-(V n * supportFun p (a n)) / b n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c' * Real.sqrt n)) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦
          (c' ^ 2)⁻¹ * ((c' * Real.sqrt n) ^ 2 * Real.exp (-c' * Real.sqrt n)))
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun y : ℝ ↦ y ^ 2 * Real.exp (-y)) atTop (𝓝 0) := by
          simpa [neg_mul] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have hc_sq : Tendsto (fun n : ℕ ↦ c' * Real.sqrt n) atTop atTop :=
          Tendsto.const_mul_atTop hc'_pos
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using (tendsto_const_nhds (x := (c' ^ 2)⁻¹)).mul (hpow.comp hc_sq)
      refine hup.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), neg_mul]
      field_simp [hc'_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (hexp_all.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n))
  have hdseq_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * dseq n) atTop (𝓝 Γ) := by
    have hquad_tend : Tendsto (fun n : ℕ ↦
        (n : ℝ) * ((1 / 2 : ℝ) * (((q n / V n) • x n).ofLp ⬝ᵥ
          (supportHessian p η *ᵥ ((q n / V n) • x n).ofLp)))) atTop (𝓝 Γ) := by
      have hquad_x : Tendsto (fun n : ℕ ↦
          (x n).ofLp ⬝ᵥ (supportHessian p η *ᵥ (x n).ofLp)) atTop (𝓝 Q) := by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            z.ofLp ⬝ᵥ (supportHessian p η *ᵥ z.ofLp)) := by
          have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
              z.ofLp ⬝ᵥ (supportHessian p η *ᵥ z.ofLp)) =
              fun z ↦ ⟪z, supportHessianCLM p η z⟫_ℝ := funext fun z ↦ by
            simp [supportHessianCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]
          rw [heq]
          exact continuous_id.inner (supportHessianCLM p η).continuous
        have ht := hcont.continuousAt.tendsto.comp hx_tend
        have hnegQ :
            (-ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (-ftlSelect p η).ofLp) = Q := by
          simp [Q, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
        rwa [hnegQ] at ht
      have hprod := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hqn_V_tend.mul hquad_x)
      rw [show (1 / 2 : ℝ) * (mp p * γ / (ρ ^ 2 * capF2 d p) * Q) = Γ by dsimp [Γ]; ring] at hprod
      refine hprod.congr fun n ↦ ?_
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    have hrem_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖(q n / V n) • x n‖ ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (q n / V n) ^ 2) *
          ‖(q n / V n) • x n‖ * ‖x n‖ ^ 2) atTop
          (𝓝 ((mp p * γ / (ρ ^ 2 * capF2 d p)) * 0 * ‖-ftlSelect p η‖ ^ 2)) :=
        ((hqn_V_tend.mul (tendsto_norm_zero.comp hqV_tend)).mul
          ((continuous_norm.continuousAt.tendsto.comp hx_tend).pow 2))
      rw [mul_zero, zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [norm_smul, Real.norm_eq_abs, pow_three, ← sq_abs (q n / V n)]; ring
    have hbr_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * supportBregman p η (a n)) atTop (𝓝 Γ) := by
      have hev_tay : ∀ᶠ n : ℕ in atTop,
          |(n : ℝ) * supportBregman p η (a n) -
            (n : ℝ) * ((1 / 2 : ℝ) * (((q n / V n) • x n).ofLp ⬝ᵥ
              (supportHessian p η *ᵥ ((q n / V n) • x n).ofLp)))| ≤
            Ctay * ((n : ℝ) * ‖(q n / V n) • x n‖ ^ 3) := by
        have hev_d := (tendsto_norm_zero.comp hqV_tend).eventually (Iic_mem_nhds hδ_pos)
        filter_upwards [hev_d] with n hn
        have hT := (hTaylor η (Metric.mem_closedBall_self hδ_pos.le) ((q n / V n) • x n) hn).2
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have ha_eq : η + (q n / V n) • x n = a n := rfl
        rw [ha_eq] at hT
        calc |(n : ℝ) * supportBregman p η (a n) -
              (n : ℝ) * ((1 / 2 : ℝ) * (((q n / V n) • x n).ofLp ⬝ᵥ
                (supportHessian p η *ᵥ ((q n / V n) • x n).ofLp)))|
            = (n : ℝ) * |supportBregman p η (a n) -
                (1 / 2 : ℝ) * (((q n / V n) • x n).ofLp ⬝ᵥ
                  (supportHessian p η *ᵥ ((q n / V n) • x n).ofLp))| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg hn0]
          _ ≤ (n : ℝ) * (Ctay * ‖(q n / V n) • x n‖ ^ 3) := mul_le_mul_of_nonneg_left hT hn0
          _ = Ctay * ((n : ℝ) * ‖(q n / V n) • x n‖ ^ 3) := by ring
      have hsub_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * supportBregman p η (a n) -
          (n : ℝ) * ((1 / 2 : ℝ) * (((q n / V n) • x n).ofLp ⬝ᵥ
            (supportHessian p η *ᵥ ((q n / V n) • x n).ofLp)))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa using (tendsto_const_nhds (x := Ctay)).mul hrem_tend)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_tay)
      simpa using hsub_tend.add hquad_tend
    have hd_all := hexp_n.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).mul hbr_tend)
    rw [sub_zero, one_mul, zero_add] at hd_all
    refine hd_all.congr' ?_
    filter_upwards [hx_eq] with n hxn
    dsimp [dseq]
    rw [hxn, inner_smul_right, supportBregman_apply, hη, real_inner_comm η (ftlSelect p (a n))]
    ring
  have hmain_harm : Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.Ico 1 T, ξ t * dseq t) / Real.log T) atTop (𝓝 (Γ * ρ)) := by
    let err : ℕ → ℝ := fun t ↦ (t : ℝ) * dseq t - Γ
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      simpa [err] using hdseq_tend.sub (tendsto_const_nhds (x := Γ))
    have herr_o1 : Tendsto (fun T : ℕ ↦
        (∑ t ∈ Finset.Ico 1 T, (ξ t * err t) / (t : ℝ)) / Real.log T) atTop (𝓝 0) := by
      have hξerr_tend : Tendsto (fun t ↦ ξ t * err t) atTop (𝓝 0) := by
        have hup : Tendsto (fun t ↦ |err t|) atTop (𝓝 0) := by
          simpa using herr_tend.abs
        exact tendsto_zero_iff_norm_tendsto_zero.2
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hξ t)))
      exact harm_o1_tendsto_zero (fun t ↦ ξ t * err t) hξerr_tend
    have hsum_comb := ((tendsto_const_nhds (x := Γ)).mul (abel_harmonic_tendsto ξ ρ hmeanξ)).add
      herr_o1
    rw [add_zero] at hsum_comb
    refine hsum_comb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T _
    have hterm : ∀ t ∈ Finset.Ico 1 T,
        ξ t * dseq t = Γ * (ξ t / (t : ℝ)) + ξ t * err t / (t : ℝ) := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := by have := (Finset.mem_Ico.1 ht).1; positivity
      dsimp [err]; field_simp [ht_pos.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, add_div,
      mul_div_assoc]
  have hterm0 : Tendsto (fun T : ℕ ↦ (ξ 0 * dseq 0) / Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ξ 0 * dseq 0)).mul
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hfin := hterm0.add hmain_harm
  rw [zero_add, show Γ * ρ = (mp p * γ / (2 * ρ * capF2 d p)) * Q by
    dsimp [Γ]; field_simp [hρ.ne']] at hfin
  refine hfin.congr' ?_
  filter_upwards [hV_pos_ev, eventually_ge_atTop 2] with T hVT hT2
  have hreg_eq : regret p x θ T = ξ 0 * dseq 0 + ∑ t ∈ Finset.Ico 1 T, ξ t * dseq t := by
    have hY : negCumLoss θ T = -(V T • η) := by
      rw [negCumLoss_apply]; dsimp [θ, V]; rw [Finset.sum_smul]
    have hsup : supportFun p (negCumLoss θ T) = V T := by
      rw [hY, supportFun_neg, supportFun_smul hp1, abs_of_pos hVT.1, hη, mul_one]
    have hsum : ∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ = ∑ t ∈ Finset.range T, ξ t * ⟪η, x t⟫_ℝ :=
      Finset.sum_congr rfl fun t _ ↦ by
        dsimp [θ]; rw [inner_smul_right, real_inner_comm (x t) η]
    have hreg : regret p x θ T = ∑ t ∈ Finset.range T, ξ t * dseq t := by
      rw [regret_apply, hsum, hsup]
      dsimp [V, dseq]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hreg, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  rw [hreg_eq, add_div]

end CollinearBias

end Papers.arxiv_2610_36097
