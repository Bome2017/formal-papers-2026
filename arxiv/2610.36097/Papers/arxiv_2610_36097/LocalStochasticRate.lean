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

public import Papers.arxiv_2610_36097.LocalStochastic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2610_36097.MeasurableLearners

/-!
# Local Curvature Stochastic Limits for Algorithm 1 and Algorithm 2 (`prop:local-stochastic`)

Formalization of `algOneClock_local_excess_loss`, `algOneClock_local_regret_limit`,
`algLpHybrid_local_regret_limsup`, and `prop_local_stochastic` (`prop:local-stochastic`) from
Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_stochastic_core.tex:84-103` and
`olo_paper_stochastic_proofs.tex:252-319`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2610_36097

section LocalRateHelpers

private lemma hd_ge_one_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    1 ≤ d :=
  Nat.pos_of_ne_zero fun h0 ↦ hv (by subst h0; ext i; exact i.elim0)

private lemma measurable_ftlSelect {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Measurable (ftlSelect (d := d) p) := by
  have hr : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  rw [show ftlSelect (d := d) p = fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦
      Convex.lpPowerDeriv (dualExp p) (y.ofLp i) / supportFun p y ^ (dualExp p - 1)) by
    ext y i; simp [ftlSelect_apply, Convex.lpVecNormGrad_apply, ← supportFun_apply]]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i ↦
    (((Convex.continuous_lpPowerDeriv hr).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).measurable).div
      ((continuous_supportFun hp).rpow_const fun _ ↦ Or.inr (sub_pos.2 hr).le).measurable)

private lemma algOneClock_effective_mean_action {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    let S := (algOneClockState p θ n).shiftedSum
    let b := beta1 d p S
    let q := beta2 d p S
    let x := algOneClockAction p θ n
    let a := empMean θ n + (q / (n : ℝ)) • x
    x = -(1 - Real.exp (-(n : ℝ) * supportFun p a / b)) • ftlSelect p a := by
  have hp1 : 1 < p := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsp := (algOneClock_state_spec hd hp θ).1 n
  obtain ⟨hb1, hq2, _⟩ := beta_pos_and_actionOf_mem hd hp hsp.2.2.1 (negCumLoss θ n)
  have heff := potBQ_effective_dual_point hp1 hb1 hq2 (negCumLoss θ n)
  intro S b q x a
  have hx_rad : x = radialAction p b (negCumLoss θ n - q • x) := by
    rw [show x = actionOf p S (negCumLoss θ n) by dsimp [x, S]; rw [algOneClockAction_apply, hsp.1],
      actionOf_apply]
    exact heff.1
  have hy_eq : negCumLoss θ n - q • x = -((n : ℝ) • a) := by
    dsimp [a]
    rw [negCumLoss_apply, smul_add, empMean_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne',
      one_smul, smul_smul, mul_div_cancel₀ _ hn_pos.ne']
    abel
  rw [hx_rad, hy_eq, radialAction_apply, supportFun_neg, supportFun_smul hp1, abs_of_pos hn_pos,
    ftlSelect_neg, ftlSelect_smul_pos hp1 hn_pos, smul_neg, neg_smul, neg_mul]

private def beta1Coeff (d : ℕ) (p : ℝ) : ℝ :=
  max (epsP p * (dStar d p + 2) ^ (1 / dualExp p)) (Real.sqrt (2 * mp p / capF2 d p))

private lemma beta1Coeff_pos {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) : 0 < beta1Coeff d p :=
  lt_max_of_lt_left (mul_pos (epsP_bounds hp).1
    (Real.rpow_pos_of_pos (by linarith [(dStar_identities hd hp).2.2.2.1]) _))

private lemma algOneClock_unif_temp_bounds {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t, supportFun p (θ t) ≤ 1) (n : ℕ) :
    beta2 d p (algOneClockState p θ n).shiftedSum ≤
      2 * Real.sqrt (mp p / capF2 d p) * Real.sqrt n ∧
    beta1 d p (algOneClockState p θ n).shiftedSum ≤ beta1Coeff d p * Real.sqrt (n + 1) := by
  have hm1 := (dStar_identities hd hp).1
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  have hsp := (algOneClock_state_spec hd hp θ).1
  have hq_le := (algOneClock_temp_bounds hd hp θ hθ).2.1 n
  set u := (algOneClockState p θ n).shiftedSum
  have hB_pos := beta1Coeff_pos hd hp
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hu0 : u = 0 := by simp [u, algOneClockState_zero]
      rw [hu0, beta2_apply,
        ite_eq_right (not_le.2 (by linarith [(dStar_identities hd hp).2.2.2.1]))]
      simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hsq : Real.sqrt (2 * (n : ℝ) + 2) ≤ 2 * Real.sqrt (n : ℝ) := by
        calc Real.sqrt (2 * (n : ℝ) + 2) ≤ Real.sqrt (4 * (n : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt (n : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      exact hq_le.trans ((mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)).trans_eq (by ring))
  · have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
    rw [beta1_apply]; split_ifs
    · have hr1 := (one_lt_dualExp_le_two hp).1
      have hb_le : epsP p * (u + 2) ^ (1 / dualExp p) ≤
          epsP p * (dStar d p + 2) ^ (1 / dualExp p) := by
        gcongr
        · exact (epsP_bounds hp).1.le
        · linarith [(hsp n).2.2.1]
      exact hb_le.trans
        ((le_max_left _ _ : _ ≤ beta1Coeff d p).trans (le_mul_of_one_le_right hB_pos.le hsq1))
    · have heq : Real.sqrt (mp p / capF2 d p) * Real.sqrt (2 * (n : ℝ) + 2) =
          Real.sqrt (2 * mp p / capF2 d p) * Real.sqrt ((n : ℝ) + 1) := by
        rw [show (2 * (n : ℝ) + 2 : ℝ) = 2 * ((n : ℝ) + 1) by ring, Real.sqrt_mul zero_le_two,
          ← mul_assoc, ← Real.sqrt_mul (div_nonneg (zero_le_one.trans hm1) hF2_pos.le)]
        congr 2; ring
      exact (hq_le.trans_eq heq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

private lemma empMean_dev_norm_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, ‖empMean (fun t ↦ θ t ω) n - ∫ ω', θ 0 ω' ∂P‖ ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hμ_bd : ‖∫ ω', θ 0 ω' ∂P‖ ≤ 1 := (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (integrable_theta hp hθm hθb 0).norm (integrable_const 1) (by
      filter_upwards [hθb 0] with ω hω
      exact (norm_le_supportFun hp _).trans hω)).trans_eq (by simp))
  filter_upwards [ae_all_iff.2 hθb] with ω hω
  have hmean1 : ‖empMean (fun t ↦ θ t ω) n‖ ≤ 1 := by
    rw [empMean_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦
      (norm_le_supportFun hp _).trans (hω t)).trans_eq (by simp)))
      (inv_nonneg.2 hn_pos.le)).trans_eq (inv_mul_cancel₀ hn_pos.ne')
  exact (norm_sub_le _ _).trans (by linarith)

private lemma algOneClock_shift_bounds {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t, supportFun p (θ t) ≤ 1)
    (μ : EuclideanSpace ℝ (Fin d)) (k : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    let q := beta2 d p (algOneClockState p θ n).shiftedSum
    let x := algOneClockAction p θ n
    let Cq := 2 * Real.sqrt (mp p / capF2 d p)
    let D := (d : ℝ) ^ (1 / 2 - 1 / p)
    (1 ≤ n → ‖(q / (n : ℝ)) • x‖ ≤ Cq * D / Real.sqrt n) ∧
      ‖(q / Real.sqrt n) • x‖ ≤ Cq * D ∧
      ‖(q / Real.sqrt n) • x + k • ftlSelect p μ‖ ≤ Cq * D + k * D := by
  have hp1 : 1 < p := by linarith
  have hD_nn : 0 ≤ (d : ℝ) ^ (1 / 2 - 1 / p) := by positivity
  have hCq_nn : 0 ≤ 2 * Real.sqrt (mp p / capF2 d p) := by positivity
  intro q x Cq D
  have hq_nn : 0 ≤ q := by dsimp [q]; rw [beta2_apply]; split_ifs <;> positivity
  have hx_bd : ‖x‖ ≤ D := (norm_le_dim_mul_primalNorm hp _).trans
    (mul_le_of_le_one_right hD_nn (mem_lpBall_iff.1 ((algOneClock_state_spec hd hp θ).1 n).2.2.2))
  have hq_le := (algOneClock_unif_temp_bounds hd hp θ hθ n).1
  have hq_div : q / Real.sqrt n ≤ Cq := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Cq]
    · exact (div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)))).2 hq_le
  have h1 : ‖(q / Real.sqrt n) • x‖ ≤ Cq * D := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hq_nn (Real.sqrt_nonneg _))]
    exact mul_le_mul hq_div hx_bd (norm_nonneg _) hCq_nn
  refine ⟨fun hn ↦ ?_, h1, ?_⟩
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hq_nn hn_pos.le)]
    calc (q / (n : ℝ)) * ‖x‖ ≤ (Cq * Real.sqrt n / (n : ℝ)) * D := by gcongr
      _ = Cq * D / Real.sqrt n := by
          rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hsq_pos.ne']
          calc Cq * Real.sqrt n * D * Real.sqrt n
              = Cq * D * (Real.sqrt n * Real.sqrt n) := by ring
            _ = Cq * D * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  · have hf_bd : ‖ftlSelect p μ‖ ≤ D := (norm_le_dim_mul_primalNorm hp _).trans
      (mul_le_of_le_one_right hD_nn (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp1 μ)))
    exact (norm_add_le _ _).trans (add_le_add h1 (by
      rw [norm_smul, Real.norm_of_nonneg hk]; exact mul_le_mul_of_nonneg_left hf_bd hk))

private lemma integrable_mul_of_meas_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A) (hfb : ∀ᵐ ω ∂P, |f ω| ≤ A) (hgb : ∀ᵐ ω ∂P, |g ω| ≤ B) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  integrable_of_meas_bd (hf.mul hg) (C := A * B) (by
    filter_upwards [hfb, hgb] with ω hfa hgb_w
    rw [abs_mul]; exact mul_le_mul hfa hgb_w (abs_nonneg _) hA)

private lemma integrable_coord_sq_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (i : Fin d) :
    Integrable (fun ω ↦ (f ω).ofLp i ^ 2) P :=
  integrable_of_meas_bd ((((continuous_apply i).comp
    (PiLp.continuous_ofLp 2 _)).measurable.comp hf).pow_const 2) (C := C ^ 2) (by
    filter_upwards [hbd] with ω hω
    have hi : |(f ω).ofLp i| ≤ C := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (f ω) i).trans hω
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2)

private lemma cross_integral_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} {M : ℝ} (hf2 : ∀ n, 1 ≤ n → Integrable (fun ω ↦ f n ω ^ 2) P)
    (hg2 : ∀ n, 1 ≤ n → Integrable (fun ω ↦ g n ω ^ 2) P)
    (hfg : ∀ n, 1 ≤ n → Integrable (fun ω ↦ f n ω * g n ω) P)
    (hf_bd : ∀ n, 1 ≤ n → ∫ ω, f n ω ^ 2 ∂P ≤ M)
    (hg_lim : Tendsto (fun n ↦ ∫ ω, g n ω ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω * g n ω ∂P) atTop (𝓝 0) := by
  have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (M * ∫ ω, g n ω ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x := M)).mul hg_lim)
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcs := sq_integral_mul_le (hf2 n hn) (hg2 n hn) (hfg n hn)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (hcs.trans (mul_le_mul_of_nonneg_right (hf_bd n hn) (integral_nonneg fun _ ↦ sq_nonneg _)))

private lemma algOneClock_sqrt_shift_l2_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let k := Real.sqrt (mp p * γ / capF2 d p)
    let r : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦
      (beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum / Real.sqrt n) •
        algOneClockAction p (fun s ↦ θ s ω) n + k • ftlSelect p μ
    Tendsto (fun n : ℕ ↦ ∫ ω, ‖r n ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have hp1 : 1 < p := by linarith
  have hd : 1 ≤ d := hd_ge_one_of_ne_zero hμ
  intro μ γ k r
  have hsup_m : Measurable (supportFun (d := d) p) := (continuous_supportFun hp1).measurable
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  have hsll_θ := ProbabilityTheory.strong_law_ae θ (integrable_theta hp hθm hθb 0)
    (fun i j hij ↦ hθind.indepFun hij) hθid
  have hsll_h := ProbabilityTheory.strong_law_ae (fun t ω ↦ supportFun p (θ t ω))
    (integrable_supportFun_theta hp hθm hθb 0)
    (fun i j hij ↦ (hθind.indepFun hij).comp hsup_m hsup_m) (fun t ↦ (hθid t).comp hsup_m)
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖r n ω‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hθ_all, hsll_θ, hsll_h] with ω hω hmean hnorm
    have hnorm' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, supportFun p (θ t ω))
        atTop (𝓝 (∫ ω', supportFun p (θ 0 ω') ∂P)) := by simpa only [smul_eq_mul] using hnorm
    obtain ⟨hx_tend, _, hq2_tend, _, _, _⟩ := algOneClock_empirical_limits hd hp
      (fun t ↦ θ t ω) hω μ hμ (∫ ω', supportFun p (θ 0 ω') ∂P) hmean hnorm'
    have hq_sqrt : Tendsto (fun n : ℕ ↦
        beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum / Real.sqrt n)
        atTop (𝓝 k) := by
      refine (Real.continuous_sqrt.continuousAt.tendsto.comp hq2_tend).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hq_nn : 0 ≤ beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum := by
        rw [beta2_apply]; split_ifs <;> positivity
      dsimp only [Function.comp_def]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hq_nn]
    have hr_lim : Tendsto (fun n ↦ r n ω) atTop (𝓝 0) := by
      have h1 := hq_sqrt.smul hx_tend
      rw [smul_neg] at h1
      simpa only [r, neg_add_cancel] using h1.add_const (k • ftlSelect p μ)
    simpa using (hr_lim.norm.pow 2)
  have hr_meas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ ‖r n ω‖ ^ 2) P := fun n ↦ by
    have hq_m := (measurable_beta2 (d := d) p).comp
      (measurable_algOneClock_shiftedSum hd hp hθm n)
    have hx_m := causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) n
    exact ((((hq_m.div_const (Real.sqrt n)).smul hx_m).add measurable_const).norm.pow_const
      2).aestronglyMeasurable
  let Bnd := 2 * Real.sqrt (mp p / capF2 d p) * (d : ℝ) ^ (1 / 2 - 1 / p) +
    k * (d : ℝ) ^ (1 / 2 - 1 / p)
  have hr_bd : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖‖r n ω‖ ^ 2‖ ≤ Bnd ^ 2 := fun n ↦ by
    filter_upwards [hθ_all] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((algOneClock_shift_bounds hd hp (fun s ↦ θ s ω) hω μ k (Real.sqrt_nonneg _) n).2.2) 2
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ Bnd ^ 2)
    hr_meas (integrable_const _) hr_bd hae_lim

private lemma algOneClock_u_second_moment_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let cov := stochasticCovMatrix P (θ 0) μ
    let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦
      empMean (fun t ↦ θ t ω) n +
        (beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum / (n : ℝ)) •
          algOneClockAction p (fun s ↦ θ s ω) n - μ
    ∀ i j : Fin d,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P) atTop
        (𝓝 (cov i j +
          (mp p * γ / capF2 d p) * ((ftlSelect p μ).ofLp i * (ftlSelect p μ).ofLp j))) := by
  have hd : 1 ≤ d := hd_ge_one_of_ne_zero hμ
  intro μ γ cov u i j
  let q : ℕ → Ω → ℝ := fun n ω ↦ beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ algOneClockAction p (fun s ↦ θ s ω) n
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n - μ
  let k : ℝ := Real.sqrt (mp p * γ / capF2 d p)
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ (q n ω / Real.sqrt n) • x n ω
  let r : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ z n ω + k • ftlSelect p μ
  have hk_sq : k ^ 2 = mp p * γ / capF2 d p := Real.sq_sqrt (div_nonneg
    (mul_nonneg (zero_le_one.trans (dStar_identities hd hp).1)
      (stochastic_bregman_information P hp θ hθm hθid hθb).1)
    (lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1).le)
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  obtain ⟨hcov, hl2, _, _, _⟩ := empMean_moment_bounds P hp θ hθm hθind hθid hθb
  have hr_l2 := algOneClock_sqrt_shift_l2_tendsto P hp θ hθm hθind hθid hθb hμ; dsimp only at hr_l2
  have he_m : ∀ n, Measurable (e n) := fun n ↦ (measurable_empMean hθm n).sub measurable_const
  have hz_m : ∀ n, Measurable (z n) := fun n ↦
    (((measurable_beta2 (d := d) p).comp
      (measurable_algOneClock_shiftedSum hd hp hθm n)).div_const
      (Real.sqrt n)).smul (causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) n)
  have hr_m : ∀ n, Measurable (r n) := fun n ↦ (hz_m n).add measurable_const
  have hcm : ∀ {f : Ω → EuclideanSpace ℝ (Fin d)}, Measurable f → ∀ idx,
      Measurable (fun ω ↦ (f ω).ofLp idx) := fun hf idx ↦
    ((continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hf
  let Zbd := 2 * Real.sqrt (mp p / capF2 d p) * (d : ℝ) ^ (1 / 2 - 1 / p)
  let Rbd := Zbd + k * (d : ℝ) ^ (1 / 2 - 1 / p)
  have hz_bd : ∀ n, ∀ᵐ ω ∂P, ‖z n ω‖ ≤ Zbd := fun n ↦ by
    filter_upwards [hθ_all] with ω hω
    exact (algOneClock_shift_bounds hd hp (fun s ↦ θ s ω) hω μ k (Real.sqrt_nonneg _) n).2.1
  have hr_bd : ∀ n, ∀ᵐ ω ∂P, ‖r n ω‖ ≤ Rbd := fun n ↦ by
    filter_upwards [hθ_all] with ω hω
    exact (algOneClock_shift_bounds hd hp (fun s ↦ θ s ω) hω μ k (Real.sqrt_nonneg _) n).2.2
  have hzc_bd : ∀ idx n, ∀ᵐ ω ∂P, |(z n ω).ofLp idx| ≤ Zbd := fun idx n ↦ by
    filter_upwards [hz_bd n] with ω hzω
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z n ω) idx).trans hzω
  have hrc_bd : ∀ idx n, ∀ᵐ ω ∂P, |(r n ω).ofLp idx| ≤ Rbd := fun idx n ↦ by
    filter_upwards [hr_bd n] with ω hrω
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (r n ω) idx).trans hrω
  have hec_bd : ∀ idx n, 1 ≤ n → ∀ᵐ ω ∂P, |(e n ω).ofLp idx| ≤ 2 := fun idx n hn ↦ by
    filter_upwards [empMean_dev_norm_le_two hp θ hθm hθb hn] with ω hω
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (e n ω) idx).trans hω
  let X : Fin d → ℕ → Ω → ℝ := fun idx n ω ↦ Real.sqrt n * (e n ω).ofLp idx
  have hX_m : ∀ idx n, Measurable (X idx n) := fun idx n ↦ (hcm (he_m n) idx).const_mul _
  have hX_bd : ∀ idx n, 1 ≤ n → ∀ᵐ ω ∂P, |X idx n ω| ≤ 2 * Real.sqrt n := fun idx n hn ↦ by
    filter_upwards [hec_bd idx n hn] with ω hi
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg n)).trans_eq (mul_comm _ 2)
  have hX_int : ∀ idx n, 1 ≤ n → Integrable (fun ω ↦ X idx n ω ^ 2) P := fun idx n hn ↦
    integrable_of_meas_bd ((hX_m idx n).pow_const 2) (C := (2 * Real.sqrt n) ^ 2) (by
      filter_upwards [hX_bd idx n hn] with ω hω
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hX_l2 : ∀ idx n, 1 ≤ n → ∫ ω, X idx n ω ^ 2 ∂P ≤ 1 := fun idx n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have he_bd := empMean_dev_norm_le_two hp θ hθm hθb hn
    have he_sq_int := integrable_coord_sq_of_bound (he_m n) he_bd idx
    have hint_n := integrable_of_meas_bd ((he_m n).norm.pow_const 2) (C := 4) (by
      filter_upwards [he_bd] with ω hω; rw [abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans_eq (by norm_num))
    have hcoord_le := integral_mono he_sq_int hint_n fun ω ↦ by
      have := PiLp.norm_apply_le (e n ω) idx; rw [Real.norm_eq_abs] at this
      rw [← sq_abs ((e n ω).ofLp idx)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [show (fun ω ↦ X idx n ω ^ 2) = fun ω ↦ (n : ℝ) * (e n ω).ofLp idx ^ 2 from
      funext fun ω ↦ by dsimp [X]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)],
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hcoord_le.trans (hl2 n hn)) hn_pos.le).trans_eq
      (mul_inv_cancel₀ hn_pos.ne')
  have hr_coord_int : ∀ idx n, Integrable (fun ω ↦ (r n ω).ofLp idx ^ 2) P := fun idx n ↦
    integrable_coord_sq_of_bound (hr_m n) (hr_bd n) idx
  have hr_coord_l2 : ∀ idx, Tendsto (fun n : ℕ ↦ ∫ ω, (r n ω).ofLp idx ^ 2 ∂P) atTop (𝓝 0) :=
    fun idx ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_l2
      (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ by
        have hint_rn := integrable_of_meas_bd ((hr_m n).norm.pow_const 2) (C := Rbd ^ 2) (by
          filter_upwards [hr_bd n] with ω hω
          rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
        exact integral_mono (hr_coord_int idx n) hint_rn fun ω ↦ by
          have := PiLp.norm_apply_le (r n ω) idx; rw [Real.norm_eq_abs] at this
          rw [← sq_abs ((r n ω).ofLp idx)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hXZ_int : ∀ idx1 idx2 n, 1 ≤ n → Integrable (fun ω ↦ X idx1 n ω * (z n ω).ofLp idx2) P :=
    fun idx1 idx2 n hn ↦ integrable_mul_of_meas_bd (hX_m idx1 n) (hcm (hz_m n) idx2) (by positivity)
      (hX_bd idx1 n hn) (hzc_bd idx2 n)
  have hXZ_tend : ∀ idx1 idx2,
      Tendsto (fun n ↦ ∫ ω, X idx1 n ω * (z n ω).ofLp idx2 ∂P) atTop (𝓝 0) := fun idx1 idx2 ↦ by
    have hXr := cross_integral_tendsto_zero (hX_int idx1) (fun n _ ↦ hr_coord_int idx2 n)
      (fun n hn ↦ integrable_mul_of_meas_bd (hX_m idx1 n) (hcm (hr_m n) idx2) (by positivity)
        (hX_bd idx1 n hn) (hrc_bd idx2 n))
      (hX_l2 idx1) (hr_coord_l2 idx2)
    refine hXr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hX_int1 := integrable_of_meas_bd (hX_m idx1 n) (C := 2 * Real.sqrt n) (hX_bd idx1 n hn)
    have hX_mean0 : ∫ ω, X idx1 n ω ∂P = 0 := by
      dsimp [X]; rw [integral_const_mul, empMean_coord_mean_zero P hp θ hθm hθid hθb hn idx1,
        mul_zero]
    have hpt : (fun ω ↦ X idx1 n ω * (r n ω).ofLp idx2) = fun ω ↦
        X idx1 n ω * (z n ω).ofLp idx2 + (k * (ftlSelect p μ).ofLp idx2) * X idx1 n ω :=
      funext fun ω ↦ by
        simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    rw [hpt, integral_add (hXZ_int idx1 idx2 n hn) (hX_int1.const_mul _), integral_const_mul,
      hX_mean0, mul_zero, add_zero]
  have hZZ_tend : Tendsto (fun n ↦ ∫ ω, (z n ω).ofLp i * (z n ω).ofLp j ∂P) atTop
      (𝓝 ((mp p * γ / capF2 d p) * ((ftlSelect p μ).ofLp i * (ftlSelect p μ).ofLp j))) := by
    let ci := -k * (ftlSelect p μ).ofLp i
    let cj := -k * (ftlSelect p μ).ofLp j
    have ht_cr := cross_integral_tendsto_zero (f := fun _ _ ↦ ci) (g := fun n ω ↦ (r n ω).ofLp j)
      (fun _ _ ↦ integrable_const _) (fun n _ ↦ hr_coord_int j n)
      (fun n _ ↦ (integrable_of_meas_bd (hcm (hr_m n) j) (C := Rbd) (hrc_bd j n)).const_mul _)
      (fun _ _ ↦ by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]) (hr_coord_l2 j)
    have ht_rz := cross_integral_tendsto_zero (f := fun n ω ↦ (z n ω).ofLp j)
      (g := fun n ω ↦ (r n ω).ofLp i)
      (fun n _ ↦ integrable_coord_sq_of_bound (hz_m n) (hz_bd n) j) (fun n _ ↦ hr_coord_int i n)
      (fun n _ ↦ integrable_mul_of_meas_bd (hcm (hz_m n) j) (hcm (hr_m n) i) (by positivity)
        (hzc_bd j n) (hrc_bd i n))
      (fun n _ ↦ by
        refine (integral_mono_ae (integrable_coord_sq_of_bound (hz_m n) (hz_bd n) j)
          (integrable_const (Zbd ^ 2)) ?_).trans_eq
          (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
        filter_upwards [hzc_bd j n] with ω hω
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      (hr_coord_l2 i)
    have hcicj : ci * cj =
      (mp p * γ / capF2 d p) * ((ftlSelect p μ).ofLp i * (ftlSelect p μ).ofLp j) := by
      dsimp [ci, cj]; rw [← hk_sq]; ring
    have hsum := (tendsto_const_nhds (x := ci * cj)).add (ht_cr.add ht_rz)
    rw [add_zero, add_zero, hcicj] at hsum
    refine hsum.congr fun n ↦ ?_
    have hr_j := integrable_of_meas_bd (hcm (hr_m n) j) (C := Rbd) (hrc_bd j n)
    have hrz := integrable_mul_of_meas_bd (hcm (hz_m n) j) (hcm (hr_m n) i) (by positivity)
      (hzc_bd j n) (hrc_bd i n)
    have hpt : (fun ω ↦ (z n ω).ofLp i * (z n ω).ofLp j) = fun ω ↦
        ci * cj + (ci * (r n ω).ofLp j + (z n ω).ofLp j * (r n ω).ofLp i) := funext fun ω ↦ by
      have hzi : (z n ω).ofLp i = ci + (r n ω).ofLp i := by
        simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp [ci]; ring
      have hzj : (z n ω).ofLp j = cj + (r n ω).ofLp j := by
        simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp [cj]; ring
      calc (z n ω).ofLp i * (z n ω).ofLp j = (ci + (r n ω).ofLp i) * (z n ω).ofLp j := by rw [hzi]
        _ = ci * (cj + (r n ω).ofLp j) + (z n ω).ofLp j * (r n ω).ofLp i := by rw [← hzj]; ring
        _ = _ := by ring
    have ha : Integrable (fun ω ↦ ci * (r n ω).ofLp j + (z n ω).ofLp j * (r n ω).ofLp i) P :=
      (hr_j.const_mul _).add hrz
    rw [← hcicj, hpt, integral_add (integrable_const _) ha, integral_add (hr_j.const_mul _) hrz,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hXX_tend : Tendsto (fun n ↦ ∫ ω, X i n ω * X j n ω ∂P) atTop (𝓝 (cov i j)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hpt : (fun ω ↦ X i n ω * X j n ω) = fun ω ↦ (n : ℝ) * ((e n ω).ofLp i * (e n ω).ofLp j) :=
      funext fun ω ↦ by
        dsimp [X]; have hsq : Real.sqrt n * Real.sqrt n = n :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        calc Real.sqrt n * (e n ω).ofLp i * (Real.sqrt n * (e n ω).ofLp j)
            = (Real.sqrt n * Real.sqrt n) * ((e n ω).ofLp i * (e n ω).ofLp j) := by ring
          _ = _ := by rw [hsq]
    rw [hpt, integral_const_mul, hcov n hn i j]; dsimp [cov, μ]
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hcomb := (hXX_tend.add (hXZ_tend i j)).add ((hXZ_tend j i).add hZZ_tend)
  rw [add_zero, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hXX_i := integrable_mul_of_meas_bd (hX_m i n) (hX_m j n) (by positivity)
    (hX_bd i n hn) (hX_bd j n hn)
  have hZZ_i := integrable_mul_of_meas_bd (hcm (hz_m n) i) (hcm (hz_m n) j) (by positivity)
    (hzc_bd i n) (hzc_bd j n)
  have hpt : (fun ω ↦ (n : ℝ) * ((u n ω).ofLp i * (u n ω).ofLp j)) = fun ω ↦
      (X i n ω * X j n ω + X i n ω * (z n ω).ofLp j) +
        (X j n ω * (z n ω).ofLp i + (z n ω).ofLp i * (z n ω).ofLp j) := funext fun ω ↦ by
    have hc : ∀ idx, Real.sqrt n * (u n ω).ofLp idx = X idx n ω + (z n ω).ofLp idx := fun idx ↦ by
      have hsq : Real.sqrt n * (q n ω / (n : ℝ)) = q n ω / Real.sqrt n := by
        rw [mul_div_assoc', div_eq_div_iff hn_pos.ne' hsq_pos.ne']
        calc Real.sqrt n * q n ω * Real.sqrt n
            = q n ω * (Real.sqrt n * Real.sqrt n) := by ring
          _ = q n ω * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hu_pt : (u n ω).ofLp idx =
          (e n ω).ofLp idx + (q n ω / (n : ℝ)) * (x n ω).ofLp idx := by
        simp only [u, e, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hz_pt : (z n ω).ofLp idx = (q n ω / Real.sqrt n) * (x n ω).ofLp idx := by
        simp only [z, PiLp.smul_apply, smul_eq_mul]
      rw [hu_pt, mul_add, ← mul_assoc, hsq, ← hz_pt]
    calc (n : ℝ) * ((u n ω).ofLp i * (u n ω).ofLp j)
        = (Real.sqrt n * Real.sqrt n) * ((u n ω).ofLp i * (u n ω).ofLp j) := by
            rw [Real.mul_self_sqrt hn_pos.le]
      _ = (Real.sqrt n * (u n ω).ofLp i) * (Real.sqrt n * (u n ω).ofLp j) := by ring
      _ = (X i n ω + (z n ω).ofLp i) * (X j n ω + (z n ω).ofLp j) := by rw [hc i, hc j]
      _ = _ := by ring
  rw [← integral_const_mul, hpt]
  have h1 := integral_add (hXX_i.add (hXZ_int i j n hn)) ((hXZ_int j i n hn).add hZZ_i)
  have h2 := integral_add hXX_i (hXZ_int i j n hn)
  have h3 := integral_add (hXZ_int j i n hn) hZZ_i
  dsimp only [Pi.add_apply] at h1 h2 h3
  linarith

private lemma tendsto_mul_exp_neg_sqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * Real.sqrt n)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ (6 / c ^ 3) / Real.sqrt n) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul (6 / c ^ 3)
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by dsimp [Function.comp_def]; rw [← div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have h3 : (c * Real.sqrt n) ^ 3 / 6 ≤ Real.exp (c * Real.sqrt n) := by
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg n)) 4
    have h4 : (∑ i ∈ Finset.range 4, (c * Real.sqrt n) ^ i / (i.factorial : ℝ)) =
        1 + c * Real.sqrt n + (c * Real.sqrt n) ^ 2 / 2 + (c * Real.sqrt n) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith [mul_nonneg hc.le (Real.sqrt_nonneg n), sq_nonneg (c * Real.sqrt n)]
  have hinv : Real.exp (-c * Real.sqrt n) ≤ 6 / (c * Real.sqrt n) ^ 3 := by
    rw [show -c * Real.sqrt n = -(c * Real.sqrt n) by ring, Real.exp_neg,
      le_div_iff₀ (pow_pos (mul_pos hc hsq_pos) 3)]
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(c * Real.sqrt n))).le
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have hcube : (c * Real.sqrt n) ^ 3 = c ^ 3 * ((n : ℝ) * Real.sqrt n) := by
    calc (c * Real.sqrt n) ^ 3
        = c ^ 3 * ((Real.sqrt n * Real.sqrt n) * Real.sqrt n) := by ring
      _ = c ^ 3 * ((n : ℝ) * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
  calc (n : ℝ) * Real.exp (-c * Real.sqrt n)
      ≤ (n : ℝ) * (6 / (c * Real.sqrt n) ^ 3) := mul_le_mul_of_nonneg_left hinv hn_pos.le
    _ = (n : ℝ) * (6 / (c ^ 3 * ((n : ℝ) * Real.sqrt n))) := by rw [hcube]
    _ = (6 / c ^ 3) / Real.sqrt n := by field_simp [hc.ne', hn_pos.ne', hsq_pos.ne']

private lemma tendsto_mul_exp_neg_linear {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) * c)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ (2 / c ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / c ^ 2)
    rw [mul_zero] at h0
    exact h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2 : ((n : ℝ) * c) ^ 2 / 2 ≤ Real.exp ((n : ℝ) * c) := by
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg hn_pos.le hc.le) 3
    have h3 : (∑ i ∈ Finset.range 3, ((n : ℝ) * c) ^ i / (i.factorial : ℝ)) =
        1 + (n : ℝ) * c + ((n : ℝ) * c) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith [mul_nonneg hn_pos.le hc.le]
  have hinv : Real.exp (-(n : ℝ) * c) ≤ 2 / ((n : ℝ) * c) ^ 2 := by
    rw [show -(n : ℝ) * c = -((n : ℝ) * c) by ring, Real.exp_neg,
      le_div_iff₀ (pow_pos (mul_pos hn_pos hc) 2)]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-((n : ℝ) * c))).le
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  calc (n : ℝ) * Real.exp (-(n : ℝ) * c)
      ≤ (n : ℝ) * (2 / ((n : ℝ) * c) ^ 2) := mul_le_mul_of_nonneg_left hinv hn_pos.le
    _ = (2 / c ^ 2) * (n : ℝ)⁻¹ := by field_simp [hc.ne', hn_pos.ne']

/-- Population excess loss limit for Algorithm 1 (`prop:local-stochastic`):
`n * E[h(μ) + ⟪μ, algOneClockAction p θ n⟫] →`
`(1 / 2) * trace(∇²h(μ) Σ) + (m_p * γ / (2 * barF2)) * ∇h(μ)ᵀ ∇²h(μ) ∇h(μ)` as `n → ∞`. -/
theorem algOneClock_local_excess_loss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let cov := stochasticCovMatrix P (θ 0) μ
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ ω, (supportFun p μ + ⟪μ, algOneClockAction p (fun t ↦ θ t ω) n⟫_ℝ) ∂P)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov) +
        (mp p * γ / (2 * capF2 d p)) *
          ((ftlSelect p μ).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (ftlSelect p μ).ofLp)))) := by
  have hd : 1 ≤ d := hd_ge_one_of_ne_zero hμ
  have hp1 : 1 < p := by linarith
  intro μ γ cov
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  obtain ⟨_, _, _, hl3, htail⟩ := empMean_moment_bounds P hp θ hθm hθind hθid hθb
  obtain ⟨δ, hδ_pos, Ctay, hCtay0, hTaylor⟩ := supportBregman_taylor_locallyUniform hp hμ hp2
  let q : ℕ → Ω → ℝ := fun n ω ↦ beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum
  let b : ℕ → Ω → ℝ := fun n ω ↦ beta1 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ algOneClockAction p (fun s ↦ θ s ω) n
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n - μ
  let shift : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ (q n ω / (n : ℝ)) • x n ω
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n + shift n ω - μ
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n + shift n ω
  let Gfn : ℕ → Ω → ℝ := fun n ω ↦ supportBregman p μ (a n ω)
  let Ffn : ℕ → Ω → ℝ := fun n ω ↦ supportFun p μ + ⟪μ, x n ω⟫_ℝ
  let Cq : ℝ := 2 * Real.sqrt (mp p / capF2 d p)
  let D : ℝ := (d : ℝ) ^ (1 / 2 - 1 / p)
  have hCq_nn : 0 ≤ Cq := by positivity
  have hD_nn : 0 ≤ D := by positivity
  have hq_m : ∀ n, Measurable (q n) := fun n ↦
    (measurable_beta2 (d := d) p).comp (measurable_algOneClock_shiftedSum hd hp hθm n)
  have hx_m : ∀ n, Measurable (x n) := fun n ↦
    causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) n
  have ha_m : ∀ n, Measurable (a n) := fun n ↦
    (measurable_empMean hθm n).add ((hq_m n |>.div_const (n : ℝ)).smul (hx_m n))
  have hu_m : ∀ n, Measurable (u n) := fun n ↦ (ha_m n).sub measurable_const
  have hG_m : ∀ n, Measurable (Gfn n) := fun n ↦ by
    simp_rw [Gfn, supportBregman_apply]
    exact measurable_const.sub ((continuous_inner (𝕜 := ℝ)).measurable.comp
      (((measurable_ftlSelect hp1).comp (ha_m n)).prodMk measurable_const))
  have hF_m : ∀ n, Measurable (Ffn n) := fun n ↦
    measurable_const.add ((innerSL ℝ μ).continuous.measurable.comp (hx_m n))
  have hshift_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖shift n ω‖ ≤ Cq * D / Real.sqrt n := fun n hn ↦ by
    filter_upwards [hθ_all] with ω hω
    exact (algOneClock_shift_bounds hd hp (fun s ↦ θ s ω) hω μ 0 le_rfl n).1 hn
  have hshift_bd1 : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖shift n ω‖ ≤ Cq * D := fun n hn ↦ by
    filter_upwards [hshift_bd n hn] with ω hω
    have hsq1 : (1 : ℝ) ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    exact hω.trans (div_le_self (by positivity) hsq1)
  have hu_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖u n ω‖ ≤ 2 + Cq * D := fun n hn ↦ by
    filter_upwards [empMean_dev_norm_le_two hp θ hθm hθb hn, hshift_bd1 n hn] with ω he hs
    have hu_eq : u n ω = e n ω + shift n ω := by dsimp [u, e, shift]; abel
    rw [hu_eq]; exact (norm_add_le _ _).trans (add_le_add he hs)
  have hG_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, |Gfn n ω| ≤ 2 * supportFun p μ := fun n _ ↦
    Eventually.of_forall fun ω ↦ by
      rw [abs_of_nonneg (supportBregman_nonneg hp1 _ _)]
      exact supportBregman_le_two_mul_supportFun hp1 _ _
  have hF_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, |Ffn n ω| ≤ 2 * supportFun p μ := fun n _ ↦
    Eventually.of_forall fun ω ↦ by
      have hx_mem : x n ω ∈ lpBall d p := ((algOneClock_state_spec hd hp _).1 n).2.2.2
      have h_abs : |⟪μ, x n ω⟫_ℝ| ≤ supportFun p μ := by
        rw [real_inner_comm]
        exact (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
          (mul_le_of_le_one_left (supportFun_nonneg p _) (mem_lpBall_iff.1 hx_mem))
      dsimp [Ffn]
      rw [abs_of_nonneg (by linarith [(abs_le.1 h_abs).1])]
      linarith [(abs_le.1 h_abs).2]
  let limMat : Fin d → Fin d → ℝ := fun i j ↦
    cov i j + (mp p * γ / capF2 d p) * ((ftlSelect p μ).ofLp i * (ftlSelect p μ).ofLp j)
  have hmat : ∀ i j : Fin d,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P)
        atTop (𝓝 (limMat i j)) := fun i j ↦ by
    simpa only [u, shift, q, x, μ, γ, cov, limMat] using
      algOneClock_u_second_moment_limit P hp θ hθm hθind hθid hθb hμ i j
  have hTay : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖u n ω‖ ≤ δ →
      |Gfn n ω - (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (u n ω).ofLp))| ≤
        Ctay * ‖u n ω‖ ^ 3 := fun n _ ↦ Eventually.of_forall fun ω hδ_mem ↦ by
    have hμu : μ + u n ω = a n ω := by dsimp [u, a]; abel
    simpa [Gfn, hμu] using (hTaylor μ (Metric.mem_closedBall_self hδ_pos.le) (u n ω) hδ_mem).2
  have hu3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖u n ω‖ ^ 3 ∂P) atTop (𝓝 0) := by
    have he3 := (empMean_cubic_and_tail_tendsto e hl3 htail hδ_pos).1
    have hs3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Cq * D / Real.sqrt n) ^ 3) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (Cq * D) ^ 3 / Real.sqrt n) atTop (𝓝 0) := by
        have h' := ((Real.tendsto_sqrt_atTop.comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul ((Cq * D) ^ 3)
        rw [mul_zero] at h'
        exact h'.congr fun n ↦ by dsimp [Function.comp_def]; rw [← div_eq_mul_inv]
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
      have hcube : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by
        calc Real.sqrt n ^ 3
            = (Real.sqrt n * Real.sqrt n) * Real.sqrt n := by ring
          _ = (n : ℝ) * Real.sqrt n := by rw [Real.mul_self_sqrt hn_pos.le]
      rw [div_pow, hcube]
      field_simp [hn_pos.ne', hsq_pos.ne']
    have hup : Tendsto (fun n : ℕ ↦
        4 * ((n : ℝ) * ∫ ω, ‖e n ω‖ ^ 3 ∂P) + 4 * ((n : ℝ) * (Cq * D / Real.sqrt n) ^ 3))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul he3).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hs3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦
        mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he_m : Measurable (e n) := (measurable_empMean hθm n).sub measurable_const
    have he3_int : Integrable (fun ω ↦ ‖e n ω‖ ^ 3) P :=
      integrable_of_meas_bd (he_m.norm.pow_const 3) (C := 8) (by
        filter_upwards [empMean_dev_norm_le_two hp θ hθm hθb hn] with ω hω
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact (pow_le_pow_left₀ (norm_nonneg _) hω 3).trans_eq (by norm_num))
    have hu3_int : Integrable (fun ω ↦ ‖u n ω‖ ^ 3) P :=
      integrable_of_meas_bd ((hu_m n).norm.pow_const 3) (C := (2 + Cq * D) ^ 3) (by
        filter_upwards [hu_bd n hn] with ω hω
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 3)
    have hpt : ∀ᵐ ω ∂P, ‖u n ω‖ ^ 3 ≤ 4 * ‖e n ω‖ ^ 3 + 4 * (Cq * D / Real.sqrt n) ^ 3 := by
      filter_upwards [hshift_bd n hn] with ω hs
      have hu_eq : u n ω = e n ω + shift n ω := by dsimp [u, e, shift]; abel
      have htri : ‖u n ω‖ ≤ ‖e n ω‖ + Cq * D / Real.sqrt n := by
        rw [hu_eq]; exact (norm_add_le _ _).trans (add_le_add le_rfl hs)
      have hpow : ‖u n ω‖ ^ 3 ≤ (‖e n ω‖ + Cq * D / Real.sqrt n) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 3
      have h4 : (‖e n ω‖ + Cq * D / Real.sqrt n) ^ 3 ≤
          4 * ‖e n ω‖ ^ 3 + 4 * (Cq * D / Real.sqrt n) ^ 3 := by
        have hsq : 0 ≤ (‖e n ω‖ - Cq * D / Real.sqrt n) ^ 2 := sq_nonneg _
        have hadd : 0 ≤ ‖e n ω‖ + Cq * D / Real.sqrt n := by positivity
        nlinarith [mul_nonneg hsq hadd]
      exact hpow.trans h4
    have hint : ∫ ω, ‖u n ω‖ ^ 3 ∂P ≤
        4 * ∫ ω, ‖e n ω‖ ^ 3 ∂P + 4 * (Cq * D / Real.sqrt n) ^ 3 := by
      refine (integral_mono_ae hu3_int ((he3_int.const_mul 4).add (integrable_const _))
        hpt).trans_eq ?_
      change ∫ ω, (4 * ‖e n ω‖ ^ 3 + 4 * (Cq * D / Real.sqrt n) ^ 3) ∂P = _
      rw [integral_add (he3_int.const_mul 4) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact (mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg n)).trans_eq (by ring)
  have hutail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | δ ≤ ‖u n ω‖}) atTop (𝓝 0) := by
    have he_tail := (empMean_cubic_and_tail_tendsto e hl3 htail (half_pos hδ_pos)).2
    have hc_tend : Tendsto (fun n : ℕ ↦ Cq * D / Real.sqrt n) atTop (𝓝 0) := by
      have h0 := ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul (Cq * D)
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by dsimp [Function.comp_def]; rw [← div_eq_mul_inv]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_tail
      (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hc_tend.eventually (Iic_mem_nhds (half_pos hδ_pos))]
      with n hn hcd
    have hmem : ∀ᵐ ω ∂P, ω ∈ {ω | δ ≤ ‖u n ω‖} → ω ∈ {ω | δ / 2 ≤ ‖e n ω‖} := by
      filter_upwards [hshift_bd n hn] with ω hs hω
      have hu_eq : u n ω = e n ω + shift n ω := by dsimp [u, e, shift]; abel
      have htri : ‖u n ω‖ ≤ ‖e n ω‖ + Cq * D / Real.sqrt n := by
        rw [hu_eq]; exact (norm_add_le _ _).trans (add_le_add le_rfl hs)
      change δ / 2 ≤ ‖e n ω‖
      change δ ≤ ‖u n ω‖ at hω
      linarith [show Cq * D / Real.sqrt n ≤ δ / 2 from hcd]
    have hm_le : P.real {ω | δ ≤ ‖u n ω‖} ≤ P.real {ω | δ / 2 ≤ ‖e n ω‖} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hmem)
    exact mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg n)
  have hG_lim := quadratic_taylor_expectation_limit p μ u hu_m (by positivity) hu_bd Gfn hG_m
    (mul_nonneg zero_le_two (supportFun_nonneg p μ)) hG_bd limMat hmat hδ_pos hCtay0 hTay
    hu3 hutail
  have htarget_eq : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j * limMat i j =
      (1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov) + (mp p * γ / (2 * capF2 d p)) *
        ((ftlSelect p μ).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (ftlSelect p μ).ofLp)) := by
    have hquad_eq : ((ftlSelect p μ).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (ftlSelect p μ).ofLp)) =
        ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j *
          ((ftlSelect p μ).ofLp i * (ftlSelect p μ).ofLp j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_split : ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j * limMat i j =
        (∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j * cov i j) +
          (mp p * γ / capF2 d p) * ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j *
            ((ftlSelect p μ).ofLp i * (ftlSelect p μ).ofLp j) := by
      dsimp [limMat]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp [cov, μ] at hsum_split ⊢
    simp_rw [stochasticCovMatrix_apply] at hsum_split
    rw [hsum_split, ← hquad_eq, ← trace_supportHessian_mul_stochasticCovMatrix]
    ring
  rw [htarget_eq] at hG_lim
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ ω, Ffn n ω ∂P - (n : ℝ) * ∫ ω, Gfn n ω ∂P) atTop (𝓝 0) := by
    let Bcoeff := beta1Coeff d p
    have hB_pos : 0 < Bcoeff := beta1Coeff_pos hd hp
    let c_exp : ℝ := supportFun p μ / (8 * Bcoeff)
    have hc_exp : 0 < c_exp := by positivity
    let c_hoeff : ℝ := supportFun p μ ^ 2 / 8
    have hc_hoeff : 0 < c_hoeff := by positivity
    have hupp : Tendsto (fun n : ℕ ↦
        supportFun p μ * ((n : ℝ) * Real.exp (-c_exp * Real.sqrt n)) +
          supportFun p μ * ((n : ℝ) * Real.exp (-(n : ℝ) * c_hoeff))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := supportFun p μ)).mul
        (tendsto_mul_exp_neg_sqrt hc_exp)).add
        ((tendsto_const_nhds (x := supportFun p μ)).mul (tendsto_mul_exp_neg_linear hc_hoeff))
    have hshift_sup : Tendsto (fun n : ℕ ↦ D * (Cq * D / Real.sqrt n)) atTop (𝓝 0) := by
      have h0 := ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul (D * (Cq * D))
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by dsimp [Function.comp_def]; rw [← div_eq_mul_inv, mul_div_assoc]
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupp (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1,
      hshift_sup.eventually (Iic_mem_nhds (div_pos hμ_pos (by norm_num : (0 : ℝ) < 4)))]
      with n hn hsh
    have hn_pos : (0 : ℝ) < n := by positivity
    have hF_int : Integrable (Ffn n) P :=
      integrable_of_meas_bd (hF_m n) (C := 2 * supportFun p μ) (hF_bd n hn)
    have hG_int : Integrable (Gfn n) P :=
      integrable_of_meas_bd (hG_m n) (C := 2 * supportFun p μ) (hG_bd n hn)
    obtain ⟨hGood_m, hGood_tail⟩ :=
      hoeffding_goodEvent_tail P hp θ hθm hθind hθid hθb hn
    let Good : Set Ω := {ω | supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ}
    have hind_int : Integrable (fun ω ↦ Goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_const 1).indicator hGood_m.compl
    have hpt_bd : ∀ᵐ ω ∂P, |Ffn n ω - Gfn n ω| ≤
        supportFun p μ * Real.exp (-c_exp * Real.sqrt n) +
          supportFun p μ * Goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hθ_all, hshift_bd n hn] with ω hω hs
      have heff := algOneClock_effective_mean_action hd hp (fun s ↦ θ s ω) hn
      dsimp only at heff
      have hα_diff : Ffn n ω - Gfn n ω =
          Real.exp (-(n : ℝ) * supportFun p (a n ω) / b n ω) * ⟪ftlSelect p (a n ω), μ⟫_ℝ := by
        have hF_eq : Ffn n ω = supportFun p μ -
            (1 - Real.exp (-(n : ℝ) * supportFun p (a n ω) / b n ω)) *
              ⟪ftlSelect p (a n ω), μ⟫_ℝ := by
          dsimp [Ffn]
          rw [show x n ω = -(1 - Real.exp (-(n : ℝ) * supportFun p (a n ω) / b n ω)) •
            ftlSelect p (a n ω) from heff, real_inner_comm, inner_smul_left, RCLike.conj_to_real]
          ring
        have hG_eq : Gfn n ω = supportFun p μ - ⟪ftlSelect p (a n ω), μ⟫_ℝ := by
          dsimp [Gfn]; rw [supportBregman_apply]
        rw [hF_eq, hG_eq]; ring
      have h_inner_le : |⟪ftlSelect p (a n ω), μ⟫_ℝ| ≤ supportFun p μ :=
        (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
          (mul_le_of_le_one_left (supportFun_nonneg p _)
            (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp1 _)))
      have hb_pos : 0 < b n ω :=
        (beta_pos_and_actionOf_mem hd hp
          ((algOneClock_state_spec hd hp (fun s ↦ θ s ω)).1 n).2.2.1 0).1
      have h_exp_le1 : Real.exp (-(n : ℝ) * supportFun p (a n ω) / b n ω) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]
        exact div_nonneg (mul_nonneg hn_pos.le (supportFun_nonneg p _)) hb_pos.le
      rw [hα_diff, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hG : ω ∈ Good
      · have hG_ineq : supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ := hG
        have hsh_sup : supportFun p (shift n ω) ≤ supportFun p μ / 4 := by
          have := (supportFun_le_dim_mul_norm hp (shift n ω)).trans
            (mul_le_mul_of_nonneg_left hs hD_nn)
          exact this.trans hsh
        have h_sh_in : -supportFun p μ / 4 ≤ ⟪ftlSelect p μ, shift n ω⟫_ℝ := by
          have h1 := (abs_le.1 ((abs_inner_le_primalNorm_mul_supportFun hp1 (ftlSelect p μ)
            (shift n ω)).trans (mul_le_of_le_one_left (supportFun_nonneg p _)
              (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp1 μ))))).1
          linarith
        have ha_ge : supportFun p μ / 4 ≤ supportFun p (a n ω) := by
          have h1 : ⟪ftlSelect p μ, a n ω⟫_ℝ ≤ supportFun p (a n ω) :=
            inner_le_supportFun_of_mem_lpBall hp1 (ftlSelect_mem_lpBall hp1 μ)
          have h2 : ⟪ftlSelect p μ, a n ω⟫_ℝ =
              ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ + ⟪ftlSelect p μ, shift n ω⟫_ℝ := by
            dsimp [a]; rw [inner_add_right]
          linarith
        have hbn : b n ω ≤ Bcoeff * Real.sqrt ((n : ℝ) + 1) :=
          (algOneClock_unif_temp_bounds hd hp (fun s ↦ θ s ω) hω n).2
        have hsq2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
          calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) :=
                Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn])
            _ = 2 * Real.sqrt (n : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
        have hratio : c_exp * Real.sqrt n ≤ (n : ℝ) * supportFun p (a n ω) / b n ω := by
          have hsq_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
          rw [le_div_iff₀ hb_pos]
          calc (c_exp * Real.sqrt n) * b n ω
              ≤ (c_exp * Real.sqrt n) * (Bcoeff * (2 * Real.sqrt n)) := by
                gcongr; exact hbn.trans (mul_le_mul_of_nonneg_left hsq2 hB_pos.le)
            _ = (supportFun p μ / 4) * (Real.sqrt n * Real.sqrt n) := by
                dsimp [c_exp]; field_simp [hB_pos.ne']; ring
            _ = (n : ℝ) * (supportFun p μ / 4) := by rw [← hsq_eq]; ring
            _ ≤ (n : ℝ) * supportFun p (a n ω) := by gcongr
        have hexp_le : Real.exp (-(n : ℝ) * supportFun p (a n ω) / b n ω) ≤
            Real.exp (-c_exp * Real.sqrt n) := by
          rw [Real.exp_le_exp]
          linarith [show -(n : ℝ) * supportFun p (a n ω) / b n ω =
            -((n : ℝ) * supportFun p (a n ω) / b n ω) by ring]
        have h1 := mul_le_mul hexp_le h_inner_le (abs_nonneg _) (Real.exp_pos _).le
        have h2 : 0 ≤ supportFun p μ * Goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg hμ_pos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        linarith
      · have hGc : ω ∈ Goodᶜ := hG
        rw [Set.indicator_of_mem hGc, mul_one]
        have h1 := mul_le_mul h_exp_le1 h_inner_le (abs_nonneg _) zero_le_one
        have h2 : 0 ≤ supportFun p μ * Real.exp (-c_exp * Real.sqrt n) :=
          mul_nonneg hμ_pos.le (Real.exp_pos _).le
        linarith
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hn_pos.le, ← integral_sub hF_int hG_int]
    have habs_le := abs_integral_le_integral_abs.trans (integral_mono_ae (hF_int.sub hG_int).abs
      ((integrable_const _).add (hind_int.const_mul (supportFun p μ))) hpt_bd)
    change |∫ ω, (Ffn n ω - Gfn n ω) ∂P| ≤ ∫ ω, (supportFun p μ * Real.exp (-c_exp * Real.sqrt n) +
      supportFun p μ * Goodᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P at habs_le
    rw [integral_add (integrable_const _) (hind_int.const_mul _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, integral_indicator hGood_m.compl,
      setIntegral_const, smul_eq_mul, mul_one] at habs_le
    have hmul := mul_le_mul_of_nonneg_left habs_le hn_pos.le
    have hGood_le : P.real Goodᶜ ≤ Real.exp (-(n : ℝ) * c_hoeff) := by
      refine hGood_tail.trans_eq ?_
      congr 1; dsimp [c_hoeff]; ring
    calc (n : ℝ) * |∫ ω, (Ffn n ω - Gfn n ω) ∂P|
        ≤ (n : ℝ) * (supportFun p μ * Real.exp (-c_exp * Real.sqrt n) +
            supportFun p μ * P.real Goodᶜ) := hmul
      _ ≤ (n : ℝ) * (supportFun p μ * Real.exp (-c_exp * Real.sqrt n) +
            supportFun p μ * Real.exp (-(n : ℝ) * c_hoeff)) := by
          gcongr
      _ = supportFun p μ * ((n : ℝ) * Real.exp (-c_exp * Real.sqrt n)) +
            supportFun p μ * ((n : ℝ) * Real.exp (-(n : ℝ) * c_hoeff)) := by ring
  have hsum := hG_lim.add hdiff_lim
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  dsimp [Ffn, Gfn]; ring

/-- Local logarithmic regret limit for Algorithm 1 (`prop:local-stochastic`):
`E[Reg_T^{algOneClock}] / log T →`
`(1 / 2) * trace(∇²h(μ) Σ) + (m_p * γ / (2 * barF2)) * ∇h(μ)ᵀ ∇²h(μ) ∇h(μ)` as `T → ∞`. -/
theorem algOneClock_local_regret_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let cov := stochasticCovMatrix P (θ 0) μ
    Tendsto (fun T : ℕ ↦
      (∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov) +
        (mp p * γ / (2 * capF2 d p)) *
          ((ftlSelect p μ).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (ftlSelect p μ).ofLp)))) := by
  have hd : 1 ≤ d := hd_ge_one_of_ne_zero hμ
  intro μ γ cov
  have hpop := harmonic_avg_tendsto_of_mul_tendsto
    (fun n ↦ ∫ ω, (supportFun p μ + ⟪μ, algOneClockAction p (fun t ↦ θ t ω) n⟫_ℝ) ∂P)
    ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov) +
      (mp p * γ / (2 * capF2 d p)) *
        ((ftlSelect p μ).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (ftlSelect p μ).ofLp)))
    (algOneClock_local_excess_loss P hp θ hθm hθind hθid hθb hμ hp2)
  have hhind := hindsight_correction_limit P hp θ hθm hθind hθid hθb hμ hp2
  have hlog_inv : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hhind_div : Tendsto (fun T : ℕ ↦
      ((∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ) /
        Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hhind.mul hlog_inv
  have hsum := hpop.add hhind_div
  rw [add_zero] at hsum
  refine hsum.congr fun T ↦ ?_
  have hdec := stochastic_hindsight_decomposition P hp θ hθm hθind hθid hθb
    (fun t θ' ↦ algOneClockAction p θ' t) (algOneClock_isMeasurableCausalLP hd hp) T
  dsimp only at hdec
  rw [hdec, add_sub_assoc, add_div]

/-- Local logarithmic regret limsup for Algorithm 2 (`prop:local-stochastic`):
`limsup_{T → ∞} E[Reg_T^{algLpHybrid}] / log T ≤ trace(∇²h(μ) Σ)`, independently of the
augmentation-bias term. -/
theorem algLpHybrid_local_regret_limsup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let cov := stochasticCovMatrix P (θ 0) μ
    Filter.limsup (fun T : ℕ ↦
      (∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T) atTop ≤
      Matrix.trace (supportHessian p μ * cov) := by
  have hd : 1 ≤ d := hd_ge_one_of_ne_zero hμ
  have hp1 : 1 < p := by linarith
  intro μ cov
  have hftl := ftl_local_regret_limit P hp θ hθm hθind hθid hθb hμ hp2
  have htwo_ftl : Tendsto (fun T : ℕ ↦
      2 * ((∫ ω, regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T)) atTop
      (𝓝 (Matrix.trace (supportHessian p μ * cov))) := by
    simpa [mul_assoc] using hftl.const_mul 2
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  have h_le : ∀ᶠ T : ℕ in atTop,
      (∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T ≤
      2 * ((∫ ω, regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T) := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT)
    have hint_hyb := integrable_regret_of_causal hp hθm hθb
      (fun t θ' ↦ ((algLpHybrid_state_spec hd hp θ').1 t).2.2.2)
      (causal_meas_of hθm (algLpHybrid_isMeasurableCausalLP hd hp)) T
    have hint_ftl := integrable_regret_of_causal hp hθm hθb
      (fun t θ' ↦ by rw [ftlSeq_apply]; exact ftlSelect_mem_lpBall hp1 _)
      (causal_meas_of hθm (ftlSeq_isMeasurableCausalLP hp1)) T
    have hpt : ∀ᵐ ω ∂P, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ≤
        2 * regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T := by
      filter_upwards [hθ_all] with ω hω
      simpa [ftlRegret_apply] using algLpHybrid_regret_le_two_ftlRegret hd hp
        (fun s ↦ θ s ω) T fun t _ ↦ hω t
    have h1 := (integral_mono_ae hint_hyb (hint_ftl.const_mul 2) hpt).trans_eq
      (integral_const_mul 2 _)
    exact (div_le_div_of_nonneg_right h1 hlog_pos.le).trans_eq (mul_div_assoc _ _ _)
  have h_ge : ∀ᶠ T : ℕ in atTop, (0 : ℝ) ≤
      (∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT)
    have hdec := stochastic_hindsight_decomposition P hp θ hθm hθind hθid hθb
      (fun t θ' ↦ algLpHybridAction p θ' t) (algLpHybrid_isMeasurableCausalLP hd hp) T
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T,
        ∫ ω, (supportFun p μ + ⟪μ, algLpHybridAction p (fun s ↦ θ s ω) t⟫_ℝ) ∂P := by
      refine Finset.sum_nonneg fun t _ ↦ MeasureTheory.integral_nonneg fun ω ↦ show (0 : ℝ) ≤
          supportFun p μ + ⟪μ, algLpHybridAction p (fun s ↦ θ s ω) t⟫_ℝ from by
        have hx_mem : algLpHybridAction p (fun s ↦ θ s ω) t ∈ lpBall d p :=
          ((algLpHybrid_state_spec hd hp _).1 t).2.2.2
        have h_abs : |⟪μ, algLpHybridAction p (fun s ↦ θ s ω) t⟫_ℝ| ≤ supportFun p μ := by
          rw [real_inner_comm]
          exact (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
            (mul_le_of_le_one_left (supportFun_nonneg p _) (mem_lpBall_iff.1 hx_mem))
        linarith [(abs_le.1 h_abs).1]
    have hbi := (stochastic_bregman_information P hp θ hθm hθid hθb).2.2 T
    have hhind_nn : 0 ≤ (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) -
        (T : ℝ) * supportFun p μ := by
      rw [← hbi.2]
      exact mul_nonneg (Nat.cast_nonneg T) (integral_nonneg fun _ ↦ supportBregman_nonneg hp1 _ _)
    have hreg_nn : 0 ≤ ∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P := by
      dsimp only at hdec; linarith
    exact div_nonneg hreg_nn hlog_pos.le
  exact (Filter.limsup_le_limsup h_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop h_ge)
    htwo_ftl.isBoundedUnder_le).trans_eq htwo_ftl.limsup_eq

/-- Proposition `prop:local-stochastic` (local stochastic asymptotics):
under the standing i.i.d. assumptions with `μ = E[θ_0] ≠ 0` and either `p = 2` or all
coordinates of `μ` nonzero, FTL satisfies `E[Reg_T^{FTL}] / log T → (1/2) tr(∇²h(μ) Σ)`,
Algorithm 1 satisfies `E[Reg_T] / log T → (1/2) tr(∇²h(μ) Σ) +`
`(m_p γ / (2 F̄_2)) ∇h(μ)ᵀ ∇²h(μ) ∇h(μ)`,
Algorithm 2 satisfies `limsup E[Reg_T] / log T ≤ tr(∇²h(μ) Σ)`, and the bias term vanishes
iff `γ = 0`, `p = 2`, or all coordinates of `μ` have equal absolute value (`∇h(μ) ∥ μ`). -/
theorem prop_local_stochastic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let cov := stochasticCovMatrix P (θ 0) μ
    let bias := (mp p * γ / (2 * capF2 d p)) *
      ((ftlSelect p μ).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (ftlSelect p μ).ofLp))
    Tendsto (fun T : ℕ ↦
      (∫ ω, regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P) / Real.log T)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov))) ∧
    Tendsto (fun T : ℕ ↦
      (∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov) + bias)) ∧
    Filter.limsup (fun T : ℕ ↦
      (∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P) / Real.log T) atTop ≤
      Matrix.trace (supportHessian p μ * cov) ∧
    (bias = 0 ↔ γ = 0 ∨ p = 2 ∨ ∀ i j : Fin d, |μ.ofLp i| = |μ.ofLp j|) := by
  have hd : 1 ≤ d := hd_ge_one_of_ne_zero hμ
  refine ⟨ftl_local_regret_limit P hp θ hθm hθind hθid hθb hμ hp2,
    algOneClock_local_regret_limit P hp θ hθm hθind hθid hθb hμ hp2,
    algLpHybrid_local_regret_limsup P hp θ hθm hθind hθid hθb hμ hp2, ?_⟩
  have hmp_pos : 0 < mp p := lt_of_lt_of_le zero_lt_one (dStar_identities hd hp).1
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  have hq := ftlSelect_quadForm_supportHessian_eq_zero_iff hp hμ hp2
  dsimp only
  rw [mul_eq_zero, div_eq_zero_iff, mul_eq_zero, hq]
  simp [hmp_pos.ne', hF2_pos.ne']

end LocalRateHelpers

end Papers.arxiv_2610_36097
