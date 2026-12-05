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

public import Papers.arxiv_2610_36097.StochasticAdaptation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Population Excess Loss Bounds and `thm:stochastic-signal`

Formalization of `eq:stochastic-population-cost` and Theorem `thm:stochastic-signal`
(`eq:stochastic-cancellation-rate`) for Algorithm 1 (`algOneClockAction`), Algorithm 2
(`algLpHybridAction`), and FTL (`ftlSeq`) from Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds
for Online Linear Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`,
`olo_paper_stochastic_core.tex:21-77` and `olo_paper_stochastic_proofs.tex:170-250`), under
standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2610_36097

private lemma algOneClock_mem_lpBall' {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : algOneClockAction p θ t ∈ lpBall d p :=
  ((algOneClock_state_spec hd hp θ).1 t).2.2.2

private lemma algLpHybrid_mem_lpBall' {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : algLpHybridAction p θ t ∈ lpBall d p :=
  ((algLpHybrid_state_spec hd hp θ).1 t).2.2.2

private lemma ftlSeq_mem_lpBall' {d : ℕ} {p : ℝ} (hp : 1 < p) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : ftlSeq p θ t ∈ lpBall d p := by
  rw [ftlSeq_apply]; exact ftlSelect_mem_lpBall hp _

private lemma supportFun_of_mem_lpBall' {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) :
    supportFun p x ≤ (d : ℝ) ^ (1 - 2 / p) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1 := supportFun_le_dim_mul_norm hp x
  have h2 := (norm_le_dim_mul_primalNorm hp x).trans
    (mul_le_of_le_one_right (by positivity) (mem_lpBall_iff.1 hx))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rwa [← Real.rpow_add hd_pos, show (1 / 2 - 1 / p) + (1 / 2 - 1 / p) = 1 - 2 / p by ring] at h3

/-! ### 1. Population Excess Loss Bounds (`eq:stochastic-population-cost`) -/

section PopulationCost

/-- Coefficient `C_3(p)` for `eq:stochastic-population-cost` (valid for both `algOneClockAction`
and `ftlSeq`). -/
def stochasticPopCostCoeff (p : ℝ) : ℝ :=
  642 * mp p + 16 + 128 * p * stochasticMomentCoeff p

/-- Pointwise unfolding of `stochasticPopCostCoeff`. -/
theorem stochasticPopCostCoeff_apply (p : ℝ) :
    stochasticPopCostCoeff p = 642 * mp p + 16 + 128 * p * stochasticMomentCoeff p := by rfl

/-- Nonnegativity of `stochasticPopCostCoeff p` for `2 ≤ p`. -/
theorem stochasticPopCostCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ stochasticPopCostCoeff p := by
  have hm1 := zero_le_one.trans (dStar_identities le_rfl hp).1
  have hm2 := stochasticMomentCoeff_nonneg hp
  rw [stochasticPopCostCoeff_apply]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hm1) (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hm2)

/-- Local boundedness of `stochasticPopCostCoeff p` on `[2, P]` for every `P ≥ 2`. -/
theorem stochasticPopCostCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, stochasticPopCostCoeff p ≤ M := by
  obtain ⟨M2, hM2⟩ := stochasticMomentCoeff_bdd_on_Icc hP
  refine ⟨642 * P + 16 + 128 * P * M2, fun p ⟨hp2, hpP⟩ ↦ ?_⟩
  have hm1 := zero_le_one.trans (dStar_identities le_rfl hp2).1
  have hm_le : mp p ≤ P := (dStar_identities le_rfl hp2).2.1.trans
    ((one_le_barKappa_lt hp2).2.le.trans hpP)
  have hm2_nn := stochasticMomentCoeff_nonneg hp2
  have hle := hM2 p ⟨hp2, hpP⟩
  rw [stochasticPopCostCoeff_apply]; gcongr

private lemma supportFun_mu_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) :
    supportFun p (∫ ω, θ 0 ω ∂P) ≤ 1 := by
  have hγ_nn := (stochastic_bregman_information P hp θ hθm hθid hθb).1
  have h1 : ∫ ω, supportFun p (θ 0 ω) ∂P ≤ 1 :=
    (integral_mono_ae (integrable_supportFun_theta hp hθm hθb 0) (integrable_const 1)
      (hθb 0)).trans_eq (by simp)
  linarith

private lemma pop_excess_bounds {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x μ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) :
    0 ≤ supportFun p μ + ⟪μ, x⟫_ℝ ∧ supportFun p μ + ⟪μ, x⟫_ℝ ≤ 2 * supportFun p μ := by
  have h_abs : |⟪μ, x⟫_ℝ| ≤ supportFun p μ := by
    rw [real_inner_comm]
    exact (abs_inner_le_primalNorm_mul_supportFun hp _ _).trans
      (mul_le_of_le_one_left (supportFun_nonneg p _) (mem_lpBall_iff.1 hx))
  exact ⟨by linarith [(abs_le.1 h_abs).1], by linarith [(abs_le.1 h_abs).2]⟩

private lemma integrable_pop_excess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxf : ∀ t θ', x t θ' ∈ lpBall d p) (hxc : IsMeasurableCausalLP p x)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (μ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ supportFun p μ + ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ) P := by
  have hp1 : 1 < p := by linarith
  refine integrable_of_meas_bd (measurable_const.add
    ((innerSL ℝ μ).continuous.measurable.comp (causal_meas_of hθm hxc t)))
    (C := 2 * supportFun p μ) (Eventually.of_forall fun ω ↦ ?_)
  have hb := pop_excess_bounds hp1 (μ := μ) (hxf t (fun s ↦ θ s ω))
  rw [abs_of_nonneg hb.1]; exact hb.2

private lemma algOneClock_beta1_bound {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t, supportFun p (θ t) ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let B0 : ℝ := Real.sqrt (3 * mp p) * (d : ℝ) ^ (1 / 2 - 1 / p)
    beta1 d p (algOneClockState p θ n).shiftedSum ≤ 2 * B0 * Real.sqrt n := by
  intro B0
  have hS_nn : 0 ≤ (algOneClockState p θ n).shiftedSum :=
    ((algOneClock_state_spec hd hp θ).1 n).2.2.1
  have hS_le := (algOneClock_temp_bounds hd hp θ hθ).1 n
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 1 ≤ mp p := (dStar_identities hd hp).1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h2n2_le : Real.sqrt (2 * (n : ℝ) + 2) ≤ 2 * Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (by linarith : 2 * (n : ℝ) + 2 ≤ 4 * (n : ℝ))
    rwa [Real.sqrt_mul (by norm_num), hsqrt4] at h
  rw [beta1_apply]; split_ifs with hlt
  · have hhexp : 1 / dualExp p = (1 / 2 - 1 / p) + 1 / 2 := by
      rw [dualExp_apply]; field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]; ring
    have hpow_d : ((algOneClockState p θ n).shiftedSum + 2) ^ (1 / 2 - 1 / p) ≤ B0 := by
      have hdstar1 : 1 ≤ dStar d p := (dStar_identities hd hp).2.2.2.1
      have h12p_nn : 0 ≤ 1 / 2 - 1 / p := by
        have := one_div_le_one_div_of_le zero_lt_two hp; linarith
      have h1 := Real.rpow_le_rpow (by linarith) (by linarith :
        (algOneClockState p θ n).shiftedSum + 2 ≤ 3 * dStar d p) h12p_nn
      rw [Real.mul_rpow (by norm_num) (by linarith), (dStar_identities hd hp).2.2.2.2.2] at h1
      have h3_le : (3 : ℝ) ^ (1 / 2 - 1 / p) ≤ Real.sqrt 3 := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (by positivity))
      exact h1.trans ((mul_le_mul_of_nonneg_right h3_le (by positivity)).trans_eq
        (by dsimp [B0]; rw [Real.sqrt_mul (by norm_num)]; ring))
    have hsq_le : Real.sqrt ((algOneClockState p θ n).shiftedSum + 2) ≤ 2 * Real.sqrt n :=
      (Real.sqrt_le_sqrt (by linarith)).trans h2n2_le
    calc epsP p * ((algOneClockState p θ n).shiftedSum + 2) ^ (1 / dualExp p)
        ≤ 1 * ((algOneClockState p θ n).shiftedSum + 2) ^ (1 / dualExp p) :=
            mul_le_mul_of_nonneg_right (epsP_bounds hp).2 (Real.rpow_nonneg (by linarith) _)
      _ = ((algOneClockState p θ n).shiftedSum + 2) ^ (1 / 2 - 1 / p) *
            Real.sqrt ((algOneClockState p θ n).shiftedSum + 2) := by
          rw [one_mul, hhexp, Real.rpow_add (by linarith), Real.sqrt_eq_rpow]
      _ ≤ B0 * (2 * Real.sqrt n) := mul_le_mul hpow_d hsq_le (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * B0 * Real.sqrt n := by ring
  · have hdp_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) :=
      Real.one_le_rpow (by exact_mod_cast hd)
        (by rw [sub_nonneg, div_le_one (by linarith)]; exact hp)
    have hmp_F2 : mp p / capF2 d p ≤ 3 * mp p * (d : ℝ) ^ (1 - 2 / p) := by
      have hF2_le : (1 / 2 : ℝ) ≤ capF2 d p := by linarith [(capF2_bounds hd hp).1]
      have h1 : mp p / capF2 d p ≤ mp p * 2 := by
        simpa [div_div_eq_mul_div] using
          div_le_div_of_nonneg_left (zero_le_one.trans hm1) (by norm_num) hF2_le
      calc mp p / capF2 d p ≤ mp p * 2 := h1
        _ ≤ 3 * mp p * 1 := by linarith
        _ ≤ 3 * mp p * (d : ℝ) ^ (1 - 2 / p) := by gcongr
    have hrt_le : Real.sqrt (mp p / capF2 d p) ≤ B0 := by
      have hB0_eq : Real.sqrt (3 * mp p * (d : ℝ) ^ (1 - 2 / p)) = B0 := by
        rw [Real.sqrt_mul (by positivity)]; nth_rw 2 [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul (Nat.cast_nonneg d), show (1 - 2 / p) * (1 / 2 : ℝ) =
          1 / 2 - 1 / p by ring]
      exact hB0_eq ▸ Real.sqrt_le_sqrt hmp_F2
    exact ((algOneClock_temp_bounds hd hp θ hθ).2.1 n).trans
      ((mul_le_mul hrt_le h2n2_le (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

private lemma supportBregman_good_bound {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {μ y : EuclideanSpace ℝ (Fin d)} (hμ : μ ≠ 0) {c : ℝ} (hc : 0 < c)
    (hA : c * supportFun p μ ≤ ⟪ftlSelect p μ, y⟫_ℝ) :
    supportBregman p μ y ≤
      (2 : ℝ) ^ (dualExp p + 1) * c ^ (-dualExp p) * supportFun p μ ^ (1 - dualExp p) *
        supportFun p (transverseProj p μ y) ^ dualExp p := by
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff (by linarith) μ).2 hμ
  set r := dualExp p
  have hr_pos : 0 < r := zero_lt_one.trans (one_lt_dualExp_le_two hp).1
  have hnr := stochastic_norm_remainder_le hp hμ (lt_of_lt_of_le (mul_pos hc hμ_pos) hA)
  have hAr : ⟪ftlSelect p μ, y⟫_ℝ ^ (-r) ≤ (c * supportFun p μ) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc hμ_pos) hA (neg_nonpos.2 hr_pos.le)
  have hpow_mu : supportFun p μ * (c * supportFun p μ) ^ (-r) =
      c ^ (-r) * supportFun p μ ^ (1 - r) := by
    rw [Real.mul_rpow hc.le hμ_pos.le]; nth_rw 1 [← Real.rpow_one (supportFun p μ)]
    rw [show supportFun p μ ^ (1 : ℝ) * (c ^ (-r) * supportFun p μ ^ (-r)) =
        c ^ (-r) * (supportFun p μ ^ (1 : ℝ) * supportFun p μ ^ (-r)) by ring,
      ← Real.rpow_add hμ_pos, show (1 : ℝ) + -r = 1 - r by ring]
  have h1 := hnr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hAr (by positivity)) (Real.rpow_nonneg (supportFun_nonneg p _) _))
  rw [mul_assoc ((2 : ℝ) ^ (r + 1)), hpow_mu] at h1; exact h1.trans_eq (by ring)

private lemma algOneClock_perturbation_norm_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t, supportFun p (θ t) ≤ 1)
    {hμ : ℝ} (hμ_pos : 0 < hμ) {n : ℕ} (hn1 : 1 ≤ n)
    (hN : 128 * mp p * (d : ℝ) ^ (1 - 2 / p) / hμ ^ 2 ≤ (n : ℝ)) :
    supportFun p ((beta2 d p (algOneClockState p θ n).shiftedSum / (n : ℝ)) •
      algOneClockAction p θ n) ≤ hμ / 4 := by
  have hp1 : 1 < p := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm1 : 1 ≤ mp p := (dStar_identities hd hp).1
  have hd_pow_pos : 0 < (d : ℝ) ^ (1 - 2 / p) := Real.rpow_pos_of_pos (by positivity) _
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  have hq_nn : 0 ≤ beta2 d p (algOneClockState p θ n).shiftedSum := by
    rw [beta2_apply]; split_ifs <;> positivity
  have h2n2 : Real.sqrt (2 * (n : ℝ) + 2) ≤ 2 * Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (by linarith : 2 * (n : ℝ) + 2 ≤ 4 * (n : ℝ))
    rwa [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
  have hcap_inv : mp p / capF2 d p ≤ 2 * mp p / (d : ℝ) ^ (1 - 2 / p) := by
    have h1 : (capF2 d p)⁻¹ ≤ 2 / (d : ℝ) ^ (1 - 2 / p) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hF2_pos hd_pow_pos]; linarith [(capF2_bounds hd hp).1]
    calc mp p / capF2 d p = mp p * (capF2 d p)⁻¹ := div_eq_mul_inv _ _
      _ ≤ mp p * (2 / (d : ℝ) ^ (1 - 2 / p)) := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hm1)
      _ = 2 * mp p / (d : ℝ) ^ (1 - 2 / p) := by ring
  have h_n_sq : 8 * mp p * (d : ℝ) ^ (1 - 2 / p) / (n : ℝ) ≤ hμ ^ 2 / 16 := by
    rw [div_le_iff₀ (sq_pos_of_pos hμ_pos)] at hN; rw [div_le_iff₀ hn_pos]; linarith
  have h_prod : (beta2 d p (algOneClockState p θ n).shiftedSum / (n : ℝ)) *
      supportFun p (algOneClockAction p θ n) ≤
      Real.sqrt (8 * mp p * (d : ℝ) ^ (1 - 2 / p) / (n : ℝ)) := by
    have h1 : beta2 d p (algOneClockState p θ n).shiftedSum *
        supportFun p (algOneClockAction p θ n) ≤
        Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (2 * Real.sqrt n) * (d : ℝ) ^ (1 - 2 / p) :=
      mul_le_mul ((algOneClock_temp_bounds hd hp θ hθ).2.1 n |>.trans
        (mul_le_mul (Real.sqrt_le_sqrt hcap_inv) h2n2 (Real.sqrt_nonneg _) (by positivity)))
        (supportFun_of_mem_lpBall' hd hp (algOneClock_mem_lpBall' hd hp n θ))
        (supportFun_nonneg p _) (by positivity)
    have h2 : beta2 d p (algOneClockState p θ n).shiftedSum / (n : ℝ) *
        supportFun p (algOneClockAction p θ n) ≤
        2 * Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (d : ℝ) ^ (1 - 2 / p) / Real.sqrt n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have h3 : 2 * Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (d : ℝ) ^ (1 - 2 / p) /
          Real.sqrt n * (n : ℝ) =
          Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (2 * Real.sqrt n) *
            (d : ℝ) ^ (1 - 2 / p) := by
        rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hn_pos).ne']
        linear_combination (-2 * Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) *
          (d : ℝ) ^ (1 - 2 / p)) * Real.mul_self_sqrt hn_pos.le
      linarith
    have h3 : 2 * Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (d : ℝ) ^ (1 - 2 / p) /
        Real.sqrt n = Real.sqrt (8 * mp p * (d : ℝ) ^ (1 - 2 / p) / (n : ℝ)) := by
      have hl : 0 ≤ 2 * Real.sqrt (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (d : ℝ) ^ (1 - 2 / p) /
          Real.sqrt n := by positivity
      rw [← Real.sqrt_sq hl, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hn_pos.le]; congr 1; field_simp [hd_pow_pos.ne', hn_pos.ne']; ring
    exact h2.trans_eq h3
  rw [supportFun_smul hp1, abs_of_nonneg (div_nonneg hq_nn hn_pos.le)]
  refine h_prod.trans ((Real.sqrt_le_sqrt h_n_sq).trans_eq ?_)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hμ_pos.le,
    show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma rpow_dim_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    (d : ℝ) ^ (1 - dualExp p / 2) ≤ (d : ℝ) ^ (1 - 2 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hle : 2 / p ≤ dualExp p / 2 := by
    rw [dualExp_apply, div_div, div_le_div_iff₀ hp0 (by positivity)]; nlinarith [sq_nonneg (p - 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith)

private lemma rpow_mu_neg_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {r : ℝ} (hr2 : r ≤ 2) :
    x ^ (1 - r) ≤ x⁻¹ := by
  rw [show x ^ (1 - r) = x⁻¹ * x ^ (2 - r) by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; congr 1; ring]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx0.le) (Real.rpow_le_one hx0.le hx1 (by linarith))

private lemma sum_Ico_exp_mu_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {hμ : ℝ} (hμ_pos : 0 < hμ) (T : ℕ) :
    ∑ n ∈ Finset.Ico 1 T, 2 * hμ * Real.exp (-(n : ℝ) * hμ ^ 2 / 8) ≤
      16 * ((d : ℝ) ^ (1 - 2 / p) / hμ) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hp)
  rw [← Finset.mul_sum]
  have hexp := sum_Ico_exp_neg_le (δ := hμ ^ 2 / 8) (by positivity) T
  simp_rw [show ∀ n : ℕ, Real.exp (-(n : ℝ) * hμ ^ 2 / 8) =
    Real.exp (-(n : ℝ) * (hμ ^ 2 / 8)) from fun n ↦ by congr 1; ring]
  have h1 : 2 * hμ * (hμ ^ 2 / 8)⁻¹ = 16 / hμ := by field_simp [hμ_pos.ne']; ring
  have h2 : 16 / hμ ≤ 16 * ((d : ℝ) ^ (1 - 2 / p) / hμ) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hμ_pos.le
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (h1.symm ▸ h2)

private lemma pop_excess_good_bad_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {μ : EuclideanSpace ℝ (Fin d)} {x : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_mem : ∀ ω, x ω ∈ lpBall d p)
    (hg_int : Integrable (fun ω ↦ supportFun p μ + ⟪μ, x ω⟫_ℝ) P)
    {G : Set Ω} (hGm : MeasurableSet G) {tail : ℝ} (hG_tail : P.real Gᶜ ≤ tail)
    {rhs : Ω → ℝ} (hrhs_int : Integrable rhs P) (hrhs_nn : ∀ ω, 0 ≤ rhs ω)
    (hG_ae : ∀ᵐ ω ∂(P.restrict G), supportFun p μ + ⟪μ, x ω⟫_ℝ ≤ rhs ω) :
    ∫ ω, (supportFun p μ + ⟪μ, x ω⟫_ℝ) ∂P ≤ (∫ ω, rhs ω ∂P) + 2 * supportFun p μ * tail := by
  have hGc_le : ∫ ω in Gᶜ, (supportFun p μ + ⟪μ, x ω⟫_ℝ) ∂P ≤ 2 * supportFun p μ * tail := by
    have h1 := setIntegral_mono_on hg_int.integrableOn
      (integrable_const (2 * supportFun p μ)).integrableOn hGm.compl
      fun ω _ ↦ (pop_excess_bounds hp1 (hx_mem ω)).2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans
      (mul_le_mul_of_nonneg_left hG_tail (mul_nonneg zero_le_two (supportFun_nonneg p μ)))
  have hG_le : ∫ ω in G, (supportFun p μ + ⟪μ, x ω⟫_ℝ) ∂P ≤ ∫ ω, rhs ω ∂P :=
    (integral_mono_ae hg_int.integrableOn hrhs_int.integrableOn hG_ae).trans
      (setIntegral_le_integral hrhs_int (Eventually.of_forall hrhs_nn))
  rw [← integral_add_compl hGm hg_int]; exact add_le_add hG_le hGc_le

private lemma algOneClock_pop_term_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) {n : ℕ} (hn1 : 1 ≤ n)
    (hN : 128 * mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p (∫ ω, θ 0 ω ∂P) ^ 2 ≤ (n : ℝ)) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let B0 : ℝ := Real.sqrt (3 * mp p) * (d : ℝ) ^ (1 / 2 - 1 / p)
    ∫ ω, (supportFun p μ + ⟪μ, algOneClockAction p (fun s ↦ θ s ω) n⟫_ℝ) ∂P ≤
      2 * supportFun p μ * Real.exp (-(n : ℝ) * supportFun p μ ^ 2 / 8) +
      supportFun p μ * Real.exp (-(supportFun p μ / (8 * B0)) * Real.sqrt n) +
      128 * supportFun p μ ^ (1 - dualExp p) *
        (stochasticMomentCoeff p * (d : ℝ) ^ (1 - dualExp p / 2) *
          ((n : ℝ) ^ (-dualExp p) + γ ^ (dualExp p / 2) * (n : ℝ) ^ (-(dualExp p / 2)))) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm1 : 1 ≤ mp p := (dStar_identities hd hp).1
  have hn_pos : (0 : ℝ) < n := by positivity
  intro μ γ B0
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hB0_pos : 0 < B0 := mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos hd_pos _)
  obtain ⟨hGm, hG_tail⟩ := hoeffding_goodEvent_tail P hp θ hθm hθind hθid hθb hn1
  set G : Set Ω := {ω | supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ}
  let S : Ω → ℝ := fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum
  let b : Ω → ℝ := fun ω ↦ beta1 d p (S ω)
  let q : Ω → ℝ := fun ω ↦ beta2 d p (S ω)
  let x : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ algOneClockAction p (fun s ↦ θ s ω) n
  let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ empMean (fun t ↦ θ t ω) n + (q ω / n) • x ω
  have hg_int := integrable_pop_excess P hp (algOneClock_mem_lpBall' hd hp)
    (algOneClock_isMeasurableCausalLP hd hp) hθm μ n
  let c0 : ℝ := supportFun p μ * Real.exp (-(supportFun p μ / (8 * B0)) * Real.sqrt n)
  let c1 : ℝ := 128 * supportFun p μ ^ (1 - r)
  let fA : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ (a ω)) ^ r
  have hfA_int : Integrable fA P := integrable_transverseProj_effMean_rpow hd hp hθm hθb μ hn1
  have hG_ae : ∀ᵐ ω ∂(P.restrict G), supportFun p μ + ⟪μ, x ω⟫_ℝ ≤ c0 + c1 * fA ω := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hθb), ae_restrict_mem hGm] with ω hω hωG
    have hS_nn : 0 ≤ S ω := ((algOneClock_state_spec hd hp _).1 n).2.2.1
    obtain ⟨hb_pos, _, _⟩ := beta_pos_and_actionOf_mem hd hp hS_nn (negCumLoss (fun s ↦ θ s ω) n)
    have hx_eff := algOneClock_effective_mean_action hd hp (fun s ↦ θ s ω) hn1
    dsimp only at hx_eff
    let α : ℝ := 1 - Real.exp (-(n : ℝ) * supportFun p (a ω) / b ω)
    have hα_le1 : α ≤ 1 := by
      dsimp [α]; linarith [Real.exp_pos (-(n : ℝ) * supportFun p (a ω) / b ω)]
    have hexcess_eq : supportFun p μ + ⟪μ, x ω⟫_ℝ =
        (1 - α) * supportFun p μ + α * supportBregman p μ (a ω) := by
      have hx_eq : x ω = -α • ftlSelect p (a ω) := hx_eff
      rw [supportBregman_apply, hx_eq, neg_smul, inner_neg_right, inner_smul_right,
        real_inner_comm μ (ftlSelect p (a ω))]; ring
    have hqx_norm := algOneClock_perturbation_norm_le hd hp (fun s ↦ θ s ω) hω hμ_pos hn1 hN
    have hA_ge : supportFun p μ / 4 ≤ ⟪ftlSelect p μ, a ω⟫_ℝ := by
      have hmem : supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ := hωG
      have h_in : |⟪ftlSelect p μ, (q ω / (n : ℝ)) • x ω⟫_ℝ| ≤ supportFun p μ / 4 :=
        (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
          ((mul_le_of_le_one_left (supportFun_nonneg p _)
            (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp1 μ))).trans hqx_norm)
      dsimp [a]; rw [inner_add_right]; linarith [(abs_le.1 h_in).1]
    have ha_ge : supportFun p μ / 4 ≤ supportFun p (a ω) :=
      hA_ge.trans (inner_le_supportFun_of_mem_lpBall hp1 (ftlSelect_mem_lpBall hp1 μ))
    have h1mα : (1 - α) * supportFun p μ ≤ c0 := by
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      have h1 : -(supportFun p μ / (8 * B0)) * Real.sqrt n =
          -((n : ℝ) * (supportFun p μ / 4) / (2 * B0 * Real.sqrt n)) := by
        nth_rw 2 [hsq]; field_simp [hB0_pos.ne', (Real.sqrt_pos.2 hn_pos).ne']; ring
      have hexp_arg : -(n : ℝ) * (supportFun p μ / 4) / b ω ≤
          -(supportFun p μ / (8 * B0)) * Real.sqrt n := by
        rw [h1, show -(n : ℝ) * (supportFun p μ / 4) / b ω =
            -((n : ℝ) * (supportFun p μ / 4) / b ω) by ring, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hb_pos
          (algOneClock_beta1_bound hd hp (fun s ↦ θ s ω) hω hn1)
      have h2 : Real.exp (-(n : ℝ) * supportFun p (a ω) / b ω) ≤
          Real.exp (-(supportFun p μ / (8 * B0)) * Real.sqrt n) := by
        refine Real.exp_le_exp.2 (le_trans ?_ hexp_arg)
        simp only [neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ge hn_pos.le) hb_pos.le
      dsimp [α, c0]; rw [sub_sub_cancel, mul_comm]; exact mul_le_mul_of_nonneg_left h2 hμ_pos.le
    have hrem : α * supportBregman p μ (a ω) ≤ c1 * fA ω := by
      have hsb := supportBregman_good_bound (y := a ω) hp hμ (by norm_num : (0 : ℝ) < 1 / 4)
        (by linarith [hA_ge])
      have hcoeff : (2 : ℝ) ^ (r + 1) * (1 / 4 : ℝ) ^ (-r) ≤ 128 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two],
          ← Real.rpow_add zero_lt_two, show r + 1 + 2 * r = 3 * r + 1 by ring]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 3 * r + 1 ≤
          7)).trans_eq (by norm_num)
      exact (mul_le_of_le_one_left (supportBregman_nonneg hp1 _ _) hα_le1).trans
        (hsb.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg hμ_pos.le _)).trans_eq (by dsimp [c1]))
          (Real.rpow_nonneg (supportFun_nonneg p _) _)))
    linarith
  have hsplit := pop_excess_good_bad_split hp1 (fun ω ↦ algOneClock_mem_lpBall' hd hp n _) hg_int
    hGm hG_tail ((integrable_const c0).add (Integrable.const_mul hfA_int c1))
    (fun ω ↦ add_nonneg (by dsimp [c0]; positivity)
      (mul_nonneg (by dsimp [c1]; positivity) (Real.rpow_nonneg (supportFun_nonneg p _) _))) hG_ae
  have h_int_rhs : ∫ ω, (c0 + c1 * fA ω) ∂P = c0 + c1 * ∫ ω, fA ω ∂P := by
    rw [integral_add (integrable_const c0) (Integrable.const_mul hfA_int c1),
      integral_const_mul c1 fA, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hmom := algOneClock_effective_mean_moment P hd hp θ hθm hθind hθid hθb hμ hn1
  dsimp only at hmom
  have hG_le : ∫ ω, (c0 + c1 * fA ω) ∂P ≤ c0 + c1 * (stochasticMomentCoeff p *
      (d : ℝ) ^ (1 - r / 2) * ((n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2)))) :=
    h_int_rhs.symm ▸
      add_le_add_right (mul_le_mul_of_nonneg_left hmom (by dsimp [c1]; positivity)) c0
  have hsplit' : ∫ ω, (supportFun p μ + ⟪μ, algOneClockAction p (fun s ↦ θ s ω) n⟫_ℝ) ∂P ≤
      (∫ ω, (c0 + c1 * fA ω) ∂P) +
        2 * supportFun p μ * Real.exp (-(n : ℝ) * supportFun p μ ^ 2 / 8) :=
    hsplit
  dsimp only [c0, c1, μ, γ, r] at hsplit' hG_le ⊢
  linarith [hsplit', hG_le]

private lemma sum_Ico_pop_moment_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {hμ γ : ℝ} (hμ_pos : 0 < hμ) (hμ_le1 : hμ ≤ 1) (_hγ_nn : 0 ≤ γ) (T : ℕ) :
    let r := dualExp p
    ∑ n ∈ Finset.Ico 1 T,
      128 * hμ ^ (1 - r) * (stochasticMomentCoeff p * (d : ℝ) ^ (1 - r / 2) *
        ((n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2)))) ≤
      128 * p * stochasticMomentCoeff p * ((d : ℝ) ^ (1 - 2 / p) / hμ) +
      128 * stochasticMomentCoeff p *
        ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / hμ ^ (r - 1) * genHarmonicSum r T) := by
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  intro r'
  change ∑ n ∈ Finset.Ico 1 T,
      128 * hμ ^ (1 - r) * (stochasticMomentCoeff p * (d : ℝ) ^ (1 - r / 2) *
        ((n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2)))) ≤ _
  have hm2_nn := stochasticMomentCoeff_nonneg hp
  rw [← Finset.mul_sum, ← Finset.mul_sum, show ∑ n ∈ Finset.Ico 1 T,
      ((n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2))) =
      (∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-r)) + γ ^ (r / 2) * genHarmonicSum r T by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, genHarmonicSum_apply], mul_add, mul_add]
  have h_rpow_sum : ∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-r) ≤ p := by
    have h1p : 1 + 1 / (r - 1) = p := by
      dsimp [r]; rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
    exact h1p ▸ sum_Ico_rpow_neg_le hr1 T
  have h_mu_inv := rpow_mu_neg_le hμ_pos hμ_le1 hr2
  have h_d_le := rpow_dim_two_le hd hp
  have h_part1 : 128 * hμ ^ (1 - r) *
      (stochasticMomentCoeff p * (d : ℝ) ^ (1 - r / 2) * ∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-r)) ≤
      128 * p * stochasticMomentCoeff p * ((d : ℝ) ^ (1 - 2 / p) / hμ) := by
    calc _ ≤ 128 * hμ⁻¹ * (stochasticMomentCoeff p * (d : ℝ) ^ (1 - 2 / p) * p) := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have h_part2 : 128 * hμ ^ (1 - r) *
      (stochasticMomentCoeff p * (d : ℝ) ^ (1 - r / 2) * (γ ^ (r / 2) * genHarmonicSum r T)) =
      128 * stochasticMomentCoeff p *
        ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / hμ ^ (r - 1) * genHarmonicSum r T) := by
    rw [show hμ ^ (1 - r) = (hμ ^ (r - 1))⁻¹ by
      rw [← Real.rpow_neg hμ_pos.le, neg_sub], div_eq_mul_inv]; ring
  exact add_le_add h_part1 h_part2.le

private lemma pop_cost_combine {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {hμ γ : ℝ} (hμ_pos : 0 < hμ) (hγ_nn : 0 ≤ γ) (T : ℕ)
    {c1 c2 lhs : ℝ} (hc1 : c1 ≤ 642 * mp p + 16 + 128 * p * stochasticMomentCoeff p)
    (hc2 : c2 ≤ 128 * p * stochasticMomentCoeff p)
    (hlhs : lhs ≤ c1 * ((d : ℝ) ^ (1 - 2 / p) / hμ) +
      c2 * ((d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
        hμ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T)) :
    lhs ≤ stochasticPopCostCoeff p * ((d : ℝ) ^ (1 - 2 / p) / hμ +
      (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
        hμ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  have hA_nn : 0 ≤ (d : ℝ) ^ (1 - 2 / p) / hμ := by positivity
  have hB_nn : 0 ≤ (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
      hμ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (Real.rpow_nonneg hγ_nn _)) (Real.rpow_nonneg hμ_pos.le _)) (genHarmonicSum_nonneg _ T)
  have hm1 := zero_le_one.trans (dStar_identities hd hp).1
  have hc2' : c2 ≤ stochasticPopCostCoeff p := by rw [stochasticPopCostCoeff_apply]; linarith
  have hc1' : c1 ≤ stochasticPopCostCoeff p := by rw [stochasticPopCostCoeff_apply]; exact hc1
  rw [mul_add]
  exact hlhs.trans (add_le_add (mul_le_mul_of_nonneg_right hc1' hA_nn)
    (mul_le_mul_of_nonneg_right hc2' hB_nn))

/-- Population excess loss bound `eq:stochastic-population-cost` for Algorithm 1:
`∑ t < T, E[h(μ) + ⟪μ, x_t⟫] ≤
  C_3(p) * (d^(1 - 2/p) / h(μ) + d^(1 - r/2) * γ^(r/2) / h(μ)^(r - 1) * H_r(T))`. -/
theorem algOneClock_population_cost_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    (∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ +
        ⟪μ, algOneClockAction p (fun s ↦ θ s ω) t⟫_ℝ) ∂P) ≤
      stochasticPopCostCoeff p *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
          (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
            supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  have hp1 : 1 < p := by linarith
  set r := dualExp p
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm1 : 1 ≤ mp p := (dStar_identities hd hp).1
  have hxc := algOneClock_isMeasurableCausalLP (d := d) hd hp
  intro μ γ
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hμ_le1 : supportFun p μ ≤ 1 := supportFun_mu_le_one P hp θ hθm hθid hθb
  have hγ_nn : 0 ≤ γ := (stochastic_bregman_information P hp θ hθm hθid hθb).1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hp)
  have hpop_le : ∀ t, ∫ ω, (supportFun p μ +
      ⟪μ, algOneClockAction p (fun s ↦ θ s ω) t⟫_ℝ) ∂P ≤ 2 * supportFun p μ := fun t ↦
    (integral_mono (integrable_pop_excess P hp (algOneClock_mem_lpBall' hd hp) hxc hθm μ t)
      (integrable_const _) fun ω ↦
        (pop_excess_bounds hp1 (algOneClock_mem_lpBall' hd hp t (fun s ↦ θ s ω))).2).trans_eq
      (by simp)
  let N : ℕ := Nat.ceil (128 * mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2)
  have h1_ratio : (1 : ℝ) ≤ mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hμ_pos)]
    have hsq : supportFun p μ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul hm1 hd_ge1 zero_le_one (zero_le_one.trans hm1)]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by
    have h128 : (1 : ℝ) ≤ 128 * mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2 := by
      rw [show 128 * mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2 =
        128 * (mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2) by ring]
      linarith
    exact h128.trans (Nat.le_ceil _)
  have hN_ge1 : 1 ≤ N := Nat.one_le_cast.1 hN_real
  have hN_le_bound : 2 * supportFun p μ * (N : ℝ) ≤
      (258 * mp p) * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) := by
    have hceil : (N : ℝ) < 128 * mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (zero_le_one.trans hm1)) (by linarith)) (sq_nonneg _))
    have hN_le : (N : ℝ) ≤ 129 * (mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2) := by
      linarith [hceil, show 128 * mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2 =
        128 * (mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2) by ring]
    calc 2 * supportFun p μ * (N : ℝ)
        ≤ 2 * supportFun p μ * (129 * (mp p * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ ^ 2)) :=
            mul_le_mul_of_nonneg_left hN_le (by positivity)
      _ = (258 * mp p) * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) := by
            field_simp [hμ_pos.ne']; ring
  let B0 : ℝ := Real.sqrt (3 * mp p) * (d : ℝ) ^ (1 / 2 - 1 / p)
  have hB0_pos : 0 < B0 := mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos hd_pos _)
  have hB0_sq : B0 ^ 2 = 3 * mp p * (d : ℝ) ^ (1 - 2 / p) := by
    dsimp [B0]
    rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 - 1 / p)) 2,
      ← Real.rpow_mul hd_pos.le, show (1 / 2 - 1 / p) * (2 : ℕ) = 1 - 2 / p by ring]
  have hsplit : ∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ +
      ⟪μ, algOneClockAction p (fun s ↦ θ s ω) t⟫_ℝ) ∂P ≤ 2 * supportFun p μ * (N : ℝ) +
      ∑ n ∈ Finset.Ico N T, ∫ ω, (supportFun p μ +
        ⟪μ, algOneClockAction p (fun s ↦ θ s ω) n⟫_ℝ) ∂P := by
    rcases le_or_gt T N with hTN | hNT
    · have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ +
          ⟪μ, algOneClockAction p (fun s ↦ θ s ω) t⟫_ℝ) ∂P ≤ 2 * supportFun p μ * (T : ℝ) :=
        (Finset.sum_le_sum fun t _ ↦ hpop_le t).trans_eq (by simp [mul_comm])
      rw [Finset.Ico_eq_empty_of_le hTN, Finset.sum_empty, add_zero]
      exact hsum_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hTN) (by positivity))
    · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) hNT.le]
      have hhead : ∑ t ∈ Finset.Ico 0 N, ∫ ω, (supportFun p μ +
          ⟪μ, algOneClockAction p (fun s ↦ θ s ω) t⟫_ℝ) ∂P ≤ 2 * supportFun p μ * (N : ℝ) :=
        (Finset.sum_le_sum fun t _ ↦ hpop_le t).trans_eq (by simp [mul_comm])
      linarith
  have hIco_sum : ∑ n ∈ Finset.Ico N T, ∫ ω, (supportFun p μ +
        ⟪μ, algOneClockAction p (fun s ↦ θ s ω) n⟫_ℝ) ∂P ≤
      (16 + 384 * mp p + 128 * p * stochasticMomentCoeff p) *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) +
      128 * stochasticMomentCoeff p *
        ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
          supportFun p μ ^ (r - 1) * genHarmonicSum r T) := by
    have hle12 := (Finset.sum_le_sum fun n hn_mem ↦
      algOneClock_pop_term_le P hd hp θ hθm hθind hθid hθb hμ
        (hN_ge1.trans (Finset.mem_Ico.1 hn_mem).1)
        ((Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.1 hn_mem).1))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hN_ge1 (le_refl T))
        fun _ _ _ ↦ by
          have := stochasticMomentCoeff_nonneg hp; positivity)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle12
    have hsum1 := sum_Ico_exp_mu_le hd hp hμ_pos T
    have hsum2 : ∑ n ∈ Finset.Ico 1 T,
        supportFun p μ * Real.exp (-(supportFun p μ / (8 * B0)) * Real.sqrt n) ≤
        384 * mp p * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) := by
      rw [← Finset.mul_sum]
      have hexp := sum_Ico_exp_neg_sqrt_le (c := supportFun p μ / (8 * B0)) (by positivity) T
      have h1 : supportFun p μ * (2 / (supportFun p μ / (8 * B0)) ^ 2) =
          384 * mp p * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) := by
        rw [div_pow, div_div_eq_mul_div, mul_pow, hB0_sq]; field_simp [hμ_pos.ne']; ring
      exact (mul_le_mul_of_nonneg_left hexp hμ_pos.le).trans_eq h1
    have hsum3 := sum_Ico_pop_moment_le hd hp hμ_pos hμ_le1 hγ_nn T
    linarith
  have hm2_nn := stochasticMomentCoeff_nonneg hp
  have hB_nn : 0 ≤ (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
      supportFun p μ ^ (r - 1) * genHarmonicSum r T :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (Real.rpow_nonneg hγ_nn _)) (Real.rpow_nonneg hμ_pos.le _)) (genHarmonicSum_nonneg _ T)
  have h128p : 128 * stochasticMomentCoeff p ≤ 128 * p * stochasticMomentCoeff p := by
    nlinarith
  have hB_le : 128 * stochasticMomentCoeff p *
      ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / supportFun p μ ^ (r - 1) * genHarmonicSum r T) ≤
      128 * p * stochasticMomentCoeff p *
      ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / supportFun p μ ^ (r - 1) * genHarmonicSum r T) :=
    mul_le_mul_of_nonneg_right h128p hB_nn
  exact pop_cost_combine (c1 := 642 * mp p + 16 + 128 * p * stochasticMomentCoeff p)
    (c2 := 128 * p * stochasticMomentCoeff p) hd hp hμ_pos hγ_nn T le_rfl le_rfl
    (by dsimp only [r] at hIco_sum hB_le; linarith)

/-- Population excess loss bound `eq:stochastic-population-cost` for FTL (`ftlSeq`):
`∑ t < T, E[h(μ) + ⟪μ, ftlSeq p θ t⟫] ≤
  C_3(p) * (d^(1 - 2/p) / h(μ) + d^(1 - r/2) * γ^(r/2) / h(μ)^(r - 1) * H_r(T))`. -/
theorem ftlSeq_population_cost_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    (∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ +
        ⟪μ, ftlSeq p (fun s ↦ θ s ω) t⟫_ℝ) ∂P) ≤
      stochasticPopCostCoeff p *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
          (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
            supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  have hm1 : 1 ≤ mp p := (dStar_identities hd hp).1
  have hxc := ftlSeq_isMeasurableCausalLP (d := d) hp1
  intro μ γ
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hμ_le1 : supportFun p μ ≤ 1 := supportFun_mu_le_one P hp θ hθm hθid hθb
  have hγ_nn : 0 ≤ γ := (stochastic_bregman_information P hp θ hθm hθid hθb).1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hp)
  rcases eq_or_ne T 0 with rfl | hT0
  · simp only [Finset.range_zero, Finset.sum_empty, genHarmonicSum_zero, mul_zero, add_zero]
    exact mul_nonneg (stochasticPopCostCoeff_nonneg hp) (by positivity)
  have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
  have h0_le : ∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) 0⟫_ℝ) ∂P ≤
      2 * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) := by
    have h1 : ∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) 0⟫_ℝ) ∂P ≤ 2 * supportFun p μ :=
      (integral_mono (integrable_pop_excess P hp (ftlSeq_mem_lpBall' hp1) hxc hθm μ 0)
        (integrable_const (2 * supportFun p μ)) fun ω ↦
          (pop_excess_bounds hp1 (ftlSeq_mem_lpBall' hp1 0 (fun s ↦ θ s ω))).2).trans_eq (by simp)
    have h2 : supportFun p μ ≤ (d : ℝ) ^ (1 - 2 / p) / supportFun p μ := by
      rw [le_div_iff₀ hμ_pos]; nlinarith
    linarith
  have hIco_term : ∀ n ∈ Finset.Ico 1 T,
      ∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) n⟫_ℝ) ∂P ≤
      2 * supportFun p μ * Real.exp (-(n : ℝ) * supportFun p μ ^ 2 / 8) +
      256 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
        supportFun p μ ^ (r - 1) * (n : ℝ) ^ (-(r / 2)) := fun n hn_mem ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn_mem).1
    have hn_pos : (0 : ℝ) < n := by positivity
    obtain ⟨hGm, hG_tail⟩ := hoeffding_goodEvent_tail P hp θ hθm hθind hθid hθb hn1
    set G : Set Ω := {ω | supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ}
    have hg_int := integrable_pop_excess P hp (ftlSeq_mem_lpBall' hp1) hxc hθm μ n
    let fE : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n)) ^ r
    have hfE_int := integrable_transverseProj_empMean_rpow hp hθm hθb μ hn1
    let cE : ℝ := 32 * supportFun p μ ^ (1 - r)
    have hcE_nn : 0 ≤ cE := by dsimp [cE]; positivity
    have hG_ae : ∀ᵐ ω ∂(P.restrict G),
        supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) n⟫_ℝ ≤ cE * fE ω := by
      filter_upwards [ae_restrict_mem hGm] with ω hωG
      have hA_ge : supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ := hωG
      have hftl_eq : ftlSeq p (fun s ↦ θ s ω) n = -ftlSelect p (empMean (fun t ↦ θ t ω) n) := by
        rw [ftlSeq_apply, negCumLoss_apply, show - ∑ t ∈ Finset.range n, θ t ω =
            -((n : ℝ) • empMean (fun t ↦ θ t ω) n) by
          rw [empMean_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul],
          ftlSelect_neg, ftlSelect_smul_pos hp1 hn_pos]
      have hsb_eq : supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) n⟫_ℝ =
          supportBregman p μ (empMean (fun t ↦ θ t ω) n) := by
        rw [supportBregman_apply, hftl_eq, inner_neg_right, real_inner_comm μ]; ring
      rw [hsb_eq]
      have hsb := supportBregman_good_bound (y := empMean (fun t ↦ θ t ω) n) hp hμ
        (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [hA_ge])
      have hcoeff : (2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ (-r) ≤ 32 := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
          ← Real.rpow_add zero_lt_two, show r + 1 + r = 2 * r + 1 by ring]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * r + 1 ≤
          5)).trans_eq (by norm_num)
      exact hsb.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcoeff
        (Real.rpow_nonneg hμ_pos.le _)).trans_eq (by dsimp [cE]))
        (Real.rpow_nonneg (supportFun_nonneg p _) _))
    have hsplit := pop_excess_good_bad_split hp1 (fun ω ↦ ftlSeq_mem_lpBall' hp1 n _) hg_int
      hGm hG_tail (hfE_int.const_mul cE) (fun ω ↦
        mul_nonneg hcE_nn (Real.rpow_nonneg (supportFun_nonneg p _) _)) hG_ae
    have hmom := empMean_transverseProj_moment P hd hp θ hθm hθind hθid hθb hμ n hn1
    have h_eq : cE * (8 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) *
          (n : ℝ) ^ (-(r / 2))) =
        256 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
          supportFun p μ ^ (r - 1) * (n : ℝ) ^ (-(r / 2)) := by
      dsimp [cE]
      rw [show supportFun p μ ^ (1 - r) = (supportFun p μ ^ (r - 1))⁻¹ by
        rw [← Real.rpow_neg hμ_pos.le, neg_sub], div_eq_mul_inv]; ring
    have hG_le : ∫ ω, cE * fE ω ∂P ≤ 256 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
        supportFun p μ ^ (r - 1) * (n : ℝ) ^ (-(r / 2)) :=
      (integral_const_mul cE fE).symm ▸ ((mul_le_mul_of_nonneg_left hmom hcE_nn).trans_eq h_eq)
    linarith
  have hsplit : ∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ +
        ⟪μ, ftlSeq p (fun s ↦ θ s ω) t⟫_ℝ) ∂P =
      (∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) 0⟫_ℝ) ∂P) +
      ∑ n ∈ Finset.Ico 1 T, ∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun s ↦ θ s ω) n⟫_ℝ) ∂P := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT1,
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hsum_Ico := Finset.sum_le_sum hIco_term
  have h_harm : ∑ n ∈ Finset.Ico 1 T, 256 * (p - 1) * (d : ℝ) ^ (1 - r / 2) *
      γ ^ (r / 2) / supportFun p μ ^ (r - 1) * (n : ℝ) ^ (-(r / 2)) =
    (256 * (p - 1)) * ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / supportFun p μ ^ (r - 1) *
      genHarmonicSum r T) := by rw [← Finset.mul_sum, genHarmonicSum_apply]; ring
  rw [Finset.sum_add_distrib, h_harm] at hsum_Ico
  have hexp_sum := sum_Ico_exp_mu_le hd hp hμ_pos T
  have hm2_ge : 16 * (p - 1) ≤ stochasticMomentCoeff p := by
    rw [stochasticMomentCoeff_apply]
    have := zero_le_two.trans (stochasticCounterCoeff_nonneg hp)
    nlinarith [zero_le_one.trans hm1]
  have h256_le : 256 * (p - 1) ≤ 128 * p * stochasticMomentCoeff p := by nlinarith
  have h18_le : 18 ≤ 642 * mp p + 16 + 128 * p * stochasticMomentCoeff p := by
    have := stochasticMomentCoeff_nonneg hp; nlinarith [zero_le_one.trans hm1]
  have hA_le : 2 * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) +
      16 * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) ≤
      (642 * mp p + 16 + 128 * p * stochasticMomentCoeff p) *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) := by
    nlinarith [div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) (1 - 2 / p)) hμ_pos.le]
  have hB_nn : 0 ≤ (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
      supportFun p μ ^ (r - 1) * genHarmonicSum r T :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (Real.rpow_nonneg hγ_nn _)) (Real.rpow_nonneg hμ_pos.le _)) (genHarmonicSum_nonneg _ T)
  have hB_le : 256 * (p - 1) *
      ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / supportFun p μ ^ (r - 1) * genHarmonicSum r T) ≤
      128 * p * stochasticMomentCoeff p *
      ((d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) / supportFun p μ ^ (r - 1) * genHarmonicSum r T) :=
    mul_le_mul_of_nonneg_right h256_le hB_nn
  exact pop_cost_combine (c1 := 642 * mp p + 16 + 128 * p * stochasticMomentCoeff p)
    (c2 := 128 * p * stochasticMomentCoeff p) hd hp hμ_pos hγ_nn T le_rfl le_rfl
    (by dsimp only [r] at hsum_Ico hB_le; linarith)

end PopulationCost

/-! ### 2. Main Theorem (`thm:stochastic-signal`, `eq:stochastic-cancellation-rate`) -/

section MainTheorem

/-- Uniform `p`-dependent constant `A_p` for Theorem `thm:stochastic-signal`
(`eq:stochastic-cancellation-rate`), bounded as `p ↓ 2` and on every compact `[2, P]`. -/
def stochasticSignalCoeff (p : ℝ) : ℝ :=
  max (max (oneClockSharpCoeff p) (hybridSharpCoeff p))
    (2 * (stochasticPopCostCoeff p + 32 * (p - 1) + 8))

/-- Pointwise unfolding of `stochasticSignalCoeff`. -/
theorem stochasticSignalCoeff_apply (p : ℝ) :
    stochasticSignalCoeff p =
      max (max (oneClockSharpCoeff p) (hybridSharpCoeff p))
        (2 * (stochasticPopCostCoeff p + 32 * (p - 1) + 8)) := by rfl

/-- Nonnegativity of `stochasticSignalCoeff p` for `2 ≤ p`. -/
theorem stochasticSignalCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ stochasticSignalCoeff p := by
  rw [stochasticSignalCoeff_apply]
  exact le_max_of_le_left (le_max_of_le_left (oneClockSharpCoeff_nonneg hp))

/-- Local boundedness of `stochasticSignalCoeff p` on `[2, P]` (including as `p ↓ 2`) for every
`P ≥ 2`. -/
theorem stochasticSignalCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, stochasticSignalCoeff p ≤ M := by
  obtain ⟨M1, hM1⟩ := oneClockSharpCoeff_bdd_on_Icc hP
  obtain ⟨M2, hM2⟩ := hybridSharpCoeff_bdd_on_Icc hP
  obtain ⟨M3, hM3⟩ := stochasticPopCostCoeff_bdd_on_Icc hP
  refine ⟨max (max M1 M2) (2 * (M3 + 32 * (P - 1) + 8)), fun p hp ↦ ?_⟩
  rw [stochasticSignalCoeff_apply, max_le_iff, max_le_iff]
  have hpP : p ≤ P := hp.2
  exact ⟨⟨(hM1 p hp).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hM2 p hp).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩,
    (by linarith [hM3 p hp] :
      2 * (stochasticPopCostCoeff p + 32 * (p - 1) + 8) ≤ 2 * (M3 + 32 * (P - 1) + 8)).trans
      (le_max_right _ _)⟩

private lemma hindsight_correction_le_all {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ ≤
      8 * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) +
        32 * (p - 1) * (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
          supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T := by
  have hp1 : 1 < p := by linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hp)
  intro μ γ
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hμ_le1 : supportFun p μ ≤ 1 := supportFun_mu_le_one P hp θ hθm hθid hθb
  rcases Nat.lt_trichotomy T 1 with hT0 | rfl | hT2
  · have : T = 0 := by omega
    subst this
    simp only [Finset.range_zero, Finset.sum_empty, supportFun_zero hp1, integral_zero,
      Nat.cast_zero, zero_mul, sub_self, genHarmonicSum_zero, mul_zero, add_zero]
    positivity
  · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul,
      genHarmonicSum_one, mul_zero, add_zero]
    have hγ_le1 : γ ≤ 1 := by
      have h1 : ∫ ω, supportFun p (θ 0 ω) ∂P ≤ 1 :=
        (integral_mono_ae (integrable_supportFun_theta hp hθm hθb 0) (integrable_const 1)
          (hθb 0)).trans_eq (by simp)
      dsimp only [γ]; linarith [supportFun_nonneg p μ]
    have h1_le : 1 ≤ (d : ℝ) ^ (1 - 2 / p) / supportFun p μ := by
      rw [le_div_iff₀ hμ_pos]; linarith
    dsimp only [γ] at hγ_le1; linarith
  · have hc := hindsight_correction_le P hd hp θ hθm hθind hθid hθb hμ hT2
    dsimp only at hc; exact hc.trans_eq (by ring)

private lemma second_branch_combine {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ)
    {pop hind : ℝ}
    (hpop : pop ≤ stochasticPopCostCoeff p *
      ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
        (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
          supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T))
    (hhind : hind ≤ 8 * ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ) +
      32 * (p - 1) * (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
        supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) :
    pop + hind ≤ (stochasticPopCostCoeff p + 32 * (p - 1) + 8) *
      ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
        (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
          supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff (by linarith) μ).2 hμ
  set A := (d : ℝ) ^ (1 - 2 / p) / supportFun p μ
  set B := (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
    supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (Real.rpow_nonneg hγ _)) (Real.rpow_nonneg hμ_pos.le _)) (genHarmonicSum_nonneg _ T)
  have h_hind' : hind ≤ 8 * A + 32 * (p - 1) * B := by refine hhind.trans_eq ?_; dsimp [A, B]; ring
  calc pop + hind
      ≤ stochasticPopCostCoeff p * (A + B) + (8 * A + 32 * (p - 1) * B) := add_le_add hpop h_hind'
    _ ≤ stochasticPopCostCoeff p * (A + B) + (32 * (p - 1) + 8) * (A + B) := by gcongr; nlinarith
    _ = _ := by ring

/-- Second-branch expected regret bound for Algorithm 1 (`algOneClockAction`). -/
theorem algOneClock_expected_regret_second_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
      (stochasticPopCostCoeff p + 32 * (p - 1) + 8) *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
          (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
            supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  intro μ γ
  have hdec := stochastic_hindsight_decomposition P hp θ hθm hθind hθid hθb
    (fun t θ' ↦ algOneClockAction p θ' t) (algOneClock_isMeasurableCausalLP hd hp) T
  have hpop := algOneClock_population_cost_le P hd hp θ hθm hθind hθid hθb hμ T
  have hhind := hindsight_correction_le_all P hd hp θ hθm hθind hθid hθb hμ T
  have hγ_nn : 0 ≤ γ := (stochastic_bregman_information P hp θ hθm hθid hθb).1
  dsimp only at hdec hpop hhind
  rw [hdec, add_sub_assoc]; exact second_branch_combine hp hμ hγ_nn T hpop hhind

/-- Second-branch expected regret bound for FTL (`ftlSeq`). -/
theorem ftlSeq_expected_regret_second_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
      (stochasticPopCostCoeff p + 32 * (p - 1) + 8) *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
          (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
            supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  intro μ γ
  have hdec := stochastic_hindsight_decomposition P hp θ hθm hθind hθid hθb
    (fun t θ' ↦ ftlSeq p θ' t) (ftlSeq_isMeasurableCausalLP (by linarith)) T
  have hpop := ftlSeq_population_cost_le P hd hp θ hθm hθind hθid hθb hμ T
  have hhind := hindsight_correction_le_all P hd hp θ hθm hθind hθid hθb hμ T
  have hγ_nn : 0 ≤ γ := (stochastic_bregman_information P hp θ hθm hθid hθb).1
  dsimp only at hdec hpop hhind
  rw [hdec, add_sub_assoc]; exact second_branch_combine hp hμ hγ_nn T hpop hhind

/-- Second-branch expected regret bound for Algorithm 2 (`algLpHybridAction`), transferred from FTL
via `algLpHybrid_regret_le_two_ftlRegret`. -/
theorem algLpHybrid_expected_regret_second_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
      2 * (stochasticPopCostCoeff p + 32 * (p - 1) + 8) *
        ((d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
          (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
            supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T) := by
  have hint_hyb := integrable_regret_of_causal hp hθm hθb (algLpHybrid_mem_lpBall' hd hp)
    (causal_meas_of hθm (algLpHybrid_isMeasurableCausalLP hd hp)) T
  have hint_ftl := integrable_regret_of_causal hp hθm hθb
    (ftlSeq_mem_lpBall' (by linarith : 1 < p))
    (causal_meas_of hθm (ftlSeq_isMeasurableCausalLP (by linarith))) T
  have hpt : ∀ᵐ ω ∂P, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t)
      (fun s ↦ θ s ω) T ≤
      2 * regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T := by
    filter_upwards [ae_all_iff.2 hθb] with ω hω
    simpa [ftlRegret_apply] using
      algLpHybrid_regret_le_two_ftlRegret hd hp (fun s ↦ θ s ω) T fun t _ ↦ hω t
  have h1 := (integral_mono_ae hint_hyb (hint_ftl.const_mul 2) hpt).trans_eq
    (integral_const_mul 2 _)
  have h2 := ftlSeq_expected_regret_second_branch P hd hp θ hθm hθind hθid hθb hμ T
  dsimp only at h2 ⊢
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by ring))

/-- Theorem `thm:stochastic-signal` (`eq:stochastic-cancellation-rate`):
`stochasticSignalCoeff p` is nonnegative for `2 ≤ p` and bounded on every compact `[2, P]`
(including as `p ↓ 2`); for any probability space, `1 ≤ d`, `2 ≤ p`, measurable i.i.d. losses `θ`
with `h(θ_t) ≤ 1` a.e. and `μ = E[θ_0] ≠ 0`, `γ = E[h(θ_0)] - h(μ)`, and all `T : ℕ`, both
`algOneClockAction p` and `algLpHybridAction p` satisfy the simultaneous `min` expected regret
bound (and `ftlSeq p` satisfies the second branch). -/
theorem thm_stochastic_signal :
    (∀ p : ℝ, 2 ≤ p → 0 ≤ stochasticSignalCoeff p) ∧
    (∀ P : ℝ, 2 ≤ P → ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, stochasticSignalCoeff p ≤ M) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {d : ℕ}, 1 ≤ d → ∀ {p : ℝ}, 2 ≤ p →
      ∀ (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)), (∀ t, Measurable (θ t)) →
      ProbabilityTheory.iIndepFun θ P →
      (∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P) →
      (∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) →
      (∫ ω, θ 0 ω ∂P) ≠ 0 → ∀ (T : ℕ),
      let μ := ∫ ω, θ 0 ω ∂P
      let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
      let B1 := 1 + widthProfile p (γ * (T : ℝ)) d
      let B2 := (d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
        (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
          supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T
      ∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
        stochasticSignalCoeff p * min B1 B2 ∧
      ∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
        stochasticSignalCoeff p * min B1 B2 ∧
      ∫ ω, regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
        stochasticSignalCoeff p * B2) := by
  refine ⟨fun _ hp ↦ stochasticSignalCoeff_nonneg hp,
    fun _ hP ↦ stochasticSignalCoeff_bdd_on_Icc hP, ?_⟩
  intro Ω _ P _ d hd p hp θ hθm hθind hθid hθb hμ T μ γ B1 B2
  have hB1_nn : 0 ≤ B1 := by
    dsimp [B1]
    have hγ_nn := (stochastic_bregman_information P hp θ hθm hθid hθb).1
    rw [← realWidthProfile_nat]
    linarith [realWidthProfile_nonneg p (mul_nonneg hγ_nn (Nat.cast_nonneg T)) (Nat.cast_nonneg d)]
  have hB2_nn : 0 ≤ B2 := by
    dsimp [B2]
    have hμ_pos := (supportFun_pos_iff (p := p) (by linarith) μ).2 hμ
    have hγ_nn := (stochastic_bregman_information P hp θ hθm hθid hθb).1
    exact add_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hμ_pos.le)
      (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        (Real.rpow_nonneg hγ_nn _)) (Real.rpow_nonneg hμ_pos.le _)) (genHarmonicSum_nonneg _ T))
  have hC_nn : 0 ≤ stochasticSignalCoeff p := stochasticSignalCoeff_nonneg hp
  have hC1 : oneClockSharpCoeff p ≤ stochasticSignalCoeff p := by
    rw [stochasticSignalCoeff_apply]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : hybridSharpCoeff p ≤ stochasticSignalCoeff p := by
    rw [stochasticSignalCoeff_apply]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_sec : stochasticPopCostCoeff p + 32 * (p - 1) + 8 ≤ stochasticSignalCoeff p := by
    have hp_pop := stochasticPopCostCoeff_nonneg hp
    have hp_lin : 0 ≤ 32 * (p - 1) := by linarith
    have h_two : stochasticPopCostCoeff p + 32 * (p - 1) + 8 ≤
        2 * (stochasticPopCostCoeff p + 32 * (p - 1) + 8) := by linarith
    rw [stochasticSignalCoeff_apply]; exact h_two.trans (le_max_right _ _)
  have hC_hyb2 : 2 * (stochasticPopCostCoeff p + 32 * (p - 1) + 8) ≤ stochasticSignalCoeff p := by
    rw [stochasticSignalCoeff_apply]; exact le_max_right _ _
  have h1a := (algOneClock_expected_regret_first_branch P hd hp θ hθm hθid hθb T).trans
    (mul_le_mul_of_nonneg_right hC1 hB1_nn)
  have h1b := (algOneClock_expected_regret_second_branch P hd hp θ hθm hθind hθid hθb hμ T).trans
    (mul_le_mul_of_nonneg_right hC_sec hB2_nn)
  have h2a := (algLpHybrid_expected_regret_first_branch P hd hp θ hθm hθid hθb T).trans
    (mul_le_mul_of_nonneg_right hC2 hB1_nn)
  have h2b := (algLpHybrid_expected_regret_second_branch P hd hp θ hθm hθind hθid hθb hμ T).trans
    (mul_le_mul_of_nonneg_right hC_hyb2 hB2_nn)
  have h3b := (ftlSeq_expected_regret_second_branch P hd hp θ hθm hθind hθid hθb hμ T).trans
    (mul_le_mul_of_nonneg_right hC_sec hB2_nn)
  rw [mul_min_of_nonneg _ _ hC_nn]
  exact ⟨le_min h1a h1b, le_min h2a h2b, h3b⟩

end MainTheorem

end Papers.arxiv_2610_36097
