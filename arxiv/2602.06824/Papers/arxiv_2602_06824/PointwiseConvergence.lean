/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.PointwiseErrorRecursion
public import Papers.arxiv_2602_06824.TuningAndRestarts

/-!
# General Pointwise `(L₀, L₁)` Convergence Rates and Tuning Regimes for RanSOM-E

Formalizes the uniform `u ≤ 1 / 4` monotonicity bounds, the shared expectation-telescoping and
hyperparameter-tuning evaluation lemmas, and the appendix general convergence theorem and tuning
regimes for unconstrained **RanSOM-E** under standard Lean axioms (`arXiv:2602.06824v3`).

## Main declarations

- **Uniform `u ≤ 1 / 4` monotonicity**: `steinTildeCB_mono`, `steinTildeCA_mono`,
  `pathSigma_le_quarter`, `pathAlpha_le_quarter`, `convESigmaH_le_quarter`,
  `convELambdaH_le_quarter`.
- **Telescoping & tuning helpers**: `telescope_descent_avg_le`, `tuning_unbounded_eval`,
  `tuning_bounded_eval`, `tuning_zero_grad_unbounded_eval`, `tuning_zero_grad_eval`,
  `tuning_Q_scale_le`, `tuning_S_scale_le`.
- **General unconstrained RanSOM-E**:
  `ransome_pointwise_convergence_master`, `ransome_pointwise_convergence_tuned_uncoupled`,
  `ransome_pointwise_convergence_tuned_q_le_p`, `ransome_pointwise_convergence_tuned_q_gt_p`,
  `ransome_pointwise_convergence_tuned_zero_grad_noise`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### Uniform `u ≤ 1 / 4` monotonicity helpers -/

section MonotonicityHelpers

/-- Monotonicity of `steinTildeCB q u` in `u` whenever `0 < q`, `u₁ ≤ u₂`, and `q * u₂ < 1`. -/
theorem steinTildeCB_mono {q u₁ u₂ : ℝ} (hq : 0 < q) (hu : u₁ ≤ u₂) (hu₂ : q * u₂ < 1) :
    steinTildeCB q u₁ ≤ steinTildeCB q u₂ := by
  have h1m₂ : 0 < 1 - q * u₂ := sub_pos.2 hu₂
  have hnum : 0 ≤ (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1); positivity
  rw [steinTildeCB_def, steinTildeCB_def]
  exact div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos h1m₂ _)
    (Real.rpow_le_rpow h1m₂.le (by nlinarith) (by linarith))

/-- Monotonicity of `steinTildeCA q u Mws` in `u` for `0 < q`, `0 ≤ u₁ ≤ u₂`, and `q * u₂ < 1`. -/
theorem steinTildeCA_mono {q u₁ u₂ : ℝ} (hq : 0 < q) (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂)
    (hu₂ : q * u₂ < 1) (Mws : ℝ) :
    steinTildeCA q u₁ Mws ≤ steinTildeCA q u₂ Mws := by
  have h1m₂ : 0 < 1 - q * u₂ := sub_pos.2 hu₂
  have h1m₁ : 0 < 1 - q * u₁ := by nlinarith
  have hnum : 0 ≤ (2 : ℝ) ^ (q - 1) * (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * q + 1); positivity
  have hfrac := div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos h1m₂ (2 * q + 1))
    (Real.rpow_le_rpow h1m₂.le (sub_le_sub_left (mul_le_mul_of_nonneg_left hu hq.le) 1)
      (by linarith : 0 ≤ 2 * q + 1))
  have hprod := mul_le_mul (Real.rpow_le_rpow hu₁ hu hq.le) hfrac
    (div_nonneg hnum (Real.rpow_pos_of_pos h1m₁ (2 * q + 1)).le)
    (Real.rpow_nonneg (hu₁.trans hu) q)
  rw [steinTildeCA_def, steinTildeCA_def]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hprod) (Real.rpow_nonneg zero_le_two _)

/-- Uniform `u ≤ 1 / 4` bound for `pathSigma`. -/
theorem pathSigma_le_quarter {κ ρ L₀ q u Mws : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hu0 : 0 ≤ u) (hu4 : u ≤ 1 / 4) (hMws : 0 ≤ Mws) :
    pathSigma κ ρ L₀ q u Mws ≤ pathSigma κ ρ L₀ q (1 / 4) Mws := by
  have hq0 : 0 < q := zero_lt_one.trans hq1; have hqu_qtr : q * (1 / 4 : ℝ) < 1 := by nlinarith
  have hqu : q * u < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu4 hq0.le) hqu_qtr
  rw [pathSigma_def, pathSigma_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (steinTildeCA_nonneg (by linarith) hu0 hqu hMws)
      (steinTildeCA_mono hq0 hu0 hu4 hqu_qtr Mws) (one_div_nonneg.2 hq0.le)) (by positivity)

/-- Uniform `u ≤ 1 / 4` bound for `pathAlpha`. -/
theorem pathAlpha_le_quarter {κ ρ L₁ q u : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₁ : 0 ≤ L₁) (hq1 : 1 < q) (hq2 : q ≤ 2) (hu4 : u ≤ 1 / 4) :
    pathAlpha κ ρ L₁ q u ≤ pathAlpha κ ρ L₁ q (1 / 4) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1; have hqu_qtr : q * (1 / 4 : ℝ) < 1 := by nlinarith
  have hqu : q * u < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu4 hq0.le) hqu_qtr
  rw [pathAlpha_def, pathAlpha_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (steinTildeCB_nonneg (by linarith) hqu)
    (steinTildeCB_mono hq0 hu4 hqu_qtr) (one_div_nonneg.2 hq0.le)) (by positivity)

/-- Uniform `u ≤ 1 / 4` bound for `convESigmaH`. -/
theorem convESigmaH_le_quarter {κ ρ L₀ σh q u Mws : ℝ} {B : ℕ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hu0 : 0 ≤ u) (hu4 : u ≤ 1 / 4) (hMws : 0 ≤ Mws) :
    convESigmaH κ ρ L₀ σh q u Mws B ≤ convESigmaH κ ρ L₀ σh q (1 / 4) Mws B := by
  have hq0 : 0 < q := zero_lt_one.trans hq1; rw [convESigmaH_def, convESigmaH_def]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pathSigma_le_quarter hκ hρ hL₀ hq1 hq2 hu0 hu4 hMws)) (by positivity)

/-- Uniform `u ≤ 1 / 4` bound for `convELambdaH`. -/
theorem convELambdaH_le_quarter {κ ρ L₁ αh q u : ℝ} {B : ℕ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₁ : 0 ≤ L₁) (hq1 : 1 < q) (hq2 : q ≤ 2) (hu4 : u ≤ 1 / 4) :
    convELambdaH κ ρ L₁ αh q u B ≤ convELambdaH κ ρ L₁ αh q (1 / 4) B := by
  rw [convELambdaH_def, convELambdaH_def]
  exact add_le_add le_rfl (pathAlpha_le_quarter hκ hρ hL₁ hq1 hq2 hu4)

end MonotonicityHelpers

/-! ### Telescoping descent and algebraic tuning evaluation helpers -/

section TelescopingAndTuningHelpers

/-- Telescoping expectation descent bound: if
`E[f(x_{t+1})] - E[f(x_t)] ≤ -cG * g t + cE * e t + cQ` for all `t < T` with `0 < cG`, `1 ≤ T`,
and `f ≥ fStar` pointwise, then the `T`-step average of `g` is bounded by
`(E[f(x_0)] - fStar) / (cG * T) + (cE / cG) * avg(e) + cQ / cG`. -/
theorem telescope_descent_avg_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : E → ℝ} {fStar cG cE cQ : ℝ}
    {x : ℕ → Ω → E} {g e : ℕ → ℝ} {T : ℕ}
    (hcG : 0 < cG) (hT : 1 ≤ T) (hf_obj : IsWellDefinedObjective f fStar)
    (hfT_int : Integrable (fun ω ↦ f (x T ω)) P)
    (hstep : ∀ t < T,
      ∫ ω, f (x (t + 1) ω) ∂P - ∫ ω, f (x t ω) ∂P ≤ -cG * g t + cE * e t + cQ) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t ≤
      (∫ ω, f (x 0 ω) ∂P - fStar) / (cG * (T : ℝ)) +
        (cE / cG) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t) + cQ / cG := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hden_pos : 0 < cG * (T : ℝ) := mul_pos hcG hTpos
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t ht ↦ hstep t (Finset.mem_range.1 ht)
  rw [Finset.sum_range_sub (fun t ↦ ∫ ω, f (x t ω) ∂P) T] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hfT : fStar ≤ ∫ ω, f (x T ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const fStar) hfT_int (fun ω ↦ hf_obj (x T ω))
  have hsc : (cG * (T : ℝ)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t) ≤
      (∫ ω, f (x 0 ω) ∂P - fStar) +
        (cG * (T : ℝ)) * ((cE / cG) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t)) +
        (cG * (T : ℝ)) * (cQ / cG) := by
    have h1 : (cG * (T : ℝ)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t) =
        cG * ∑ t ∈ Finset.range T, g t := by
      rw [← mul_assoc, mul_assoc cG, mul_one_div_cancel hTpos.ne', mul_one]
    have h2 : (cG * (T : ℝ)) * ((cE / cG) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t)) =
        cE * ∑ t ∈ Finset.range T, e t := by
      calc (cG * (T : ℝ)) * ((cE / cG) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t))
          = (cG * (cE / cG)) * ((T : ℝ) * (1 / (T : ℝ))) * ∑ t ∈ Finset.range T, e t := by ring
        _ = cE * ∑ t ∈ Finset.range T, e t := by
            rw [mul_div_cancel₀ cE hcG.ne', mul_one_div_cancel hTpos.ne', mul_one]
    have h3 : (cG * (T : ℝ)) * (cQ / cG) = (T : ℝ) * cQ := by
      calc (cG * (T : ℝ)) * (cQ / cG) = (T : ℝ) * (cG * (cQ / cG)) := by ring
        _ = (T : ℝ) * cQ := by rw [mul_div_cancel₀ cQ hcG.ne']
    rw [h1, h2, h3]; linarith
  have hdiv := div_le_div_of_nonneg_right hsc hden_pos.le
  rw [mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  rw [add_div, add_div, mul_div_cancel_left₀ _ hden_pos.ne', mul_div_cancel_left₀ _ hden_pos.ne']

private lemma steinTildeCB_quarter_pos_pc {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    0 < steinTildeCB q (1 / 4) := by
  rw [steinTildeCB_def]; have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have : 0 < 1 - q * (1 / 4 : ℝ) := by linarith
  positivity

private lemma steinTildeCA_quarter_pos_pc {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    0 < steinTildeCA q (1 / 4) 5 := by
  rw [steinTildeCA_def]; have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * q + 1)
  have : 0 < 1 - q * (1 / 4 : ℝ) := by linarith
  positivity

private lemma convESigmaH_pos_pc {κ ρ L₀ σh q : ℝ} {B : ℕ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hL₀ : 0 ≤ L₀) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) :
    0 < convESigmaH κ ρ L₀ σh q (1 / 4) 5 B := by
  have hCA := steinTildeCA_quarter_pos_pc hq1 hq2; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  rw [convESigmaH_def, pathSigma_def]; rcases hLh with h1 | h2 <;> positivity

private lemma convELambdaH_pos_pc {κ ρ L₁ αh q : ℝ} {B : ℕ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hL₁ : 0 ≤ L₁) (hαh : 0 ≤ αh) (hΛh : 0 < L₁ ∨ 0 < αh)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) :
    0 < convELambdaH κ ρ L₁ αh q (1 / 4) B := by
  have hCB := steinTildeCB_quarter_pos_pc hq1 hq2; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  rw [convELambdaH_def, pathAlpha_def]; rcases hΛh with h1 | h2 <;> positivity

private lemma half_rpow_neg_eq (K : ℝ) : (1 / 2 : ℝ) ^ (-K) = (2 : ℝ) ^ K := by
  rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]

private lemma tuning_S_identities_pc {A K a b c T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    let D₀ := 2 * A + K; let z := tuningZ A K a b c T
    let ηStar := tuningEtaStar A K a b c T
    let S := (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) * T ^ (-(A / D₀))
    b * z ^ A = S ∧ c * ηStar * z ^ (-K) = S ∧ a / (ηStar * T) = S := by
  intro D₀ z ηStar S
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hz_pos : 0 < z := by
    dsimp [z]; rw [tuningZ_def]; exact Real.rpow_pos_of_pos (by positivity) _
  have hηStar_pos : 0 < ηStar := by
    dsimp [ηStar]; rw [tuningEtaStar_def]; exact mul_pos (div_pos hb hc)
      (Real.rpow_pos_of_pos hz_pos _)
  have hbz : b * z ^ A = S := by
    dsimp [z, S]
    rw [tuningZ_def, ← Real.rpow_mul (by positivity), show (1 / D₀) * A = A / D₀ by ring,
      Real.div_rpow (mul_nonneg ha.le hc.le) (mul_nonneg (sq_nonneg b) hT.le),
      Real.mul_rpow ha.le hc.le, Real.mul_rpow (sq_nonneg b) hT.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hc.le A),
      Real.mul_rpow (Real.rpow_nonneg ha.le A) (Real.rpow_nonneg hb.le K),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul hc.le]
    have hb_sq : (b ^ 2) ^ (A / D₀) = b ^ ((2 * A) / D₀) := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le]; congr 1; norm_num; ring
    have hb_ratio : b / b ^ ((2 * A) / D₀) = b ^ (K * (1 / D₀)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_sub hb]; congr 1; dsimp [D₀]; field_simp [hD₀.ne']; ring
    rw [hb_sq, show b * (a ^ (A / D₀) * c ^ (A / D₀) / (b ^ ((2 * A) / D₀) * T ^ (A / D₀))) =
        (b / b ^ ((2 * A) / D₀)) * (a ^ (A / D₀) * c ^ (A / D₀)) * (T ^ (A / D₀))⁻¹ by ring,
      hb_ratio, ← Real.rpow_neg hT.le, show A * (1 / D₀) = A / D₀ by ring]; ring
  have hcz : c * ηStar * z ^ (-K) = b * z ^ A := by
    dsimp [ηStar, z]; rw [tuningEtaStar_def,
      show c * (b / c * tuningZ A K a b c T ^ (A + K)) * tuningZ A K a b c T ^ (-K) =
        b * (tuningZ A K a b c T ^ (A + K) * tuningZ A K a b c T ^ (-K)) by field_simp [hc.ne'],
      ← Real.rpow_add hz_pos, add_neg_cancel_right]
  have haz : a / (ηStar * T) = b * z ^ A := by
    have hz_pow : z ^ D₀ = a * c / (b ^ 2 * T) := by
      dsimp [z]; rw [tuningZ_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hD₀.ne',
        Real.rpow_one]
    rw [div_eq_iff (mul_ne_zero hηStar_pos.ne' hT.ne'), eq_comm]; dsimp [ηStar, z]
    rw [tuningEtaStar_def, show (b * tuningZ A K a b c T ^ A) *
        (b / c * tuningZ A K a b c T ^ (A + K) * T) =
        (b ^ 2 * T / c) * (tuningZ A K a b c T ^ (A + K) * tuningZ A K a b c T ^ A) by ring,
      ← Real.rpow_add hz_pos, show A + K + A = D₀ by dsimp [D₀]; ring, hz_pow]
    field_simp [hb.ne', hc.ne', hT.ne']
  exact ⟨hbz, hcz.trans hbz, haz.trans hbz⟩

private lemma tuning_Q_identities_pc {K a c d T : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hT : 0 < T) :
    let qStep := Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))
    let Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
    0 < qStep ∧ ((2 : ℝ) ^ K * c + d) * qStep = Q ∧ a / (qStep * T) = Q := by
  intro qStep Q
  have hq : 0 < qStep := Real.sqrt_pos.2 (div_pos ha (mul_pos hcd hT))
  refine ⟨hq, ?_, ?_⟩
  · dsimp [qStep, Q]; conv_lhs => arg 1; rw [← Real.sqrt_sq hcd.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hcd.ne', hT.ne']
  · rw [div_eq_iff (mul_ne_zero hq.ne' hT.ne'), eq_comm]; dsimp [qStep, Q]
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show a * ((2 : ℝ) ^ K * c + d) / T *
        (a / (((2 : ℝ) ^ K * c + d) * T)) = (a / T) ^ 2 by field_simp [hcd.ne', hT.ne'],
      Real.sqrt_sq (div_nonneg ha.le hT.le), div_mul_cancel₀ _ hT.ne']

private lemma tuning_core_pc {A K a b c d η T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hT : 0 < T)
    (hη_le : η ≤ tuningEtaUnbounded A K a b c d T) :
    let β := tuningBeta A K a b c T
    let S := (a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))
    let Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
    0 < β ∧ β ≤ 1 / 2 ∧ b * β ^ A ≤ S ∧ c * η * β ^ (-K) + d * η ≤ S + Q := by
  intro β S Q
  have hz_pos : 0 < tuningZ A K a b c T := by
    rw [tuningZ_def]; exact Real.rpow_pos_of_pos (by positivity) _
  have hβ_pos : 0 < β := lt_min (by norm_num) hz_pos
  have hcd : 0 < (2 : ℝ) ^ K * c + d :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨hS1, hS2, _⟩ := tuning_S_identities_pc hA hK ha hb hc hT
  obtain ⟨hqStep, hQ1, _⟩ := tuning_Q_identities_pc ha hcd hT
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hη_star : η ≤ tuningEtaStar A K a b c T :=
    hη_le.trans (by rw [tuningEtaUnbounded_def]; exact min_le_left _ _)
  have hη_q : η ≤ Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) :=
    hη_le.trans (by rw [tuningEtaUnbounded_def]; exact min_le_right _ _)
  refine ⟨hβ_pos, min_le_left _ _, (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hβ_pos.le (min_le_right _ _) hA.le) hb.le).trans_eq hS1, ?_⟩
  by_cases hz : tuningZ A K a b c T ≤ 1 / 2
  · rw [show β = tuningZ A K a b c T by dsimp [β]; rw [tuningBeta_def, min_eq_right hz]]
    exact add_le_add ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_star hc.le)
        (Real.rpow_nonneg hz_pos.le _)).trans_eq hS2)
      (((mul_le_mul_of_nonneg_left hη_q hd).trans (mul_le_mul_of_nonneg_right
        (by linarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc]) hqStep.le)).trans_eq hQ1)
  · push Not at hz
    rw [show β = 1 / 2 by dsimp [β]; rw [tuningBeta_def, min_eq_left hz.le], half_rpow_neg_eq,
      show c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η by ring]
    exact ((mul_le_mul_of_nonneg_left hη_q hcd.le).trans_eq hQ1).trans (le_add_of_nonneg_left hS_nn)

/-- Explicit evaluation of the unbounded tuning schedule `(tuningBeta, tuningEtaUnbounded)`
on the 4-term surrogate `a / (η T) + b β ^ A + c η β ^ (-K) + d η`. -/
theorem tuning_unbounded_eval {A K a b c d T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hT : 0 < T) :
    let β := tuningBeta A K a b c T; let η := tuningEtaUnbounded A K a b c d T
    0 < β ∧ β ≤ 1 / 2 ∧ 0 < η ∧
      a / (η * T) + b * β ^ A + c * η * β ^ (-K) + d * η ≤
        3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))) +
          2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := by
  intro β η
  have hcd : 0 < (2 : ℝ) ^ K * c + d :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨_, _, hS3⟩ := tuning_S_identities_pc hA hK ha hb hc hT
  obtain ⟨hqStep, _, hQ2⟩ := tuning_Q_identities_pc ha hcd hT
  have hηStar_pos : 0 < tuningEtaStar A K a b c T := by
    rw [tuningEtaStar_def]; exact mul_pos (div_pos hb hc)
      (Real.rpow_pos_of_pos (by rw [tuningZ_def]; exact Real.rpow_pos_of_pos (by positivity) _) _)
  obtain ⟨hβ_pos, hβ_le, hbβ, hcorr⟩ := tuning_core_pc hA hK ha hb hc hd hT le_rfl
  set S := (a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))
  set Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have ha_term : a / (η * T) ≤ S + Q := by
    dsimp [η]; rw [tuningEtaUnbounded_def]
    rcases min_cases (tuningEtaStar A K a b c T)
        (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, hS3]; linarith
    · rw [hmin, hQ2]; linarith
  exact ⟨hβ_pos, hβ_le, lt_min hηStar_pos hqStep, by linarith⟩

/-- Explicit evaluation of the capped tuning schedule `(tuningBeta, tuningEta)` with cap `ηBar > 0`
on the 4-term surrogate `a / (η T) + b β ^ A + c η β ^ (-K) + d η`. -/
theorem tuning_bounded_eval {A K a b c d ηBar T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (hηBar : 0 < ηBar) (hT : 0 < T) :
    let β := tuningBeta A K a b c T; let η := tuningEta A K a b c d ηBar T
    let S := (a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))
    let Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
    0 < β ∧ β ≤ 1 / 2 ∧ 0 < η ∧ η ≤ ηBar ∧ a / (η * T) ≤ a / (ηBar * T) + S + Q ∧
      a / (η * T) + b * β ^ A + c * η * β ^ (-K) + d * η ≤ 3 * S + 2 * Q + a / (ηBar * T) := by
  intro β η S Q
  have hη_eq : η = min ηBar (tuningEtaUnbounded A K a b c d T) := tuningEta_eq_min_unbounded ..
  obtain ⟨hβ_pos, hβ_le, hηU_pos, _⟩ := tuning_unbounded_eval hA hK ha hb hc hd hT
  obtain ⟨_, _, hbβ, hcorr⟩ := tuning_core_pc hA hK ha hb hc hd hT (hη_eq ▸ min_le_right _ _)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _; have hC_nn : 0 ≤ a / (ηBar * T) := by positivity
  have ha_term : a / (η * T) ≤ a / (ηBar * T) + S + Q := by
    rw [hη_eq, tuningEtaUnbounded_def]
    rcases min_cases ηBar (min (tuningEtaStar A K a b c T)
        (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith
    · have hcd : 0 < (2 : ℝ) ^ K * c + d :=
        add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
      obtain ⟨_, _, hS3⟩ := tuning_S_identities_pc hA hK ha hb hc hT
      obtain ⟨_, _, hQ2⟩ := tuning_Q_identities_pc ha hcd hT
      rw [hmin]; rcases min_cases (tuningEtaStar A K a b c T)
          (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
      · rw [hmin2, hS3]; linarith
      · rw [hmin2, hQ2]; linarith
  exact ⟨hβ_pos, hβ_le, hη_eq ▸ lt_min hηBar hηU_pos, hη_eq ▸ min_le_left _ _, ha_term, by linarith⟩

/-- Explicit evaluation of the zero-gradient-noise (`β = 1 / 2`) unbounded step size
`η = √(a / ((2 ^ K * c + d) * T))`. -/
theorem tuning_zero_grad_unbounded_eval {K a c d T : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hT : 0 < T) :
    let η := Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))
    0 < η ∧ a / (η * T) + c * η * (1 / 2 : ℝ) ^ (-K) + d * η =
      2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := by
  intro η; obtain ⟨hqStep, hQ1, hQ2⟩ := tuning_Q_identities_pc ha hcd hT
  refine ⟨hqStep, ?_⟩
  rw [add_assoc, half_rpow_neg_eq,
    show c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η by ring, hQ1, hQ2]; ring

/-- Explicit evaluation of the zero-gradient-noise (`β = 1 / 2`) capped step size
`η = min ηCap √(a / ((2 ^ K * c + d) * T))`. -/
theorem tuning_zero_grad_eval {K a c d ηCap T : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hηCap : 0 < ηCap) (hT : 0 < T) :
    let η := min ηCap (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))
    0 < η ∧ η ≤ ηCap ∧ a / (η * T) + c * η * (1 / 2 : ℝ) ^ (-K) + d * η ≤
      a / (ηCap * T) + 2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := by
  intro η; obtain ⟨hqStep, hQ1, hQ2⟩ := tuning_Q_identities_pc ha hcd hT
  have hQ_nn : 0 ≤ Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ a / (ηCap * T) := by positivity
  have ha_term : a / (η * T) ≤ a / (ηCap * T) + Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := by
    dsimp [η]; rcases min_cases ηCap
        (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith
    · rw [h, hQ2]; linarith
  have hcorr : c * η * (1 / 2 : ℝ) ^ (-K) + d * η ≤
      Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := by
    rw [half_rpow_neg_eq, show c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η by ring]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hcd.le).trans_eq hQ1
  exact ⟨lt_min hηCap hqStep, min_le_left _ _, by linarith⟩

/-- Square-root envelope scaling helper: if `M ≤ C₁ * R` with `0 ≤ C₁ ≤ S ^ 2` and `0 ≤ S`, then
`2 * √M ≤ (2 * S) * √R`. -/
theorem tuning_Q_scale_le {M C₁ R S : ℝ} (hC : 0 ≤ C₁) (hS : 0 ≤ S)
    (hMR : M ≤ C₁ * R) (hC_sq : C₁ ≤ S ^ 2) :
    2 * Real.sqrt M ≤ (2 * S) * Real.sqrt R := by
  have h1 : Real.sqrt M ≤ Real.sqrt C₁ * Real.sqrt R := by
    rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt hMR
  have h2 : Real.sqrt C₁ ≤ S := Real.sqrt_le_iff.2 ⟨hS, hC_sq⟩
  have h3 := Real.sqrt_nonneg R; nlinarith

/-- Geometric-mean envelope scaling helper for the interior rate coefficient. -/
theorem tuning_S_scale_le {A K c₁ c₂ κ X Y Z : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hκ : 0 < κ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hc₁ : 0 < c₁) (hc₂ : 1 ≤ c₂) (hc₁₂ : c₁ ≤ c₂) :
    let D₀ := 2 * A + K
    (X ^ A * (c₁ * κ * Y) ^ K * (c₂ * κ * Z) ^ A) ^ (1 / D₀) ≤
      c₂ * κ ^ ((A + K) / D₀) * X ^ (A / D₀) * Y ^ (K / D₀) * Z ^ (A / D₀) := by
  intro D₀
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans_le hc₂
  have hprod : X ^ A * (c₁ * κ * Y) ^ K * (c₂ * κ * Z) ^ A =
      (c₁ ^ K * c₂ ^ A) * κ ^ (A + K) * X ^ A * Y ^ K * Z ^ A := by
    rw [Real.mul_rpow (by positivity) hY, Real.mul_rpow hc₁.le hκ.le,
      Real.mul_rpow (by positivity) hZ, Real.mul_rpow hc₂_pos.le hκ.le]
    rw [show X ^ A * (c₁ ^ K * κ ^ K * Y ^ K) * (c₂ ^ A * κ ^ A * Z ^ A) =
      (c₁ ^ K * c₂ ^ A) * (κ ^ A * κ ^ K) * X ^ A * Y ^ K * Z ^ A by ring, ← Real.rpow_add hκ]
  have hpow : c₁ ^ K * c₂ ^ A ≤ c₂ ^ D₀ :=
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc₁.le hc₁₂ hK.le)
      (Real.rpow_nonneg hc₂_pos.le A)).trans_eq
      (by rw [← Real.rpow_add hc₂_pos, add_comm K A])).trans
      (Real.rpow_le_rpow_of_exponent_le hc₂ (by dsimp [D₀]; linarith))
  have hcoef : (c₁ ^ K * c₂ ^ A) ^ (1 / D₀) ≤ c₂ :=
    (Real.rpow_le_rpow (by positivity) hpow (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hc₂_pos.le, mul_one_div_cancel hD₀.ne', Real.rpow_one])
  rw [hprod, Real.mul_rpow (by positivity) (Real.rpow_nonneg hZ A),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hY K),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hX A),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hκ.le (A + K)),
    ← Real.rpow_mul hκ.le, ← Real.rpow_mul hX, ← Real.rpow_mul hY, ← Real.rpow_mul hZ,
    show (A + K) * (1 / D₀) = (A + K) / D₀ by ring,
    show A * (1 / D₀) = A / D₀ by ring, show K * (1 / D₀) = K / D₀ by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hκ.le _)) (Real.rpow_nonneg hX _))
    (Real.rpow_nonneg hY _)) (Real.rpow_nonneg hZ _)

end TelescopingAndTuningHelpers

/-! ### Unconstrained RanSOM-E master theorem & tuning regimes -/

section RansomeGeneralConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Master Pointwise `(L₀, L₁)` Convergence Theorem for RanSOM-E (`\label{thm:app:conv-e}`,
`eq:app:master-e`)**: under pointwise `(L₀, L₁)` smoothness, norm compatibility `κ`, step limit
`L₁ * ρ * η ≤ 1 / 4`, `β ∈ (0, 1 / 2]`, and self-coupling `8 κ Λ_g ≤ 1 / 4` and `32 κ Λ_h η ≤ β`,
bounds `(1 / T) ∑_{t < T} E‖∇f(x_t)‖_*` via the `u = 1 / 4` constants (strictly stronger than
requiring the additional `L₀ * ρ * η ≤ 1` cap, which is not needed in the proof). -/
theorem ransome_pointwise_convergence_master
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ fStar L₀ L₁ ρ η β p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hη : 0 < η) (hL₁_step : L₁ * ρ * η ≤ 1 / 4) (hT : 1 ≤ T)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hf_obj : IsWellDefinedObjective f fStar)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P)
    (habs_grad : 8 * κ * convELambdaG p αg B ≤ 1 / 4)
    (habs_hess : 32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B * η ≤ β) :
    let Δ₀ := ∫ ω, f (traj.x 0 ω) ∂P - fStar
    let e₀ := ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P
    let sigG := convESigmaG p σg B
    let sigH := convESigmaH κ ρ L₀ σh q (1 / 4) 5 B
    let G_avg := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P
    G_avg ≤ 4 * Δ₀ / (ρ * η * (T : ℝ)) + 8 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) +
      8 * κ * sigG * β ^ ((p - 1) / p) + 8 * κ * sigH * η * β ^ (-(1 / q)) +
      (16 / 3 : ℝ) * ρ * L₀ * η := by
  intro Δ₀ e₀ sigG sigH G_avg
  have hp1 := hnoise.p_gt_one; have hq1 := hnoise.q_gt_one; have hq2 := hnoise.q_le_two
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hu_nn : 0 ≤ L₁ * ρ * η := mul_nonneg (mul_nonneg hf.L1_nonneg hρ.le) hη.le
  have hqu : q * (L₁ * ρ * η) ≤ 1 / 2 := by nlinarith
  have hall := ransome_pointwise_integrable hN_zero hN hp1 hq1 (fun _ ↦ hη) (fun _ ↦ hqu)
    traj hf hint hgrad0_q
  have hG_nn : 0 ≤ G_avg := mul_nonneg (one_div_nonneg.2 hTpos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ dualNorm_nonneg (hN.bddAbove _))
  set e_avg : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P
  have hden1 : 0 < ρ * η / 2 := by positivity
  have hden2 : 0 < ρ * η * (T : ℝ) := by positivity
  have hG_desc : G_avg ≤ 2 * Δ₀ / (ρ * η * (T : ℝ)) + 4 * κ * e_avg +
      (8 / 3 : ℝ) * ρ * L₀ * η := by
    have htel := telescope_descent_avg_le (cG := ρ * η / 2) (cE := 2 * ρ * κ * η)
      (cQ := (2 * ρ ^ 2 * L₀ / 2) * η ^ 2 * (4 / 3))
      (g := fun t ↦ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P)
      (e := fun t ↦ ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P)
      hden1 hT hf_obj (hall T).1 fun t _ ↦
        ransome_descent_pointwise_expectation hN_zero hN traj hf t hη hL₁_step
          (hall t).1 (hall t).2.1 (hall t).2.2.2.1
    refine htel.trans_eq ?_
    dsimp only [Δ₀, e_avg]
    rw [show (∫ ω, f (traj.x 0 ω) ∂P - fStar) / ((ρ * η / 2) * (T : ℝ)) =
          2 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) by
          rw [div_eq_iff (mul_pos hden1 hTpos).ne',
            show 2 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) *
                ((ρ * η / 2) * (T : ℝ)) =
              (1 / 2 : ℝ) * ((ρ * η * (T : ℝ)) *
                (2 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)))) by ring,
            mul_div_cancel₀ _ hden2.ne']; ring,
      show (2 * ρ * κ * η) / (ρ * η / 2) = 4 * κ by rw [div_eq_iff hden1.ne']; ring,
      show (2 * ρ ^ 2 * L₀ / 2) * η ^ 2 * (4 / 3) / (ρ * η / 2) = (8 / 3 : ℝ) * ρ * L₀ * η by
        rw [div_eq_iff hden1.ne']; ring]
  have herr := ransome_pointwise_average_error_bound_five hN_zero hN hβ0 hβ12 hη hqu hT
    traj hf hnoise hint hgrad0_q
  have hsigH_le := convESigmaH_le_quarter hκ0 hρ.le hf.L0_nonneg hq1 hq2 hu_nn hL₁_step
    (by norm_num : (0 : ℝ) ≤ 5) (σh := σh) (B := B)
  have hΛh_le := convELambdaH_le_quarter hκ0 hρ.le hf.L1_nonneg hq1 hq2 hL₁_step
    (αh := αh) (B := B)
  have he_avg_le : e_avg ≤ e₀ * min 1 (1 / (β * (T : ℝ))) + sigG * β ^ ((p - 1) / p) +
      convELambdaG p αg B * G_avg + sigH * η * β ^ (-(1 / q)) +
      (convELambdaH κ ρ L₁ αh q (1 / 4) B * η / β) * G_avg := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsigH_le hη.le) (Real.rpow_nonneg hβ0.le (-(1 / q)))
    have h2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΛh_le hη.le) hβ0.le) hG_nn
    dsimp only [e_avg, e₀, sigG, sigH, G_avg] at herr h1 h2 ⊢
    rw [show 1 - 1 / p = (p - 1) / p by field_simp [hp0.ne']] at herr; linarith
  have hκ_hess : 4 * κ * (convELambdaH κ ρ L₁ αh q (1 / 4) B * η / β) ≤ 1 / 8 := by
    rw [show 4 * κ * (convELambdaH κ ρ L₁ αh q (1 / 4) B * η / β) =
      (4 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B * η) / β by ring, div_le_iff₀ hβ0]
    linarith
  have h4κ := mul_le_mul_of_nonneg_left he_avg_le (by positivity : 0 ≤ 4 * κ)
  have h4κ_dist : 4 * κ * e_avg ≤ 4 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) +
      4 * κ * sigG * β ^ ((p - 1) / p) + (4 * κ * convELambdaG p αg B) * G_avg +
      4 * κ * sigH * η * β ^ (-(1 / q)) +
      (4 * κ * (convELambdaH κ ρ L₁ αh q (1 / 4) B * η / β)) * G_avg := by
    linarith [h4κ, show 4 * κ * (e₀ * min 1 (1 / (β * (T : ℝ))) + sigG * β ^ ((p - 1) / p) +
        convELambdaG p αg B * G_avg + sigH * η * β ^ (-(1 / q)) +
        (convELambdaH κ ρ L₁ αh q (1 / 4) B * η / β) * G_avg) =
      4 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) + 4 * κ * sigG * β ^ ((p - 1) / p) +
        (4 * κ * convELambdaG p αg B) * G_avg + 4 * κ * sigH * η * β ^ (-(1 / q)) +
        (4 * κ * (convELambdaH κ ρ L₁ αh q (1 / 4) B * η / β)) * G_avg by ring]
  have hg := mul_le_mul_of_nonneg_right (show 4 * κ * convELambdaG p αg B ≤ 1 / 8 by linarith)
    hG_nn
  have hh := mul_le_mul_of_nonneg_right hκ_hess hG_nn
  have h_half : 3 / 4 * G_avg ≤ 2 * Δ₀ / (ρ * η * (T : ℝ)) +
      4 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) + 4 * κ * sigG * β ^ ((p - 1) / p) +
      4 * κ * sigH * η * β ^ (-(1 / q)) + (8 / 3 : ℝ) * ρ * L₀ * η := by linarith
  have h2x : 2 * (2 * Δ₀ / (ρ * η * (T : ℝ)) +
      4 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) + 4 * κ * sigG * β ^ ((p - 1) / p) +
      4 * κ * sigH * η * β ^ (-(1 / q)) + (8 / 3 : ℝ) * ρ * L₀ * η) =
      4 * Δ₀ / (ρ * η * (T : ℝ)) + 8 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) +
      8 * κ * sigG * β ^ ((p - 1) / p) + 8 * κ * sigH * η * β ^ (-(1 / q)) +
      (16 / 3 : ℝ) * ρ * L₀ * η := by ring
  linarith

private lemma ransome_master_abcd_pc
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ fStar L₀ L₁ ρ Δ₀ η β p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hη : 0 < η) (hL₁_step : L₁ * ρ * η ≤ 1 / 4)
    (hT : 1 ≤ T) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hf_obj : IsWellDefinedObjective f fStar)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hΔ_le : ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P)
    (habs_grad : 8 * κ * convELambdaG p αg B ≤ 1 / 4)
    (habs_hess : 32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B * η ≤ β) :
    let A := (p - 1) / p; let K := 1 / q
    let a := 4 * Δ₀ / ρ; let b := 8 * κ * convESigmaG p σg B
    let c := 8 * κ * convESigmaH κ ρ L₀ σh q (1 / 4) 5 B; let d := (16 / 3 : ℝ) * ρ * L₀
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
      a / (η * (T : ℝ)) + b * β ^ A + c * η * β ^ (-K) + d * η +
        8 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
          min 1 (1 / (β * (T : ℝ))) := by
  intro A K a b c d
  have hm := ransome_pointwise_convergence_master hN_zero hN hρ hβ0 hβ12 hη hL₁_step
    hT traj hf hf_obj hnoise hint hgrad0_q habs_grad habs_hess
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hΔ_term : 4 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) ≤ a / (η * (T : ℝ)) := by
    rw [show 4 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) =
      (4 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / ρ) / (η * (T : ℝ)) by ring]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num)) hρ.le)
      (mul_nonneg hη.le hTpos.le)
  dsimp only [A, K, a, b, c, d] at hm hΔ_term ⊢; linarith

/-- **Tuned RanSOM-E Rate (`\label{rem:app:tuning-e}`, Case `Λ_h = 0`)**:
when `L₁ = 0`, `αh = 0`, `0 < σg`, and `0 < L₀ ∨ 0 < σh`, the uncoupled tuning schedule
`(tuningEta ..., tuningBeta ...)` with any positive step-size cap `ηBar > 0` achieves
the `3 S + 2 Q + 4 Δ₀ / (ρ ηBar T) + 8 κ e₀ min(1, 1/(β_T T))` finite-horizon bound. -/
theorem ransome_pointwise_convergence_tuned_uncoupled
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ Δ₀ p q σg αg σh ηBar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hσg : 0 < σg)
    (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh) (hηBar : 0 < ηBar)
    (hp1 : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (habs_grad : 8 * κ * convELambdaG p αg B ≤ 1 / 4)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let A := (p - 1) / p; let K := 1 / q; let a := 4 * Δ₀ / ρ
    let b := 8 * κ * convESigmaG p σg B; let c := 8 * κ * convESigmaH κ ρ L₀ σh q (1 / 4) 5 B
    let d := (16 / 3 : ℝ) * ρ * L₀
    let β := tuningBeta A K a b c (T : ℝ); let η := tuningEta A K a b c d ηBar (T : ℝ)
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh 0 B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * (T : ℝ) ^ (-(A / (2 * A + K)))) +
          2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) + a / (ηBar * (T : ℝ)) +
          8 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro A K a b c d β η traj hnoise hΔ_le hint
  have hA : 0 < A := div_pos (sub_pos.2 hp1) (zero_lt_one.trans hp1)
  have hK : 0 < K := one_div_pos.2 (zero_lt_one.trans hq1)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; rw [convESigmaG_def]; positivity
  have hc : 0 < c :=
    mul_pos (by positivity) (convESigmaH_pos_pc hκ0 hρ hf.1 hσh hLh hq1 hq2 hB)
  have hd : 0 ≤ d := by dsimp [d]; have := hf.1; positivity
  obtain ⟨hβ0, hβ12, hη0, _, _, heval⟩ := tuning_bounded_eval hA hK ha hb hc hd hηBar hTpos
  have hΛh : 32 * κ * convELambdaH κ ρ 0 0 q (1 / 4) B * η ≤ β := by
    rw [convELambdaH_def, pathAlpha_def]; norm_num; exact hβ0.le
  have hm := ransome_master_abcd_pc hN_zero hN hρ hβ0 hβ12 hη0 (by simp) hT traj
    ((hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf) hf_obj hnoise hΔ_le hint (Or.inl rfl)
    habs_grad hΛh
  dsimp only [A, K, a, b, c, d, β, η] at hm heval ⊢; exact hm.trans (by linarith)

/-- **Tuned RanSOM-E Rate (`\label{rem:app:tuning-e}`, Case `Λ_h > 0, q ≤ p`)**:
clipping `η = min (tuningEta ...) (c₀ * β)` with `c₀ = 1 / (32 κ Λ_h)` enforces
`32 κ Λ_h η ≤ β` while preserving the `T ^ (-(A / (2 * A + K)))` interior rate. -/
theorem ransome_pointwise_convergence_tuned_q_le_p
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ L₁ ρ Δ₀ p q σg αg σh αh ηBar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hσg : 0 < σg)
    (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh) (hΛh_pos : 0 < L₁ ∨ 0 < αh)
    (hηBar : 0 < ηBar) (hL₁_bar : L₁ * ρ * ηBar ≤ 1 / 4)
    (hp1 : 1 < p) (hq1 : 1 < q) (hqp : q ≤ p) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (habs_grad : 8 * κ * convELambdaG p αg B ≤ 1 / 4)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
      (hf_obj : IsWellDefinedObjective f fStar) :
    let A := (p - 1) / p; let K := 1 / q; let D₀ := 2 * A + K
    let a := 4 * Δ₀ / ρ; let b := 8 * κ * convESigmaG p σg B
    let c := 8 * κ * convESigmaH κ ρ L₀ σh q (1 / 4) 5 B; let d := (16 / 3 : ℝ) * ρ * L₀
    let c₀ := 1 / (32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B)
    let cβ := (a * c / b ^ 2) ^ (1 / D₀)
    let β := tuningBeta A K a b c (T : ℝ)
    let η := min (tuningEta A K a b c d ηBar (T : ℝ)) (c₀ * β)
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        (3 * (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) + max (2 * a / c₀) (a / (c₀ * cβ))) *
          (T : ℝ) ^ (-(A / D₀)) +
          2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) + a / (ηBar * (T : ℝ)) +
          8 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro A K D₀ a b c d c₀ cβ β η traj hnoise hΔ_le hint hgrad0_q
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0; have hK : 0 < K := one_div_pos.2 hq0
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hTreal : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hTreal
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; rw [convESigmaG_def]; positivity
  have hc : 0 < c :=
    mul_pos (by positivity) (convESigmaH_pos_pc hκ0 hρ hf.L0_nonneg hσh hLh hq1 hq2 hB)
  have hd : 0 ≤ d := by dsimp [d]; have := hf.L0_nonneg; positivity
  have hΛh_pos' := convELambdaH_pos_pc hκ0 hρ hf.L1_nonneg hnoise.αh_nonneg hΛh_pos hq1 hq2 hB
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hcβ_pos : 0 < cβ := by dsimp [cβ]; positivity
  obtain ⟨hβ_pos, hβ_le, hη₀_pos, hη₀_le, ha_η₀, _⟩ :=
    tuning_bounded_eval hA hK ha hb hc hd hηBar hTpos
  have hη_pos : 0 < η := lt_min hη₀_pos (mul_pos hc₀ hβ_pos)
  have hη_le_ηBar : η ≤ ηBar := (min_le_left _ _).trans hη₀_le
  have hL₁_step : L₁ * ρ * η ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hη_le_ηBar (mul_nonneg hf.L1_nonneg hρ.le)).trans hL₁_bar
  have habs_hess : 32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B * η ≤ β :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by dsimp [c₀]; field_simp [hκ0.ne', hΛh_pos'.ne'])
  have hm := ransome_master_abcd_pc hN_zero hN hρ hβ_pos hβ_le hη_pos hL₁_step hT traj
    hf hf_obj hnoise hΔ_le hint hgrad0_q habs_grad habs_hess
  have hη_le_ηU : η ≤ tuningEtaUnbounded A K a b c d (T : ℝ) :=
    (min_le_left _ _).trans (by rw [tuningEta_eq_min_unbounded]; exact min_le_right _ _)
  obtain ⟨_, _, hbβ, hcorr⟩ := tuning_core_pc hA hK ha hb hc hd hTpos hη_le_ηU
  have hθ_ge : A / D₀ ≤ 1 - 1 / D₀ := by
    rw [← sub_nonneg, show 1 - 1 / D₀ - A / D₀ = (A + K - 1) / D₀ by
      dsimp [D₀]; field_simp [hD₀.ne']; ring]
    refine div_nonneg (sub_nonneg.2 ?_) hD₀.le
    dsimp [A, K]; have := one_div_le_one_div_of_le hq0 hqp
    rw [show (p - 1) / p = 1 - 1 / p by field_simp [hp0.ne']]; linarith
  have hβT_r : min (1 / 2) cβ * (T : ℝ) ^ (A / D₀) ≤ β * (T : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTreal hθ_ge)
      (lt_min (by norm_num) hcβ_pos).le).trans (tuningBeta_mul_T_ge hA hK ha hb hc hTreal)
  have ha_cβ : a / (c₀ * β * (T : ℝ)) ≤
      max (2 * a / c₀) (a / (c₀ * cβ)) * (T : ℝ) ^ (-(A / D₀)) := by
    have h1 : a / (c₀ * β * (T : ℝ)) ≤ a / (c₀ * min (1 / 2) cβ * (T : ℝ) ^ (A / D₀)) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)
    have hcoef : a / (c₀ * min (1 / 2) cβ) ≤ max (2 * a / c₀) (a / (c₀ * cβ)) := by
      rcases min_cases (1 / 2 : ℝ) cβ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, show a / (c₀ * (1 / 2)) = 2 * a / c₀ by ring]; exact le_max_left _ _
      · rw [h]; exact le_max_right _ _
    exact (h1.trans_eq (by rw [Real.rpow_neg hTpos.le]; ring)).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hTpos.le _))
  have ha_split : a / (η * (T : ℝ)) ≤
      a / (tuningEta A K a b c d ηBar (T : ℝ) * (T : ℝ)) + a / (c₀ * β * (T : ℝ)) := by
    dsimp [η]; rcases min_cases (tuningEta A K a b c d ηBar (T : ℝ)) (c₀ * β) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_add_of_nonneg_right (by positivity)
    · rw [h]; exact le_add_of_nonneg_left (by positivity)
  dsimp only [A, K, D₀, a, b, c, d, c₀, cβ, β, η] at hm ha_split ha_η₀ ha_cβ hbβ hcorr ⊢
  linarith [hm, ha_split, ha_η₀, ha_cβ, hbβ, hcorr]

/-- **Tuned RanSOM-E Rate (`\label{rem:app:tuning-e}`, Case `Λ_h > 0, q > p`)**:
under the boundary choice `η = c₀ * β` with `c₀ = 1 / (32 κ Λ_h)` and
`β = min (1 / 2) (min (ηBar / c₀) ((a / (b * c₀ * T)) ^ (1 / (1 + A))))`, achieves the rate
`O(T ^ (-((p - 1) / (2 * p - 1))))`. -/
theorem ransome_pointwise_convergence_tuned_q_gt_p
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ L₁ ρ Δ₀ p q σg αg σh αh ηBar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hσg : 0 < σg)
    (hσh : 0 ≤ σh) (hΛh_pos : 0 < L₁ ∨ 0 < αh)
    (hηBar : 0 < ηBar) (hL₁_bar : L₁ * ρ * ηBar ≤ 1 / 4)
    (hp1 : 1 < p) (hq1 : 1 < q) (hpq : p < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (habs_grad : 8 * κ * convELambdaG p αg B ≤ 1 / 4)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
      (hf_obj : IsWellDefinedObjective f fStar) :
    let A := (p - 1) / p; let a := 4 * Δ₀ / ρ; let b := 8 * κ * convESigmaG p σg B
    let c := 8 * κ * convESigmaH κ ρ L₀ σh q (1 / 4) 5 B; let d := (16 / 3 : ℝ) * ρ * L₀
    let c₀ := 1 / (32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B)
    let β := min (1 / 2) (min (ηBar / c₀) ((a / (b * c₀ * (T : ℝ))) ^ (1 / (1 + A))))
    let η := c₀ * β
    let C_rate := 2 * (a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) +
      2 * a / c₀ + a / ηBar + (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        C_rate * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
          8 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro A a b c d c₀ β η C_rate traj hnoise hΔ_le hint hgrad0_q
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0; have h1A : 0 < 1 + A := by linarith
  have hTreal : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hTreal
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; rw [convESigmaG_def]; positivity
  have hc_nn : 0 ≤ c := by
    have hCA := steinTildeCA_quarter_pos_pc hq1 hq2
    dsimp [c]; rw [convESigmaH_def, pathSigma_def]; have := hf.L0_nonneg; positivity
  have hd_nn : 0 ≤ d := by dsimp [d]; have := hf.L0_nonneg; positivity
  have hΛh_pos' := convELambdaH_pos_pc hκ0 hρ hf.L1_nonneg hnoise.αh_nonneg hΛh_pos hq1 hq2 hB
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  set βStar := (a / (b * c₀ * (T : ℝ))) ^ (1 / (1 + A))
  have hβStar_pos : 0 < βStar := Real.rpow_pos_of_pos (by positivity) _
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (div_pos hηBar hc₀) hβStar_pos)
  have hβ_le_half : β ≤ 1 / 2 := min_le_left _ _
  have hβ_le_ηBar : β ≤ ηBar / c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le_star : β ≤ βStar := (min_le_right _ _).trans (min_le_right _ _)
  have hη_pos : 0 < η := mul_pos hc₀ hβ_pos
  have hη_le_ηBar : η ≤ ηBar :=
    (mul_le_mul_of_nonneg_left hβ_le_ηBar hc₀.le).trans_eq (mul_div_cancel₀ ηBar hc₀.ne')
  have hL₁_step : L₁ * ρ * η ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hη_le_ηBar (mul_nonneg hf.L1_nonneg hρ.le)).trans hL₁_bar
  have habs_hess : 32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B * η ≤ β := by
    rw [show 32 * κ * convELambdaH κ ρ L₁ αh q (1 / 4) B * η = β by
      dsimp [η, c₀]; field_simp [hκ0.ne', hΛh_pos'.ne']]
  have hm := ransome_master_abcd_pc hN_zero hN hρ hβ_pos hβ_le_half hη_pos hL₁_step hT traj
    hf hf_obj hnoise hΔ_le hint hgrad0_q habs_grad habs_hess
  have hexp_eq : A / (1 + A) = (p - 1) / (2 * p - 1) := by
    dsimp [A]; rw [show 1 + (p - 1) / p = (2 * p - 1) / p by field_simp [hp0.ne']; ring,
      div_div_div_cancel_right₀ hp0.ne']
  have hK_gt : A < 1 - 1 / q := by
    dsimp [A]; have := one_div_lt_one_div_of_lt hp0 hpq
    rw [show (p - 1) / p = 1 - 1 / p by field_simp [hp0.ne']]; linarith
  set S_bdry := (a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) * (T : ℝ) ^ (-(A / (1 + A)))
  have hbStar : b * βStar ^ A = S_bdry := by
    dsimp [βStar, S_bdry]
    rw [← Real.rpow_mul (by positivity), show 1 / (1 + A) * A = A / (1 + A) by ring,
      show a / (b * c₀ * (T : ℝ)) = (a / c₀) / (b * (T : ℝ)) by ring,
      Real.div_rpow (div_nonneg ha.le hc₀.le) (mul_nonneg hb.le hTpos.le),
      Real.mul_rpow hb.le hTpos.le]
    have hb_ratio : b / b ^ (A / (1 + A)) = b ^ (1 / (1 + A)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_sub hb]; congr 1; field_simp [h1A.ne']; ring
    rw [show b * ((a / c₀) ^ (A / (1 + A)) / (b ^ (A / (1 + A)) * (T : ℝ) ^ (A / (1 + A)))) =
        (a / c₀) ^ (A / (1 + A)) * (b / b ^ (A / (1 + A))) *
          ((T : ℝ) ^ (A / (1 + A)))⁻¹ by ring, hb_ratio, ← Real.rpow_neg hTpos.le]
  have haStar : a / (c₀ * βStar * (T : ℝ)) = S_bdry := by
    have hpow : βStar ^ (1 + A) = a / (b * c₀ * (T : ℝ)) := by
      dsimp [βStar]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1A.ne', Real.rpow_one]
    have hprod : βStar * (b * βStar ^ A) = a / (c₀ * (T : ℝ)) := by
      rw [show βStar * (b * βStar ^ A) = b * (βStar ^ (1 : ℝ) * βStar ^ A) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hβStar_pos, hpow]; field_simp [hb.ne']
    rw [← hbStar, div_eq_iff (mul_ne_zero (mul_ne_zero hc₀.ne' hβStar_pos.ne') hTpos.ne'), eq_comm,
      show b * βStar ^ A * (c₀ * βStar * (T : ℝ)) = (βStar * (b * βStar ^ A)) * (c₀ * (T : ℝ)) by
        ring, hprod]
    exact div_mul_cancel₀ a (mul_ne_zero hc₀.ne' hTpos.ne')
  have hbβ : b * β ^ A ≤ S_bdry :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hβ_pos.le hβ_le_star hA.le) hb.le).trans_eq hbStar
  have haη : a / (η * (T : ℝ)) ≤ S_bdry + 2 * a / (c₀ * (T : ℝ)) + a / (ηBar * (T : ℝ)) := by
    have h1 : 0 ≤ 2 * a / (c₀ * (T : ℝ)) := by positivity
    have h2 : 0 ≤ a / (ηBar * (T : ℝ)) := by positivity
    have hS_nn : 0 ≤ S_bdry := by dsimp [S_bdry]; positivity
    dsimp [η, β]
    rcases min_cases (1 / 2 : ℝ) (min (ηBar / c₀) βStar) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, show a / (c₀ * (1 / 2) * (T : ℝ)) = 2 * a / (c₀ * (T : ℝ)) by ring]; linarith
    · rw [h]; rcases min_cases (ηBar / c₀) βStar with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2, mul_div_cancel₀ ηBar hc₀.ne']; linarith
      · rw [h2, haStar]; linarith
  have hβ_pow : β * β ^ (-(1 / q)) = β ^ (1 - 1 / q) := by
    conv_lhs => arg 1; rw [← Real.rpow_one β]
    rw [← Real.rpow_add hβ_pos, sub_eq_add_neg]
  have hTinv_le : (T : ℝ)⁻¹ ≤ (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    rw [← Real.rpow_neg_one (T : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hTreal
      (neg_le_neg ((div_le_one (by linarith)).2 (by linarith)))
  have hβ_le_βA : β ≤ β ^ A := by
    have hA1 : A < 1 := by dsimp [A]; rw [div_lt_one hp0]; linarith
    conv_lhs => rw [← Real.rpow_one β]
    exact Real.rpow_le_rpow_of_exponent_ge hβ_pos (hβ_le_half.trans (by norm_num)) hA1.le
  have hβA_le : β ^ A ≤ (a / (b * c₀)) ^ (A / (1 + A)) *
      (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    refine (Real.rpow_le_rpow hβ_pos.le hβ_le_star hA.le).trans_eq ?_
    dsimp [βStar]; rw [← Real.rpow_mul (by positivity),
      show 1 / (1 + A) * A = A / (1 + A) by ring,
      show a / (b * c₀ * (T : ℝ)) = (a / (b * c₀)) / (T : ℝ) by ring,
      Real.div_rpow (by positivity) hTpos.le, div_eq_mul_inv, Real.rpow_neg hTpos.le, hexp_eq]
  have hcorr_le : c * η * β ^ (-(1 / q)) + d * η ≤
      (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A)) * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    rw [show c * (c₀ * β) * β ^ (-(1 / q)) + d * (c₀ * β) =
      c * c₀ * (β * β ^ (-(1 / q))) + d * c₀ * β by ring, hβ_pow]
    have hβ_rpow_le : β ^ (1 - 1 / q) ≤ β ^ A :=
      Real.rpow_le_rpow_of_exponent_ge hβ_pos (hβ_le_half.trans (by norm_num)) hK_gt.le
    refine (add_le_add (mul_le_mul_of_nonneg_left hβ_rpow_le (mul_nonneg hc_nn hc₀.le))
      (mul_le_mul_of_nonneg_left hβ_le_βA (mul_nonneg hd_nn hc₀.le))).trans ?_
    rw [show c * c₀ * β ^ A + d * c₀ * β ^ A = (c + d) * c₀ * β ^ A by ring]
    exact (mul_le_mul_of_nonneg_left hβA_le
      (mul_nonneg (add_nonneg hc_nn hd_nn) hc₀.le)).trans_eq (by ring)
  have hT_a : 2 * a / (c₀ * (T : ℝ)) ≤ (2 * a / c₀) * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    rw [show 2 * a / (c₀ * (T : ℝ)) = (2 * a / c₀) * (T : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hTinv_le (by positivity)
  have hT_η : a / (ηBar * (T : ℝ)) ≤ (a / ηBar) * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    rw [show a / (ηBar * (T : ℝ)) = (a / ηBar) * (T : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hTinv_le (by positivity)
  have hrate_eq : 2 * S_bdry + (2 * a / c₀) * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
        (a / ηBar) * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
        (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A)) * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) =
      C_rate * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    dsimp only [S_bdry, C_rate]; rw [hexp_eq]; ring
  dsimp only [A, a, b, c, d, c₀, β, η, C_rate] at hm haη hbβ hcorr_le hT_a hT_η hrate_eq ⊢
  linarith [hm, haη, hbβ, hcorr_le, hT_a, hT_η, hrate_eq]

/-- **Tuned RanSOM-E Rate (`\label{rem:app:tuning-e}`, Zero Gradient Noise `σg = 0`)**:
setting `β = 1 / 2` and replacing `ηBar` by `min ηBar (1 / (64 κ Λ_h))` when `Λ_h > 0` yields the
`O(T^{-1/2})` rate plus `64 κ Λ_h a / T + a / (ηBar * T) + 8 κ e₀ min(1, 2/T)`. -/
theorem ransome_pointwise_convergence_tuned_zero_grad_noise
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ L₁ ρ Δ₀ p q αg σh αh ηBar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀)
    (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hηBar : 0 < ηBar) (hL₁_bar : L₁ * ρ * ηBar ≤ 1 / 4)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (habs_grad : 8 * κ * convELambdaG p αg B ≤ 1 / 4)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
      (hf_obj : IsWellDefinedObjective f fStar) :
    let K := 1 / q; let a := 4 * Δ₀ / ρ
    let c := 8 * κ * convESigmaH κ ρ L₀ σh q (1 / 4) 5 B; let d := (16 / 3 : ℝ) * ρ * L₀
    let Λh := convELambdaH κ ρ L₁ αh q (1 / 4) B
    let ηCap := if 0 < Λh then min ηBar (1 / (64 * κ * Λh)) else ηBar
    let η := min ηCap (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) (1 / 2)),
      HasAffineHeavyTailedNoise P ℱ N f p q 0 αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) (1 / 2) traj f p q →
      (L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        a / (ηBar * (T : ℝ)) + 64 * κ * Λh * a / (T : ℝ) +
          2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) +
          8 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (2 / (T : ℝ)) := by
  intro K a c d Λh ηCap η traj hnoise hΔ_le hint hgrad0_q
  have hK : 0 < K := one_div_pos.2 (zero_lt_one.trans hq1)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c :=
    mul_pos (by positivity) (convESigmaH_pos_pc hκ0 hρ hf.L0_nonneg hσh hLh hq1 hq2 hB)
  have hd : 0 ≤ d := by dsimp [d]; have := hf.L0_nonneg; positivity
  have hcd : 0 < (2 : ℝ) ^ K * c + d :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  have hΛh_nn : 0 ≤ Λh := by
    have hCB := steinTildeCB_quarter_pos_pc hq1 hq2
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
    dsimp [Λh]; rw [convELambdaH_def, pathAlpha_def]
    have := hnoise.αh_nonneg; have := hf.L1_nonneg; positivity
  have hηCap_pos : 0 < ηCap := by
    dsimp [ηCap]; split_ifs with hpos; exacts [lt_min hηBar (by positivity), hηBar]
  obtain ⟨hη_pos, hη_le_cap, heval⟩ := tuning_zero_grad_eval ha hcd hηCap_pos hTpos
  have hη_le_ηBar : η ≤ ηBar := hη_le_cap.trans (by
    dsimp [ηCap]; split_ifs with hpos; exacts [min_le_left _ _, le_rfl])
  have hL₁_step : L₁ * ρ * η ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hη_le_ηBar (mul_nonneg hf.L1_nonneg hρ.le)).trans hL₁_bar
  have habs_hess : 32 * κ * Λh * η ≤ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hΛh_nn with hΛ0 | hΛ_pos
    · rw [← hΛ0]; norm_num
    · have hη_le' : η ≤ 1 / (64 * κ * Λh) := hη_le_cap.trans (by
        dsimp only [ηCap]; split_ifs with h0 <;> [exact min_le_right _ _; exact absurd hΛ_pos h0])
      refine (mul_le_mul_of_nonneg_left hη_le' (by positivity)).trans_eq ?_
      field_simp [hκ0.ne', hΛ_pos.ne']; ring
  have hm := ransome_master_abcd_pc hN_zero hN hρ (by norm_num) le_rfl hη_pos hL₁_step
    hT traj hf hf_obj hnoise hΔ_le hint hgrad0_q habs_grad habs_hess
  have hcap_split : a / (ηCap * (T : ℝ)) ≤ a / (ηBar * (T : ℝ)) + 64 * κ * Λh * a / (T : ℝ) := by
    dsimp [ηCap]; split_ifs with hpos
    · rcases min_cases ηBar (1 / (64 * κ * Λh)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact le_add_of_nonneg_right (by positivity)
      · rw [h, show a / (1 / (64 * κ * Λh) * (T : ℝ)) = 64 * κ * Λh * a / (T : ℝ) by
          field_simp [hTpos.ne']]; exact le_add_of_nonneg_left (by positivity)
    · rw [le_antisymm (not_lt.1 hpos) hΛh_nn]; simp
  have hσg0 : convESigmaG p 0 B = 0 := by rw [convESigmaG_def]; simp
  dsimp only [K, a, c, d, Λh, ηCap, η] at hm heval hcap_split ⊢
  rw [hσg0, mul_zero, zero_mul, add_zero,
    show 1 / ((1 / 2 : ℝ) * (T : ℝ)) = 2 / (T : ℝ) by ring] at hm
  linarith [hm, heval, hcap_split]

end RansomeGeneralConvergence

end Papers.arxiv_2602_06824
