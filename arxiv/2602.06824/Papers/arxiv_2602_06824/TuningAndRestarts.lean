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

public import Papers.arxiv_2602_06824.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Explicit Tuning, Coupled Regimes, Oracle Complexity, and Doubling Restarts

Formalizes the hyperparameter tuning lemma, coupled `(p, q)` regimes for nonzero Hessian
affine noise `Λ_h > 0`, oracle sample-complexity corollary, and unknown-horizon doubling restart
scheme for RanSOM-E and RanSOM-B (`arXiv:2602.06824v3`).

## Main declarations

- **Explicit tuning schedules & lemma**: `tuningZ`, `tuningBeta`, `tuningEtaStar`,
  `tuningEtaUnbounded`, `tuningEta`, `explicit_tuning_bound`, `explicit_tuning_bound_unbounded`,
  `explicit_tuning_bound_zero_grad_noise`, `explicit_tuning_bound_zero_grad_noise_unbounded`,
  `tuningBeta_mul_T_eq`, `tuningBeta_mul_T_ge`, `one_div_tuningBeta_mul_T_eq`.
- **Coupled tuning regimes (`Λ_h > 0`)**: `tuning_coupled_q_le_p`, `tuning_coupled_q_gt_p`,
  `tuning_coupled_q_gt_p_rate`, `tuning_coupled_zero_grad_noise`.
- **Oracle complexity**: `oracle_complexity_bound`.
- **Unknown horizon / doubling restarts**: `restartPsi`, `restartPhi`, `restartPhi_antitone`,
  `restartPhi_doubling`, `restartEpochLen`, `restartCumSteps`, `restart_cumSteps_eq`,
  `exists_last_completed_epoch`, `restartEpochLen_gt_div_four`, `restart_epoch_count_le_logb`,
  `restart_init_queries_le`, `restart_proposition`, `restart_unknown_horizon`.

## Source correspondence

Formalizes Section 4.3 (`\label{eq:init-exponent}`,
`\label{eq:sample-complexity}` of `preprint.tex`) and
Appendices C.10
and C.12 (`\label{app:anytime}`, `\label{prop:app:restart}` of
`appendix_body.tex`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

/-! ### Explicit tuning schedules and Lemma `lem:app:tuning` -/

section ExplicitTuning

/-- Interior momentum parameter `z = (a * c / (b ^ 2 * T)) ^ (1 / (2 * A + K))`
(Appendix C.10). -/
@[expose] def tuningZ (A K a b c T : ℝ) : ℝ :=
  (a * c / (b ^ 2 * T)) ^ (1 / (2 * A + K))

/-- Definitional unfolding of `tuningZ`. -/
theorem tuningZ_def (A K a b c T : ℝ) :
    tuningZ A K a b c T = (a * c / (b ^ 2 * T)) ^ (1 / (2 * A + K)) := rfl

/-- Clipped momentum schedule `β_T = min (1 / 2) z` (Appendix C.10). -/
@[expose] def tuningBeta (A K a b c T : ℝ) : ℝ :=
  min (1 / 2) (tuningZ A K a b c T)

/-- Definitional unfolding of `tuningBeta`. -/
theorem tuningBeta_def (A K a b c T : ℝ) :
    tuningBeta A K a b c T = min (1 / 2) (tuningZ A K a b c T) := rfl

/-- Interior step-size schedule `η⋆ = (b / c) * z ^ (A + K)` (Appendix C.10). -/
@[expose] def tuningEtaStar (A K a b c T : ℝ) : ℝ :=
  (b / c) * (tuningZ A K a b c T) ^ (A + K)

/-- Definitional unfolding of `tuningEtaStar`. -/
theorem tuningEtaStar_def (A K a b c T : ℝ) :
    tuningEtaStar A K a b c T = (b / c) * (tuningZ A K a b c T) ^ (A + K) := rfl

/-- Unbounded-cap step-size schedule `η_T = min η⋆ √(a / ((2^K c + d) T))` for `ηBar = ∞`
(Appendix C.10). -/
@[expose] def tuningEtaUnbounded (A K a b c d T : ℝ) : ℝ :=
  min (tuningEtaStar A K a b c T) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))

/-- Definitional unfolding of `tuningEtaUnbounded`. -/
theorem tuningEtaUnbounded_def (A K a b c d T : ℝ) :
    tuningEtaUnbounded A K a b c d T =
      min (tuningEtaStar A K a b c T) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) := rfl

/-- Capped step-size schedule `η_T = min ηBar (min η⋆ √(a / ((2^K c + d) T)))`
(Appendix C.10). -/
@[expose] def tuningEta (A K a b c d ηBar T : ℝ) : ℝ :=
  min ηBar (min (tuningEtaStar A K a b c T) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))))

/-- Definitional unfolding of `tuningEta`. -/
theorem tuningEta_def (A K a b c d ηBar T : ℝ) :
    tuningEta A K a b c d ηBar T =
      min ηBar
        (min (tuningEtaStar A K a b c T) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))) := rfl

/-- `tuningEta` coincides with `min ηBar (tuningEtaUnbounded ...)`. -/
theorem tuningEta_eq_min_unbounded (A K a b c d ηBar T : ℝ) :
    tuningEta A K a b c d ηBar T = min ηBar (tuningEtaUnbounded A K a b c d T) := rfl

private lemma tuningZ_pos {A K a b c T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    0 < tuningZ A K a b c T := by
  rw [tuningZ_def]
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma tuningEtaStar_pos {A K a b c T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    0 < tuningEtaStar A K a b c T := by
  rw [tuningEtaStar_def]
  exact mul_pos (div_pos hb hc) (Real.rpow_pos_of_pos (tuningZ_pos ha hb hc hT) _)

private lemma tuning_S_identities {A K a b c T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    let D₀ := 2 * A + K
    let z := tuningZ A K a b c T
    let ηStar := tuningEtaStar A K a b c T
    let S := (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) * T ^ (-(A / D₀))
    b * z ^ A = S ∧ c * ηStar * z ^ (-K) = S ∧ a / (ηStar * T) = S := by
  intro D₀ z ηStar S
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hz_pos : 0 < z := tuningZ_pos ha hb hc hT
  have hηStar_pos : 0 < ηStar := tuningEtaStar_pos ha hb hc hT
  have hbz : b * z ^ A = S := by
    dsimp [z, S]
    rw [tuningZ_def, ← Real.rpow_mul (by positivity),
      show (1 / D₀) * A = A / D₀ by ring,
      Real.div_rpow (mul_nonneg ha.le hc.le) (mul_nonneg (sq_nonneg b) hT.le),
      Real.mul_rpow ha.le hc.le,
      Real.mul_rpow (sq_nonneg b) hT.le,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg ha.le A) (Real.rpow_nonneg hb.le K))
        (Real.rpow_nonneg hc.le A),
      Real.mul_rpow (Real.rpow_nonneg ha.le A) (Real.rpow_nonneg hb.le K)]
    simp only [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul hc.le]
    have hb_sq : (b ^ 2) ^ (A / D₀) = b ^ ((2 * A) / D₀) := by
      rw [show b ^ 2 = b ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hb.le]
      congr 1; ring
    have hb_ratio : b / b ^ ((2 * A) / D₀) = b ^ (K * (1 / D₀)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_sub hb]
      congr 1; dsimp [D₀]; field_simp [hD₀.ne']; ring
    have hT_inv : (T ^ (A / D₀))⁻¹ = T ^ (-(A / D₀)) := by
      rw [← Real.rpow_neg hT.le]
    rw [hb_sq]
    calc
      b * (a ^ (A / D₀) * c ^ (A / D₀) / (b ^ ((2 * A) / D₀) * T ^ (A / D₀)))
          = (b / b ^ ((2 * A) / D₀)) * (a ^ (A / D₀) * c ^ (A / D₀)) * (T ^ (A / D₀))⁻¹ := by
              ring
      _ = (a ^ (A * (1 / D₀)) * b ^ (K * (1 / D₀)) * c ^ (A * (1 / D₀))) * T ^ (-(A / D₀)) := by
              rw [hb_ratio, hT_inv, show A * (1 / D₀) = A / D₀ by ring]; ring
  have hcz : c * ηStar * z ^ (-K) = b * z ^ A := by
    dsimp [ηStar, z]
    rw [tuningEtaStar_def]
    calc
      c * ((b / c) * tuningZ A K a b c T ^ (A + K)) * tuningZ A K a b c T ^ (-K)
          = b * (tuningZ A K a b c T ^ (A + K) * tuningZ A K a b c T ^ (-K)) := by
              field_simp [hc.ne']
      _ = b * tuningZ A K a b c T ^ A := by
              rw [← Real.rpow_add hz_pos]
              congr 2; ring
  have haz : a / (ηStar * T) = b * z ^ A := by
    have hz_pow : z ^ D₀ = a * c / (b ^ 2 * T) := by
      dsimp [z]
      rw [tuningZ_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hD₀.ne', Real.rpow_one]
    have hprod : ηStar * T * (b * z ^ A) = a := by
      dsimp [ηStar, z]
      rw [tuningEtaStar_def]
      calc
        (b / c) * tuningZ A K a b c T ^ (A + K) * T * (b * tuningZ A K a b c T ^ A)
            = (b ^ 2 * T / c) * (tuningZ A K a b c T ^ (A + K) * tuningZ A K a b c T ^ A) := by
                ring
        _ = (b ^ 2 * T / c) * tuningZ A K a b c T ^ D₀ := by
                rw [← Real.rpow_add hz_pos]
                congr 2; dsimp [D₀]; ring
        _ = (b ^ 2 * T / c) * (a * c / (b ^ 2 * T)) := by rw [hz_pow]
        _ = a := by field_simp [hb.ne', hc.ne', hT.ne']
    rw [div_eq_iff (mul_ne_zero hηStar_pos.ne' hT.ne')]
    linarith [hprod]
  exact ⟨hbz, hcz.trans hbz, haz.trans hbz⟩

private lemma tuning_Q_identities {K a c d T : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hT : 0 < T) :
    let qStep := Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))
    let Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
    0 < qStep ∧ ((2 : ℝ) ^ K * c + d) * qStep = Q ∧ a / (qStep * T) = Q := by
  intro qStep Q
  have hden : 0 < ((2 : ℝ) ^ K * c + d) * T := mul_pos hcd hT
  have hqStep : 0 < qStep := Real.sqrt_pos.2 (div_pos ha hden)
  have hmul : ((2 : ℝ) ^ K * c + d) * qStep = Q := by
    dsimp [qStep, Q]
    conv_lhs => arg 1; rw [← Real.sqrt_sq hcd.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [hcd.ne', hT.ne']
  have hdiv : a / (qStep * T) = Q := by
    rw [div_eq_iff (mul_ne_zero hqStep.ne' hT.ne'), eq_comm]
    dsimp [qStep, Q]
    calc
      Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) *
          (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) * T)
          = (Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) *
              Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) * T := by ring
      _ = Real.sqrt ((a * ((2 : ℝ) ^ K * c + d) / T) *
            (a / (((2 : ℝ) ^ K * c + d) * T))) * T := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((a / T) ^ 2) * T := by
            congr 2; field_simp [hcd.ne', hT.ne']
      _ = (a / T) * T := by
            rw [Real.sqrt_sq (div_nonneg ha.le hT.le)]
      _ = a := div_mul_cancel₀ a hT.ne'
  exact ⟨hqStep, hmul, hdiv⟩

private lemma explicit_tuning_core {A K a b c d η T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hT : 0 < T)
    (hη_le : η ≤ tuningEtaUnbounded A K a b c d T) :
    let D₀ := 2 * A + K
    let β := tuningBeta A K a b c T
    let S := (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) * T ^ (-(A / D₀))
    let Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
    0 < β ∧ β ≤ 1 / 2 ∧
      b * β ^ A ≤ S ∧ c * η * β ^ (-K) + d * η ≤ S + Q := by
  intro D₀ β S Q
  have hz_pos : 0 < tuningZ A K a b c T := tuningZ_pos ha hb hc hT
  have hβ_pos : 0 < β := lt_min (by norm_num) hz_pos
  have hβ_le : β ≤ 1 / 2 := min_le_left _ _
  have hcd : 0 < (2 : ℝ) ^ K * c + d := add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨hS1, hS2, _⟩ := tuning_S_identities hA hK ha hb hc hT
  obtain ⟨hqStep, hQ1, _⟩ := tuning_Q_identities ha hcd hT
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hη_star : η ≤ tuningEtaStar A K a b c T :=
    hη_le.trans (by rw [tuningEtaUnbounded_def]; exact min_le_left _ _)
  have hη_q : η ≤ Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) :=
    hη_le.trans (by rw [tuningEtaUnbounded_def]; exact min_le_right _ _)
  have hbβ : b * β ^ A ≤ S := by
    calc
      b * β ^ A ≤ b * tuningZ A K a b c T ^ A :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hβ_pos.le (min_le_right _ _) hA.le) hb.le
      _ = S := hS1
  have hcorr : c * η * β ^ (-K) + d * η ≤ S + Q := by
    by_cases hz : tuningZ A K a b c T ≤ 1 / 2
    · have hβ_eq : β = tuningZ A K a b c T := by
        dsimp [β]; rw [tuningBeta_def, min_eq_right hz]
      rw [hβ_eq]
      have hc_term : c * η * tuningZ A K a b c T ^ (-K) ≤ S := by
        calc
          c * η * tuningZ A K a b c T ^ (-K)
              ≤ c * tuningEtaStar A K a b c T * tuningZ A K a b c T ^ (-K) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hη_star hc.le) (Real.rpow_nonneg hz_pos.le _)
          _ = S := hS2
      have hd_term : d * η ≤ Q := by
        calc
          d * η ≤ d * Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) :=
              mul_le_mul_of_nonneg_left hη_q hd
          _ ≤ ((2 : ℝ) ^ K * c + d) * Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) := by
              refine mul_le_mul_of_nonneg_right ?_ hqStep.le
              linarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc]
          _ = Q := hQ1
      exact add_le_add hc_term hd_term
    · push Not at hz
      have hβ_eq : β = 1 / 2 := by
        dsimp [β]; rw [tuningBeta_def, min_eq_left hz.le]
      rw [hβ_eq]
      have hhalf_rpow : (1 / 2 : ℝ) ^ (-K) = (2 : ℝ) ^ K := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      rw [hhalf_rpow]
      calc
        c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η := by ring
        _ ≤ ((2 : ℝ) ^ K * c + d) * Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) :=
            mul_le_mul_of_nonneg_left hη_q hcd.le
        _ = Q := hQ1
        _ ≤ S + Q := le_add_of_nonneg_left hS_nn
  exact ⟨hβ_pos, hβ_le, hbβ, hcorr⟩

/-- **Explicit Tuning Lemma (`\label{lem:app:tuning}`, finite `ηBar`)**:
under `0 < A, K`, `0 < a, b, c`, `0 ≤ d`, `0 < ηBar`, `0 < T`, the explicit schedule
`(tuningEta A K a b c d ηBar T, tuningBeta A K a b c T)` is feasible and achieves the bound
`3 S + 2 Q + a / (ηBar * T) + e * min 1 (1 / (β_T * T))`. -/
theorem explicit_tuning_bound {A K a b c d e ηBar T G : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (hηBar : 0 < ηBar) (hT : 0 < T)
    (hG : ∀ η β, 0 < η → η ≤ ηBar → 0 < β → β ≤ 1 / 2 →
      G ≤ a / (η * T) + b * β ^ A + c * η * β ^ (-K) + d * η + e * min 1 (1 / (β * T))) :
    0 < tuningBeta A K a b c T ∧ tuningBeta A K a b c T ≤ 1 / 2 ∧
      0 < tuningEta A K a b c d ηBar T ∧ tuningEta A K a b c d ηBar T ≤ ηBar ∧
      G ≤ 3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))) +
        2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) + a / (ηBar * T) +
        e * min 1 (1 / (tuningBeta A K a b c T * T)) := by
  set β := tuningBeta A K a b c T
  set η := tuningEta A K a b c d ηBar T
  set ηU := tuningEtaUnbounded A K a b c d T
  have hcd : 0 < (2 : ℝ) ^ K * c + d := add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨_, _, hS3⟩ := tuning_S_identities hA hK ha hb hc hT
  obtain ⟨hqStep, _, hQ2⟩ := tuning_Q_identities ha hcd hT
  have hηStar_pos : 0 < tuningEtaStar A K a b c T := tuningEtaStar_pos ha hb hc hT
  have hηU_pos : 0 < ηU := lt_min hηStar_pos hqStep
  have hη_pos : 0 < η := lt_min hηBar hηU_pos
  have hη_le_ηBar : η ≤ ηBar := min_le_left _ _
  have hη_le_ηU : η ≤ ηU := min_le_right _ _
  obtain ⟨hβ_pos, hβ_le, hbβ, hcorr⟩ :=
    explicit_tuning_core hA hK ha hb hc hd hT hη_le_ηU
  set S := (a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))
  set Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
  set C := a / (ηBar * T)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ C := by positivity
  have ha_term : a / (η * T) ≤ C + S + Q := by
    dsimp [η, ηU]
    rw [tuningEta_eq_min_unbounded, tuningEtaUnbounded_def]
    rcases min_cases ηBar (min (tuningEtaStar A K a b c T)
        (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith
    · rw [hmin]
      rcases min_cases (tuningEtaStar A K a b c T)
          (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
      · rw [hmin2, hS3]; linarith
      · rw [hmin2, hQ2]; linarith
  have hG_inst := hG η β hη_pos hη_le_ηBar hβ_pos hβ_le
  refine ⟨hβ_pos, hβ_le, hη_pos, hη_le_ηBar, ?_⟩
  linarith [hG_inst, ha_term, hbβ, hcorr]

/-- **Explicit Tuning Lemma (`\label{lem:app:tuning}`, unbounded `ηBar = ∞`)**:
when no upper cap on `η` is imposed, `(tuningEtaUnbounded A K a b c d T, tuningBeta A K a b c T)`
is positive and yields `3 S + 2 Q + e * min 1 (1 / (β_T * T))` with `C = 0`. -/
theorem explicit_tuning_bound_unbounded {A K a b c d e T G : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (hT : 0 < T)
    (hG : ∀ η β, 0 < η → 0 < β → β ≤ 1 / 2 →
      G ≤ a / (η * T) + b * β ^ A + c * η * β ^ (-K) + d * η + e * min 1 (1 / (β * T))) :
    0 < tuningBeta A K a b c T ∧ tuningBeta A K a b c T ≤ 1 / 2 ∧
      0 < tuningEtaUnbounded A K a b c d T ∧
      G ≤ 3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))) +
        2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) +
        e * min 1 (1 / (tuningBeta A K a b c T * T)) := by
  set β := tuningBeta A K a b c T
  set η := tuningEtaUnbounded A K a b c d T
  have hcd : 0 < (2 : ℝ) ^ K * c + d := add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨_, _, hS3⟩ := tuning_S_identities hA hK ha hb hc hT
  obtain ⟨hqStep, _, hQ2⟩ := tuning_Q_identities ha hcd hT
  have hηStar_pos : 0 < tuningEtaStar A K a b c T := tuningEtaStar_pos ha hb hc hT
  have hη_pos : 0 < η := lt_min hηStar_pos hqStep
  obtain ⟨hβ_pos, hβ_le, hbβ, hcorr⟩ :=
    explicit_tuning_core hA hK ha hb hc hd hT le_rfl
  set S := (a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * T ^ (-(A / (2 * A + K)))
  set Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have ha_term : a / (η * T) ≤ S + Q := by
    dsimp [η]
    rw [tuningEtaUnbounded_def]
    rcases min_cases (tuningEtaStar A K a b c T)
        (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, hS3]; linarith
    · rw [hmin, hQ2]; linarith
  have hG_inst := hG η β hη_pos hβ_pos hβ_le
  refine ⟨hβ_pos, hβ_le, hη_pos, ?_⟩
  linarith [hG_inst, ha_term, hbβ, hcorr]

/-- **Explicit Tuning Lemma (`b = 0` / zero gradient noise, finite `ηBar`)**:
setting `β_T = 1 / 2` and `η_T = min ηBar √(a / ((2^K c + d) T))` yields
`G ≤ a / (ηBar * T) + 2 Q + e * min 1 (2 / T)`. -/
theorem explicit_tuning_bound_zero_grad_noise {K a c d e ηBar T G : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hηBar : 0 < ηBar) (hT : 0 < T)
    (hG : ∀ η β, 0 < η → η ≤ ηBar → 0 < β → β ≤ 1 / 2 →
      G ≤ a / (η * T) + c * η * β ^ (-K) + d * η + e * min 1 (1 / (β * T))) :
    let η := min ηBar (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))
    0 < η ∧ η ≤ ηBar ∧
      G ≤ a / (ηBar * T) + 2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) +
        e * min 1 (2 / T) := by
  intro η
  obtain ⟨hqStep, hQ1, hQ2⟩ := tuning_Q_identities ha hcd hT
  have hη_pos : 0 < η := lt_min hηBar hqStep
  have hη_le_ηBar : η ≤ ηBar := min_le_left _ _
  have hη_le_q : η ≤ Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) := min_le_right _ _
  set Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
  set C := a / (ηBar * T)
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ C := by positivity
  have ha_term : a / (η * T) ≤ C + Q := by
    dsimp [η]
    rcases min_cases ηBar (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith
    · rw [hmin, hQ2]; linarith
  have hcorr : c * η * (1 / 2 : ℝ) ^ (-K) + d * η ≤ Q := by
    have hhalf : (1 / 2 : ℝ) ^ (-K) = (2 : ℝ) ^ K := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    rw [hhalf]
    calc
      c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η := by ring
      _ ≤ ((2 : ℝ) ^ K * c + d) * Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) :=
          mul_le_mul_of_nonneg_left hη_le_q hcd.le
      _ = Q := hQ1
  have hG_inst := hG η (1 / 2) hη_pos hη_le_ηBar (by norm_num) le_rfl
  have htrans : 1 / ((1 / 2 : ℝ) * T) = 2 / T := by ring
  rw [htrans] at hG_inst
  refine ⟨hη_pos, hη_le_ηBar, ?_⟩
  linarith [hG_inst, ha_term, hcorr]

/-- **Explicit Tuning Lemma (`b = 0` / zero gradient noise, unbounded `ηBar = ∞`)**:
setting `β_T = 1 / 2` and `η_T = √(a / ((2^K c + d) T))` gives
`G ≤ 2 Q + e * min 1 (2 / T)`. -/
theorem explicit_tuning_bound_zero_grad_noise_unbounded {K a c d e T G : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hT : 0 < T)
    (hG : ∀ η β, 0 < η → 0 < β → β ≤ 1 / 2 →
      G ≤ a / (η * T) + c * η * β ^ (-K) + d * η + e * min 1 (1 / (β * T))) :
    let η := Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))
    0 < η ∧ G ≤ 2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) + e * min 1 (2 / T) := by
  intro η
  obtain ⟨hqStep, hQ1, hQ2⟩ := tuning_Q_identities ha hcd hT
  have hη_pos : 0 < η := hqStep
  have hG_inst := hG η (1 / 2) hη_pos (by norm_num) le_rfl
  have hC : a / (η * T) = Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := hQ2
  have hcorr : c * η * (1 / 2 : ℝ) ^ (-K) + d * η =
      Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := by
    have hhalf : (1 / 2 : ℝ) ^ (-K) = (2 : ℝ) ^ K := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    rw [hhalf]
    calc
      c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η := by ring
      _ = Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) := hQ1
  have htrans : 1 / ((1 / 2 : ℝ) * T) = 2 / T := by ring
  rw [htrans] at hG_inst
  refine ⟨hη_pos, ?_⟩
  linarith [hG_inst, hC, hcorr]

/-- Exact formula `tuningBeta A K a b c T * T = min (T / 2) (c_β * T ^ θ)` where
`c_β = (a * c / b ^ 2) ^ (1 / (2 * A + K))` and `θ = 1 - 1 / (2 * A + K)` (Appendix C.10). -/
theorem tuningBeta_mul_T_eq {A K a b c T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    let D₀ := 2 * A + K
    let cβ := (a * c / b ^ 2) ^ (1 / D₀)
    let θ := 1 - 1 / D₀
    tuningBeta A K a b c T * T = min (T / 2) (cβ * T ^ θ) := by
  intro D₀ cβ θ
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hzT : tuningZ A K a b c T * T = cβ * T ^ θ := by
    rw [tuningZ_def]
    have hfac : a * c / (b ^ 2 * T) = (a * c / b ^ 2) * T⁻¹ := by ring
    rw [hfac, Real.mul_rpow (by positivity) (inv_nonneg.2 hT.le),
      ← Real.rpow_neg_one T, ← Real.rpow_mul hT.le]
    calc
      (a * c / b ^ 2) ^ (1 / (2 * A + K)) * T ^ (-1 * (1 / (2 * A + K))) * T
          = cβ * (T ^ (-(1 / D₀)) * T ^ (1 : ℝ)) := by
              rw [Real.rpow_one]
              dsimp [cβ, D₀]
              ring_nf
      _ = cβ * T ^ θ := by
            rw [← Real.rpow_add hT]; congr 2; dsimp [θ]; ring
  rw [tuningBeta_def, min_mul_of_nonneg _ _ hT.le, hzT]
  congr 1; ring

/-- Exact inverse formula `1 / (tuningBeta A K a b c T * T) = max (2 * T⁻¹) (c_β⁻¹ * T ^ (-θ))`
(Appendix C.12). -/
theorem one_div_tuningBeta_mul_T_eq {A K a b c T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) :
    let D₀ := 2 * A + K
    let cβ := (a * c / b ^ 2) ^ (1 / D₀)
    let θ := 1 - 1 / D₀
    1 / (tuningBeta A K a b c T * T) = max (2 * T ^ (-1 : ℝ)) (cβ⁻¹ * T ^ (-θ)) := by
  intro D₀ cβ θ
  have hcβ : 0 < cβ := Real.rpow_pos_of_pos (by positivity) _
  have hprod := tuningBeta_mul_T_eq hA hK ha hb hc hT
  dsimp only at hprod
  rw [hprod]
  have h1 : 0 < T / 2 := half_pos hT
  have h2 : 0 < cβ * T ^ θ := mul_pos hcβ (Real.rpow_pos_of_pos hT _)
  have hinv_l : (T / 2)⁻¹ = 2 * T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; field_simp [hT.ne']
  have hinv_r : (cβ * T ^ θ)⁻¹ = cβ⁻¹ * T ^ (-θ) := by
    rw [mul_inv, Real.rpow_neg hT.le]
  rcases le_total (T / 2) (cβ * T ^ θ) with hle | hle
  · rw [min_eq_left hle, one_div, hinv_l, max_eq_left]
    rw [← hinv_l, ← hinv_r]
    exact inv_anti₀ h1 hle
  · rw [min_eq_right hle, one_div, hinv_r, max_eq_right]
    rw [← hinv_l, ← hinv_r]
    exact inv_anti₀ h2 hle

/-- Lower bound on `β_T * T` (`\label{eq:app:betaT}`, `appendix_body.tex:1935-1941`):
for `1 ≤ T`, `min (1 / 2) c_β * T ^ θ ≤ tuningBeta A K a b c T * T`. -/
theorem tuningBeta_mul_T_ge {A K a b c T : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 1 ≤ T) :
    let D₀ := 2 * A + K
    let cβ := (a * c / b ^ 2) ^ (1 / D₀)
    let θ := 1 - 1 / D₀
    min (1 / 2) cβ * T ^ θ ≤ tuningBeta A K a b c T * T := by
  intro D₀ cβ θ
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hTθ_nn : 0 ≤ T ^ θ := Real.rpow_nonneg hTpos.le _
  have hTθ_le : T ^ θ ≤ T := by
    have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith [one_div_pos.2 hD₀]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hθ1
  rw [tuningBeta_mul_T_eq hA hK ha hb hc hTpos, min_mul_of_nonneg _ _ hTθ_nn]
  refine min_le_min ?_ le_rfl
  linarith

end ExplicitTuning

/-! ### Coupled tuning regimes when `Λ_h > 0` (Appendix C.10) -/

section CoupledTuning

/-- **Coupled Tuning for `q ≤ p` (`\label{rem:app:tuning-e}`, `Λ_h > 0`, `A + K ≥ 1`)**:
clipping `η_T' = min (tuningEta A K a b c d ηBar T) (c₀ * tuningBeta A K a b c T)` enforces
`η_T' / β_T ≤ c₀` for all `T ≥ 1` while preserving the interior exponent `A / (2 * A + K)` because
`θ = 1 - 1 / (2 * A + K) ≥ A / (2 * A + K)` whenever `q ≤ p`. -/
theorem tuning_coupled_q_le_p {p q a b c d e ηBar c₀ T G : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (hηBar : 0 < ηBar) (hc₀ : 0 < c₀) (hT : 1 ≤ T)
    (hG : ∀ η β, 0 < η → η ≤ ηBar → 0 < β → β ≤ 1 / 2 → η / β ≤ c₀ →
      G ≤ a / (η * T) + b * β ^ ((p - 1) / p) + c * η * β ^ (-(1 / q)) + d * η +
        e * min 1 (1 / (β * T))) :
    let A := (p - 1) / p
    let K := 1 / q
    let D₀ := 2 * A + K
    let cβ := (a * c / b ^ 2) ^ (1 / D₀)
    let β := tuningBeta A K a b c T
    let η := min (tuningEta A K a b c d ηBar T) (c₀ * β)
    0 < β ∧ β ≤ 1 / 2 ∧ 0 < η ∧ η ≤ ηBar ∧ η / β ≤ c₀ ∧
      A / D₀ ≤ 1 - 1 / D₀ ∧
      G ≤ (3 * (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) + max (2 * a / c₀) (a / (c₀ * cβ))) *
          T ^ (-(A / D₀)) +
        2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) + a / (ηBar * T) +
        e * min 1 (1 / (β * T)) := by
  intro A K D₀ cβ β η
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hA : 0 < A := div_pos (sub_pos.2 hp) hp0
  have hK : 0 < K := one_div_pos.2 hq0
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hcβ_pos : 0 < cβ := Real.rpow_pos_of_pos (by positivity) _
  have hAK_ge_one : 1 ≤ A + K := by
    dsimp [A, K]
    have hinv : 1 / p ≤ 1 / q := one_div_le_one_div_of_le hq0 hqp
    have hrew : (p - 1) / p = 1 - 1 / p := by field_simp [hp0.ne']
    linarith
  have hθ_ge : A / D₀ ≤ 1 - 1 / D₀ := by
    rw [← sub_nonneg]
    have hdiff : 1 - 1 / D₀ - A / D₀ = (A + K - 1) / D₀ := by
      dsimp [D₀]; field_simp [hD₀.ne']; ring
    rw [hdiff]
    exact div_nonneg (sub_nonneg.2 hAK_ge_one) hD₀.le
  have hcd : 0 < (2 : ℝ) ^ K * c + d := add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨_, _, hS3⟩ := tuning_S_identities hA hK ha hb hc hTpos
  obtain ⟨hqStep, _, hQ2⟩ := tuning_Q_identities ha hcd hTpos
  have hηStar_pos : 0 < tuningEtaStar A K a b c T := tuningEtaStar_pos ha hb hc hTpos
  have hη₀_pos : 0 < tuningEta A K a b c d ηBar T :=
    lt_min hηBar (lt_min hηStar_pos hqStep)
  have hβ_pos : 0 < β := lt_min (by norm_num) (tuningZ_pos ha hb hc hTpos)
  have hβ_le : β ≤ 1 / 2 := min_le_left _ _
  have hη_pos : 0 < η := lt_min hη₀_pos (mul_pos hc₀ hβ_pos)
  have hη_le_ηBar : η ≤ ηBar := (min_le_left _ _).trans (min_le_left _ _)
  have hη_div_β : η / β ≤ c₀ := (div_le_iff₀ hβ_pos).2 (min_le_right _ _)
  have hη_le_ηU : η ≤ tuningEtaUnbounded A K a b c d T :=
    (min_le_left _ _).trans (by rw [tuningEta_eq_min_unbounded]; exact min_le_right _ _)
  obtain ⟨_, _, hbβ, hcorr⟩ :=
    explicit_tuning_core hA hK ha hb hc hd hTpos hη_le_ηU
  set S := (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) * T ^ (-(A / D₀))
  set Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
  set C := a / (ηBar * T)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ C := by positivity
  have ha_η₀ : a / (tuningEta A K a b c d ηBar T * T) ≤ C + S + Q := by
    rw [tuningEta_def]
    rcases min_cases ηBar (min (tuningEtaStar A K a b c T)
        (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith
    · rw [hmin]
      rcases min_cases (tuningEtaStar A K a b c T)
          (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
      · rw [hmin2, hS3]; linarith
      · rw [hmin2, hQ2]; linarith
  have hβT_ge := tuningBeta_mul_T_ge hA hK ha hb hc hT
  dsimp only at hβT_ge
  have hTr_le : T ^ (A / D₀) ≤ T ^ (1 - 1 / D₀) :=
    Real.rpow_le_rpow_of_exponent_le hT hθ_ge
  have hmin_cβ_pos : 0 < min (1 / 2) cβ := lt_min (by norm_num) hcβ_pos
  have hβT_r : min (1 / 2) cβ * T ^ (A / D₀) ≤ β * T :=
    (mul_le_mul_of_nonneg_left hTr_le hmin_cβ_pos.le).trans hβT_ge
  have ha_cβ : a / (c₀ * β * T) ≤ max (2 * a / c₀) (a / (c₀ * cβ)) * T ^ (-(A / D₀)) := by
    have hden : 0 < c₀ * min (1 / 2) cβ * T ^ (A / D₀) :=
      mul_pos (mul_pos hc₀ hmin_cβ_pos) (Real.rpow_pos_of_pos hTpos _)
    have hden_le : c₀ * min (1 / 2) cβ * T ^ (A / D₀) ≤ c₀ * β * T := by
      calc
        c₀ * min (1 / 2) cβ * T ^ (A / D₀) = c₀ * (min (1 / 2) cβ * T ^ (A / D₀)) := by ring
        _ ≤ c₀ * (β * T) := mul_le_mul_of_nonneg_left hβT_r hc₀.le
        _ = c₀ * β * T := by ring
    have h1 : a / (c₀ * β * T) ≤ a / (c₀ * min (1 / 2) cβ * T ^ (A / D₀)) :=
      div_le_div_of_nonneg_left ha.le hden hden_le
    have hcoef : a / (c₀ * min (1 / 2) cβ) ≤ max (2 * a / c₀) (a / (c₀ * cβ)) := by
      rcases min_cases (1 / 2 : ℝ) cβ with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin, show a / (c₀ * (1 / 2)) = 2 * a / c₀ by ring]
        exact le_max_left _ _
      · rw [hmin]; exact le_max_right _ _
    calc
      a / (c₀ * β * T) ≤ (a / (c₀ * min (1 / 2) cβ)) * T ^ (-(A / D₀)) := by
            refine h1.trans_eq ?_
            rw [Real.rpow_neg hTpos.le]
            ring
      _ ≤ max (2 * a / c₀) (a / (c₀ * cβ)) * T ^ (-(A / D₀)) :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hTpos.le _)
  have ha_η : a / (η * T) ≤
      (C + S + Q) + max (2 * a / c₀) (a / (c₀ * cβ)) * T ^ (-(A / D₀)) := by
    have hsplit : a / (η * T) ≤ a / (tuningEta A K a b c d ηBar T * T) + a / (c₀ * β * T) := by
      dsimp [η]
      rcases min_cases (tuningEta A K a b c d ηBar T) (c₀ * β) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; exact le_add_of_nonneg_right (by positivity)
      · rw [hmin]; exact le_add_of_nonneg_left (by positivity)
    linarith [hsplit, ha_η₀, ha_cβ]
  have hG_inst := hG η β hη_pos hη_le_ηBar hβ_pos hβ_le hη_div_β
  refine ⟨hβ_pos, hβ_le, hη_pos, hη_le_ηBar, hη_div_β, hθ_ge, ?_⟩
  linarith [hG_inst, ha_η, hbβ, hcorr]

/-- **Coupled Tuning for `q > p` (`\label{rem:app:tuning-e}`, `Λ_h > 0`, `1 - K > A`)**:
under the boundary choice `η = c₀ * β` and
`β = min (1 / 2) (min (ηBar / c₀) ((a / (b * c₀ * T)) ^ (1 / (1 + A))))`,
`η / β = c₀` and `G` satisfies the boundary-regime bound with interior exponent
`A / (1 + A) = (p - 1) / (2 * p - 1)` and `β ^ (1 - K) ≤ β ^ A`. -/
theorem tuning_coupled_q_gt_p {p q a b c d e ηBar c₀ T G : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hηBar : 0 < ηBar) (hc₀ : 0 < c₀) (hT : 0 < T)
    (hG : ∀ η β, 0 < η → η ≤ ηBar → 0 < β → β ≤ 1 / 2 → η / β ≤ c₀ →
      G ≤ a / (η * T) + b * β ^ ((p - 1) / p) + c * η * β ^ (-(1 / q)) + d * η +
        e * min 1 (1 / (β * T))) :
    let A := (p - 1) / p
    let K := 1 / q
    let β := min (1 / 2) (min (ηBar / c₀) ((a / (b * c₀ * T)) ^ (1 / (1 + A))))
    let η := c₀ * β
    0 < η ∧ η ≤ ηBar ∧ 0 < β ∧ β ≤ 1 / 2 ∧ η / β = c₀ ∧
      A / (1 + A) = (p - 1) / (2 * p - 1) ∧ β ^ (1 - K) ≤ β ^ A ∧
      G ≤ 2 * ((a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) * T ^ (-(A / (1 + A)))) +
        2 * a / (c₀ * T) + a / (ηBar * T) + c * c₀ * β ^ (1 - K) + d * c₀ * β +
        e * min 1 (1 / (β * T)) := by
  intro A K β η
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hA : 0 < A := div_pos (sub_pos.2 hp) hp0
  have h1A : 0 < 1 + A := by linarith
  set βStar := (a / (b * c₀ * T)) ^ (1 / (1 + A))
  have hβStar_pos : 0 < βStar := Real.rpow_pos_of_pos (by positivity) _
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (div_pos hηBar hc₀) hβStar_pos)
  have hβ_le_half : β ≤ 1 / 2 := min_le_left _ _
  have hβ_le_ηBar : β ≤ ηBar / c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le_star : β ≤ βStar := (min_le_right _ _).trans (min_le_right _ _)
  have hη_pos : 0 < η := mul_pos hc₀ hβ_pos
  have hη_le_ηBar : η ≤ ηBar := by
    calc
      c₀ * β ≤ c₀ * (ηBar / c₀) := mul_le_mul_of_nonneg_left hβ_le_ηBar hc₀.le
      _ = ηBar := mul_div_cancel₀ ηBar hc₀.ne'
  have hη_div_β : η / β = c₀ := mul_div_cancel_right₀ c₀ hβ_pos.ne'
  have hexp_eq : A / (1 + A) = (p - 1) / (2 * p - 1) := by
    dsimp [A]
    have h1A' : 1 + (p - 1) / p = (2 * p - 1) / p := by
      field_simp [hp0.ne']; ring
    rw [h1A', div_div_div_cancel_right₀ hp0.ne']
  have hK_gt : A < 1 - K := by
    dsimp [A, K]
    have hinv : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
    have hrew : (p - 1) / p = 1 - 1 / p := by field_simp [hp0.ne']
    linarith
  have hβ_rpow_le : β ^ (1 - K) ≤ β ^ A :=
    Real.rpow_le_rpow_of_exponent_ge hβ_pos (hβ_le_half.trans (by norm_num)) hK_gt.le
  set S_bdry := (a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) * T ^ (-(A / (1 + A)))
  have hS_nn : 0 ≤ S_bdry := by dsimp [S_bdry]; positivity
  have hbStar : b * βStar ^ A = S_bdry := by
    dsimp [βStar, S_bdry]
    rw [← Real.rpow_mul (by positivity), show 1 / (1 + A) * A = A / (1 + A) by ring,
      show a / (b * c₀ * T) = (a / c₀) / (b * T) by ring,
      Real.div_rpow (div_nonneg ha.le hc₀.le) (mul_nonneg hb.le hT.le),
      Real.mul_rpow hb.le hT.le]
    have hb_ratio : b / b ^ (A / (1 + A)) = b ^ (1 / (1 + A)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_sub hb]
      congr 1; field_simp [h1A.ne']; ring
    have hT_inv : (T ^ (A / (1 + A)))⁻¹ = T ^ (-(A / (1 + A))) := by
      rw [← Real.rpow_neg hT.le]
    calc
      b * ((a / c₀) ^ (A / (1 + A)) / (b ^ (A / (1 + A)) * T ^ (A / (1 + A))))
          = (a / c₀) ^ (A / (1 + A)) * (b / b ^ (A / (1 + A))) * (T ^ (A / (1 + A)))⁻¹ := by
              ring
      _ = (a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) * T ^ (-(A / (1 + A))) := by
            rw [hb_ratio, hT_inv]
  have haStar : a / (c₀ * βStar * T) = S_bdry := by
    have hpow : βStar ^ (1 + A) = a / (b * c₀ * T) := by
      dsimp [βStar]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1A.ne', Real.rpow_one]
    have hprod : βStar * (b * βStar ^ A) = a / (c₀ * T) := by
      calc
        βStar * (b * βStar ^ A) = b * (βStar ^ (1 : ℝ) * βStar ^ A) := by
            rw [Real.rpow_one]; ring
        _ = b * βStar ^ (1 + A) := by rw [← Real.rpow_add hβStar_pos]
        _ = b * (a / (b * c₀ * T)) := by rw [hpow]
        _ = a / (c₀ * T) := by field_simp [hb.ne']
    rw [← hbStar, div_eq_iff (mul_ne_zero (mul_ne_zero hc₀.ne' hβStar_pos.ne') hT.ne'), eq_comm]
    calc
      (b * βStar ^ A) * (c₀ * βStar * T)
          = (βStar * (b * βStar ^ A)) * (c₀ * T) := by ring
      _ = (a / (c₀ * T)) * (c₀ * T) := by rw [hprod]
      _ = a := div_mul_cancel₀ a (mul_ne_zero hc₀.ne' hT.ne')
  have hbβ : b * β ^ A ≤ S_bdry := by
    calc
      b * β ^ A ≤ b * βStar ^ A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hβ_pos.le hβ_le_star hA.le) hb.le
      _ = S_bdry := hbStar
  have haη : a / (η * T) ≤ S_bdry + 2 * a / (c₀ * T) + a / (ηBar * T) := by
    have h1 : 0 ≤ 2 * a / (c₀ * T) := by positivity
    have h2 : 0 ≤ a / (ηBar * T) := by positivity
    dsimp [η, β]
    rcases min_cases (1 / 2 : ℝ) (min (ηBar / c₀) βStar) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, show a / (c₀ * (1 / 2) * T) = 2 * a / (c₀ * T) by ring]
      linarith
    · rw [hmin]
      rcases min_cases (ηBar / c₀) βStar with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
      · rw [hmin2, show c₀ * (ηBar / c₀) = ηBar by exact mul_div_cancel₀ ηBar hc₀.ne']
        linarith
      · rw [hmin2, haStar]
        linarith
  have hcorr : c * η * β ^ (-K) + d * η = c * c₀ * β ^ (1 - K) + d * c₀ * β := by
    have hβ_pow : β * β ^ (-K) = β ^ (1 - K) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ_pos, sub_eq_add_neg]
    calc
      c * (c₀ * β) * β ^ (-K) + d * (c₀ * β)
          = c * c₀ * (β * β ^ (-K)) + d * c₀ * β := by ring
      _ = c * c₀ * β ^ (1 - K) + d * c₀ * β := by rw [hβ_pow]
  have hG_inst := hG η β hη_pos hη_le_ηBar hβ_pos hβ_le_half (le_of_eq hη_div_β)
  refine ⟨hη_pos, hη_le_ηBar, hβ_pos, hβ_le_half, hη_div_β, hexp_eq, hβ_rpow_le, ?_⟩
  linarith [hG_inst, haη, hbβ, hcorr]

/-- **Coupled Tuning Rate Summary for `q > p` (`\label{rem:app:tuning-e}`, `1 ≤ T`)**:
absorbs the lower-order `O(T⁻¹)`, `β ^ (1 - K)`, and `β` terms into `T ^ (-((p - 1) / (2 * p - 1)))`
so every tunable term decays at rate `T ^ (-((p - 1) / (2 * p - 1)))`. -/
theorem tuning_coupled_q_gt_p_rate {p q a b c d e ηBar c₀ T G : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hηBar : 0 < ηBar) (hc₀ : 0 < c₀) (hT : 1 ≤ T)
    (hG : ∀ η β, 0 < η → η ≤ ηBar → 0 < β → β ≤ 1 / 2 → η / β ≤ c₀ →
      G ≤ a / (η * T) + b * β ^ ((p - 1) / p) + c * η * β ^ (-(1 / q)) + d * η +
        e * min 1 (1 / (β * T))) :
    let A := (p - 1) / p
    let β := min (1 / 2) (min (ηBar / c₀) ((a / (b * c₀ * T)) ^ (1 / (1 + A))))
    let C_rate := 2 * (a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) +
      2 * a / c₀ + a / ηBar + (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A))
    G ≤ C_rate * T ^ (-((p - 1) / (2 * p - 1))) + e * min 1 (1 / (β * T)) := by
  intro A β C_rate
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : 0 < A := div_pos (sub_pos.2 hp) hp0
  have hA_lt : A < 1 := by dsimp [A]; rw [div_lt_one hp0]; linarith
  have hbase := tuning_coupled_q_gt_p hp hq hpq ha hb hηBar hc₀ hTpos hG
  dsimp only at hbase
  obtain ⟨_, _, hβ_pos, hβ_le_half, _, hexp_eq, hβ_rpow_le, hG_le⟩ := hbase
  have hr_le_one : (p - 1) / (2 * p - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hTinv_le : T⁻¹ ≤ T ^ (-((p - 1) / (2 * p - 1))) := by
    rw [← Real.rpow_neg_one T]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hβ_le_1 : β ≤ 1 := hβ_le_half.trans (by norm_num)
  have hβ_le_βA : β ≤ β ^ A := by
    conv_lhs => rw [← Real.rpow_one β]
    exact Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le_1 hA_lt.le
  have hβA_le : β ^ A ≤ (a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-((p - 1) / (2 * p - 1))) := by
    have hβ_star : β ≤ (a / (b * c₀ * T)) ^ (1 / (1 + A)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      β ^ A ≤ ((a / (b * c₀ * T)) ^ (1 / (1 + A))) ^ A :=
          Real.rpow_le_rpow hβ_pos.le hβ_star hA.le
      _ = ((a / (b * c₀)) / T) ^ (A / (1 + A)) := by
          rw [← Real.rpow_mul (by positivity), show 1 / (1 + A) * A = A / (1 + A) by ring,
            show a / (b * c₀ * T) = (a / (b * c₀)) / T by ring]
      _ = (a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-(A / (1 + A))) := by
          rw [Real.div_rpow (by positivity) hTpos.le, div_eq_mul_inv, Real.rpow_neg hTpos.le]
      _ = (a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-((p - 1) / (2 * p - 1))) := by
          rw [hexp_eq]
  have hcorr_le : c * c₀ * β ^ (1 - 1 / q) + d * c₀ * β ≤
      (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-((p - 1) / (2 * p - 1))) := by
    calc
      c * c₀ * β ^ (1 - 1 / q) + d * c₀ * β
          ≤ c * c₀ * β ^ A + d * c₀ * β ^ A :=
            add_le_add (mul_le_mul_of_nonneg_left hβ_rpow_le (mul_nonneg hc hc₀.le))
              (mul_le_mul_of_nonneg_left hβ_le_βA (mul_nonneg hd hc₀.le))
      _ = (c + d) * c₀ * β ^ A := by ring
      _ ≤ (c + d) * c₀ * ((a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-((p - 1) / (2 * p - 1)))) :=
            mul_le_mul_of_nonneg_left hβA_le (mul_nonneg (add_nonneg hc hd) hc₀.le)
      _ = (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-((p - 1) / (2 * p - 1))) := by
            ring
  have hT_a : 2 * a / (c₀ * T) ≤ (2 * a / c₀) * T ^ (-((p - 1) / (2 * p - 1))) := by
    rw [show 2 * a / (c₀ * T) = (2 * a / c₀) * T⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hTinv_le (by positivity)
  have hT_η : a / (ηBar * T) ≤ (a / ηBar) * T ^ (-((p - 1) / (2 * p - 1))) := by
    rw [show a / (ηBar * T) = (a / ηBar) * T⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hTinv_le (by positivity)
  rw [hexp_eq] at hG_le
  calc
    G ≤ 2 * ((a / c₀) ^ ((p - 1) / (2 * p - 1)) * b ^ (1 / (1 + A)) *
            T ^ (-((p - 1) / (2 * p - 1)))) +
          2 * a / (c₀ * T) + a / (ηBar * T) + c * c₀ * β ^ (1 - 1 / q) + d * c₀ * β +
          e * min 1 (1 / (β * T)) := hG_le
    _ ≤ 2 * ((a / c₀) ^ ((p - 1) / (2 * p - 1)) * b ^ (1 / (1 + A)) *
            T ^ (-((p - 1) / (2 * p - 1)))) +
          (2 * a / c₀) * T ^ (-((p - 1) / (2 * p - 1))) +
          (a / ηBar) * T ^ (-((p - 1) / (2 * p - 1))) +
          (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A)) * T ^ (-((p - 1) / (2 * p - 1))) +
          e * min 1 (1 / (β * T)) := by
            linarith [hT_a, hT_η, hcorr_le]
    _ = C_rate * T ^ (-((p - 1) / (2 * p - 1))) + e * min 1 (1 / (β * T)) := by
            dsimp [C_rate]; rw [hexp_eq]; ring

/-- **Coupled Tuning for Zero Gradient Noise (`b = 0`, `Λ_h > 0`, `appendix_body.tex:2018-2023`)**:
setting `β_T = 1 / 2` and `η_T = min (min ηBar (c₀ / 2)) √(a / ((2^K c + d) T))` enforces
`η_T / β_T ≤ c₀` and gives `a / (ηBar * T) + 2 * a / (c₀ * T) + 2 Q + e * min 1 (2 / T)`. -/
theorem tuning_coupled_zero_grad_noise {K a c d e ηBar c₀ T G : ℝ}
    (ha : 0 < a) (hcd : 0 < (2 : ℝ) ^ K * c + d) (hηBar : 0 < ηBar) (hc₀ : 0 < c₀) (hT : 0 < T)
    (hG : ∀ η β, 0 < η → η ≤ ηBar → 0 < β → β ≤ 1 / 2 → η / β ≤ c₀ →
      G ≤ a / (η * T) + c * η * β ^ (-K) + d * η + e * min 1 (1 / (β * T))) :
    let ηCap := min ηBar (c₀ / 2)
    let η := min ηCap (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)))
    0 < η ∧ η ≤ ηBar ∧ η / (1 / 2) ≤ c₀ ∧
      G ≤ a / (ηBar * T) + 2 * a / (c₀ * T) + 2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T) +
        e * min 1 (2 / T) := by
  intro ηCap η
  obtain ⟨hqStep, hQ1, hQ2⟩ := tuning_Q_identities ha hcd hT
  have hηCap_pos : 0 < ηCap := lt_min hηBar (half_pos hc₀)
  have hη_pos : 0 < η := lt_min hηCap_pos hqStep
  have hη_le_cap : η ≤ ηCap := min_le_left _ _
  have hη_le_ηBar : η ≤ ηBar := hη_le_cap.trans (min_le_left _ _)
  have hη_le_c₀ : η / (1 / 2) ≤ c₀ := by
    have hhalf : η ≤ c₀ / 2 := hη_le_cap.trans (min_le_right _ _)
    linarith
  have hη_le_q : η ≤ Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) := min_le_right _ _
  set Q := Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / T)
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hC1_nn : 0 ≤ a / (ηBar * T) := by positivity
  have hC2_nn : 0 ≤ 2 * a / (c₀ * T) := by positivity
  have ha_term : a / (η * T) ≤ a / (ηBar * T) + 2 * a / (c₀ * T) + Q := by
    dsimp [η, ηCap]
    rcases min_cases (min ηBar (c₀ / 2)) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T))) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      rcases min_cases ηBar (c₀ / 2) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
      · rw [hmin2]; linarith
      · rw [hmin2, show a / (c₀ / 2 * T) = 2 * a / (c₀ * T) by ring]; linarith
    · rw [hmin, hQ2]; linarith
  have hcorr : c * η * (1 / 2 : ℝ) ^ (-K) + d * η ≤ Q := by
    have hhalf : (1 / 2 : ℝ) ^ (-K) = (2 : ℝ) ^ K := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    rw [hhalf]
    calc
      c * η * (2 : ℝ) ^ K + d * η = ((2 : ℝ) ^ K * c + d) * η := by ring
      _ ≤ ((2 : ℝ) ^ K * c + d) * Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * T)) :=
          mul_le_mul_of_nonneg_left hη_le_q hcd.le
      _ = Q := hQ1
  have hG_inst := hG η (1 / 2) hη_pos hη_le_ηBar (by norm_num) le_rfl hη_le_c₀
  have htrans : 1 / ((1 / 2 : ℝ) * T) = 2 / T := by ring
  rw [htrans] at hG_inst
  refine ⟨hη_pos, hη_le_ηBar, hη_le_c₀, ?_⟩
  linarith [hG_inst, ha_term, hcorr]

end CoupledTuning

/-! ### Oracle complexity corollary (Section 4.3) -/

section OracleComplexity

private lemma rpow_neg_antitone {a T₁ T₂ : ℝ} (ha : 0 ≤ a) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    T₂ ^ (-a) ≤ T₁ ^ (-a) := by
  rw [Real.rpow_neg hT₁.le, Real.rpow_neg (hT₁.trans_le hT).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hT₁ a) (Real.rpow_le_rpow hT₁.le hT ha)

private lemma oracle_term3_le {p ε κ σg C₃ : ℝ} {B_init : ℕ} {e0val : ℝ}
    (hp : 1 < p) (hε : 0 < ε) (hκ : 0 < κ) (hσg : 0 ≤ σg) (hC₃ : 0 < C₃)
    (he0 : e0val ≤ 2 ^ (1 / p) * σg * (B_init : ℝ) ^ (-((p - 1) / p)))
    (hXB_lt : (3 * C₃ * 2 ^ (1 / p)) ^ (1 / ((p - 1) / p)) *
      (κ * σg / ε) ^ (p / (p - 1)) < (B_init : ℝ)) :
    C₃ * κ * e0val ≤ ε / 3 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set A := (p - 1) / p
  have hA : 0 < A := div_pos hp1 hp0
  have hA_inv : p / (p - 1) = 1 / A := by dsimp [A]; rw [one_div_div]
  have hinit := mul_le_mul_of_nonneg_left he0 (mul_nonneg hC₃.le hκ.le)
  rcases eq_or_lt_of_le hσg with rfl | hσg_pos
  · simp only [mul_zero, zero_mul] at hinit
    linarith
  · set X_B := (3 * C₃ * 2 ^ (1 / p)) ^ (1 / A) * (κ * σg / ε) ^ (p / (p - 1))
    have hXB_pos : 0 < X_B := by dsimp [X_B]; positivity
    have hB_rpow : (B_init : ℝ) ^ (-A) ≤ X_B ^ (-A) :=
      rpow_neg_antitone hA.le hXB_pos hXB_lt.le
    have hXB_pow : X_B ^ (-A) = ε / (3 * C₃ * 2 ^ (1 / p) * κ * σg) := by
      dsimp [X_B]
      rw [hA_inv,
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      simp only [mul_neg, one_div_mul_cancel hA.ne', Real.rpow_neg_one, inv_div]
      ring
    have hmul : C₃ * κ * (2 ^ (1 / p) * σg * (B_init : ℝ) ^ (-A)) ≤ ε / 3 := by
      calc
        C₃ * κ * (2 ^ (1 / p) * σg * (B_init : ℝ) ^ (-A))
            ≤ C₃ * κ * (2 ^ (1 / p) * σg * X_B ^ (-A)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hB_rpow (by positivity)) (by positivity)
        _ = C₃ * κ * (2 ^ (1 / p) * σg * (ε / (3 * C₃ * 2 ^ (1 / p) * κ * σg))) := by
                rw [hXB_pow]
        _ = ε / 3 := by
                field_simp [hC₃.ne', hκ.ne', hσg_pos.ne',
                  (Real.rpow_pos_of_pos zero_lt_two (1 / p)).ne']
    exact hinit.trans hmul

private lemma oracle_term2_le {ε κ Δ₀ L₀ h C₂ T : ℝ}
    (hε : 0 < ε) (hΔ₀ : 0 < Δ₀) (hLh : 0 < L₀ + κ * h) (hC₂ : 0 < C₂)
    (hXT2_le : (3 * C₂) ^ 2 * (Δ₀ * (L₀ + κ * h) / ε ^ 2) ≤ T) :
    C₂ * Real.sqrt (Δ₀ * (L₀ + κ * h) / T) ≤ ε / 3 := by
  set X_T2 := (3 * C₂) ^ 2 * (Δ₀ * (L₀ + κ * h) / ε ^ 2)
  have hXT2_pos : 0 < X_T2 := by dsimp [X_T2]; positivity
  have hdiv : Δ₀ * (L₀ + κ * h) / T ≤ (ε / (3 * C₂)) ^ 2 := by
    have h1 : Δ₀ * (L₀ + κ * h) / T ≤ Δ₀ * (L₀ + κ * h) / X_T2 :=
      div_le_div_of_nonneg_left (mul_nonneg hΔ₀.le hLh.le) hXT2_pos hXT2_le
    have h2 : Δ₀ * (L₀ + κ * h) / X_T2 = (ε / (3 * C₂)) ^ 2 := by
      dsimp [X_T2]
      field_simp [hC₂.ne', hΔ₀.ne', hLh.ne', hε.ne']
    exact h1.trans_eq h2
  have hsqrt : Real.sqrt (Δ₀ * (L₀ + κ * h) / T) ≤ ε / (3 * C₂) := by
    simpa [Real.sqrt_sq (div_nonneg hε.le (by positivity : 0 ≤ 3 * C₂))] using
      Real.sqrt_le_sqrt hdiv
  calc
    C₂ * Real.sqrt (Δ₀ * (L₀ + κ * h) / T) ≤ C₂ * (ε / (3 * C₂)) :=
        mul_le_mul_of_nonneg_left hsqrt hC₂.le
    _ = ε / 3 := by field_simp [hC₂.ne']

private lemma oracle_term1_le {p q ε κ Δ₀ σg h C₁ T : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hε : 0 < ε) (hκ : 0 < κ) (hΔ₀ : 0 < Δ₀)
    (hσg : 0 ≤ σg) (hh : 0 ≤ h) (hC₁ : 0 < C₁)
    (hXT1_le : (3 * C₁) ^ (1 / (((p - 1) / p) / (2 * ((p - 1) / p) + 1 / q))) *
      ((Δ₀ * (κ * h) / ε ^ 2) * (κ * σg / ε) ^ (p / (q * (p - 1)))) ≤ T) :
    let A := (p - 1) / p
    let K := 1 / q
    let r := A / (2 * A + K)
    C₁ * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r * σg ^ (K / (2 * A + K)) *
      T ^ (-r) ≤ ε / 3 := by
  intro A K r
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hA : 0 < A := div_pos hp1 hp0
  have hK : 0 < K := one_div_pos.2 hq0
  have hD₀ : 0 < 2 * A + K := by linarith
  have hr : 0 < r := div_pos hA hD₀
  have hKA : K / A = p / (q * (p - 1)) := by
    dsimp [A, K]; field_simp [hp0.ne', hq0.ne', hp1.ne']
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [mul_zero, Real.zero_rpow hr.ne']
    simp only [mul_zero, zero_mul]
    linarith
  · rcases eq_or_lt_of_le hσg with rfl | hσg_pos
    · rw [Real.zero_rpow (div_pos hK hD₀).ne']
      simp only [mul_zero, zero_mul]
      linarith
    · set X_T1 := (3 * C₁) ^ (1 / r) *
        ((Δ₀ * (κ * h) / ε ^ 2) * (κ * σg / ε) ^ (p / (q * (p - 1))))
      have hXT1_pos : 0 < X_T1 := by dsimp [X_T1]; positivity
      have hT_rpow : T ^ (-r) ≤ X_T1 ^ (-r) := rpow_neg_antitone hr.le hXT1_pos hXT1_le
      have hXT1_pow : X_T1 ^ r =
          (3 * C₁) * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r *
            σg ^ (K / (2 * A + K)) / ε := by
        dsimp [X_T1]
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), ← hKA]
        have h1 : Δ₀ * (κ * h) / ε ^ 2 = (Δ₀ * h) * κ * ε ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hε.le, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
          ring
        rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _),
          Real.mul_rpow (mul_nonneg hΔ₀.le hh_pos.le) hκ.le,
          ← Real.rpow_mul hε.le,
          Real.div_rpow (mul_nonneg hκ.le hσg_pos.le) hε.le,
          Real.mul_rpow hκ.le hσg_pos.le,
          div_eq_mul_inv]
        have hσ_exp : K / A * r = K / (2 * A + K) := by
          dsimp [r]; field_simp [hA.ne', hD₀.ne']
        have hκ_exp : κ ^ r * κ ^ (K / (2 * A + K)) = κ ^ ((A + K) / (2 * A + K)) := by
          rw [← Real.rpow_add hκ]
          congr 1; dsimp [r]; field_simp [hA.ne', hD₀.ne']
        have hε_exp : ε ^ (-2 * r) * (ε ^ (K / (2 * A + K)))⁻¹ = ε ^ (-1 : ℝ) := by
          rw [← Real.rpow_neg hε.le, ← Real.rpow_add hε]
          congr 1; dsimp [r]; field_simp [hA.ne', hD₀.ne']; ring
        rw [hσ_exp]
        calc
          (3 * C₁) * ((Δ₀ * h) ^ r * κ ^ r * ε ^ (-2 * r) *
                (κ ^ (K / (2 * A + K)) * σg ^ (K / (2 * A + K)) *
                  (ε ^ (K / (2 * A + K)))⁻¹))
              = (3 * C₁) * (κ ^ r * κ ^ (K / (2 * A + K))) * (Δ₀ * h) ^ r *
                  σg ^ (K / (2 * A + K)) *
                  (ε ^ (-2 * r) * (ε ^ (K / (2 * A + K)))⁻¹) := by ring
          _ = (3 * C₁) * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r *
                  σg ^ (K / (2 * A + K)) * ε⁻¹ := by
                rw [hκ_exp, hε_exp, Real.rpow_neg_one]
          _ = (3 * C₁) * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r *
                  σg ^ (K / (2 * A + K)) / ε := by ring
      have hXT1_neg : X_T1 ^ (-r) =
          ε / ((3 * C₁) * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r *
            σg ^ (K / (2 * A + K))) := by
        rw [Real.rpow_neg hXT1_pos.le, hXT1_pow, inv_div]
      have hcoef_nn : 0 ≤ C₁ * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r *
          σg ^ (K / (2 * A + K)) := by positivity
      calc
        C₁ * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r * σg ^ (K / (2 * A + K)) * T ^ (-r)
            ≤ C₁ * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r * σg ^ (K / (2 * A + K)) *
                X_T1 ^ (-r) := mul_le_mul_of_nonneg_left hT_rpow hcoef_nn
        _ = ε / 3 := by
              rw [hXT1_neg]
              field_simp [hC₁.ne', (Real.rpow_pos_of_pos hκ ((A + K) / (2 * A + K))).ne',
                (Real.rpow_pos_of_pos (mul_pos hΔ₀ hh_pos) r).ne',
                (Real.rpow_pos_of_pos hσg_pos (K / (2 * A + K))).ne']

private lemma oracle_cost_le {Q_B Q_S Q_C M₁ M₂ M₃ X_B X_T1 X_T2 B_real T_real : ℝ}
    (hQB : 0 ≤ Q_B) (hQS : 0 ≤ Q_S) (hQC : 0 ≤ Q_C)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hXB_le : X_B ≤ M₃ * Q_B) (hXT2_le : X_T2 ≤ M₂ * Q_S) (hXT1_le : X_T1 ≤ M₁ * (Q_S * Q_C))
    (hB : B_real ≤ X_B + 1) (hT : T_real ≤ X_T1 + X_T2 + 1) :
    B_real + T_real ≤ (2 + M₃ + M₂ + M₁) * (1 + Q_B + Q_S * (1 + Q_C)) := by
  let N_tot : ℝ := 1 + Q_B + Q_S * (1 + Q_C)
  have hQSC_nn : 0 ≤ Q_S * Q_C := mul_nonneg hQS hQC
  have hN_eq : N_tot = 1 + Q_B + Q_S + Q_S * Q_C := by dsimp [N_tot]; ring
  have hone_N : 1 ≤ N_tot := by rw [hN_eq]; linarith
  have hQB_N : Q_B ≤ N_tot := by rw [hN_eq]; linarith
  have hQS_N : Q_S ≤ N_tot := by rw [hN_eq]; linarith
  have hQSC_N : Q_S * Q_C ≤ N_tot := by rw [hN_eq]; linarith
  have hXB_N : X_B ≤ M₃ * N_tot := hXB_le.trans (mul_le_mul_of_nonneg_left hQB_N hM₃)
  have hXT2_N : X_T2 ≤ M₂ * N_tot := hXT2_le.trans (mul_le_mul_of_nonneg_left hQS_N hM₂)
  have hXT1_N : X_T1 ≤ M₁ * N_tot := hXT1_le.trans (mul_le_mul_of_nonneg_left hQSC_N hM₁)
  calc
    B_real + T_real ≤ (X_B + 1) + (X_T1 + X_T2 + 1) := add_le_add hB hT
    _ = 2 + X_B + X_T2 + X_T1 := by ring
    _ ≤ 2 * N_tot + M₃ * N_tot + M₂ * N_tot + M₁ * N_tot := by
          linarith [hone_N, hXB_N, hXT2_N, hXT1_N]
    _ = (2 + M₃ + M₂ + M₁) * (1 + Q_B + Q_S * (1 + Q_C)) := by
          dsimp [N_tot]; ring

/-- **Oracle Complexity Corollary (`\label{cor:oracle_complexity}`, `eq:sample-complexity`)**:
given a tuned convergence bound with exact `κ` exponent `(A + K) / (2 * A + K)` and initial batch
error `e₀ B_init T ≤ 2^(1/p) * σ_g * B_init^(-A)`, explicit choices of `B_init ≥ 1` and
`T ≥ 1` achieve `G B_init T ≤ ε` with total oracle cost
`B_init + T ≤ C * (1 + (κ σ_g / ε)^(p/(p-1)) + (Δ₀ (L₀ + κ h) / ε²) (1 + ...))`. -/
theorem oracle_complexity_bound {p q ε κ Δ₀ L₀ σg h C₁ C₂ C₃ : ℝ}
    {G : ℕ → ℕ → ℝ} {e₀ : ℕ → ℕ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hε : 0 < ε) (hκ : 1 ≤ κ) (hΔ₀ : 0 < Δ₀)
    (hL₀ : 0 ≤ L₀) (hσg : 0 ≤ σg) (hh : 0 ≤ h) (hLh : 0 < L₀ + κ * h)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    let A := (p - 1) / p
    let K := 1 / q
    let r := A / (2 * A + K)
    (∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
      e₀ B_init T ≤ 2 ^ (1 / p) * σg * (B_init : ℝ) ^ (-A)) →
    (∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
      G B_init T ≤
        C₁ * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r * σg ^ (K / (2 * A + K)) *
          (T : ℝ) ^ (-r) +
        C₂ * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) + C₃ * κ * e₀ B_init T) →
    ∃ B_init T : ℕ, 1 ≤ B_init ∧ 1 ≤ T ∧ G B_init T ≤ ε ∧
      (B_init + T : ℝ) ≤
        (2 + (3 * C₃ * 2 ^ (1 / p)) ^ (1 / A) + (3 * C₂) ^ 2 + (3 * C₁) ^ (1 / r)) *
          (1 + (κ * σg / ε) ^ (p / (p - 1)) +
            (Δ₀ * (L₀ + κ * h) / ε ^ 2) *
              (1 + (κ * σg / ε) ^ (p / (q * (p - 1))))) := by
  intro A K r he₀ hG
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  set X_B : ℝ := (3 * C₃ * 2 ^ (1 / p)) ^ (1 / A) * (κ * σg / ε) ^ (p / (p - 1))
  set X_T1 : ℝ := (3 * C₁) ^ (1 / r) *
    ((Δ₀ * (κ * h) / ε ^ 2) * (κ * σg / ε) ^ (p / (q * (p - 1))))
  set X_T2 : ℝ := (3 * C₂) ^ 2 * (Δ₀ * (L₀ + κ * h) / ε ^ 2)
  have hXB_nn : 0 ≤ X_B := by dsimp [X_B]; positivity
  have hXT1_nn : 0 ≤ X_T1 := by dsimp [X_T1]; positivity
  have hXT2_nn : 0 ≤ X_T2 := by dsimp [X_T2]; positivity
  set B_init : ℕ := Nat.floor X_B + 1
  set T : ℕ := Nat.floor (X_T1 + X_T2) + 1
  have hB1 : 1 ≤ B_init := Nat.le_add_left 1 _
  have hT1 : 1 ≤ T := Nat.le_add_left 1 _
  have hXB_lt : X_B < (B_init : ℝ) := by dsimp [B_init]; push_cast; exact Nat.lt_floor_add_one X_B
  have hB_le : (B_init : ℝ) ≤ X_B + 1 := by
    dsimp [B_init]; push_cast; linarith [Nat.floor_le hXB_nn]
  have hXT_lt : X_T1 + X_T2 < (T : ℝ) := by
    dsimp [T]; push_cast; exact Nat.lt_floor_add_one (X_T1 + X_T2)
  have hT_le : (T : ℝ) ≤ X_T1 + X_T2 + 1 := by
    dsimp [T]; push_cast; linarith [Nat.floor_le (add_nonneg hXT1_nn hXT2_nn)]
  have hterm3 := oracle_term3_le hp hε hκ0 hσg hC₃ (he₀ B_init T hB1 hT1) hXB_lt
  have hterm2 := oracle_term2_le hε hΔ₀ hLh hC₂ (show X_T2 ≤ (T : ℝ) by linarith)
  have hterm1 := oracle_term1_le hp hq hε hκ0 hΔ₀ hσg hh hC₁ (show X_T1 ≤ (T : ℝ) by linarith)
  have hG_le : G B_init T ≤ ε := by
    linarith [hG B_init T hB1 hT1, hterm1, hterm2, hterm3]
  have hXT1_le : X_T1 ≤
      (3 * C₁) ^ (1 / r) * ((Δ₀ * (L₀ + κ * h) / ε ^ 2) * (κ * σg / ε) ^ (p / (q * (p - 1)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL₀) hΔ₀.le) (sq_nonneg ε))
        (by positivity))
      (Real.rpow_nonneg (by positivity) _)
  have hcost := oracle_cost_le (B_real := (B_init : ℝ)) (T_real := (T : ℝ))
    (by positivity) (by positivity) (by positivity)
    (Real.rpow_nonneg (by positivity) _) (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    le_rfl le_rfl hXT1_le hB_le hT_le
  exact ⟨B_init, T, hB1, hT1, hG_le, hcost⟩

end OracleComplexity

/-! ### Unknown horizon and doubling restarts (Appendix C.12) -/

section DoublingRestarts

/-- Transient multiplier `ψ(T)` in the anytime convergence envelope
(Appendix C.12, lines 2196–2201). -/
@[expose] def restartPsi (θ cβ σg T : ℝ) : ℝ :=
  if 0 < σg then
    (if 0 < θ then min 1 (max (2 * T ^ (-1 : ℝ)) (cβ⁻¹ * T ^ (-θ))) else 1)
  else
    min 1 (2 * T ^ (-1 : ℝ))

/-- Definitional unfolding of `restartPsi`. -/
theorem restartPsi_def (θ cβ σg T : ℝ) :
    restartPsi θ cβ σg T =
      if 0 < σg then
        (if 0 < θ then min 1 (max (2 * T ^ (-1 : ℝ)) (cβ⁻¹ * T ^ (-θ))) else 1)
      else
        min 1 (2 * T ^ (-1 : ℝ)) := rfl

/-- Horizon-indexed convergence envelope `Φ(T)` for doubling restarts
(Appendix C.12, line 2194). -/
@[expose] def restartPhi (C₁ C₂ C₃ C₄ r θ cβ σg T : ℝ) : ℝ :=
  C₁ * T ^ (-r) + C₂ * T ^ (-(1 / 2 : ℝ)) + C₃ * T ^ (-1 : ℝ) + C₄ * restartPsi θ cβ σg T

/-- Definitional unfolding of `restartPhi`. -/
theorem restartPhi_def (C₁ C₂ C₃ C₄ r θ cβ σg T : ℝ) :
    restartPhi C₁ C₂ C₃ C₄ r θ cβ σg T =
      C₁ * T ^ (-r) + C₂ * T ^ (-(1 / 2 : ℝ)) + C₃ * T ^ (-1 : ℝ) +
        C₄ * restartPsi θ cβ σg T := rfl

private lemma rpow_neg_quarter_le {a T : ℝ} (ha1 : a ≤ 1) (hT : 0 < T) :
    (T / 4) ^ (-a) ≤ 4 * T ^ (-a) := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  rw [show T / 4 = T * (4 : ℝ)⁻¹ by ring, Real.mul_rpow hT.le (inv_nonneg.2 h4pos.le),
    ← Real.rpow_neg_one (4 : ℝ), ← Real.rpow_mul h4pos.le, neg_one_mul, neg_neg]
  have hpow : (4 : ℝ) ^ a ≤ 4 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ha1
  calc
    T ^ (-a) * (4 : ℝ) ^ a ≤ T ^ (-a) * 4 :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hT.le _)
    _ = 4 * T ^ (-a) := mul_comm _ _

private lemma min_one_four_mul_le (x : ℝ) : min 1 (4 * x) ≤ 4 * min 1 x := by
  rcases le_total 1 x with hx | hx
  · rw [min_eq_left hx, min_eq_left (by linarith)]; norm_num
  · rw [min_eq_right hx]
    exact min_le_right 1 (4 * x)

/-- Monotonicity of `restartPhi`: `T ↦ restartPhi ... T` is non-increasing on `(0, ∞)` when
`C₁, C₂, C₃, C₄ ≥ 0`, `r ≥ 0`, and `cβ > 0` (`\label{app:anytime}`, line 2203). -/
theorem restartPhi_antitone {C₁ C₂ C₃ C₄ r θ cβ σg T₁ T₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hr : 0 ≤ r) (hcβ : 0 < cβ) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    restartPhi C₁ C₂ C₃ C₄ r θ cβ σg T₂ ≤ restartPhi C₁ C₂ C₃ C₄ r θ cβ σg T₁ := by
  rw [restartPhi_def, restartPhi_def]
  have h1 : C₁ * T₂ ^ (-r) ≤ C₁ * T₁ ^ (-r) :=
    mul_le_mul_of_nonneg_left (rpow_neg_antitone hr hT₁ hT) hC₁
  have h2 : C₂ * T₂ ^ (-(1 / 2 : ℝ)) ≤ C₂ * T₁ ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (rpow_neg_antitone (by norm_num) hT₁ hT) hC₂
  have h3 : C₃ * T₂ ^ (-1 : ℝ) ≤ C₃ * T₁ ^ (-1 : ℝ) :=
    mul_le_mul_of_nonneg_left (rpow_neg_antitone zero_le_one hT₁ hT) hC₃
  have hpsi : restartPsi θ cβ σg T₂ ≤ restartPsi θ cβ σg T₁ := by
    rw [restartPsi_def, restartPsi_def]
    split_ifs with hσ hθ
    · refine min_le_min le_rfl (max_le_max ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (rpow_neg_antitone zero_le_one hT₁ hT) zero_le_two
      · exact mul_le_mul_of_nonneg_left (rpow_neg_antitone hθ.le hT₁ hT) (inv_nonneg.2 hcβ.le)
    · exact le_rfl
    · refine min_le_min le_rfl ?_
      exact mul_le_mul_of_nonneg_left (rpow_neg_antitone zero_le_one hT₁ hT) zero_le_two
  have h4 : C₄ * restartPsi θ cβ σg T₂ ≤ C₄ * restartPsi θ cβ σg T₁ :=
    mul_le_mul_of_nonneg_left hpsi hC₄
  linarith

/-- Doubling envelope bound (`\label{eq:app:phi-doubling}`, `appendix_body.tex:2204-2207`):
`restartPhi ... (T / 4) ≤ 4 * restartPhi ... T` for all `T > 0` (and in particular `T ≥ 1`). -/
theorem restartPhi_doubling {C₁ C₂ C₃ C₄ r θ cβ σg T : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hr1 : r ≤ 1) (hθ1 : θ ≤ 1) (hcβ : 0 < cβ) (hT : 0 < T) :
    restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (T / 4) ≤ 4 * restartPhi C₁ C₂ C₃ C₄ r θ cβ σg T := by
  rw [restartPhi_def, restartPhi_def]
  have h1 : C₁ * (T / 4) ^ (-r) ≤ 4 * (C₁ * T ^ (-r)) := by
    calc
      C₁ * (T / 4) ^ (-r) ≤ C₁ * (4 * T ^ (-r)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_quarter_le hr1 hT) hC₁
      _ = 4 * (C₁ * T ^ (-r)) := by ring
  have h2 : C₂ * (T / 4) ^ (-(1 / 2 : ℝ)) ≤ 4 * (C₂ * T ^ (-(1 / 2 : ℝ))) := by
    calc
      C₂ * (T / 4) ^ (-(1 / 2 : ℝ)) ≤ C₂ * (4 * T ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_quarter_le (by norm_num) hT) hC₂
      _ = 4 * (C₂ * T ^ (-(1 / 2 : ℝ))) := by ring
  have h3 : C₃ * (T / 4) ^ (-1 : ℝ) ≤ 4 * (C₃ * T ^ (-1 : ℝ)) := by
    calc
      C₃ * (T / 4) ^ (-1 : ℝ) ≤ C₃ * (4 * T ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_quarter_le le_rfl hT) hC₃
      _ = 4 * (C₃ * T ^ (-1 : ℝ)) := by ring
  have hpsi : restartPsi θ cβ σg (T / 4) ≤ 4 * restartPsi θ cβ σg T := by
    rw [restartPsi_def, restartPsi_def]
    split_ifs with hσ hθ
    · have ha : 2 * (T / 4) ^ (-1 : ℝ) ≤ 4 * (2 * T ^ (-1 : ℝ)) := by
        calc
          2 * (T / 4) ^ (-1 : ℝ) ≤ 2 * (4 * T ^ (-1 : ℝ)) :=
              mul_le_mul_of_nonneg_left (rpow_neg_quarter_le le_rfl hT) zero_le_two
          _ = 4 * (2 * T ^ (-1 : ℝ)) := by ring
      have hb : cβ⁻¹ * (T / 4) ^ (-θ) ≤ 4 * (cβ⁻¹ * T ^ (-θ)) := by
        calc
          cβ⁻¹ * (T / 4) ^ (-θ) ≤ cβ⁻¹ * (4 * T ^ (-θ)) :=
              mul_le_mul_of_nonneg_left (rpow_neg_quarter_le hθ1 hT) (inv_nonneg.2 hcβ.le)
          _ = 4 * (cβ⁻¹ * T ^ (-θ)) := by ring
      have hmax : max (2 * (T / 4) ^ (-1 : ℝ)) (cβ⁻¹ * (T / 4) ^ (-θ)) ≤
          4 * max (2 * T ^ (-1 : ℝ)) (cβ⁻¹ * T ^ (-θ)) := by
        rw [mul_max_of_nonneg _ _ (by norm_num)]
        exact max_le_max ha hb
      exact (min_le_min le_rfl hmax).trans (min_one_four_mul_le _)
    · norm_num
    · have ha : 2 * (T / 4) ^ (-1 : ℝ) ≤ 4 * (2 * T ^ (-1 : ℝ)) := by
        calc
          2 * (T / 4) ^ (-1 : ℝ) ≤ 2 * (4 * T ^ (-1 : ℝ)) :=
              mul_le_mul_of_nonneg_left (rpow_neg_quarter_le le_rfl hT) zero_le_two
          _ = 4 * (2 * T ^ (-1 : ℝ)) := by ring
      exact (min_le_min le_rfl ha).trans (min_one_four_mul_le _)
  have h4 : C₄ * restartPsi θ cβ σg (T / 4) ≤ 4 * (C₄ * restartPsi θ cβ σg T) := by
    calc
      C₄ * restartPsi θ cβ σg (T / 4) ≤ C₄ * (4 * restartPsi θ cβ σg T) :=
          mul_le_mul_of_nonneg_left hpsi hC₄
      _ = 4 * (C₄ * restartPsi θ cβ σg T) := by ring
  linarith

/-- Epoch length `T_k = 2 ^ k * T₀` in the doubling restart schedule
(Appendix C.12, line 2209). -/
@[expose] def restartEpochLen (T₀ k : ℕ) : ℕ :=
  2 ^ k * T₀

/-- Definitional unfolding of `restartEpochLen`. -/
theorem restartEpochLen_def (T₀ k : ℕ) :
    restartEpochLen T₀ k = 2 ^ k * T₀ := rfl

/-- Cumulative steps across epochs `0, ..., K`: `∑_{k=0}^K T_k`
(Appendix C.12). -/
@[expose] def restartCumSteps (T₀ K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (K + 1), restartEpochLen T₀ k

/-- Definitional unfolding of `restartCumSteps`. -/
theorem restartCumSteps_def (T₀ K : ℕ) :
    restartCumSteps T₀ K = ∑ k ∈ Finset.range (K + 1), restartEpochLen T₀ k := rfl

/-- Closed-form geometric sum `restartCumSteps T₀ K = (2 ^ (K + 1) - 1) * T₀`. -/
theorem restart_cumSteps_eq (T₀ K : ℕ) :
    restartCumSteps T₀ K = (2 ^ (K + 1) - 1) * T₀ := by
  induction K with
  | zero =>
    simp [restartCumSteps_def, restartEpochLen_def]
  | succ k ih =>
    rw [restartCumSteps_def, Finset.sum_range_succ, ← restartCumSteps_def, ih,
      restartEpochLen_def]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    rw [hpow2]
    zify [hpow, show 1 ≤ 2 ^ (k + 1) + 2 ^ (k + 1) from by omega]
    ring

private lemma add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

private lemma restartCumSteps_strictMono {T₀ : ℕ} (hT₀ : 1 ≤ T₀) :
    StrictMono (restartCumSteps T₀) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  conv_rhs => rw [restartCumSteps_def, Finset.sum_range_succ, ← restartCumSteps_def]
  have hpos : 0 < restartEpochLen T₀ (k + 1) := by
    rw [restartEpochLen_def]
    exact Nat.mul_pos (pow_pos (by decide) _) hT₀
  omega

/-- Existence and uniqueness of the last completed epoch index `K` for any `T₀ ≥ 1` and `T ≥ T₀`. -/
theorem exists_last_completed_epoch {T₀ T : ℕ} (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T) :
    ∃! K : ℕ, restartCumSteps T₀ K ≤ T ∧ T < restartCumSteps T₀ (K + 1) := by
  let S : Finset ℕ := (Finset.range (T + 1)).filter (fun k ↦ restartCumSteps T₀ k ≤ T)
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos T), ?_⟩
    simpa [restart_cumSteps_eq] using hT
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  let K := S.max' hS_ne
  have hK_mem : K ∈ S := Finset.max'_mem S hS_ne
  have hK_le : restartCumSteps T₀ K ≤ T := (Finset.mem_filter.1 hK_mem).2
  have hK_lt : T < restartCumSteps T₀ (K + 1) := by
    by_contra hnot
    push Not at hnot
    have hK_range : K + 1 < T + 1 := by
      have h1 : K + 3 ≤ 2 ^ (K + 2) := add_two_le_two_pow_succ (K + 1)
      have hpow : 1 ≤ 2 ^ (K + 2) := Nat.one_le_two_pow
      have h2 : 2 ^ (K + 2) - 1 ≤ (2 ^ (K + 2) - 1) * T₀ := by
        simpa [one_mul] using Nat.mul_le_mul_left (2 ^ (K + 2) - 1) hT₀
      rw [← restart_cumSteps_eq] at h2
      omega
    have hK1_mem : K + 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hK_range, hnot⟩
    have hle := Finset.le_max' S (K + 1) hK1_mem
    omega
  refine ⟨K, ⟨hK_le, hK_lt⟩, ?_⟩
  intro K' ⟨hK'_le, hK'_lt⟩
  rcases lt_trichotomy K' K with hlt | rfl | hgt
  · have hstep : restartCumSteps T₀ (K' + 1) ≤ restartCumSteps T₀ K :=
      (restartCumSteps_strictMono hT₀).monotone hlt
    omega
  · rfl
  · have hstep : restartCumSteps T₀ (K + 1) ≤ restartCumSteps T₀ K' :=
      (restartCumSteps_strictMono hT₀).monotone hgt
    omega

/-- Last completed epoch length exceeds `T / 4` (`appendix_body.tex:2213, 2221`). -/
theorem restartEpochLen_gt_div_four {T₀ T K : ℕ} (hT₀ : 1 ≤ T₀)
    (hT_lt : T < restartCumSteps T₀ (K + 1)) :
    (T : ℝ) / 4 < (restartEpochLen T₀ K : ℝ) := by
  rw [restart_cumSteps_eq] at hT_lt
  have hpow : 1 ≤ 2 ^ (K + 2) := Nat.one_le_two_pow
  have hmul : (2 ^ (K + 2) - 1) * T₀ < 2 ^ (K + 2) * T₀ := by
    have hsub : 2 ^ (K + 2) - 1 < 2 ^ (K + 2) := Nat.sub_lt hpow Nat.one_pos
    exact Nat.mul_lt_mul_of_pos_right hsub hT₀
  have hnat : T < 4 * restartEpochLen T₀ K := by
    rw [restartEpochLen_def]
    calc
      T < (2 ^ (K + 2) - 1) * T₀ := hT_lt
      _ < 2 ^ (K + 2) * T₀ := hmul
      _ = 4 * (2 ^ K * T₀) := by ring
  have hreal : (T : ℝ) < 4 * (restartEpochLen T₀ K : ℝ) := by exact_mod_cast hnat
  linarith

/-- Epoch-count logarithmic bound `K + 2 ≤ log₂ (T / T₀) + 2`
(`appendix_body.tex:2217`). -/
theorem restart_epoch_count_le_logb {T₀ T K : ℕ} (hT₀ : 1 ≤ T₀)
    (hK_le : restartCumSteps T₀ K ≤ T) :
    (K : ℝ) + 2 ≤ Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2 := by
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast hT₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have hpos : 0 < restartCumSteps T₀ K := by
      rw [restart_cumSteps_eq]
      exact Nat.mul_pos (Nat.sub_pos_of_lt (by
        have := Nat.one_lt_two_pow (n := K + 1) (by omega)
        exact this)) hT₀
    exact_mod_cast (lt_of_lt_of_le hpos hK_le)
  have h2K : 2 ^ K ≤ 2 ^ (K + 1) - 1 := by
    have h1 : 2 ^ K + 1 ≤ 2 ^ K + 2 ^ K := Nat.add_le_add_left Nat.one_le_two_pow _
    have h2 : 2 ^ K + 2 ^ K = 2 ^ (K + 1) := by ring
    omega
  have hnat : 2 ^ K * T₀ ≤ T := by
    calc
      2 ^ K * T₀ ≤ (2 ^ (K + 1) - 1) * T₀ := Nat.mul_le_mul_right T₀ h2K
      _ = restartCumSteps T₀ K := (restart_cumSteps_eq T₀ K).symm
      _ ≤ T := hK_le
  have hreal : (2 : ℝ) ^ (K : ℝ) ≤ (T : ℝ) / (T₀ : ℝ) := by
    rw [Real.rpow_natCast, le_div_iff₀ hT₀_pos]
    exact_mod_cast hnat
  have hlog : (K : ℝ) ≤ Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (div_pos hT_pos hT₀_pos)).2 hreal
  linarith

/-- Total initial-batch gradient query bound `(K + 2) * B_init ≤ (log₂ (T / T₀) + 2) * B_init`
(`appendix_body.tex:2217`). -/
theorem restart_init_queries_le {T₀ T K B_init : ℕ} (hT₀ : 1 ≤ T₀)
    (hK_le : restartCumSteps T₀ K ≤ T) :
    ((K + 2) * B_init : ℝ) ≤ (Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2) * (B_init : ℝ) := by
  have hlog := restart_epoch_count_le_logb hT₀ hK_le
  have hB_nn : (0 : ℝ) ≤ (B_init : ℝ) := Nat.cast_nonneg B_init
  calc
    ((K + 2) * B_init : ℝ) = ((K : ℝ) + 2) * (B_init : ℝ) := by ring
    _ ≤ (Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2) * (B_init : ℝ) :=
        mul_le_mul_of_nonneg_right hlog hB_nn

/-- **Doubling Restarts Proposition (`\label{prop:app:restart}`, `appendix_body.tex:2211-2218`)**:
for the last completed epoch `K` within `T ≥ T₀ ≥ 1` total steps,
1. `T_K > T / 4`,
2. `Φ(T_K) ≤ 4 * Φ(T)` (so any run bounded by `Φ(T_K)` satisfies `≤ 4 * Φ(T)`),
3. `K + 2 ≤ log₂(T / T₀) + 2` and `(K + 2) * B_init ≤ (log₂(T / T₀) + 2) * B_init`. -/
theorem restart_proposition {T₀ T K B_init : ℕ} {C₁ C₂ C₃ C₄ r θ cβ σg : ℝ}
    (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T)
    (hK_le : restartCumSteps T₀ K ≤ T) (hK_lt : T < restartCumSteps T₀ (K + 1))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hθ1 : θ ≤ 1) (hcβ : 0 < cβ) :
    (T : ℝ) / 4 < (restartEpochLen T₀ K : ℝ) ∧
      restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ≤
        4 * restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (T : ℝ) ∧
      (K : ℝ) + 2 ≤ Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2 ∧
      ((K + 2) * B_init : ℝ) ≤ (Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2) * (B_init : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le hT₀ hT)
  have hTK_gt := restartEpochLen_gt_div_four hT₀ hK_lt
  have hanti :
      restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ≤
        restartPhi C₁ C₂ C₃ C₄ r θ cβ σg ((T : ℝ) / 4) :=
    restartPhi_antitone hC₁ hC₂ hC₃ hC₄ hr0 hcβ (div_pos hT_pos (by norm_num)) hTK_gt.le
  have hdbl :
      restartPhi C₁ C₂ C₃ C₄ r θ cβ σg ((T : ℝ) / 4) ≤
        4 * restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (T : ℝ) :=
    restartPhi_doubling hC₁ hC₂ hC₃ hC₄ hr1 hθ1 hcβ hT_pos
  exact ⟨hTK_gt, hanti.trans hdbl, restart_epoch_count_le_logb hT₀ hK_le,
    restart_init_queries_le hT₀ hK_le⟩

/-- Existential unknown-horizon restart guarantee combining `exists_last_completed_epoch` with
`restart_proposition`. -/
theorem restart_unknown_horizon {T₀ T B_init : ℕ} {C₁ C₂ C₃ C₄ r θ cβ σg : ℝ}
    (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hθ1 : θ ≤ 1) (hcβ : 0 < cβ) :
    ∃ K : ℕ, restartCumSteps T₀ K ≤ T ∧ T < restartCumSteps T₀ (K + 1) ∧
      (T : ℝ) / 4 < (restartEpochLen T₀ K : ℝ) ∧
      restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ≤
        4 * restartPhi C₁ C₂ C₃ C₄ r θ cβ σg (T : ℝ) ∧
      (K : ℝ) + 2 ≤ Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2 ∧
      ((K + 2) * B_init : ℝ) ≤ (Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2) * (B_init : ℝ) := by
  obtain ⟨K, ⟨hK_le, hK_lt⟩, _⟩ := exists_last_completed_epoch hT₀ hT
  obtain ⟨h1, h2, h3, h4⟩ :=
    restart_proposition (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (C₄ := C₄) (r := r) (θ := θ) (cβ := cβ)
      (σg := σg) hT₀ hT hK_le hK_lt hC₁ hC₂ hC₃ hC₄ hr0 hr1 hθ1 hcβ
  exact ⟨K, hK_le, hK_lt, h1, h2, h3, h4⟩

end DoublingRestarts

end Papers.arxiv_2602_06824
