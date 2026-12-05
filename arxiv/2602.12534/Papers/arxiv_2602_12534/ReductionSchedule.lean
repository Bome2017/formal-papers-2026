module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.ReductionTheorem

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Parameter-Schedule Bounds for the Phase II Reduction (`thm:reduction`)

Explicit $\exp(\mathrm{poly}(\Lambda, M, 1/\rho, 1/\alpha)) \cdot \widetilde{O}(\dots)$ sample
complexity, $\varepsilon$-threshold, and runtime bounds for `algReduction` and `algReductionWork`
(`thm:reduction`, `main.tex` L1554--1615):

1. `olsWarmStartSampleSize_le_poly`: polynomial warm-start sample bound.
2. `psgdHorizon_le_exp_poly_clean`: $\exp(\mathrm{poly})$ horizon bound.
3. `psgdStepCap_le_poly`: polynomial per-step DGT19 work cap bound.
4. `reduction_parameter_estimation_schedule`: full explicit schedule guarantee for `thm:reduction`.

## Main declarations

- `Papers.«arxiv-2602.12534».reduction_parameter_estimation_schedule`

## Source correspondence

- `thm:reduction` (`main.tex` L1554--1615): `reduction_parameter_estimation_schedule`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

section ReductionSchedule

private lemma prod2_le_one_of_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : a * b ≤ 1 :=
  let _ := ha0
  (mul_le_of_le_one_left hb0 ha1).trans hb1

private lemma one_add_log_inv_le_two_div {α : ℝ} (hα0 : 0 < α) :
    1 + Real.log (1 / α) ≤ 2 / α := by
  have h2 : Real.log (1 / α) ≤ 1 / α - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hα0)
  have h3 : 1 / α ≤ 2 / α := div_le_div_of_nonneg_right (by norm_num) hα0.le
  linarith only [h2, h3]

private lemma param_combo_facts (d : ℕ) {α : ℝ} (Λ M : ℝ) {ρ σ μ_bd W_bd ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd)
    (hW0 : 0 ≤ W_bd) (hζ_pos : 0 < ζ) :
    1 ≤ max Λ 1 ∧ 1 ≤ max M 1 ∧ 0 < min ρ 1 ∧ min ρ 1 ≤ 1 ∧
      (1 : ℝ) ≤ (d : ℝ) + 1 ∧ 1 ≤ 1 + W_bd ∧ 1 ≤ σ + μ_bd ∧
      0 < min ζ 1 ∧ min ζ 1 ≤ 1 ∧ 0 ≤ Real.log (1 / α) ∧
      1 + Real.log (1 / α) ≤ 2 / α :=
  ⟨le_max_right Λ 1, le_max_right M 1, lt_min hρ0 zero_lt_one, min_le_right ρ 1,
    by linarith only [Nat.cast_nonneg (α := ℝ) d], by linarith only [hW0],
    by linarith only [hσ1, hμ0], lt_min hζ_pos zero_lt_one, min_le_right ζ 1,
    Real.log_nonneg ((one_le_div hα0).mpr hα1), one_add_log_inv_le_two_div hα0⟩

private lemma pow28_pack_le {Λ' M' ρ' α D1 W S_sm ζ1 : ℝ}
    (hΛ1 : 1 ≤ Λ') (hM1 : 1 ≤ M') (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD1 : 1 ≤ D1) (hW1 : 1 ≤ W) (hS1 : 1 ≤ S_sm)
    (hζ1_pos : 0 < ζ1) (hζ1_le1 : ζ1 ≤ 1) :
    (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) ≤
      (D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1)) ^ 28 := by
  have hU28 : (D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1)) ^ 28 =
      (D1 ^ 28 * W ^ 28 * S_sm ^ 28 * Λ' ^ 28 * M' ^ 28) /
        (ρ' ^ 28 * α ^ 28 * ζ1 ^ 28) := by ring
  have hΛ28 : Λ' ^ 20 ≤ Λ' ^ 28 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hM28 : M' ^ 4 ≤ M' ^ 28 := pow_le_pow_right₀ hM1 (by norm_num)
  have hD28 : D1 ≤ D1 ^ 28 := le_self_pow₀ hD1 (by norm_num)
  have hW28 : W ^ 2 ≤ W ^ 28 := pow_le_pow_right₀ hW1 (by norm_num)
  have hS28 : S_sm ^ 4 ≤ S_sm ^ 28 := pow_le_pow_right₀ hS1 (by norm_num)
  have hρ28 : ρ' ^ 28 ≤ ρ' ^ 24 := pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num)
  have hα28 : α ^ 28 ≤ α ^ 16 := pow_le_pow_of_le_one hα0.le hα1 (by norm_num)
  have hζ28 : ζ1 ^ 28 ≤ ζ1 ^ 2 := pow_le_pow_of_le_one hζ1_pos.le hζ1_le1 (by norm_num)
  rw [show (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) =
      (D1 * W ^ 2 * S_sm ^ 4 * Λ' ^ 20 * M' ^ 4) / (ρ' ^ 24 * α ^ 16 * ζ1 ^ 2) by ring, hU28]
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

private lemma one_le_log_combo {d : ℕ} {α Λ M ρ σ μ_bd W_bd ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ_pos : 0 < ζ) :
    let Λ' := max Λ 1; let M' := max M 1; let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1; let S_sm := σ + μ_bd; let W := 1 + W_bd; let ζ1 := min ζ 1
    1 ≤ D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1) := by
  intro Λ' M' ρ' D1 S_sm W ζ1
  obtain ⟨hΛ1, hM1, hρ'0, hρ'1, hD1, hW1, hS1, hζ1_pos, hζ1_le1, _, _⟩ :=
    param_combo_facts d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  refine (one_le_div (by positivity)).mpr ?_
  have hnum : 1 ≤ D1 * W * S_sm * Λ' * M' := by
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ D1 * W * S_sm * Λ' * M' := by gcongr
  have hden : ρ' * α * ζ1 ≤ 1 :=
    prod2_le_one_of_le_one (mul_nonneg hρ'0.le hα0.le)
      (prod2_le_one_of_le_one hρ'0.le hρ'1 hα0.le hα1) hζ1_pos.le hζ1_le1
  exact hden.trans hnum

private lemma olsWarmStartSampleSize_le_poly (d : ℕ) {α Λ M ρ σ μ_bd W_bd ζ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ_pos : 0 < ζ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) :
    let Λ' := max Λ 1; let M' := max M 1; let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1; let S_sm := σ + μ_bd; let W := 1 + W_bd; let ζ1 := min ζ 1
    let Lδ := 1 + Real.log (2 / δ)
    let Llog := 1 + Real.log (D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1))
    (olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2) : ℝ) ≤
      10 ^ 13 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
  intro Λ' M' ρ' D1 S_sm W ζ1 Lδ Llog
  obtain ⟨hΛ1, hM1, hρ'0, hρ'1, hD1, hW1, hS1, hζ1_pos, hζ1_le1, h1α, h1_α⟩ :=
    param_combo_facts d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  set U := D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1)
  have hU1 : 1 ≤ U := one_le_log_combo hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  have hLlog1 : 1 ≤ Llog := by
    dsimp [Llog]; change 1 ≤ 1 + Real.log U; linarith only [Real.log_nonneg hU1]
  have h2δ0 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ_lt1]))
  have hLδ1 : 1 ≤ Lδ := by dsimp [Lδ]; linarith only [h2δ0]
  have h2α_ge1 : 1 ≤ 2 / α := (one_le_div hα0).mpr (by linarith only [hα1])
  have hK_le : 48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2) ≤
      96 * W * S_sm ^ 2 / α := by
    have hss : σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2 ≤ S_sm ^ 2 * (2 / α) := by
      have h1 : σ ^ 2 * (1 + Real.log (1 / α)) ≤ σ ^ 2 * (2 / α) := by gcongr
      have h2 : μ_bd ^ 2 ≤ μ_bd ^ 2 * (2 / α) := le_mul_of_one_le_right (sq_nonneg _) h2α_ge1
      have h3 : σ ^ 2 + μ_bd ^ 2 ≤ S_sm ^ 2 := by dsimp [S_sm]; nlinarith [hσ1, hμ0]
      calc _ ≤ (σ ^ 2 + μ_bd ^ 2) * (2 / α) := by linarith only [h1, h2]
        _ ≤ S_sm ^ 2 * (2 / α) := by gcongr
    calc _ ≤ 48 * W * (S_sm ^ 2 * (2 / α)) := by gcongr
      _ = 96 * W * S_sm ^ 2 / α := by ring
  have hKmat_le : 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2 ≤ 8 * S_sm ^ 2 / α := by
    have hsq : Real.sqrt (1 + Real.log (1 / α)) ≤ Real.sqrt (2 / α) := Real.sqrt_le_sqrt h1_α
    have h1rt : 1 ≤ Real.sqrt (2 / α) := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h2α_ge1)
    have h1 : σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd ≤ S_sm * Real.sqrt (2 / α) := by
      dsimp [S_sm]; nlinarith [hσ1, hμ0, h1rt, hsq]
    calc _ ≤ 4 * (S_sm * Real.sqrt (2 / α)) ^ 2 := by gcongr
      _ = 4 * S_sm ^ 2 * (Real.sqrt (2 / α)) ^ 2 := by ring
      _ = 4 * S_sm ^ 2 * (2 / α) := by rw [Real.sq_sqrt (by positivity)]
      _ = 8 * S_sm ^ 2 / α := by ring
  have hW2 : W ≤ W ^ 2 := le_self_pow₀ hW1 (by norm_num)
  have hS4 : S_sm ^ 2 ≤ S_sm ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hnVec_le :
      ((48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2))) ^ 2 *
          (d : ℝ) / (ρ' ^ 2) ^ 2 +
        48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)) * Real.sqrt d /
          ρ' ^ 2) * Real.log (2 * max (d : ℝ) 1 / ((δ / 2) / 2)) ≤
        10 ^ 12 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
    have hd1 : (d : ℝ) ≤ D1 := by dsimp [D1]; linarith only
    have hsd : Real.sqrt d ≤ D1 :=
      (Real.sqrt_le_sqrt hd1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    have hmaxd : max (d : ℝ) 1 ≤ D1 := max_le hd1 hD1
    have hmaxd_pos : (0 : ℝ) < max (d : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hlog_d_le : Real.log (2 * max (d : ℝ) 1 / ((δ / 2) / 2)) ≤ 2 * Llog * Lδ := by
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; linarith only [Real.log_two_lt_d9]
      have hden_le1 : ρ' * α * ζ1 ≤ 1 :=
        prod2_le_one_of_le_one (mul_nonneg hρ'0.le hα0.le)
          (prod2_le_one_of_le_one hρ'0.le hρ'1 hα0.le hα1) hζ1_pos.le hζ1_le1
      have hlogd : Real.log (max (d : ℝ) 1) ≤ Real.log U := Real.log_le_log hmaxd_pos <|
        hmaxd.trans <| (le_div_iff₀ (by positivity)).mpr <|
          (mul_le_of_le_one_right (zero_le_one.trans hD1) hden_le1).trans
          (by calc D1 = D1 * 1 * 1 * 1 * 1 := by ring
                _ ≤ D1 * W * S_sm * Λ' * M' := by gcongr)
      rw [show 2 * max (d : ℝ) 1 / ((δ / 2) / 2) = max (d : ℝ) 1 * (4 * (2 / δ)) by ring,
        Real.log_mul hmaxd_pos.ne' (by positivity),
        Real.log_mul (by norm_num) (div_pos two_pos hδ_pos).ne']
      have hld : 0 ≤ Real.log (max (d : ℝ) 1) := Real.log_nonneg (le_max_right _ 1)
      dsimp [Llog, Lδ]
      change Real.log (max (d : ℝ) 1) + (Real.log 4 + Real.log (2 / δ)) ≤
        2 * (1 + Real.log U) * (1 + Real.log (2 / δ))
      nlinarith only [h2δ0, hld, hlog4, hlogd]
    have hterm0 : (48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2))) ^ 2 *
        (d : ℝ) / (ρ' ^ 2) ^ 2 +
        48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)) * Real.sqrt d /
          ρ' ^ 2 ≤ 10 ^ 8 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) := by
      have hdiv1 : 1 / (ρ' ^ 4 * α ^ 2) ≤ 1 / (ρ' ^ 8 * α ^ 2) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
            (by positivity))
      have hdiv2 : 1 / (ρ' ^ 2 * α) ≤ 1 / (ρ' ^ 8 * α ^ 2) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
            ((pow_le_pow_of_le_one hα0.le hα1 (by norm_num : 1 ≤ 2)).trans_eq (pow_one α))
            (by positivity) (by positivity))
      calc _ ≤ (48 * (96 * W * S_sm ^ 2 / α)) ^ 2 * D1 / (ρ' ^ 2) ^ 2 +
              48 * (96 * W * S_sm ^ 2 / α) * D1 / ρ' ^ 2 := by gcongr
        _ = 21233664 * (1 / (ρ' ^ 4 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) +
              4608 * (1 / (ρ' ^ 2 * α)) * (D1 * W * S_sm ^ 2) := by ring
        _ ≤ 21233664 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) +
              4608 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) := by gcongr
        _ ≤ 10 ^ 8 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) := by
            have := show (0 : ℝ) ≤ (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) by positivity
            linarith only [this]
    have hlog_nn : 0 ≤ Real.log (2 * max (d : ℝ) 1 / ((δ / 2) / 2)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr
        (by have := le_max_right (d : ℝ) 1; linarith only [hδ_lt1, this]))
    calc _ ≤ (10 ^ 8 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4)) * (2 * Llog * Lδ) :=
          mul_le_mul hterm0 hlog_d_le hlog_nn (by positivity)
      _ ≤ 10 ^ 12 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
          have := show (0 : ℝ) ≤ (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ by
            positivity
          linarith only [this]
  have hnMat_le :
      ((96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2)) ^ 2 /
          (ρ' ^ 2 / (2 * (1 + W_bd))) ^ 2 +
        96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2) /
          (ρ' ^ 2 / (2 * (1 + W_bd)))) *
          ((d : ℝ) * Real.log 81 + Real.log (2 / ((δ / 2) / 2))) ≤
        10 ^ 12 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
    have h81 : Real.log 81 ≤ 5 := by
      have h1 := Real.log_le_log (by norm_num) (by norm_num : (81 : ℝ) ≤ 2 ^ 7)
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, Real.log_two_lt_d9]
    have h4l : Real.log (2 / ((δ / 2) / 2)) ≤ 2 * Lδ := by
      have h1 := Real.log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 2 ^ 2)
      rw [Real.log_pow] at h1; push_cast at h1
      have hlog4 : Real.log 4 ≤ 2 := by linarith only [h1, Real.log_two_lt_d9]
      rw [show 2 / ((δ / 2) / 2) = 4 * (2 / δ) by ring,
        Real.log_mul (by norm_num) (div_pos two_pos hδ_pos).ne']
      dsimp [Lδ]; linarith only [hlog4, h2δ0]
    have hlog_mat_le : (d : ℝ) * Real.log 81 + Real.log (2 / ((δ / 2) / 2)) ≤ 7 * D1 * Lδ := by
      have hd1 : (d : ℝ) ≤ D1 := by dsimp [D1]; linarith only
      have hdx : (d : ℝ) * Real.log 81 ≤ D1 * 5 :=
        mul_le_mul hd1 h81 (Real.log_nonneg (by norm_num)) (by positivity)
      have h5 : 5 * D1 ≤ 5 * D1 * Lδ := le_mul_of_one_le_right (by positivity) hLδ1
      have h2 : 2 * Lδ ≤ 2 * D1 * Lδ := by
        calc 2 * Lδ = 2 * 1 * Lδ := by ring
          _ ≤ 2 * D1 * Lδ := by gcongr
      linarith only [hdx, h4l, h5, h2]
    have hlog_mat_nn : 0 ≤ (d : ℝ) * Real.log 81 + Real.log (2 / ((δ / 2) / 2)) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num)))
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hδ_lt1])))
    have hdiv2 : 1 / (ρ' ^ 2 * α) ≤ 1 / (ρ' ^ 8 * α ^ 2) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
          ((pow_le_pow_of_le_one hα0.le hα1 (by norm_num : 1 ≤ 2)).trans_eq (pow_one α))
          (by positivity) (by positivity))
    have hterm0 :
        (96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2)) ^ 2 /
            (ρ' ^ 2 / (2 * (1 + W_bd))) ^ 2 +
          96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2) /
            (ρ' ^ 2 / (2 * (1 + W_bd))) ≤
        10 ^ 7 * (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4) := by
      have hW_ne : (2 * W) ≠ 0 := (by positivity)
      calc _ ≤ (96 * (8 * S_sm ^ 2 / α)) ^ 2 / (ρ' ^ 2 / (2 * W)) ^ 2 +
              96 * (8 * S_sm ^ 2 / α) / (ρ' ^ 2 / (2 * W)) := by gcongr
        _ = 2359296 * (1 / (ρ' ^ 4 * α ^ 2)) * (W ^ 2 * S_sm ^ 4) +
              1536 * (1 / (ρ' ^ 2 * α)) * (W * S_sm ^ 2) := by
            field_simp [hρ'0.ne', hα0.ne', hW_ne]; ring
        _ ≤ 2359296 * (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4) +
              1536 * (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4) := by
            have hdiv4 : 1 / (ρ' ^ 4 * α ^ 2) ≤ 1 / (ρ' ^ 8 * α ^ 2) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
                  (by positivity))
            gcongr
        _ ≤ 10 ^ 7 * (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4) := by
            have := show (0 : ℝ) ≤ (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4) by positivity
            linarith only [this]
    have hLlog_mul : 7 * D1 * Lδ ≤ 7 * D1 * Lδ * Llog :=
      le_mul_of_one_le_right (by positivity) hLlog1
    calc _ ≤ (10 ^ 7 * (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4)) * (7 * D1 * Lδ) :=
          mul_le_mul hterm0 hlog_mat_le hlog_mat_nn (by positivity)
      _ ≤ (10 ^ 7 * (1 / (ρ' ^ 8 * α ^ 2)) * (W ^ 2 * S_sm ^ 4)) * (7 * D1 * Lδ * Llog) :=
          mul_le_mul_of_nonneg_left hLlog_mul (by positivity)
      _ ≤ 10 ^ 12 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
          have := show (0 : ℝ) ≤ (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ by
            positivity
          linarith only [this]
  have h1_le : (1 : ℝ) ≤ (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
    have hdiv1 : 1 ≤ 1 / (ρ' ^ 8 * α ^ 2) := (one_le_div (by positivity)).mpr
      (prod2_le_one_of_le_one (pow_nonneg hρ'0.le 8) (pow_le_one₀ hρ'0.le hρ'1)
        (pow_nonneg hα0.le 2) (pow_le_one₀ hα0.le hα1))
    calc (1 : ℝ) = 1 * (1 * 1 ^ 2 * 1 ^ 4) * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  rw [olsWarmStartSampleSize_def, Nat.cast_add, Nat.cast_one]
  set M_sz := max
    (((48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2))) ^ 2 *
        (d : ℝ) / (ρ' ^ 2) ^ 2 +
      48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)) * Real.sqrt d /
        ρ' ^ 2) * Real.log (2 * max (d : ℝ) 1 / ((δ / 2) / 2)))
    (((96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2)) ^ 2 /
        (ρ' ^ 2 / (2 * (1 + W_bd))) ^ 2 +
      96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2) /
        (ρ' ^ 2 / (2 * (1 + W_bd)))) *
      ((d : ℝ) * Real.log 81 + Real.log (2 / ((δ / 2) / 2))))
  have hM_nn : 0 ≤ M_sz := le_max_of_le_left (mul_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by have := le_max_right (d : ℝ) 1; linarith only [hδ_lt1, this]))))
  have hceil : (Nat.ceil M_sz : ℝ) < M_sz + 1 := Nat.ceil_lt_add_one hM_nn
  have hM_le : M_sz ≤ 10 ^ 12 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ :=
    max_le hnVec_le hnMat_le
  linarith only [hceil, hM_le, h1_le]

private lemma psgdHorizon_le_exp_poly_clean (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ_pos : 0 < ζ) :
    let Λ' := max Λ 1; let M' := max M 1; let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1; let S_sm := σ + μ_bd; let W := 1 + W_bd; let ζ1 := min ζ 1
    let X_exp := M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)
    let Llog := 1 + Real.log (D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1))
    (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ : ℝ) ≤
      10 ^ 20 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
        (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := by
  intro Λ' M' ρ' D1 S_sm W ζ1 X_exp Llog
  obtain ⟨hΛ1, hM1, hρ'0, hρ'1, hD1, hW1, hS1, hζ1_pos, hζ1_le1, h1α, h1_α⟩ :=
    param_combo_facts d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  have hζ1_le : ζ1 ≤ ζ := min_le_left ζ 1
  set U := D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1)
  have hU1 : 1 ≤ U := one_le_log_combo hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  have hLlog1 : 1 ≤ Llog := by
    dsimp [Llog]; change 1 ≤ 1 + Real.log U; linarith only [Real.log_nonneg hU1]
  set κ := psgdLocalSCModulus α Λ' M' ρ'
  have hκ_pos : 0 < κ := psgdLocalSCModulus_pos M' hα0 (zero_lt_one.trans_le hΛ1) hρ'0
  have he4 : Real.exp 4 ≤ 64 := by
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.72 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 4
      _ ≤ 64 := by norm_num
  have hκ_inv : 1 / κ = 24 * Real.exp 4 * (Λ' ^ 8 / (α ^ 5 * ρ' ^ 10)) *
      Real.exp (1440 * X_exp) := by
    dsimp [κ, X_exp]; rw [psgdLocalSCModulus_def, Real.exp_neg, Real.exp_neg]
    have h4 : Real.exp 4 ≠ 0 := (Real.exp_pos 4).ne'
    have hex : Real.exp (1440 * (M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hα0.ne', hρ'0.ne', (zero_lt_one.trans_le hΛ1).ne', h4, hex]
  have hexp_sq : (Real.exp (1440 * X_exp)) ^ 2 = Real.exp (2880 * X_exp) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hκinv_le1 : 1 / κ ≤ 1536 * (Λ' ^ 8 / (α ^ 5 * ρ' ^ 10)) * Real.exp (1440 * X_exp) := by
    rw [hκ_inv]
    calc _ ≤ 24 * 64 * (Λ' ^ 8 / (α ^ 5 * ρ' ^ 10)) * Real.exp (1440 * X_exp) := by gcongr
      _ = _ := by ring
  have hκinv_le2 : 1 / κ ^ 2 ≤
      1536 ^ 2 * (Λ' ^ 16 / (α ^ 10 * ρ' ^ 20)) * Real.exp (2880 * X_exp) := by
    rw [show 1 / κ ^ 2 = (1 / κ) ^ 2 by ring]
    calc _ ≤ (1536 * (Λ' ^ 8 / (α ^ 5 * ρ' ^ 10)) * Real.exp (1440 * X_exp)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hκinv_le1 2
      _ = _ := by
          rw [mul_pow, mul_pow, div_pow, mul_pow, hexp_sq, ← pow_mul, ← pow_mul, ← pow_mul]
  have hμg2_le : psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd ≤
      180000 * (Λ' ^ 4 * M' ^ 4 / (ρ' ^ 4 * α ^ 5)) * (D1 * W ^ 2 * S_sm ^ 4) := by
    rw [psgdSecondMomentSq_def]; dsimp only
    calc _ ≤ 45000 * D1 * W ^ 2 * (2 / α) ^ 2 * S_sm ^ 4 * Λ' ^ 4 * M' ^ 4 /
            (ρ' ^ 4 * α ^ 3) := by gcongr
      _ = _ := by ring
  have hbase := @psgdHorizon_le_exp_poly d α Λ M ρ σ μ_bd W_bd ζ hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  dsimp only at hbase
  set μ_g2 := psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd
  set B := max (3000 * μ_g2 / (κ ^ 2 * ζ ^ 2)) 1
  have hμ0_g2 : 0 ≤ μ_g2 :=
    (by norm_num : (0 : ℝ) ≤ 45000).trans (psgdSecondMomentSq_ge_one d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0)
  have hζsq : ζ1 ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ hζ1_pos.le hζ1_le 2
  have h1p : 1 ≤ Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16) := (one_le_div (by positivity)).mpr
    ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 24) (pow_le_one₀ hρ'0.le hρ'1)
      (pow_nonneg hα0.le 16) (pow_le_one₀ hα0.le hα1)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) (one_le_pow₀ hM1)))
  have h1q : 1 ≤ D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2 := (one_le_div (by positivity)).mpr
    ((pow_le_one₀ hζ1_pos.le hζ1_le1).trans
      (by calc (1 : ℝ) = 1 * 1 ^ 2 * 1 ^ 4 := by norm_num
        _ ≤ D1 * W ^ 2 * S_sm ^ 4 := by gcongr))
  have hB_le : B ≤ 10 ^ 16 * Real.exp (2880 * X_exp) *
      (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) := by
    refine max_le ?_ ?_
    · have hα15 : 1 / α ^ 15 ≤ 1 / α ^ 16 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hα0.le hα1 (by norm_num))
      calc 3000 * μ_g2 / (κ ^ 2 * ζ ^ 2) = 3000 * μ_g2 * (1 / κ ^ 2) * (1 / ζ ^ 2) := by ring
        _ ≤ 3000 * (180000 * (Λ' ^ 4 * M' ^ 4 / (ρ' ^ 4 * α ^ 5)) * (D1 * W ^ 2 * S_sm ^ 4)) *
              (1536 ^ 2 * (Λ' ^ 16 / (α ^ 10 * ρ' ^ 20)) * Real.exp (2880 * X_exp)) *
              (1 / ζ1 ^ 2) := by gcongr
        _ = 1274019840000000 * Real.exp (2880 * X_exp) *
              (Λ' ^ 20 * M' ^ 4 / ρ' ^ 24) * (1 / α ^ 15) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) := by
            ring
        _ ≤ 10 ^ 16 * Real.exp (2880 * X_exp) *
              (Λ' ^ 20 * M' ^ 4 / ρ' ^ 24) * (1 / α ^ 16) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) := by
            gcongr; norm_num
        _ = 10 ^ 16 * Real.exp (2880 * X_exp) *
              (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) := by
            ring
    · have h1e : 1 ≤ Real.exp (2880 * X_exp) := Real.one_le_exp (by positivity)
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr; norm_num
  have hU_pow28 : (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
      (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) ≤ U ^ 28 :=
    pow28_pack_le hΛ1 hM1 hρ'0 hρ'1 hα0 hα1 hD1 hW1 hS1 hζ1_pos hζ1_le1
  have hlog4B : 1 + Real.log (4 * B) ≤ 50 * Llog + 144 * Real.exp (20 * X_exp) := by
    have h4B : 4 * B ≤ (2 ^ 56 : ℝ) * Real.exp (2880 * X_exp) * U ^ 28 := by
      calc 4 * B ≤ 4 * (10 ^ 16 * Real.exp (2880 * X_exp) *
              ((Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2))) := by
            linarith only [hB_le]
        _ = (4 * 10 ^ 16 : ℝ) * Real.exp (2880 * X_exp) *
              ((Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2)) := by
            ring
        _ ≤ (2 ^ 56 : ℝ) * Real.exp (2880 * X_exp) * U ^ 28 := by gcongr; norm_num
    have hlog_bd := Real.log_le_log (by positivity) h4B
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
      at hlog_bd
    have hlog56 : (56 : ℝ) * Real.log 2 ≤ 40 := by linarith only [Real.log_two_lt_d9]
    have hlin : 2880 * X_exp ≤ 144 * Real.exp (20 * X_exp) := by
      have := Real.add_one_le_exp (20 * X_exp); linarith only [this]
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    dsimp [Llog]; change 1 + Real.log (4 * B) ≤ 50 * (1 + Real.log U) + 144 * Real.exp (20 * X_exp)
    rw [Real.log_mul (by norm_num) hB_pos.ne']
    push_cast at hlog_bd; linarith only [hlog_bd, hlog56, hlin, Real.log_nonneg hU1]
  have hX_nn : 0 ≤ X_exp := by positivity
  have h1_ex29 : 1 ≤ Real.exp (2900 * X_exp) := Real.one_le_exp (by positivity)
  have h1_ex28 : Real.exp (2880 * X_exp) ≤ Real.exp (2900 * X_exp) :=
    Real.exp_le_exp.mpr (by linarith only [hX_nn])
  have hT_term1 : 288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2) * μ_g2 ≤
      10 ^ 15 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
        (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := by
    have hΛ13 : Λ' ^ 13 ≤ Λ' ^ 20 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hρ16 : 1 / ρ' ^ 16 ≤ 1 / ρ' ^ 24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
    have hα11 : 1 / α ^ 11 ≤ 1 / α ^ 16 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hα0.le hα1 (by norm_num))
    calc 288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2) * μ_g2
        = 288000 * (Λ' / (ρ' ^ 2 * α)) * (1 / κ) * (1 / ζ ^ 2) * μ_g2 := by ring
      _ ≤ 288000 * (Λ' / (ρ' ^ 2 * α)) *
            (1536 * (Λ' ^ 8 / (α ^ 5 * ρ' ^ 10)) * Real.exp (1440 * X_exp)) * (1 / ζ1 ^ 2) *
            (180000 * (Λ' ^ 4 * M' ^ 4 / (ρ' ^ 4 * α ^ 5)) * (D1 * W ^ 2 * S_sm ^ 4)) := by gcongr
      _ = 79626240000000 * Real.exp (1440 * X_exp) *
            (Λ' ^ 13 * M' ^ 4 * (1 / ρ' ^ 16) * (1 / α ^ 11)) *
            (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) := by ring
      _ ≤ 10 ^ 15 * Real.exp (2900 * X_exp) *
            (Λ' ^ 20 * M' ^ 4 * (1 / ρ' ^ 24) * (1 / α ^ 16)) *
            (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := by
          have hex14 : Real.exp (1440 * X_exp) ≤ Real.exp (2900 * X_exp) :=
            Real.exp_le_exp.mpr (by linarith only [hX_nn])
          calc _ ≤ 10 ^ 15 * Real.exp (2900 * X_exp) *
                  (Λ' ^ 20 * M' ^ 4 * (1 / ρ' ^ 24) * (1 / α ^ 16)) *
                  (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) := by gcongr; norm_num
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hLlog1
      _ = _ := by ring
  have hT_term2 : 4 * B * (1 + Real.log (4 * B)) ≤
      8 * 10 ^ 18 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
        (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := by
    have hexp_add : Real.exp (2880 * X_exp) * Real.exp (20 * X_exp) = Real.exp (2900 * X_exp) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmult : Real.exp (2880 * X_exp) * (50 * Llog + 144 * Real.exp (20 * X_exp)) ≤
        194 * Real.exp (2900 * X_exp) * Llog := by
      have ha : Real.exp (2880 * X_exp) * (50 * Llog) ≤ 50 * Real.exp (2900 * X_exp) * Llog := by
        nlinarith only [h1_ex28, hLlog1, Real.exp_pos (2880 * X_exp)]
      have hb : Real.exp (2880 * X_exp) * (144 * Real.exp (20 * X_exp)) ≤
          144 * Real.exp (2900 * X_exp) * Llog := by
        rw [show Real.exp (2880 * X_exp) * (144 * Real.exp (20 * X_exp)) =
            144 * Real.exp (2900 * X_exp) by rw [← hexp_add]; ring]
        exact le_mul_of_one_le_right (by positivity) hLlog1
      linarith only [ha, hb]
    have hlog4B_nn : 0 ≤ 1 + Real.log (4 * B) := by
      have hB1' : (1 : ℝ) ≤ B := le_max_right (3000 * μ_g2 / (κ ^ 2 * ζ ^ 2)) 1
      linarith only [Real.log_nonneg (by linarith only [hB1'] : (1 : ℝ) ≤ 4 * B)]
    calc 4 * B * (1 + Real.log (4 * B))
        ≤ 4 * (10 ^ 16 * Real.exp (2880 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
            (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2)) * (50 * Llog + 144 * Real.exp (20 * X_exp)) := by
          gcongr
      _ = 4 * 10 ^ 16 * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
            (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) *
            (Real.exp (2880 * X_exp) * (50 * Llog + 144 * Real.exp (20 * X_exp))) := by ring
      _ ≤ 4 * 10 ^ 16 * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
            (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * (194 * Real.exp (2900 * X_exp) * Llog) := by gcongr
      _ ≤ _ := by
          have := show (0 : ℝ) ≤ Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
            (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog by positivity
          linarith only [this]
  have h2_le : (2 : ℝ) ≤ 2 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
      (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := by
    calc (2 : ℝ) = 2 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hcore_nn : 0 ≤ Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
      (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := by positivity
  linarith only [hbase, hT_term1, hT_term2, h2_le, hcore_nn]

private lemma log_four_div_eta_le {K T : ℝ} {δ η X_exp U Llog Lδ p28 : ℝ}
    (hδ_pos : 0 < δ) (hKT1 : 1 ≤ K * T) (hη : η = (δ / 4) / (K * T))
    (hU1 : 1 ≤ U) (hLlog1 : 1 ≤ Llog) (hLδ1 : 1 ≤ Lδ)
    (hUL : Real.log U ≤ Llog) (h2δ : Real.log (2 / δ) ≤ Lδ)
    (hK_le : K ≤ 600 * Lδ) (hp28 : p28 ≤ U ^ 28)
    (hT_le : T ≤ 10 ^ 20 * Real.exp (2900 * X_exp) * p28 * Llog) (hK0 : 0 ≤ K) :
    Real.log (4 / η) ≤ 65 + 2900 * X_exp + 29 * Llog + 2 * Lδ := by
  have hLδ_pos : 0 < Lδ := zero_lt_one.trans_le hLδ1
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hT_nn : 0 ≤ T := by
    by_cases hT0 : 0 ≤ T
    · exact hT0
    · have := mul_nonpos_of_nonneg_of_nonpos hK0 (le_of_not_ge hT0)
      linarith only [hKT1, this]
  have hKT_le : K * T ≤ 10 ^ 24 * Real.exp (2900 * X_exp) * U ^ 28 * Llog * Lδ := by
    have hT_u : T ≤ 10 ^ 20 * Real.exp (2900 * X_exp) * U ^ 28 * Llog :=
      hT_le.trans (by gcongr)
    calc K * T ≤ (600 * Lδ) * (10 ^ 20 * Real.exp (2900 * X_exp) * U ^ 28 * Llog) :=
          mul_le_mul hK_le hT_u hT_nn (by positivity)
      _ = 600 * 10 ^ 20 * Real.exp (2900 * X_exp) * U ^ 28 * Llog * Lδ := by ring
      _ ≤ 10 ^ 24 * Real.exp (2900 * X_exp) * U ^ 28 * Llog * Lδ := by
          have hpos : 0 ≤ Real.exp (2900 * X_exp) * U ^ 28 * Llog * Lδ := by positivity
          linarith only [hpos]
  have h4η_le : 4 / η ≤ (2 ^ 85 : ℝ) * Real.exp (2900 * X_exp) * U ^ 28 * Llog * (2 / δ) * Lδ := by
    have h4η_eq : 4 / η = 8 * K * T * (2 / δ) := by
      rw [hη]; field_simp [hδ_pos.ne', (zero_lt_one.trans_le hKT1).ne']; ring
    rw [h4η_eq]
    have hpos : 0 ≤ Real.exp (2900 * X_exp) * U ^ 28 * Llog * (2 / δ) * Lδ := by positivity
    calc 8 * K * T * (2 / δ)
        = 8 * (K * T) * (2 / δ) := by ring
      _ ≤ 8 * (10 ^ 24 * Real.exp (2900 * X_exp) * U ^ 28 * Llog * Lδ) * (2 / δ) := by gcongr
      _ = (8 * 10 ^ 24 : ℝ) * (Real.exp (2900 * X_exp) * U ^ 28 * Llog * (2 / δ) * Lδ) := by ring
      _ ≤ (2 ^ 85 : ℝ) * (Real.exp (2900 * X_exp) * U ^ 28 * Llog * (2 / δ) * Lδ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = (2 ^ 85 : ℝ) * Real.exp (2900 * X_exp) * U ^ 28 * Llog * (2 / δ) * Lδ := by ring
  have h4η_pos : 0 < 4 / η := by rw [hη]; positivity
  have hl1 := Real.log_le_log h4η_pos h4η_le
  rw [Real.log_mul (by positivity) hLδ_pos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at hl1
  simp only [Real.log_pow] at hl1
  have hlog85 : (85 : ℝ) * Real.log 2 ≤ 65 := by linarith only [Real.log_two_lt_d9]
  have hlLlog : Real.log Llog ≤ Llog := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hLlog1)]
  have hlLδ : Real.log Lδ ≤ Lδ := by linarith only [Real.log_le_sub_one_of_pos hLδ_pos]
  push_cast at hl1; linarith only [hl1, hlog85, hlLlog, hlLδ, h2δ, hUL]

private lemma psgdStepCap_core_le {d : ℕ}
    {α Λ' ρ' D1 S_sm W W_bd X_exp Llog Lδ q_v K_sg_v log4η : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hΛ1 : 1 ≤ Λ') (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hD1 : (d : ℝ) ≤ D1) (hD1_ge : 1 ≤ D1) (hW0 : 0 ≤ W_bd) (hW_eq : W = 1 + W_bd)
    (hS1 : 1 ≤ S_sm) (hX0 : 0 ≤ X_exp) (hLlog1 : 1 ≤ Llog) (hLδ1 : 1 ≤ Lδ)
    (hq_nn : 0 ≤ q_v) (hq_le : q_v ≤ 600 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)))
    (hKsg_nn : 0 ≤ K_sg_v) (hKsg_le : K_sg_v ≤ 4 * S_sm * Λ' / α)
    (hlog4η_nn : 0 ≤ log4η) (hlog4η : log4η ≤ 65 + 2900 * X_exp + 29 * Llog + 2 * Lδ) :
    4 + 2 * q_v + 32 * (W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) *
        K_sg_v ^ 2 * (2 * (d : ℝ) + q_v + log4η) ≤
      5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
  have hW1 : 1 ≤ W := by linarith only [hW0, hW_eq]
  have hW_bd_sq : W_bd ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hW0 (by linarith only [hW_eq]) 2
  have hB_big : 1 ≤ 100 + 3000 * X_exp + 30 * Llog + Lδ := by linarith only [hX0, hLlog1, hLδ1]
  have hWΛ : W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2) ≤
      145 * W ^ 2 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2) := by
    have h1 : 1 ≤ Λ' ^ 2 / (ρ' ^ 4 * α ^ 2) := (one_le_div (by positivity)).mpr
      ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 4) (pow_le_one₀ hρ'0.le hρ'1)
        (pow_nonneg hα0.le 2) (pow_le_one₀ hα0.le hα1)).trans (one_le_pow₀ hΛ1))
    calc W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)
        ≤ W ^ 2 * (Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) + 144 * W ^ 2 * (Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) := by
          refine add_le_add (hW_bd_sq.trans (le_mul_of_one_le_right (sq_nonneg W) h1)) ?_
          calc 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2) = 144 * (1 * (Λ' ^ 2 / (ρ' ^ 4 * α ^ 2))) := by
                ring
            _ ≤ 144 * (W ^ 2 * (Λ' ^ 2 / (ρ' ^ 4 * α ^ 2))) := by gcongr; exact one_le_pow₀ hW1
            _ = _ := by ring
      _ = 145 * W ^ 2 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2) := by ring
  have hA4 : 1 ≤ Λ' ^ 4 / (ρ' ^ 4 * α ^ 5) := (one_le_div (by positivity)).mpr
    ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 4) (pow_le_one₀ hρ'0.le hρ'1)
      (pow_nonneg hα0.le 5) (pow_le_one₀ hα0.le hα1)).trans (one_le_pow₀ hΛ1))
  have htail_le : 2 * (d : ℝ) + q_v + log4η ≤
      604 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 * (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
    have h2d : 2 * (d : ℝ) ≤ 2 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
      calc 2 * (d : ℝ) ≤ 2 * D1 := by linarith only [hD1]
        _ = 2 * 1 * D1 * 1 := by ring
        _ ≤ 2 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 *
            (100 + 3000 * X_exp + 30 * Llog + Lδ) := by gcongr
    have hq' : q_v ≤ 600 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) :=
      (hq_le.trans (le_mul_of_one_le_right (by positivity) hD1_ge)).trans
        (le_mul_of_one_le_right (by positivity) hB_big)
    have hl : log4η ≤ 2 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
      calc log4η ≤ 2 * 1 * 1 * (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
            linarith only [hlog4η, hX0, hLlog1, hLδ1]
        _ ≤ 2 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 *
            (100 + 3000 * X_exp + 30 * Llog + Lδ) := by gcongr
    linarith only [h2d, hq', hl]
  have htail_nn : 0 ≤ 2 * (d : ℝ) + q_v + log4η := by positivity
  have hmain_term : 32 * (W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) *
      K_sg_v ^ 2 * (2 * (d : ℝ) + q_v + log4η) ≤
      45000000 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
    calc _ ≤ 32 * (145 * W ^ 2 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) * (4 * S_sm * Λ' / α) ^ 2 *
            (604 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) * D1 *
              (100 + 3000 * X_exp + 30 * Llog + Lδ)) := by gcongr
      _ = 44840960 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
            (100 + 3000 * X_exp + 30 * Llog + Lδ) := by ring
      _ ≤ _ := by
          have := show (0 : ℝ) ≤ (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
            (100 + 3000 * X_exp + 30 * Llog + Lδ) by positivity
          linarith only [this]
  have hΛ48 : Λ' ^ 4 / (ρ' ^ 4 * α ^ 5) ≤ Λ' ^ 8 / (ρ' ^ 8 * α ^ 9) :=
    div_le_div₀ (by positivity) (pow_le_pow_right₀ hΛ1 (by norm_num)) (by positivity)
      (mul_le_mul (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
        (pow_le_pow_of_le_one hα0.le hα1 (by norm_num)) (by positivity) (by positivity))
  have hΛ8 : 1 ≤ Λ' ^ 8 / (ρ' ^ 8 * α ^ 9) := hA4.trans hΛ48
  have h1_DWS : 1 ≤ D1 * W ^ 2 * S_sm ^ 2 := by
    calc (1 : ℝ) = 1 * 1 ^ 2 * 1 ^ 2 := by norm_num
      _ ≤ D1 * W ^ 2 * S_sm ^ 2 := by gcongr
  have hq8 : q_v ≤ 600 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ) :=
    ((hq_le.trans (mul_le_mul_of_nonneg_left hΛ48 (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) h1_DWS)).trans
      (le_mul_of_one_le_right (by positivity) hB_big)
  have h4_le : 4 ≤ 4 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
    calc (4 : ℝ) = 4 * 1 * 1 * 1 := by ring
      _ ≤ 4 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
          (100 + 3000 * X_exp + 30 * Llog + Lδ) := by gcongr
  linarith only [hq8, h4_le, hmain_term]

private lemma psgdStepCap_outer_le {kS : ℕ} {Λ' ρ' α D1 W S_sm X_exp Llog Lδ E_v lrs : ℝ}
    (hΛ8 : 1 ≤ Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) (h1_DWS : 1 ≤ D1 * W ^ 2 * S_sm ^ 2)
    (hB_big : 1 ≤ 100 + 3000 * X_exp + 30 * Llog + Lδ) (hlrs0 : 0 ≤ lrs)
    (hE0 : 0 ≤ E_v)
    (hE_le : E_v ≤ 5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ)) :
    80 * ((kS : ℝ) ^ 2 + 1) * (1 + E_v + lrs) ≤
      10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2) *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + lrs) := by
  have hone_E : 1 ≤ 5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ) := by
    have h_p : 1 ≤ (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) :=
      one_le_mul_of_one_le_of_one_le hΛ8 h1_DWS
    have h_q : 1 ≤ 5 * 10 ^ 7 * ((Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2)) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) h_p
    simpa only [mul_assoc] using one_le_mul_of_one_le_of_one_le h_q hB_big
  have hk_sq : (kS : ℝ) ^ 2 + 1 ≤ ((kS : ℝ) + 1) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) kS]
  have h1E : 1 + E_v + lrs ≤ 2 * (5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
      (D1 * W ^ 2 * S_sm ^ 2) * (100 + 3000 * X_exp + 30 * Llog + Lδ)) + lrs := by
    linarith only [hE_le, hone_E]
  have h2Elrs : 2 * (5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ)) + lrs ≤
      2 * (5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
        (100 + 3000 * X_exp + 30 * Llog + Lδ)) * (1 + lrs) := by
    nlinarith only [hone_E, hlrs0]
  have hpos_rhs : 0 ≤ (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 *
      S_sm ^ 2) * (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + lrs) := by
    have hDWS' : 0 ≤ D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2 := by
      have hDWS_le : D1 * W ^ 2 * S_sm ^ 2 ≤ D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2 := by
        have hk1 : (1 : ℝ) ≤ ((kS : ℝ) + 1) ^ 2 :=
          one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) kS])
        calc D1 * W ^ 2 * S_sm ^ 2 = (D1 * W ^ 2 * S_sm ^ 2) * 1 := by ring
          _ ≤ (D1 * W ^ 2 * S_sm ^ 2) * ((kS : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hk1 (zero_le_one.trans h1_DWS)
          _ = D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2 := by ring
      exact (zero_le_one.trans h1_DWS).trans hDWS_le
    exact mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hΛ8) hDWS')
      (zero_le_one.trans hB_big)) (by linarith only [hlrs0])
  calc 80 * ((kS : ℝ) ^ 2 + 1) * (1 + E_v + lrs)
      ≤ 80 * ((kS : ℝ) + 1) ^ 2 *
          (2 * (5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
            (100 + 3000 * X_exp + 30 * Llog + Lδ)) + lrs) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk_sq (by norm_num)) h1E
            (by linarith only [hE0, hlrs0]) (by positivity)
    _ ≤ 80 * ((kS : ℝ) + 1) ^ 2 *
          (2 * (5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
            (100 + 3000 * X_exp + 30 * Llog + Lδ)) * (1 + lrs)) := by
        exact mul_le_mul_of_nonneg_left h2Elrs (by positivity)
    _ = 8 * 10 ^ 9 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
          (D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2) *
          (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + lrs) := by ring
    _ ≤ _ := by linarith only [hpos_rhs]

private lemma psgdStepCap_nonneg_of_kt (d kS : ℕ) {α Λ ρ σ W_bd ε ζ_grad δ K_r T_r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hKT1 : 1 ≤ K_r * T_r) :
    0 ≤ psgdStepCap d kS α Λ ρ σ W_bd ε ζ_grad ((δ / 4) / (K_r * T_r)) := by
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  have h2α : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr (by linarith only [hα1]))
  have hρ'0 : 0 < min ρ 1 := lt_min hρ0 zero_lt_one
  have hKT0 : 0 < K_r * T_r := zero_lt_one.trans_le hKT1
  have hη0 : 0 < (δ / 4) / (K_r * T_r) := by positivity
  have h4η_ge1 : 1 ≤ 4 / ((δ / 4) / (K_r * T_r)) := by
    refine (one_le_div hη0).mpr ?_
    rw [div_le_iff₀ hKT0]
    calc δ / 4 ≤ 1 := by linarith only [hδ_lt1]
      _ ≤ 1 * (K_r * T_r) := by linarith only [hKT1]
      _ ≤ 4 * (K_r * T_r) := mul_le_mul_of_nonneg_right (by norm_num) hKT0.le
  have h4η0 : 0 ≤ Real.log (4 / ((δ / 4) / (K_r * T_r))) := Real.log_nonneg h4η_ge1
  rw [psgdStepCap_def]; positivity

private lemma psgdStepCap_le_poly_aux (d kS : ℕ) {α Λ M ρ σ μ_bd W_bd ε ζ δ K_r T_r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ_pos : 0 < ζ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hK1 : 1 ≤ K_r) (hT1 : 1 ≤ T_r)
    (hK_le : K_r ≤ 600 * (1 + Real.log (2 / δ)))
    (hT_le : T_r ≤
      10 ^ 20 * Real.exp (2900 * (max M 1 ^ 4 * max Λ 1 ^ 2 / (min ρ 1 ^ 6 * α ^ 3))) *
        (max Λ 1 ^ 20 * max M 1 ^ 4 / (min ρ 1 ^ 24 * α ^ 16)) *
        (((d : ℝ) + 1) * (1 + W_bd) ^ 2 * (σ + μ_bd) ^ 4 / min ζ 1 ^ 2) *
        (1 + Real.log (((d : ℝ) + 1) * (1 + W_bd) * (σ + μ_bd) * max Λ 1 * max M 1 /
          (min ρ 1 * α * min ζ 1)))) :
    let Λ' := max Λ 1; let M' := max M 1; let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1; let S_sm := σ + μ_bd; let W := 1 + W_bd; let ζ1 := min ζ 1
    let X_exp := M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)
    let Lδ := 1 + Real.log (2 / δ)
    let Llog := 1 + Real.log (D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1))
    psgdStepCap d kS α Λ ρ σ W_bd ε (Real.sqrt ε) ((δ / 4) / (K_r * T_r)) ≤
      10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2) *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + Real.log (1 / ε)) := by
  intro Λ' M' ρ' D1 S_sm W ζ1 X_exp Lδ Llog
  set η := (δ / 4) / (K_r * T_r)
  obtain ⟨hΛ1, hM1, hρ'0, hρ'1, hD1, hW1, hS1, hζ1_pos, hζ1_le1, h1α, h1_α⟩ :=
    param_combo_facts d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  set U := D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1)
  have hU1 : 1 ≤ U := one_le_log_combo hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  have hUL : Real.log U ≤ Llog := by dsimp [Llog]; change Real.log U ≤ 1 + Real.log U; linarith only
  have hLlog1 : 1 ≤ Llog := by linarith only [hUL, Real.log_nonneg hU1]
  have h2δ : Real.log (2 / δ) ≤ Lδ := by dsimp [Lδ]; linarith only
  have h2δ0 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ_lt1]))
  have hLδ1 : 1 ≤ Lδ := by dsimp [Lδ]; linarith only [h2δ0]
  have hq_le : 2 + 2 * Real.log (2 / α) + 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5) ≤
      600 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) := by
    have h1a : 1 ≤ Λ' ^ 4 / (ρ' ^ 4 * α ^ 5) := (one_le_div (by positivity)).mpr
      ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 4) (pow_le_one₀ hρ'0.le hρ'1)
        (pow_nonneg hα0.le 5) (pow_le_one₀ hα0.le hα1)).trans (one_le_pow₀ hΛ1))
    have h4a : 1 / α ≤ Λ' ^ 4 / (ρ' ^ 4 * α ^ 5) :=
      (one_div_le_one_div_of_le (by positivity)
        ((mul_le_of_le_one_left (pow_nonneg hα0.le 5) (pow_le_one₀ hρ'0.le hρ'1)).trans
          ((pow_le_pow_of_le_one hα0.le hα1 (by norm_num : 1 ≤ 5)).trans_eq (pow_one α)))).trans
        (div_le_div_of_nonneg_right (one_le_pow₀ hΛ1) (by positivity))
    have hlog2a : 2 * Real.log (2 / α) ≤ 4 / α := by
      have h := Real.log_le_sub_one_of_pos (div_pos two_pos hα0)
      linarith only [h, show 2 * (2 / α) = 4 / α by ring]
    have hmul : 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5) = 576 * (Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)) := by ring
    linarith only [h1a, h4a, hlog2a, hmul, show 4 / α = 4 * (1 / α) by ring]
  have hKsg_le : (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α) ≤
      4 * S_sm * Λ' / α := by
    have hrt : Real.sqrt (1 + Real.log (1 / α)) ≤ 2 / α :=
      (Real.sqrt_le_sqrt h1_α).trans (Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [(one_le_div hα0).mpr hα1]⟩)
    have h1 : σ * Real.sqrt (1 + Real.log (1 / α)) ≤ 2 * (S_sm * Λ' / α) := by
      calc _ ≤ S_sm * (2 / α) := by gcongr; dsimp [S_sm]; linarith only [hμ0]
        _ = 2 * (S_sm * 1 / α) := by ring
        _ ≤ 2 * (S_sm * Λ' / α) := by gcongr
    have h2 : Λ' / α ≤ S_sm * Λ' / α := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hS1
    calc (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α)
        ≤ (5 / 4 : ℝ) * (2 * (S_sm * Λ' / α) + S_sm * Λ' / α) := by linarith only [h1, h2]
      _ = 4 * S_sm * Λ' / α - (1 / 4 : ℝ) * (S_sm * Λ' / α) := by ring
      _ ≤ 4 * S_sm * Λ' / α := by
          have := show (0 : ℝ) ≤ S_sm * Λ' / α by positivity
          linarith only [this]
  have hKT1 : 1 ≤ K_r * T_r := one_le_mul_of_one_le_of_one_le hK1 hT1
  have hU_pow28 : (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
      (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) ≤ U ^ 28 :=
    pow28_pack_le hΛ1 hM1 hρ'0 hρ'1 hα0 hα1 hD1 hW1 hS1 hζ1_pos hζ1_le1
  have hlog4η : Real.log (4 / η) ≤ 65 + 2900 * X_exp + 29 * Llog + 2 * Lδ := by
    have hT_le' : T_r ≤ 10 ^ 20 * Real.exp (2900 * X_exp) *
        ((Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2)) * Llog := by
      simpa only [mul_assoc] using hT_le
    exact log_four_div_eta_le hδ_pos hKT1 rfl hU1 hLlog1 hLδ1 hUL h2δ hK_le
      hU_pow28 hT_le' (zero_le_one.trans hK1)
  have hlog_sqrt : max 0 (Real.log (1 / Real.sqrt ε)) ≤ Real.log (1 / ε) := by
    have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    rw [max_eq_right (Real.log_nonneg ((one_le_div hsε_pos).mpr (Real.sqrt_le_one.mpr hε_le1)))]
    exact Real.log_le_log (one_div_pos.mpr hsε_pos)
      (one_div_le_one_div_of_le hε_pos (Real.le_sqrt_of_sq_le (by nlinarith only [hε_pos, hε_le1])))
  rw [psgdStepCap_def]; dsimp only
  set q_v := 2 + 2 * Real.log (2 / α) + 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)
  set K_sg_v := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α)
  have hq_nn : 0 ≤ q_v := by
    have hlog2α_nn : 0 ≤ Real.log (2 / α) :=
      Real.log_nonneg ((one_le_div hα0).mpr (by linarith only [hα1]))
    dsimp [q_v]; positivity
  have h4η_nn : 0 ≤ Real.log (4 / η) := by
    refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
    dsimp [η]; rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hδ_lt1, hKT1]
  have hE_nn : 0 ≤ 4 + 2 * q_v + 32 * (W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) *
      K_sg_v ^ 2 * (2 * (d : ℝ) + q_v + Real.log (4 / η)) := by positivity
  have hE_le : 4 + 2 * q_v + 32 * (W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) *
      K_sg_v ^ 2 * (2 * (d : ℝ) + q_v + Real.log (4 / η)) ≤
      5 * 10 ^ 7 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) * (D1 * W ^ 2 * S_sm ^ 2) *
        (100 + 3000 * X_exp + 30 * Llog + Lδ) :=
    psgdStepCap_core_le hα0 hα1 hΛ1 hρ'0 hρ'1 (by dsimp [D1]; linarith only) hD1 hW0 rfl hS1
      (by positivity) hLlog1 hLδ1 hq_nn hq_le (by dsimp [K_sg_v]; positivity) hKsg_le
      h4η_nn hlog4η
  have hA8_ge1 : 1 ≤ Λ' ^ 8 / (ρ' ^ 8 * α ^ 9) := (one_le_div (by positivity)).mpr
    ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 8) (pow_le_one₀ hρ'0.le hρ'1)
      (pow_nonneg hα0.le 9) (pow_le_one₀ hα0.le hα1)).trans (one_le_pow₀ hΛ1))
  have h1_DWS : 1 ≤ D1 * W ^ 2 * S_sm ^ 2 := by
    calc (1 : ℝ) = 1 * 1 ^ 2 * 1 ^ 2 := by norm_num
      _ ≤ D1 * W ^ 2 * S_sm ^ 2 := by gcongr
  have hB_big : 1 ≤ 100 + 3000 * X_exp + 30 * Llog + Lδ := by
    have : 0 ≤ X_exp := by positivity
    linarith only [this, hLlog1, hLδ1]
  have houter := psgdStepCap_outer_le (kS := kS) hA8_ge1 h1_DWS hB_big
    (le_max_left 0 (Real.log (1 / Real.sqrt ε))) hE_nn hE_le
  have hlogε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le1)
  have hpos_m : 0 ≤ 10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
      (D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ) := by positivity
  exact houter.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog_sqrt]) hpos_m)

private lemma nat_sq_add_add_one_le (d : ℕ) :
    (d : ℝ) ^ 2 + (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 := by
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private lemma nat_cube_add_one_le (d : ℕ) :
    (d : ℝ) ^ 3 + 1 ≤ ((d : ℝ) + 1) ^ 3 := by
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private lemma reduction_workCap_le_core (d kS : ℕ)
    {α Λ' M' ρ' D1 S_sm W ζ1 X_exp Llog Lδ expTerm log_inv_eps n_ols_r K_r T_r stepCap_r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hΛ1 : 1 ≤ Λ') (hM1 : 1 ≤ M')
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hD1 : D1 = (d : ℝ) + 1) (hD1_ge : 1 ≤ D1)
    (hW1 : 1 ≤ W) (hS1 : 1 ≤ S_sm) (hζ1_pos : 0 < ζ1) (hζ1_le1 : ζ1 ≤ 1)
    (hX_nn : 0 ≤ X_exp) (hexp_ge : Real.exp (2900 * X_exp) ≤ expTerm)
    (hhexp_join : Real.exp (2900 * X_exp) * Real.exp (100 * X_exp) = expTerm)
    (hLlog1 : 1 ≤ Llog) (hLδ1 : 1 ≤ Lδ) (hlε0 : 0 ≤ log_inv_eps)
    (hK_nn : 0 ≤ K_r) (hKT1 : 1 ≤ K_r * T_r)
    (hstep0 : 0 ≤ stepCap_r)
    (hn_ols_le : n_ols_r ≤ 10 ^ 13 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ)
    (hK_le : K_r ≤ 600 * Lδ)
    (hT_le : T_r ≤ 10 ^ 20 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
      (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog)
    (hstep : stepCap_r ≤ 10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
      (D1 * ((kS : ℝ) + 1) ^ 2 * W ^ 2 * S_sm ^ 2) *
      (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + log_inv_eps)) :
    n_ols_r * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
        K_r * T_r * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap_r) + K_r ^ 2 * ((d : ℝ) + 1) ≤
      10 ^ 36 * expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
        (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
          (1 + log_inv_eps) := by
  have hkS1 : (1 : ℝ) ≤ (kS : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) kS]
  have hLε : 1 ≤ 1 + log_inv_eps := by linarith only [hlε0]
  have h1_ex : 1 ≤ expTerm := (Real.one_le_exp (by positivity)).trans hexp_ge
  have h1_p28 : 1 ≤ Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25) := (one_le_div (by positivity)).mpr
    ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 32) (pow_le_one₀ hρ'0.le hρ'1)
      (pow_nonneg hα0.le 25) (pow_le_one₀ hα0.le hα1)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) (one_le_pow₀ hM1)))
  have hW24 : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
  have hS46 : S_sm ^ 4 ≤ S_sm ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have hζ_le2 : ∀ X : ℝ, 0 ≤ X → X ≤ X / ζ1 ^ 2 := fun X hX ↦
    le_div_self hX (by positivity) (pow_le_one₀ hζ1_pos.le hζ1_le1)
  have hL12 : Llog ≤ Llog ^ 2 := le_self_pow₀ hLlog1 (by norm_num)
  have hδ12 : Lδ ≤ Lδ ^ 2 := le_self_pow₀ hLδ1 (by norm_num)
  have h1_L2 : 1 ≤ Llog ^ 2 := one_le_pow₀ hLlog1
  have h1_δ2 : 1 ≤ Lδ ^ 2 := one_le_pow₀ hLδ1
  have hols_term :
      n_ols_r * ((d : ℝ) ^ 2 + (d : ℝ) + 1) ≤
        10 ^ 14 * expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
          (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
          (1 + log_inv_eps) := by
    have hd_sq : (d : ℝ) ^ 2 + (d : ℝ) + 1 ≤ D1 ^ 2 := by
      rw [hD1]; exact nat_sq_add_add_one_le d
    have hρ8 : 1 / (ρ' ^ 8 * α ^ 2) ≤ Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25) :=
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul
        (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
        (pow_le_pow_of_le_one hα0.le hα1 (by norm_num)) (by positivity) (by positivity))).trans
        (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ hΛ1) (one_le_pow₀ hM1)) (by positivity))
    have hmult : (D1 * W ^ 2 * S_sm ^ 4) * D1 ^ 2 * Llog * Lδ ≤
        expTerm * (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) *
          Llog ^ 2 * Lδ ^ 2 * (1 + log_inv_eps) := by
      calc (D1 * W ^ 2 * S_sm ^ 4) * D1 ^ 2 * Llog * Lδ
          = 1 * (D1 ^ 3 * 1 ^ 3 * W ^ 2 * S_sm ^ 4) * Llog * Lδ * 1 := by ring
        _ ≤ expTerm * (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) *
              Llog ^ 2 * Lδ ^ 2 * (1 + log_inv_eps) := by
            gcongr; exact (hζ_le2 _ (by positivity)).trans' (by gcongr)
    calc n_ols_r * ((d : ℝ) ^ 2 + (d : ℝ) + 1)
        ≤ (10 ^ 13 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ) * D1 ^ 2 :=
          mul_le_mul hn_ols_le hd_sq (by positivity) (by positivity)
      _ = 10 ^ 13 * (1 / (ρ' ^ 8 * α ^ 2)) * ((D1 * W ^ 2 * S_sm ^ 4) * D1 ^ 2 * Llog * Lδ) := by
          ring
      _ ≤ 10 ^ 13 * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (expTerm * (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) *
              Llog ^ 2 * Lδ ^ 2 * (1 + log_inv_eps)) := by gcongr
      _ ≤ _ := by
          have := show (0 : ℝ) ≤ expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (1 + log_inv_eps) by positivity
          linarith only [this]
  have hd3_le : ((d : ℝ) ^ 3 + 1) ≤ expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
      (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
      (1 + log_inv_eps) := by
    have hd3 : (d : ℝ) ^ 3 + 1 ≤ D1 ^ 3 := by rw [hD1]; exact nat_cube_add_one_le d
    have hD3_0 : D1 ^ 3 ≤ D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 := by
      calc D1 ^ 3 = D1 ^ 3 * 1 ^ 3 * 1 ^ 4 * 1 ^ 6 := by ring
        _ ≤ D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 := by gcongr
    have hD3 : D1 ^ 3 ≤ D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2 :=
      hD3_0.trans (hζ_le2 _ (by positivity))
    calc (d : ℝ) ^ 3 + 1 ≤ D1 ^ 3 := hd3
      _ = 1 * 1 * D1 ^ 3 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hK2_le : K_r ^ 2 * ((d : ℝ) + 1) ≤
      10 ^ 6 * expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
        (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
        (1 + log_inv_eps) := by
    have hD13_0 : D1 ≤ D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 := by
      have := le_self_pow₀ hD1_ge (by norm_num : (3 : ℕ) ≠ 0)
      calc D1 = D1 * 1 ^ 3 * 1 ^ 4 * 1 ^ 6 := by ring
        _ ≤ D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 := by gcongr
    have hD13 : D1 ≤ D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2 :=
      hD13_0.trans (hζ_le2 _ (by positivity))
    calc K_r ^ 2 * ((d : ℝ) + 1) ≤ (600 * Lδ) ^ 2 * D1 := by rw [hD1]; gcongr
      _ = 360000 * (1 * 1 * D1 * 1 * Lδ ^ 2 * 1) := by ring
      _ ≤ 360000 * (expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (1 + log_inv_eps)) := by gcongr
      _ ≤ _ := by
          have := show (0 : ℝ) ≤ expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (1 + log_inv_eps) by positivity
          linarith only [this]
  have hKT_step : K_r * T_r * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap_r) ≤
      2 * 10 ^ 35 * expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
        (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
        (1 + log_inv_eps) := by
    have hexp_combo : Real.exp (2900 * X_exp) * (100 + 3000 * X_exp + 30 * Llog + Lδ) ≤
        161 * expTerm * Llog * Lδ := by
      have h3000 : 3000 * X_exp ≤ 30 * Real.exp (100 * X_exp) := by
        have := Real.add_one_le_exp (100 * X_exp); linarith only [this]
      have h100_le : 100 ≤ 100 * Llog * Lδ := by
        calc (100 : ℝ) = 100 * 1 * 1 := by ring
          _ ≤ 100 * Llog * Lδ := by gcongr
      have h30_le : 30 * Llog ≤ 30 * Llog * Lδ := by
        calc 30 * Llog = 30 * Llog * 1 := by ring
          _ ≤ 30 * Llog * Lδ := by gcongr
      have hLδ_le : Lδ ≤ 1 * Llog * Lδ := by
        calc Lδ = 1 * 1 * Lδ := by ring
          _ ≤ 1 * Llog * Lδ := by gcongr
      have h30e : 30 * Real.exp (100 * X_exp) ≤ 30 * Real.exp (100 * X_exp) * Llog * Lδ := by
        calc 30 * Real.exp (100 * X_exp) = 30 * Real.exp (100 * X_exp) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      have hle_sum : 100 + 3000 * X_exp + 30 * Llog + Lδ ≤
          131 * Llog * Lδ + 30 * Real.exp (100 * X_exp) * Llog * Lδ := by
        linarith only [h100_le, h30_le, hLδ_le, h3000, h30e]
      calc _ ≤ Real.exp (2900 * X_exp) * (131 * Llog * Lδ + 30 * Real.exp (100 * X_exp) * Llog *
            Lδ) := mul_le_mul_of_nonneg_left hle_sum (Real.exp_pos _).le
        _ = 131 * Real.exp (2900 * X_exp) * Llog * Lδ +
              30 * (Real.exp (2900 * X_exp) * Real.exp (100 * X_exp)) * Llog * Lδ := by ring
        _ ≤ 131 * expTerm * Llog * Lδ + 30 * expTerm * Llog * Lδ := by rw [hhexp_join]; gcongr
        _ = 161 * expTerm * Llog * Lδ := by ring
    have hd_step : (d : ℝ) + ((kS : ℝ) + 1) * stepCap_r ≤
        2 * 10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
          (D1 * ((kS : ℝ) + 1) ^ 3 * W ^ 2 * S_sm ^ 2) *
          (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + log_inv_eps) := by
      have h1_p : 1 ≤ Λ' ^ 8 / (ρ' ^ 8 * α ^ 9) := (one_le_div (by positivity)).mpr
        ((prod2_le_one_of_le_one (pow_nonneg hρ'0.le 8) (pow_le_one₀ hρ'0.le hρ'1)
          (pow_nonneg hα0.le 9) (pow_le_one₀ hα0.le hα1)).trans (one_le_pow₀ hΛ1))
      have h1_q : D1 ≤ D1 * ((kS : ℝ) + 1) ^ 3 * W ^ 2 * S_sm ^ 2 := by
        calc D1 = D1 * 1 ^ 3 * 1 ^ 2 * 1 ^ 2 := by ring
          _ ≤ _ := by gcongr
      have h1_b : 1 ≤ 100 + 3000 * X_exp + 30 * Llog + Lδ := by linarith only [hX_nn, hLlog1, hLδ1]
      have hd_le : (d : ℝ) ≤ 10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
          (D1 * ((kS : ℝ) + 1) ^ 3 * W ^ 2 * S_sm ^ 2) *
          (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + log_inv_eps) := by
        calc (d : ℝ) ≤ D1 := by rw [hD1]; linarith only
          _ = 1 * 1 * D1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; norm_num
      have hks_step : ((kS : ℝ) + 1) * stepCap_r ≤
          10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
            (D1 * ((kS : ℝ) + 1) ^ 3 * W ^ 2 * S_sm ^ 2) *
            (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + log_inv_eps) :=
        (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring)
      linarith only [hd_le, hks_step]
    have hT_nn : 0 ≤ T_r := by
      by_cases hT0 : 0 ≤ T_r
      · exact hT0
      · have := mul_nonpos_of_nonneg_of_nonpos hK_nn (le_of_not_ge hT0)
        linarith only [hKT1, this]
    have hKT_raw : K_r * T_r ≤
        600 * 10 ^ 20 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
          (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ :=
      (mul_le_mul hK_le hT_le hT_nn (by positivity)).trans_eq (by ring)
    have hd_step_nn : 0 ≤ (d : ℝ) + ((kS : ℝ) + 1) * stepCap_r := by positivity
    calc K_r * T_r * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap_r)
        ≤ (600 * 10 ^ 20 * Real.exp (2900 * X_exp) * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
              (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ) *
            (2 * 10 ^ 10 * (Λ' ^ 8 / (ρ' ^ 8 * α ^ 9)) *
              (D1 * ((kS : ℝ) + 1) ^ 3 * W ^ 2 * S_sm ^ 2) *
              (100 + 3000 * X_exp + 30 * Llog + Lδ) * (1 + log_inv_eps)) :=
          mul_le_mul hKT_raw hd_step hd_step_nn (by positivity)
      _ = 1200 * 10 ^ 30 * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 2 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog * Lδ *
            (Real.exp (2900 * X_exp) * (100 + 3000 * X_exp + 30 * Llog + Lδ)) *
            (1 + log_inv_eps) := by ring
      _ ≤ 1200 * 10 ^ 30 * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog * Lδ *
            (161 * expTerm * Llog * Lδ) * (1 + log_inv_eps) := by
          gcongr; norm_num
      _ = 193200 * 10 ^ 30 * expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (1 + log_inv_eps) := by ring
      _ ≤ _ := by
          have := show (0 : ℝ) ≤ expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (1 + log_inv_eps) by positivity
          linarith only [this]
  have hB_nn : 0 ≤ expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
      (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
      (1 + log_inv_eps) := by positivity
  linarith only [hols_term, hd3_le, hK2_le, hKT_step, hB_nn]

/-- **Explicit parameter-schedule bounds for `thm:reduction` (`main.tex` L1554--1615)**:
gives (1) the $\exp(\mathrm{poly}(\Lambda, M, 1/\rho, 1/\alpha)) \cdot \widetilde{O}(
d (\sigma + \mu_{\mathrm{bd}})^4 (1 + W_{\mathrm{bd}})^2 \zeta^{-2} \log(1/\delta))$
sample-complexity upper bound on `reductionSampleSize`, (2) the explicit lower threshold on
`reductionEpsReq`, and (3) the runtime upper bound on `workCap`. -/
theorem reduction_parameter_estimation_schedule (d kS : ℕ)
    {α Λ M ρ σ μ_bd W_bd C_R ε ζ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd) (hC_R : 0 ≤ C_R)
    (hζ_pos : 0 < ζ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let Λ' := max Λ 1
    let M' := max M 1
    let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1
    let S_sm := σ + μ_bd
    let W := 1 + W_bd
    let C1 := C_R + 1
    let ζ1 := min ζ 1
    let Lδ := 1 + Real.log (2 / δ)
    let Llog := 1 + Real.log (D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1))
    let expTerm := Real.exp (3000 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))
    let N := reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ
    let K := psgdBoosterReps (δ / 2)
    let T := psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ
    let η := (δ / 4) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d kS α Λ ρ σ W_bd ε (Real.sqrt ε) η
    let workCap := (olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2) : ℝ) *
        ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
        (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap) + (K : ℝ) ^ 2 * ((d : ℝ) + 1)
    (N : ℝ) ≤ 10 ^ 24 * expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
        (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ ∧
      (1 / (10 ^ 9 : ℝ)) ^ 24 *
          Real.exp (-(96 + 34560 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) *
          (α ^ 144 * ρ' ^ 240 / (Λ' ^ 216 * M' ^ 4)) *
          (ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * C1 ^ 16)) ≤
        reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ ∧
      workCap ≤ 10 ^ 36 * expTerm * (Λ' ^ 28 * M' ^ 4 / (ρ' ^ 32 * α ^ 25)) *
        (D1 ^ 3 * ((kS : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
          (1 + Real.log (1 / ε)) := by
  intro Λ' M' ρ' D1 S_sm W C1 ζ1 Lδ Llog expTerm N K T η stepCap workCap
  obtain ⟨hΛ1, hM1, hρ'0, hρ'1, hD1, hW1, hS1, hζ1_pos, hζ1_le1, _, _⟩ :=
    param_combo_facts d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  have hU1 : 1 ≤ D1 * W * S_sm * Λ' * M' / (ρ' * α * ζ1) :=
    one_le_log_combo hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos
  have hLlog1 : 1 ≤ Llog := by dsimp [Llog]; linarith only [Real.log_nonneg hU1]
  have h2δ0 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ_lt1]))
  have hLδ1 : 1 ≤ Lδ := by dsimp [Lδ]; linarith only [h2δ0]
  have hlog2δ_le : 1 + Real.log (4 / δ) ≤ 2 * Lδ := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    rw [show 4 / δ = 2 * (2 / δ) by ring, Real.log_mul two_ne_zero (div_pos two_pos hδ_pos).ne']
    dsimp [Lδ]; linarith only [hlog2, h2δ0]
  have hK_le : (K : ℝ) ≤ 600 * Lδ := by
    have h1 := psgdBoosterReps_le (half_pos hδ_pos) (by linarith only [hδ_lt1])
    calc (K : ℝ) ≤ 300 * Real.log (2 / (δ / 2)) + 2 := h1
      _ = 300 * Real.log (4 / δ) + 2 := by ring_nf
      _ ≤ 300 * (1 + Real.log (4 / δ)) := by linarith only
      _ ≤ 300 * (2 * Lδ) := by linarith only [hlog2δ_le]
      _ = 600 * Lδ := by ring
  set X_exp := M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)
  have h2900_exp : Real.exp (2900 * X_exp) ≤ expTerm :=
    Real.exp_le_exp.mpr (by
      calc 2900 * X_exp ≤ 3000 * X_exp := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 3000 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3) := by dsimp [X_exp]; ring)
  have hols := @olsWarmStartSampleSize_le_poly d α Λ M ρ σ μ_bd W_bd ζ δ hα0 hα1 hρ0 hσ1 hμ0
    hW0 hζ_pos hδ_pos hδ_lt1
  have hT := psgdHorizon_le_exp_poly_clean d α Λ M ρ σ μ_bd W_bd ζ hα0 hα1 hρ0 hσ1 hμ0 hW0
    hζ_pos
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast psgdBoosterReps_pos (δ / 2)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast psgdHorizon_pos d α Λ M ρ σ μ_bd W_bd ζ
  have hstep := psgdStepCap_le_poly_aux d kS hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ_pos hδ_pos hδ_lt1
    hε_pos hε_le1 hK1 hT1 hK_le hT
  have h1_ex : 1 ≤ expTerm := Real.one_le_exp (by positivity)
  have h1_Λ : 1 ≤ Λ' ^ 20 * M' ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) (one_le_pow₀ hM1)
  have hρ_20 : 1 / (ρ' ^ 8 * α ^ 2) ≤ Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16) :=
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (pow_le_pow_of_le_one hρ'0.le hρ'1 (by norm_num))
        (pow_le_pow_of_le_one hα0.le hα1 (by norm_num)) (by positivity) (by positivity))).trans
      (div_le_div_of_nonneg_right h1_Λ (by positivity))
  have hζ_le1 : D1 * W ^ 2 * S_sm ^ 4 ≤ D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2 :=
    le_div_self (by positivity) (by positivity) (pow_le_one₀ hζ1_pos.le hζ1_le1)
  have hN_le : (N : ℝ) ≤ 10 ^ 24 * expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
      (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ := by
    have hols_up : (olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2) : ℝ) ≤
        10 ^ 13 * expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
          (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ := by
      calc _ ≤ 10 ^ 13 * (1 / (ρ' ^ 8 * α ^ 2)) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := hols
        _ = 10 ^ 13 * (1 * (1 / (ρ' ^ 8 * α ^ 2))) * (D1 * W ^ 2 * S_sm ^ 4) * Llog * Lδ := by
            ring
        _ ≤ 10 ^ 13 * (expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16))) *
              (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ := by gcongr
        _ = _ := by ring
    have hKT_up : (2 * K * T : ℝ) ≤
        1200 * 10 ^ 20 * expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
          (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ := by
      have hT_exp : (T : ℝ) ≤ 10 ^ 20 * expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
          (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog := hT.trans (by gcongr)
      calc (2 * K * T : ℝ) = 2 * (K : ℝ) * (T : ℝ) := by ring
        _ ≤ 2 * (600 * Lδ) * (10 ^ 20 * expTerm * (Λ' ^ 20 * M' ^ 4 / (ρ' ^ 24 * α ^ 16)) *
              (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog) := by gcongr
        _ = _ := by ring
    dsimp [N]
    rw [reductionSampleSize_def, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hols_up, hKT_up, show (0 : ℝ) ≤ expTerm * (Λ' ^ 20 * M' ^ 4 /
      (ρ' ^ 24 * α ^ 16)) * (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ by positivity]
  refine ⟨hN_le, reductionEpsReq_ge_exp_poly d hα0 hα1 hρ0 hσ1 hμ0 hW0 hC_R hζ_pos, ?_⟩
  have hex_add : Real.exp (2900 * X_exp) * Real.exp (100 * X_exp) = expTerm := by
    dsimp [expTerm, X_exp]; rw [← Real.exp_add]; congr 1; ring
  have hlogε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le1)
  have h1KT : 1 ≤ (K : ℝ) * (T : ℝ) := one_le_mul_of_one_le_of_one_le hK1 hT1
  have hstep0 : 0 ≤ stepCap := psgdStepCap_nonneg_of_kt d kS hα0 hα1 hρ0 hσ1 hδ_pos hδ_lt1 h1KT
  exact reduction_workCap_le_core d kS hα0 hα1 hΛ1 hM1 hρ'0 hρ'1 rfl hD1 hW1 hS1 hζ1_pos
    hζ1_le1 (by positivity) h2900_exp hex_add hLlog1 hLδ1 hlogε0
    (Nat.cast_nonneg _) h1KT hstep0 hols hK_le hT hstep

end ReductionSchedule

end Papers.arxiv_2602_12534

end
