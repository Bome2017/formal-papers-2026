module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250 (v2), https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.RemainderEstimates

import Papers.arxiv_2603_14250.UpperBoundAlgebra

/-!
# Main-Term Asymptotics for Theorem 3.2

This module establishes the main-term upper bound for `ballSymbolIntegral` needed in Step 5 of
Section 3 of `arXiv:2603.14250v2` (`Theorem 3.2`).

## Main declarations

- `Papers.arxiv_2603_14250.upperBound_main_term_le`: upper bound comparing
  $(2\pi)^{-n} \mathcal{M}_{s,\ln}(r_k) \|w_{\sigma_k}\|_{L^2(\Omega)}^2$ against
  `weylSumLeadingCoeff E Ω s * k^(1 + 2s/n) * Real.log k + C_main * k^(1 + 2s/n)`.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Step 5
of Theorem 3.2 (`lines 1505–1861`).
-/

public section
noncomputable section

open FractionalLogLaplacian MeasureTheory
open scoped Real

namespace Papers.arxiv_2603_14250

section UpperBoundEstimates

/-- Main-term upper bound on `(2π)^(-n) * M_{s,ln}(r_k) * ‖w_{σ_k}‖_{L^2(Ω)}^2`. -/
lemma upperBound_main_term_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_pos : 0 < volume.real Ω) {s α A : ℝ} (hs0 : 0 < s)
    (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (hA_def : A = (2 * Real.pi) *
      (unitBallVolume E * volume.real Ω) ^ (-(1 : ℝ) / (Module.finrank ℝ E : ℝ)))
    {k : ℕ} (hk1 : 1 ≤ k) {rk w2 : ℝ} (hr4 : 4 ≤ rk)
    (hrk_def : rk = A * ((k : ℝ) + (k : ℝ) ^ α) ^ ((1 : ℝ) / (Module.finrank ℝ E : ℝ)))
    (hw2_le : w2 ≤ volume.real Ω) :
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * (ballSymbolIntegral E s rk * w2) ≤
      weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
        Real.log k +
        weylSumLeadingCoeff E Ω s *
          ((1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
            2 ^ (2 * s / (Module.finrank ℝ E : ℝ)) * (1 / (1 - α)) +
            ((Module.finrank ℝ E : ℝ) / 2) *
              (1 + (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
                2 ^ (2 * s / (Module.finrank ℝ E : ℝ))) *
              |Real.log (A ^ 2 * 2 ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)))|) *
          (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hdp_pos : 0 < d + 2 * s := by positivity
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hrk_pos : 0 < rk := by linarith
  let L_A : ℝ := |Real.log (A ^ 2 * 2 ^ ((2 : ℝ) / d))|
  let C_main : ℝ := weylSumLeadingCoeff E Ω s *
    ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α)) +
      (d / 2) * (1 + (1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A)
  change (2 * Real.pi) ^ (-d) * (ballSymbolIntegral E s rk * w2) ≤
    weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
      C_main * (k : ℝ) ^ (1 + 2 * s / d)
  have hexp4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / 2) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 2)]
    have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((1 : ℝ) / 2)).le
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    have h3 : Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := by
      rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos ((1 : ℝ) / 2)
    calc Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := h3
      _ ≤ 2 * 2 := mul_le_mul h2 h2 hp.le (by norm_num)
      _ = 4 := by norm_num
  have h_ball_pos : 0 < ballSymbolIntegral E s rk :=
    ballSymbolIntegral_pos hd hs0 (hexp4.trans hr4)
  have h_rk_pow_sum : rk ^ (d + 2 * s) =
      A ^ (d + 2 * s) * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) := by
    rw [hrk_def, Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2
    dsimp [d]
    field_simp [hd_pos.ne']
  have h_rk_sq_le : rk ^ 2 ≤ A ^ 2 * 2 ^ ((2 : ℝ) / d) * (k : ℝ) ^ ((2 : ℝ) / d) := by
    have hkα_le : (k : ℝ) ^ α ≤ (k : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 hα_lt1.le
    have h1 : rk ^ 2 = rk ^ (2 : ℝ) := (Real.rpow_two rk).symm
    rw [h1, hrk_def, Real.mul_rpow hA_pos.le (by positivity),
      ← Real.rpow_mul (by positivity), Real.rpow_two]
    have h2d : (1 : ℝ) / d * 2 = 2 / d := by ring
    rw [h2d]
    calc A ^ 2 * ((k : ℝ) + (k : ℝ) ^ α) ^ ((2 : ℝ) / d)
        ≤ A ^ 2 * (2 * (k : ℝ)) ^ ((2 : ℝ) / d) := by gcongr; linarith
      _ = A ^ 2 * (2 ^ ((2 : ℝ) / d) * (k : ℝ) ^ ((2 : ℝ) / d)) := by
          rw [Real.mul_rpow (by norm_num) hk_pos.le]
      _ = A ^ 2 * 2 ^ ((2 : ℝ) / d) * (k : ℝ) ^ ((2 : ℝ) / d) := by ring
  have h_log_rk_sq : Real.log (rk ^ 2) ≤ (2 / d) * Real.log k + L_A := by
    have h1 := Real.log_le_log (sq_pos_of_pos hrk_pos) h_rk_sq_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hk_pos] at h1
    have hLA : Real.log (A ^ 2 * 2 ^ ((2 : ℝ) / d)) ≤ L_A := le_abs_self _
    linarith
  have hA_pow : A ^ (d + 2 * s) = (2 * Real.pi) ^ (d + 2 * s) *
      ((unitBallVolume E * volume.real Ω)⁻¹ *
        (unitBallVolume E * volume.real Ω) ^ (-2 * s / d)) := by
    rw [hA_def, Real.mul_rpow hpi_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    have he1 : -(1 : ℝ) / d * (d + 2 * s) = -1 + (-2 * s / d) := by
      field_simp [hd_pos.ne']; ring
    rw [he1, Real.rpow_add (by positivity), Real.rpow_neg_one]
  have h_prefac_vol_eq : (2 * Real.pi) ^ (-d) *
      (d * unitBallVolume E * A ^ (d + 2 * s)) * volume.real Ω *
      ((2 / d) / (d + 2 * s)) = weylSumLeadingCoeff E Ω s := by
    rw [weylSumLeadingCoeff_def, hA_pow]
    have hpi_comb : (2 * Real.pi) ^ (-d) * (2 * Real.pi) ^ (d + 2 * s) =
        (2 * Real.pi) ^ (2 * s) := by
      rw [← Real.rpow_add hpi_pos]; congr 1; ring
    have h_alg : (2 * Real.pi) ^ (-d) *
        (d * unitBallVolume E * ((2 * Real.pi) ^ (d + 2 * s) *
          ((unitBallVolume E * volume.real Ω)⁻¹ *
            (unitBallVolume E * volume.real Ω) ^ (-2 * s / d)))) * volume.real Ω *
        ((2 / d) / (d + 2 * s)) =
        ((2 * Real.pi) ^ (-d) * (2 * Real.pi) ^ (d + 2 * s)) *
          ((unitBallVolume E * volume.real Ω) * (unitBallVolume E * volume.real Ω)⁻¹) *
          (unitBallVolume E * volume.real Ω) ^ (-2 * s / d) *
          ((d * (2 / d)) / (d + 2 * s)) := by ring
    rw [h_alg, hpi_comb, mul_inv_cancel₀ (by positivity), mul_one]
    dsimp [d]
    field_simp [hd_pos.ne', hdp_pos.ne']
  have hW_pos := weylSumLeadingCoeff_pos hd hΩ_pos hs0
  calc (2 * Real.pi) ^ (-d) * (ballSymbolIntegral E s rk * w2)
      ≤ (2 * Real.pi) ^ (-d) * (ballSymbolIntegral E s rk * volume.real Ω) := by
        gcongr
    _ ≤ (2 * Real.pi) ^ (-d) *
          ((d * unitBallVolume E * A ^ (d + 2 * s)) *
            ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) *
            (((2 / d) * Real.log k + L_A) / (d + 2 * s)) * volume.real Ω) := by
        rw [ballSymbolIntegral_def]
        dsimp [d]
        rw [h_rk_pow_sum]
        have h_neg_sub : Real.log (rk ^ 2) / (d + 2 * s) - 2 / (d + 2 * s) ^ 2 ≤
            ((2 / d) * Real.log k + L_A) / (d + 2 * s) := by
          have h1 : Real.log (rk ^ 2) / (d + 2 * s) ≤
              ((2 / d) * Real.log k + L_A) / (d + 2 * s) :=
            div_le_div_of_nonneg_right h_log_rk_sq hdp_pos.le
          have h2 : 0 < 2 / (d + 2 * s) ^ 2 := by positivity
          linarith
        have h_pref_nn : 0 ≤ (2 * Real.pi) ^ (-d) *
            (d * unitBallVolume E * A ^ (d + 2 * s)) *
            ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) * volume.real Ω := by positivity
        calc (2 * Real.pi) ^ (-d) *
              (d * unitBallVolume E * (A ^ (d + 2 * s) *
                ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d)) *
                (Real.log (rk ^ 2) / (d + 2 * s) - 2 / (d + 2 * s) ^ 2) * volume.real Ω)
            = ((2 * Real.pi) ^ (-d) * (d * unitBallVolume E * A ^ (d + 2 * s)) *
                ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) * volume.real Ω) *
                (Real.log (rk ^ 2) / (d + 2 * s) - 2 / (d + 2 * s) ^ 2) := by ring
          _ ≤ ((2 * Real.pi) ^ (-d) * (d * unitBallVolume E * A ^ (d + 2 * s)) *
                ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) * volume.real Ω) *
                (((2 / d) * Real.log k + L_A) / (d + 2 * s)) :=
              mul_le_mul_of_nonneg_left h_neg_sub h_pref_nn
          _ = (2 * Real.pi) ^ (-d) *
                ((d * unitBallVolume E * A ^ (d + 2 * s)) *
                  ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) *
                  (((2 / d) * Real.log k + L_A) / (d + 2 * s)) * volume.real Ω) := by ring
    _ = weylSumLeadingCoeff E Ω s * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) *
          (Real.log k + (d / 2) * L_A) := by
        rw [← h_prefac_vol_eq]
        field_simp [hd_pos.ne', hdp_pos.ne']
    _ ≤ weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
          C_main * (k : ℝ) ^ (1 + 2 * s / d) :=
        upperBound_alpha_log_step hW_pos.le hα_pos hα_lt1 hs0.le hd_pos hk1 (abs_nonneg _)

end UpperBoundEstimates

end Papers.arxiv_2603_14250
