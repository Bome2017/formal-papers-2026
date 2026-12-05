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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real-Analytic Power and Logarithm Estimates for Theorem 3.2

This module provides the elementary real-variable convexity, logarithm, denominator positivity,
and $\alpha$-perturbation inequalities used in Step 5 of Section 3 of `arXiv:2603.14250v2`
(`Theorem 3.2`).

## Main declarations

- `Papers.arxiv_2603_14250.upperBound_denom_pos`: positivity of the averaged Rayleigh–Ritz
  denominator $\omega r_k^n w_2 - (2\pi)^n k$ under $\sigma_k = c_0 r_k^{-\beta}$.
- `Papers.arxiv_2603_14250.upperBound_alpha_log_step`: asymptotic comparison of
  $W (k + k^\alpha)^{1 + 2s/d} (\ln k + \frac{d}{2} L_A)$ with
  $W k^{1 + 2s/d} \ln k + C_{\mathrm{main}} k^{1 + 2s/d}$.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Step 5
of Theorem 3.2 (`lines 1505–1861`).
-/

public section
noncomputable section

open Set
open scoped Real

namespace Papers.arxiv_2603_14250

section UpperBoundAlgebra

private lemma rpow_add_rpow_le {α q : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1) (hq : 0 ≤ q)
    {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + q) ≤
      (k : ℝ) ^ (1 + q) + (1 + q) * 2 ^ q * (k : ℝ) ^ (α + q) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkα_le : (k : ℝ) ^ α ≤ (k : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge1 hα_lt1.le
  let p : ℝ := 1 + q
  have hp_ge1 : 1 ≤ p := by dsimp [p]; linarith
  have hconv : Convex ℝ (Icc (k : ℝ) (2 * (k : ℝ))) := convex_Icc _ _
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (k : ℝ) (2 * (k : ℝ))) (x := (k : ℝ)) (y := (k : ℝ) + (k : ℝ) ^ α)
    (f := fun t : ℝ ↦ t ^ p) (f' := fun t : ℝ ↦ p * t ^ (p - 1))
    (C := p * (2 * (k : ℝ)) ^ (p - 1))
    (fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans_le ht.1).ne')).hasDerivWithinAt)
    (fun t ht ↦ by
      have hp_nn : 0 ≤ p := by positivity
      have hp1_nn : 0 ≤ p - 1 := by linarith
      have htp_nn : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg (hk_pos.le.trans ht.1) _
      rw [Real.norm_of_nonneg (mul_nonneg hp_nn htp_nn)]
      gcongr
      · exact hk_pos.le.trans ht.1
      · exact ht.2)
    ⟨le_rfl, by linarith⟩
    ⟨by linarith [Real.rpow_nonneg hk_pos.le α], by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left (k : ℝ) ((k : ℝ) ^ α),
    abs_of_nonneg (Real.rpow_nonneg hk_pos.le α), abs_le] at hmv
  have hp1 : p - 1 = q := by dsimp [p]; ring
  have hpow_split : (2 * (k : ℝ)) ^ (p - 1) = 2 ^ q * (k : ℝ) ^ q := by
    rw [hp1, Real.mul_rpow (by norm_num) hk_pos.le]
  have hcomb : (k : ℝ) ^ q * (k : ℝ) ^ α = (k : ℝ) ^ (α + q) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  have h1 := hmv.2
  rw [hpow_split] at h1
  dsimp [p] at h1 ⊢
  nlinarith [show (1 + q) * (2 ^ q * (k : ℝ) ^ q) * (k : ℝ) ^ α =
    (1 + q) * 2 ^ q * (k : ℝ) ^ (α + q) by rw [mul_assoc, mul_assoc, hcomb]; ring]

private lemma rpow_neg_mul_log_le {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-c) * Real.log x ≤ 1 / c := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog_le : c * Real.log x ≤ x ^ c := by
    have h1 : c * Real.log x = Real.log (x ^ c) := by rw [Real.log_rpow hx_pos]
    rw [h1]
    exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hx_pos.le (-c))
  have hpow_one : x ^ (-c) * x ^ c = 1 := by
    rw [← Real.rpow_add hx_pos]
    simp
  rw [hpow_one] at hmul
  rw [le_div_iff₀ hc]
  linarith

/-- Positivity of the averaged Rayleigh–Ritz denominator in Proof Step 5 of Theorem 3.2. -/
lemma upperBound_denom_pos (n : ℕ) (hn : 1 ≤ n)
    {ω volΩ CΩ β α A c₀ rk w2 : ℝ}
    (hω_pos : 0 < ω) (hvol_pos : 0 < volΩ) (hCΩ : 0 ≤ CΩ)
    (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (hβ_eq : β = (n : ℝ) * (1 - α))
    (hA_def : A = (2 * Real.pi) * (ω * volΩ) ^ (-(1 : ℝ) / (n : ℝ)))
    (hc₀_pos : 0 < c₀)
    (hc₀_le : c₀ ≤ (2 * Real.pi) ^ n /
      (2 * (ω * (CΩ + 1) * A ^ ((n : ℝ) - β) * 2 ^ (1 - β / (n : ℝ)))))
    {k : ℕ} (hk1 : 1 ≤ k)
    (hrk_def : rk = A * ((k : ℝ) + (k : ℝ) ^ α) ^ ((1 : ℝ) / (n : ℝ)))
    (h_diff_w2 : volΩ - w2 ≤ CΩ * c₀ * rk ^ (-β)) :
    0 < ω * rk ^ (n : ℝ) * w2 - (2 * Real.pi) ^ (n : ℝ) * (k : ℝ) := by
  let d : ℝ := (n : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  have hrk_pos : 0 < rk := by rw [hrk_def]; positivity
  have h_rk_n_minus_β : rk ^ (d - β) ≤ A ^ (d - β) * 2 ^ (1 - β / d) * (k : ℝ) ^ α := by
    have h1 : rk ^ (d - β) = A ^ (d - β) * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 - β / d) := by
      rw [hrk_def, Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2
      dsimp [d]
      field_simp [hd_pos.ne']
    have h1_minus_β : 1 - β / d = α := by
      rw [hβ_eq]
      field_simp [hd_pos.ne']
      ring
    have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkα_le : (k : ℝ) ^ α ≤ (k : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 hα_lt1.le
    rw [h1, h1_minus_β]
    calc A ^ (d - β) * ((k : ℝ) + (k : ℝ) ^ α) ^ α
        ≤ A ^ (d - β) * (2 * (k : ℝ)) ^ α := by gcongr; linarith
      _ = A ^ (d - β) * 2 ^ α * (k : ℝ) ^ α := by
          rw [Real.mul_rpow (by norm_num) hk_pos.le]; ring
  have h_vol_id : ω * rk ^ d * volΩ = (2 * Real.pi) ^ d * ((k : ℝ) + (k : ℝ) ^ α) := by
    have hrd : rk ^ d = (2 * Real.pi) ^ d *
        ((ω * volΩ)⁻¹ * ((k : ℝ) + (k : ℝ) ^ α)) := by
      rw [hrk_def, hA_def, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hpi_pos.le (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have he1 : -(1 : ℝ) / d * d = -1 := by field_simp [hd_pos.ne']
      have he2 : (1 : ℝ) / d * d = 1 := by field_simp [hd_pos.ne']
      rw [he1, he2, Real.rpow_neg_one, Real.rpow_one, mul_assoc]
    rw [hrd]
    have h_alg : ω * ((2 * Real.pi) ^ d * ((ω * volΩ)⁻¹ * ((k : ℝ) + (k : ℝ) ^ α))) * volΩ =
        ((ω * volΩ) * (ω * volΩ)⁻¹) * ((2 * Real.pi) ^ d * ((k : ℝ) + (k : ℝ) ^ α)) := by ring
    rw [h_alg, mul_inv_cancel₀ (by positivity), one_mul]
  have h_rk_mul : rk ^ d * rk ^ (-β) = rk ^ (d - β) := by
    rw [← Real.rpow_add hrk_pos, sub_eq_add_neg]
  have h_sub_bound : ω * rk ^ d * (volΩ - w2) ≤
      (1 / 2) * (2 * Real.pi) ^ d * (k : ℝ) ^ α := by
    calc ω * rk ^ d * (volΩ - w2)
        ≤ ω * rk ^ d * (CΩ * c₀ * rk ^ (-β)) := by gcongr
      _ = ω * CΩ * c₀ * (rk ^ d * rk ^ (-β)) := by ring
      _ ≤ ω * (CΩ + 1) * c₀ * rk ^ (d - β) := by
          rw [h_rk_mul]
          have : 0 ≤ ω * c₀ * rk ^ (d - β) := by positivity
          nlinarith
      _ ≤ ω * (CΩ + 1) * c₀ * (A ^ (d - β) * 2 ^ (1 - β / d) * (k : ℝ) ^ α) := by gcongr
      _ = (c₀ * (ω * (CΩ + 1) * A ^ (d - β) * 2 ^ (1 - β / d))) * (k : ℝ) ^ α := by ring
      _ ≤ ((2 * Real.pi) ^ n / 2) * (k : ℝ) ^ α := by
          have hc₀_bound : c₀ * (ω * (CΩ + 1) * A ^ (d - β) * 2 ^ (1 - β / d)) ≤
              (2 * Real.pi) ^ n / 2 := by
            have hden_pos : 0 < ω * (CΩ + 1) * A ^ (d - β) * 2 ^ (1 - β / d) := by positivity
            rw [le_div_iff₀ (by positivity)] at hc₀_le
            linarith
          gcongr
      _ = (1 / 2) * (2 * Real.pi) ^ d * (k : ℝ) ^ α := by
          dsimp [d]
          rw [Real.rpow_natCast]
          ring
  have h_pi_kα_pos : 0 < (2 * Real.pi) ^ d * (k : ℝ) ^ α := by positivity
  dsimp [d] at h_vol_id h_sub_bound h_pi_kα_pos
  linarith

/-- Perturbation algebra separating the leading `k^{1+2s/d} ln k` term from `C_main k^{1+2s/d}`. -/
lemma upperBound_alpha_log_step {W d s α L_A : ℝ}
    (hW_nn : 0 ≤ W) (hα_pos : 0 < α) (hα_lt1 : α < 1) (hs_nn : 0 ≤ s) (hd_pos : 0 < d)
    {k : ℕ} (hk1 : 1 ≤ k) (hLA_nn : 0 ≤ L_A) :
    W * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) * (Real.log k + (d / 2) * L_A) ≤
      W * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
        W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α)) +
          (d / 2) * (1 + (1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A) *
          (k : ℝ) ^ (1 + 2 * s / d) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  let C_main : ℝ := W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α)) +
    (d / 2) * (1 + (1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A)
  change W * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) * (Real.log k + (d / 2) * L_A) ≤
    W * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k + C_main * (k : ℝ) ^ (1 + 2 * s / d)
  have h_step1 : W * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) * (Real.log k + (d / 2) * L_A) ≤
      W * ((k : ℝ) ^ (1 + 2 * s / d) +
        (1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) *
        (Real.log k + (d / 2) * L_A) := by
    have hlog_nn : 0 ≤ Real.log k + (d / 2) * L_A := by
      have : 0 ≤ Real.log k := Real.log_nonneg hk_ge1
      positivity
    have h_pow := rpow_add_rpow_le hα_pos hα_lt1 (show 0 ≤ 2 * s / d by positivity) hk1
    gcongr
  have h_k_split : (k : ℝ) ^ (α + 2 * s / d) =
      (k : ℝ) ^ (1 + 2 * s / d) * (k : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  have h_kα_le_1 : (k : ℝ) ^ (α - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by linarith)
  have h_log_alpha : (k : ℝ) ^ (α - 1) * Real.log k ≤ 1 / (1 - α) := by
    rw [show α - 1 = -(1 - α) by ring]
    exact rpow_neg_mul_log_le (sub_pos.mpr hα_lt1) hk_ge1
  have hk_pow_nn : 0 ≤ (k : ℝ) ^ (1 + 2 * s / d) := Real.rpow_nonneg hk_pos.le _
  have h_log_term : (k : ℝ) ^ (α + 2 * s / d) * Real.log k ≤
      (1 / (1 - α)) * (k : ℝ) ^ (1 + 2 * s / d) := by
    rw [h_k_split, mul_assoc]
    calc (k : ℝ) ^ (1 + 2 * s / d) * ((k : ℝ) ^ (α - 1) * Real.log k)
        ≤ (k : ℝ) ^ (1 + 2 * s / d) * (1 / (1 - α)) :=
          mul_le_mul_of_nonneg_left h_log_alpha hk_pow_nn
      _ = (1 / (1 - α)) * (k : ℝ) ^ (1 + 2 * s / d) := by ring
  have h_const_term : (k : ℝ) ^ (α + 2 * s / d) ≤ (k : ℝ) ^ (1 + 2 * s / d) := by
    rw [h_k_split]
    calc (k : ℝ) ^ (1 + 2 * s / d) * (k : ℝ) ^ (α - 1)
        ≤ (k : ℝ) ^ (1 + 2 * s / d) * 1 := mul_le_mul_of_nonneg_left h_kα_le_1 hk_pow_nn
      _ = (k : ℝ) ^ (1 + 2 * s / d) := mul_one _
  have h_nonneg1 : 0 ≤ W * ((1 + 2 * s / d) * 2 ^ (2 * s / d)) := by positivity
  have h_b1 : W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) * Real.log k ≤
      W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α))) * (k : ℝ) ^ (1 + 2 * s / d) := by
    calc W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) * Real.log k
        = (W * ((1 + 2 * s / d) * 2 ^ (2 * s / d))) *
            ((k : ℝ) ^ (α + 2 * s / d) * Real.log k) := by ring
      _ ≤ (W * ((1 + 2 * s / d) * 2 ^ (2 * s / d))) *
            ((1 / (1 - α)) * (k : ℝ) ^ (1 + 2 * s / d)) :=
          mul_le_mul_of_nonneg_left h_log_term h_nonneg1
      _ = W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α))) *
            (k : ℝ) ^ (1 + 2 * s / d) := by ring
  have h_b2 : W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) *
      ((d / 2) * L_A) ≤
      W * ((d / 2) * ((1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A) *
        (k : ℝ) ^ (1 + 2 * s / d) := by
    calc W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) * ((d / 2) * L_A)
        = (W * ((d / 2) * L_A)) * ((1 + 2 * s / d) * 2 ^ (2 * s / d)) *
            (k : ℝ) ^ (α + 2 * s / d) := by ring
      _ ≤ (W * ((d / 2) * L_A)) * ((1 + 2 * s / d) * 2 ^ (2 * s / d)) *
            (k : ℝ) ^ (1 + 2 * s / d) :=
          mul_le_mul_of_nonneg_left h_const_term (by positivity)
      _ = W * ((d / 2) * ((1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A) *
            (k : ℝ) ^ (1 + 2 * s / d) := by ring
  have h_expand : W * ((k : ℝ) ^ (1 + 2 * s / d) +
      (1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) *
      (Real.log k + (d / 2) * L_A) =
      W * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
        W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) * Real.log k +
        W * ((d / 2) * 1 * L_A) * (k : ℝ) ^ (1 + 2 * s / d) +
        W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (k : ℝ) ^ (α + 2 * s / d)) * ((d / 2) * L_A) := by
    ring
  have h_cmain : W * ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α))) *
      (k : ℝ) ^ (1 + 2 * s / d) +
      W * ((d / 2) * 1 * L_A) * (k : ℝ) ^ (1 + 2 * s / d) +
      W * ((d / 2) * ((1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A) *
        (k : ℝ) ^ (1 + 2 * s / d) =
      C_main * (k : ℝ) ^ (1 + 2 * s / d) := by
    dsimp [C_main]; ring
  linarith

end UpperBoundAlgebra

end Papers.arxiv_2603_14250
