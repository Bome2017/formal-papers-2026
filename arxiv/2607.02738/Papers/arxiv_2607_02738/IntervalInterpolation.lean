module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02738.CarmichaelProducts
public import Papers.arxiv_2607_02738.Defs

import PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_02738.AuxiliaryPrime
import Papers.arxiv_2607_02738.MainTheorem
import Papers.arxiv_2607_02738.PrimePools
import Papers.arxiv_2607_02738.ShiftedPools

/-!
# Interval Interpolation Across $[X(y), X(y+1)]$

This module fills the Section 8 interval-extension gap of Thomas Wright, *"$(a,a)$-Carmichael
numbers and greatest common divisors of $p-a$"* (`arXiv:2607.02738v2`) across
$[X(y), X(y + 1)]$ under standard Lean axioms, without relying on the refuted inequality
`X(y + 1) - X(y) ≤ y^(y^2) * X(y)` (`targetThresholdX_diff_gt_of_three_le`).

Instead of shifting `X₀` down to `X(y)`, the proof chooses an interpolated prime-multiplicity
parameter `t = ⌊(log X₀ - log P_ub) / (2 * log B)⌋` in
`pow_div_le_card_carmichaelFactorFamily` for any `X₀ ∈ [X(y), X(y + 1)]`, tracks the factor
bounds uniformly across the interval, and relates `log (log y) / log y` to `iterLogRatio X₀` via
monotonicity of iterated logarithms and `targetThresholdX_lookup_table`.

## Main declarations

- `Papers.arxiv_2607_02738.eventually_exists_targetThresholdX_mem_Icc`: for `0 ≤ A`, any
  sufficiently large `X₀ : ℝ` lies in `[targetThresholdX A y, targetThresholdX A (y + 1))` for
  some arbitrarily large `y : ℕ`.
- `Papers.arxiv_2607_02738.eventually_fixedGcdCarmichaelCount_interval_ge`: uniform lower bound
  `X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ fixedGcdCarmichaelCount ν X₀ a` across
  `Set.Icc (targetThresholdX A y) (targetThresholdX A (y + 1))` for sufficiently large `y` when
  `a ≠ 0`.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 8 Theorem 4 (`\label{ThmX0}`, lines 602--625): interval interpolation replacing the
  refuted step at line 608.

## Formalization notes

- Theorem 4 (`\label{ThmX0}`, line 608) claims `X(y + 1) - X(y) ≤ y^(y^2) * X(y)`, refuted by
  `targetThresholdX_diff_gt_of_three_le`. `eventually_fixedGcdCarmichaelCount_interval_ge` proves
  the full interval lower bound on `[X(y), X(y + 1)]` directly by varying `t` in
  `pow_div_le_card_carmichaelFactorFamily`.
-/

public section

namespace Papers.arxiv_2607_02738

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 < Real.log (z : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (2.7182818286 : ℝ) < (3 : ℝ) := by norm_num
  exact (Real.exp_one_lt_d9.trans h3).trans_le (by exact_mod_cast hz)

private lemma one_lt_llog_of_twenty_eight_le {y : ℕ} (hy : 28 ≤ y) :
    1 < Real.log (Real.log (y : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (y : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le (by omega))
  have hexp3 : Real.exp 3 < (y : ℝ) := by
    have he : Real.exp 1 < (2.72 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h3 : (2.72 : ℝ) ^ 3 < (28 : ℝ) := by norm_num
    exact h1 ▸ (h2.trans h3).trans_le (by exact_mod_cast hy)
  have hlog3 : 3 < Real.log (y : ℝ) := (Real.lt_log_iff_exp_lt hy_pos).mpr hexp3
  rw [Real.lt_log_iff_exp_lt hlog_pos]
  exact (Real.exp_one_lt_d9.trans (by norm_num)).trans hlog3

private lemma log_targetThresholdX_succ_le {A : ℝ} (hA : 0 ≤ A) {y : ℕ} (hy : 28 ≤ y) :
    Real.log (targetThresholdX A (y + 1)) ≤
      144 * (y : ℝ) ^ (y + 2) *
        ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hy3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 3 ≤ y)
  have hy1_3 : (3 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlog1 : 1 < Real.log (y : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (y : ℝ) := zero_lt_one.trans hlog1
  have hll_1 : 1 < Real.log (Real.log (y : ℝ)) := one_lt_llog_of_twenty_eight_le hy
  have hll_pos : 0 < Real.log (Real.log (y : ℝ)) := zero_lt_one.trans hll_1
  set Sy : ℝ := (Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))
  set Sy1 : ℝ := (Real.log ((y + 1 : ℕ) : ℝ)) ^ 2 +
    2 * A * Real.log (Real.log ((y + 1 : ℕ) : ℝ))
  have hSy_nn : 0 ≤ Sy := by positivity
  have hSy1_nn : 0 ≤ Sy1 := by
    have h1 := one_lt_log_of_three_le (by omega : 3 ≤ y + 1)
    have h2 : 0 ≤ Real.log (Real.log ((y + 1 : ℕ) : ℝ)) := Real.log_nonneg h1.le
    dsimp [Sy1]; positivity
  have hlog_y1_le : Real.log ((y + 1 : ℕ) : ℝ) ≤ 2 * Real.log (y : ℝ) := by
    have hmul : ((y + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by push_cast; linarith
    have h1 := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hll_y1_le : Real.log (Real.log ((y + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (y : ℝ)) := by
    have hy1_log_pos : 0 < Real.log ((y + 1 : ℕ) : ℝ) :=
      zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y + 1))
    have h1 := Real.log_le_log hy1_log_pos hlog_y1_le
    rw [Real.log_mul two_ne_zero hlog_pos.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hSy1_le : Sy1 ≤ 4 * Sy := by
    have hlog_y1_nn : 0 ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
      (zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y + 1))).le
    have hsq : (Real.log ((y + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (y : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_y1_nn hlog_y1_le 2
      linarith
    have h2A : 2 * A * Real.log (Real.log ((y + 1 : ℕ) : ℝ)) ≤
        4 * A * Real.log (Real.log (y : ℝ)) := by nlinarith
    dsimp [Sy1, Sy]; nlinarith
  have hlog_le_exp : Real.log ((y + 1 : ℕ) : ℝ) ≤ (y : ℝ) + 2 := by
    have h1 : Real.log ((y + 1 : ℕ) : ℝ) ≤ ((y + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    push_cast at h1 ⊢; linarith
  have hy1_ge1 : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hrpow_cmp : ((y + 1 : ℕ) : ℝ) ^ (Real.log ((y + 1 : ℕ) : ℝ)) ≤
      ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) :=
    Real.rpow_le_rpow_of_exponent_le hy1_ge1 hlog_le_exp
  have hpow_ratio : ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) ≤ 9 * (y : ℝ) ^ (y + 2) := by
    have hbase : ((y + 1 : ℕ) : ℝ) = (y : ℝ) * (1 + 1 / (y : ℝ)) := by
      push_cast; field_simp [hy_pos.ne']
    have hrhs : (y : ℝ) ^ ((y : ℝ) + 2) = (y : ℝ) ^ (y + 2) := by
      rw [← Real.rpow_natCast (y : ℝ) (y + 2)]; push_cast; rfl
    rw [hbase, Real.mul_rpow hy_pos.le (by positivity), hrhs]
    have hadd_exp : 1 + 1 / (y : ℝ) ≤ Real.exp (1 / (y : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (y : ℝ))]
    have hexp_pow : (1 + 1 / (y : ℝ)) ^ ((y : ℝ) + 2) ≤ Real.exp (((y : ℝ) + 2) / (y : ℝ)) := by
      calc (1 + 1 / (y : ℝ)) ^ ((y : ℝ) + 2)
          ≤ (Real.exp (1 / (y : ℝ))) ^ ((y : ℝ) + 2) :=
            Real.rpow_le_rpow (by positivity) hadd_exp (by positivity)
        _ = Real.exp (((y : ℝ) + 2) / (y : ℝ)) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
    have hfrac_le : ((y : ℝ) + 2) / (y : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hy_pos]; linarith
    have hexp2 : Real.exp 2 < 9 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hfac : (1 + 1 / (y : ℝ)) ^ ((y : ℝ) + 2) ≤ 9 :=
      hexp_pow.trans ((Real.exp_le_exp.mpr hfrac_le).trans hexp2.le)
    calc (y : ℝ) ^ (y + 2) * (1 + 1 / (y : ℝ)) ^ ((y : ℝ) + 2)
        ≤ (y : ℝ) ^ (y + 2) * 9 := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 9 * (y : ℝ) ^ (y + 2) := by ring
  rw [targetThresholdX_eq_real, log_targetThresholdXReal hy1_3]
  have hcast_exp : (((y + 1 : ℕ) : ℝ) + 1) = (y : ℝ) + 2 := by push_cast; ring
  rw [hcast_exp]
  calc 2 * ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) * Sy1 +
        2 * ((y + 1 : ℕ) : ℝ) ^ (Real.log ((y + 1 : ℕ) : ℝ)) * Sy1
      ≤ 2 * ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) * Sy1 +
          2 * ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) * Sy1 := by gcongr
    _ = 4 * ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) * Sy1 := by ring
    _ ≤ 4 * (9 * (y : ℝ) ^ (y + 2)) * (4 * Sy) := by gcongr
    _ = 144 * (y : ℝ) ^ (y + 2) * Sy := by ring

private lemma tendsto_log_div_self_real :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine ((tendsto_exp_mul_div_rpow_atTop 1 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Function.comp_apply, Real.rpow_def_of_pos hx]
  refine h.inv_tendsto_atTop.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with _ _; simp [inv_div]

private lemma tendsto_llog_div_log_nat :
    Filter.Tendsto (fun y : ℕ ↦ Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_log_div_self_real.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_interval_err_helpers {A : ℝ} (hA : 2 ≤ A)
    {η₂ η₃ η₄ : ℝ} (hη₃ : 0 < η₃) (hη₄ : 0 < η₄) :
    ∀ᶠ y : ℕ in Filter.atTop,
      ((2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) + ((y : ℝ) + 2) * Real.log (y : ℝ) ≤
          η₃ * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ))) ∧
        (Real.exp (y : ℝ) + 2 < (y : ℝ) ^ y / 2) ∧
        ((y : ℝ) ^ (y + 2) < (y : ℝ) ^ ((y : ℝ) * Real.log (y : ℝ) -
          (2 + η₂) * (y : ℝ) * Real.log (Real.log (y : ℝ)))) ∧
        ((2 + η₂ + η₃) * (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) ≤ 1 / 2) ∧
        (2 * (y : ℝ) ^ (Real.log (y : ℝ)) *
            ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))) +
          2 * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
            (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ))) +
          2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
          η₄ * (2 * (y : ℝ) ^ (y + 1) *
            ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ)))) *
            (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ))) := by
  have ht_log := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_llog := Real.tendsto_log_atTop.comp ht_log
  have ht_inv_log : Filter.Tendsto (fun y : ℕ ↦ (Real.log (y : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ht_log
  have ht_inv_llog :
      Filter.Tendsto (fun y : ℕ ↦ (Real.log (Real.log (y : ℝ)))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ht_llog
  have h_e1 : ∀ᶠ y : ℕ in Filter.atTop,
      (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) + ((y : ℝ) + 2) * Real.log (y : ℝ) ≤
        η₃ * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) := by
    have hm1 := ht_inv_log.const_mul (2 * A + 1)
    have hm2 := ht_inv_llog.const_mul (2 : ℝ)
    rw [mul_zero] at hm1 hm2
    have hsum := hm1.add hm2
    rw [add_zero] at hsum
    filter_upwards [hsum.eventually (Iic_mem_nhds hη₃), Filter.eventually_ge_atTop 28]
      with y hy hy28
    have hy2 : (y : ℝ) + 2 ≤ 2 * (y : ℝ) := by
      have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 2 ≤ y)
      linarith
    have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y))
    have hll_pos := zero_lt_one.trans (one_lt_llog_of_twenty_eight_le hy28)
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hy (by positivity :
      0 ≤ (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)))
    have hrew : ((2 * A + 1) * (Real.log (y : ℝ))⁻¹ + 2 * (Real.log (Real.log (y : ℝ)))⁻¹) *
        ((y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ))) =
        (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) +
          2 * (y : ℝ) * Real.log (y : ℝ) := by
      field_simp [hlog_pos.ne', hll_pos.ne']
    have hle2 : ((y : ℝ) + 2) * Real.log (y : ℝ) ≤ 2 * (y : ℝ) * Real.log (y : ℝ) := by gcongr
    linarith
  have h_e2 : ∀ᶠ y : ℕ in Filter.atTop, Real.exp (y : ℝ) + 2 < (y : ℝ) ^ y / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 12] with y hy12
    have he : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have hy6 : (6 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 6 ≤ y)
    have hexp_eq : Real.exp (y : ℝ) = (Real.exp 1) ^ y := by rw [← Real.exp_nat_mul, mul_one]
    have h1 : (Real.exp 1) ^ y ≤ (3 : ℝ) ^ y := pow_le_pow_left₀ (Real.exp_pos _).le he.le y
    have h2 : (6 : ℝ) ^ y ≤ (y : ℝ) ^ y := pow_le_pow_left₀ (by norm_num) hy6 y
    have h6 : (6 : ℝ) ^ y = (2 : ℝ) ^ y * (3 : ℝ) ^ y := by rw [← mul_pow]; norm_num
    have h212 : (4096 : ℝ) ≤ (2 : ℝ) ^ y := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hy12
      norm_num at this ⊢; exact this
    have h3y : (1 : ℝ) ≤ (3 : ℝ) ^ y := one_le_pow₀ (by norm_num)
    nlinarith
  have h_e3 : ∀ᶠ y : ℕ in Filter.atTop,
      (y : ℝ) ^ (y + 2) < (y : ℝ) ^ ((y : ℝ) * Real.log (y : ℝ) -
        (2 + η₂) * (y : ℝ) * Real.log (Real.log (y : ℝ))) := by
    filter_upwards [tendsto_llog_div_log_nat.eventually (Iic_mem_nhds
        (by positivity : (0 : ℝ) < 1 / (2 * (2 + |η₂|)))),
      ht_log.eventually (Filter.eventually_gt_atTop 6),
      Filter.eventually_ge_atTop 28] with y hrat hlog6 hy28
    have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y))
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
    have hll_pos := zero_lt_one.trans (one_lt_llog_of_twenty_eight_le hy28)
    have h1 : Real.log (Real.log (y : ℝ)) ≤ 1 / (2 * (2 + |η₂|)) * Real.log (y : ℝ) := by
      rwa [div_le_iff₀ hlog_pos] at hrat
    have h2 : (2 + η₂) * Real.log (Real.log (y : ℝ)) ≤ Real.log (y : ℝ) / 2 := by
      have hc : (2 + η₂) ≤ (2 + |η₂|) := by linarith [le_abs_self η₂]
      calc (2 + η₂) * Real.log (Real.log (y : ℝ))
          ≤ (2 + |η₂|) * Real.log (Real.log (y : ℝ)) := by gcongr
        _ ≤ (2 + |η₂|) * (1 / (2 * (2 + |η₂|)) * Real.log (y : ℝ)) := by gcongr
        _ = Real.log (y : ℝ) / 2 := by
            have hne : (2 + |η₂|) ≠ 0 := by positivity
            field_simp [hne]
    have h3 : (y : ℝ) + 2 < (y : ℝ) * (Real.log (y : ℝ) / 2) := by
      have hlog6' : (6 : ℝ) < Real.log (y : ℝ) := hlog6
      have hy2' : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 2 ≤ y)
      nlinarith
    have hexp_lt : ((y + 2 : ℕ) : ℝ) < (y : ℝ) * Real.log (y : ℝ) -
        (2 + η₂) * (y : ℝ) * Real.log (Real.log (y : ℝ)) := by
      push_cast; nlinarith
    rw [← Real.rpow_natCast (y : ℝ) (y + 2)]
    exact Real.rpow_lt_rpow_of_exponent_lt hy1 hexp_lt
  have h_e4 : ∀ᶠ y : ℕ in Filter.atTop,
      (2 + η₂ + η₃) * (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) ≤ 1 / 2 := by
    have hm := tendsto_llog_div_log_nat.const_mul (2 + |η₂| + η₃)
    rw [mul_zero] at hm
    filter_upwards [hm.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      Filter.eventually_ge_atTop 28] with y hy hy28
    have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y))
    have hll_pos := zero_lt_one.trans (one_lt_llog_of_twenty_eight_le hy28)
    have hrat_nn : 0 ≤ Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ) := by positivity
    calc (2 + η₂ + η₃) * (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ))
        ≤ (2 + |η₂| + η₃) * (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self η₂]) hrat_nn
      _ ≤ 1 / 2 := hy
  have h_e5 : ∀ᶠ y : ℕ in Filter.atTop,
      2 * (y : ℝ) ^ (Real.log (y : ℝ)) *
          ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))) +
        2 * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
          (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ))) +
        2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
        η₄ * (2 * (y : ℝ) ^ (y + 1) *
          ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ)))) *
          (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) := by
    have ht_inv_y : Filter.Tendsto (fun y : ℕ ↦ ((y : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht_exp : Filter.Tendsto (fun y : ℕ ↦ (y : ℝ) * (1 / 2 : ℝ) ^ y)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-(Real.log 2) * x))
          Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using
          tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2) (Real.log_pos (by norm_num))
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards with y
      simp only [Function.comp_apply, neg_mul, Real.exp_neg]
      rw [mul_comm (Real.log 2) (y : ℝ), Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), ← inv_pow, one_div]
    have ht_comb : Filter.Tendsto (fun y : ℕ ↦
        (1 + 2 * A) / (y : ℝ) + (2 * A + 2) / (y : ℝ) + (y : ℝ) * (1 / 2 : ℝ) ^ y)
        Filter.atTop (nhds 0) := by
      have hm1 := ht_inv_y.const_mul (1 + 2 * A)
      have hm2 := ht_inv_y.const_mul (2 * A + 2)
      rw [mul_zero] at hm1 hm2
      have hs := (hm1.add hm2).add ht_exp
      rw [add_zero, add_zero] at hs
      refine hs.congr' ?_
      filter_upwards with y; simp only [div_eq_mul_inv]
    filter_upwards [ht_comb.eventually (Iic_mem_nhds hη₄), Filter.eventually_ge_atTop 28]
      with y hy hy28
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
    have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y))
    have hll_1 := one_lt_llog_of_twenty_eight_le hy28
    have hll_le_log : Real.log (Real.log (y : ℝ)) ≤ Real.log (y : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have hll_le_sq : Real.log (Real.log (y : ℝ)) ≤ (Real.log (y : ℝ)) ^ 2 := by nlinarith
    have hlog_le_y : Real.log (y : ℝ) ≤ (y : ℝ) :=
      (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    have hlog_sq_le : (Real.log (y : ℝ)) ^ 2 ≤ (y : ℝ) * Real.log (y : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hlog_le_y hlog_pos.le
    have hlog_le_y1 : Real.log (y : ℝ) ≤ (y : ℝ) - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hpow_log : (y : ℝ) ^ (Real.log (y : ℝ)) ≤ (y : ℝ) ^ (y - 1) := by
      rw [← Real.rpow_natCast (y : ℝ) (y - 1), Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hy1 hlog_le_y1
    have hy_pow_split : (y : ℝ) ^ (y + 1) = (y : ℝ) ^ (y - 1) * (y : ℝ) ^ 2 := by
      have heq : y + 1 = (y - 1) + 2 := by omega
      rw [heq, pow_add]
    have hden_ge : 2 * (y : ℝ) ^ (y + 1) * (Real.log (y : ℝ)) ^ 2 ≤
        2 * (y : ℝ) ^ (y + 1) *
          ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))) := by
      have hnn : 0 ≤ 2 * A * Real.log (Real.log (y : ℝ)) := by nlinarith
      gcongr; linarith
    have hden_r : 2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ) ≤
        (2 * (y : ℝ) ^ (y + 1) *
          ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ)))) *
          (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) := by
      have h1 : (2 * (y : ℝ) ^ (y + 1) * (Real.log (y : ℝ)) ^ 2) *
          (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) =
          2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) := by
        field_simp [hlog_pos.ne']
      have h2 : 2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ) ≤
          2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hll_1.le
      calc 2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)
          ≤ 2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) := h2
        _ = (2 * (y : ℝ) ^ (y + 1) * (Real.log (y : ℝ)) ^ 2) *
              (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) := h1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hden_ge (by positivity)
    have hD_pos : 0 < 2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ) := by positivity
    have ht1 : 2 * (y : ℝ) ^ (Real.log (y : ℝ)) *
          ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))) ≤
        ((1 + 2 * A) / (y : ℝ)) * (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by
      have hS : (Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ)) ≤
          (1 + 2 * A) * (Real.log (y : ℝ)) ^ 2 := by nlinarith
      calc 2 * (y : ℝ) ^ (Real.log (y : ℝ)) *
              ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ)))
          ≤ 2 * (y : ℝ) ^ (y - 1) * ((1 + 2 * A) * (Real.log (y : ℝ)) ^ 2) := by gcongr
        _ ≤ 2 * (y : ℝ) ^ (y - 1) * ((1 + 2 * A) * ((y : ℝ) * Real.log (y : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (by positivity)
        _ = ((1 + 2 * A) / (y : ℝ)) *
              (2 * ((y : ℝ) ^ (y - 1) * (y : ℝ) ^ 2) * Real.log (y : ℝ)) := by
            field_simp [hy_pos.ne']
        _ = ((1 + 2 * A) / (y : ℝ)) * (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by
            rw [← hy_pow_split]
    have ht2 : 2 * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
          (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ))) ≤
        ((2 * A + 2) / (y : ℝ)) * (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by
      have hS : (y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
            (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) ≤
          (2 * A + 2) * (y : ℝ) * (Real.log (y : ℝ)) ^ 2 := by
        have hterm : (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) ≤
            (2 * A + 1) * (y : ℝ) * (Real.log (y : ℝ)) ^ 2 := by gcongr
        linarith
      have hy3_y : (y : ℝ) ^ 3 ≤ (y : ℝ) ^ (y + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ y) (by omega : 3 ≤ y + 1)
      calc 2 * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
              (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)))
          ≤ 2 * ((2 * A + 2) * (y : ℝ) * (Real.log (y : ℝ)) ^ 2) := by gcongr
        _ ≤ 2 * ((2 * A + 2) * (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (by norm_num)
        _ = ((2 * A + 2) / (y : ℝ)) * (2 * (y : ℝ) ^ 3 * Real.log (y : ℝ)) := by
            field_simp [hy_pos.ne']
        _ ≤ ((2 * A + 2) / (y : ℝ)) * (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by gcongr
    have ht3 : 2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
        ((y : ℝ) * (1 / 2 : ℝ) ^ y) * (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by
      have hratio : Real.exp (y : ℝ) / (y : ℝ) ^ y ≤ (1 / 2 : ℝ) ^ y := by
        rw [show Real.exp (y : ℝ) = (Real.exp 1) ^ y by rw [← Real.exp_nat_mul, mul_one], ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ y
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hy6 : (6 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 6 ≤ y)
        rw [div_le_iff₀ hy_pos]; linarith
      have hexp_le : Real.exp (y : ℝ) ≤ (1 / 2 : ℝ) ^ y * (y : ℝ) ^ y := by
        rwa [div_le_iff₀ (by positivity)] at hratio
      have hy_succ : (y : ℝ) ^ (y + 1) = (y : ℝ) ^ y * (y : ℝ) := by rw [pow_succ]
      calc 2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ)
          ≤ 2 * ((1 / 2 : ℝ) ^ y * (y : ℝ) ^ y) * ((y : ℝ) * (y : ℝ)) * Real.log (y : ℝ) := by
            gcongr
        _ = ((y : ℝ) * (1 / 2 : ℝ) ^ y) *
              (2 * ((y : ℝ) ^ y * (y : ℝ)) * Real.log (y : ℝ)) := by ring
        _ = ((y : ℝ) * (1 / 2 : ℝ) ^ y) * (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by
            rw [← hy_succ]
    have hsum_le : 2 * (y : ℝ) ^ (Real.log (y : ℝ)) *
          ((Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))) +
        2 * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
          (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ))) +
        2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
        ((1 + 2 * A) / (y : ℝ) + (2 * A + 2) / (y : ℝ) + (y : ℝ) * (1 / 2 : ℝ) ^ y) *
          (2 * (y : ℝ) ^ (y + 1) * Real.log (y : ℝ)) := by linarith
    exact (hsum_le.trans (mul_le_mul_of_nonneg_right hy hD_pos.le)).trans
      ((mul_le_mul_of_nonneg_left hden_r hη₄.le).trans_eq (mul_assoc _ _ _).symm)
  filter_upwards [h_e1, h_e2, h_e3, h_e4, h_e5] with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma eventually_iterLogRatio_interval_ge {A : ℝ} (hA : 0 ≤ A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y : ℕ in Filter.atTop,
      Real.exp (Real.exp (Real.exp 1)) < targetThresholdX A y ∧
        (1 - δ) * (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) ≤
          Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
            Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) := by
  have htbl := targetThresholdX_lookup_table hA
  have hL3 := htbl.2.2.1
  have hL4 := htbl.2.2.2.1
  have hL3_shift : Filter.Tendsto (fun y : ℕ ↦
      Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) / Real.log ((y + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := hL3.comp (Filter.tendsto_add_atTop_nat 1)
  have hlog_ratio : Filter.Tendsto (fun y : ℕ ↦
      Real.log ((y + 1 : ℕ) : ℝ) / Real.log (y : ℝ)) Filter.atTop (nhds 1) := by
    have hlog2 : Filter.Tendsto (fun y : ℕ ↦ 1 + Real.log 2 / Real.log (y : ℝ))
        Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := Real.log 2)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have ha := (tendsto_const_nhds (x := (1 : ℝ))).add h
      rwa [add_zero] at ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog2 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with y hy3
      have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
      have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le hy3)
      rw [one_le_div hlog_pos]
      exact Real.log_le_log hy_pos (by push_cast; linarith)
    · filter_upwards [Filter.eventually_ge_atTop 3] with y hy3
      have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
      have hy3R : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
      have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le hy3)
      rw [div_le_iff₀ hlog_pos, one_add_mul, div_mul_cancel₀ _ hlog_pos.ne',
        add_comm (Real.log (y : ℝ)), ← Real.log_mul two_ne_zero hy_pos.ne']
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hquot : Filter.Tendsto (fun y : ℕ ↦
      (Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
        Real.log (Real.log (y : ℝ))) /
      ((Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) /
        Real.log ((y + 1 : ℕ) : ℝ)) *
       (Real.log ((y + 1 : ℕ) : ℝ) / Real.log (y : ℝ)))) Filter.atTop (nhds 1) := by
    have hdiv := hL4.div (hL3_shift.mul hlog_ratio) (by norm_num)
    rw [mul_one, div_one] at hdiv
    exact hdiv
  have hX_big : ∀ᶠ y : ℕ in Filter.atTop,
      Real.exp (Real.exp (Real.exp 1)) < targetThresholdX A y :=
    (tendsto_targetThresholdX_atTop hA).eventually
      (Filter.eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))))
  filter_upwards [hquot.eventually (Ici_mem_nhds (by linarith : 1 - δ < 1)), hX_big,
    Filter.eventually_ge_atTop 28] with y hq hXb hy28
  refine ⟨hXb, ?_⟩
  have hlog_pos := zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y))
  have hlog1_pos := zero_lt_one.trans (one_lt_log_of_three_le (by omega : 3 ≤ y + 1))
  have hll_pos := zero_lt_one.trans (one_lt_llog_of_twenty_eight_le hy28)
  have hL3y1_pos : 0 < Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) := by
    have hmono : targetThresholdX A y ≤ targetThresholdX A (y + 1) := by
      rw [targetThresholdX_eq_real, targetThresholdX_eq_real]
      exact (strictMonoOn_targetThresholdXReal hA).monotoneOn
        (show (y : ℝ) ∈ Set.Ici 3 from Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ y)))
        (show ((y + 1 : ℕ) : ℝ) ∈ Set.Ici 3 from
          Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ y + 1)))
        (by push_cast; linarith)
    have hX3 : Real.exp (Real.exp (Real.exp 1)) < targetThresholdX A (y + 1) :=
      hXb.trans_le hmono
    have h1 := Real.log_lt_log (Real.exp_pos _) hX3; rw [Real.log_exp] at h1
    have h2 := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have h3 := Real.log_lt_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    linarith
  have hrew : (Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
        Real.log (Real.log (y : ℝ))) /
      ((Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) /
        Real.log ((y + 1 : ℕ) : ℝ)) *
       (Real.log ((y + 1 : ℕ) : ℝ) / Real.log (y : ℝ))) *
      (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) =
      Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
        Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) := by
    field_simp [hll_pos.ne', hlog_pos.ne', hlog1_pos.ne', hL3y1_pos.ne']
  calc (1 - δ) * (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ))
      ≤ ((Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
            Real.log (Real.log (y : ℝ))) /
          ((Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) /
            Real.log ((y + 1 : ℕ) : ℝ)) *
           (Real.log ((y + 1 : ℕ) : ℝ) / Real.log (y : ℝ)))) *
          (Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ = Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
          Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) := hrew

/-- For `0 ≤ A` and any threshold `N : ℕ`, every sufficiently large `X₀ : ℝ` lies in
`Set.Ico (targetThresholdX A y) (targetThresholdX A (y + 1))` for some `y ≥ max 3 N`. -/
theorem eventually_exists_targetThresholdX_mem_Icc {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∀ᶠ X₀ : ℝ in Filter.atTop,
      ∃ y : ℕ, max 3 N ≤ y ∧ targetThresholdX A y ≤ X₀ ∧ X₀ < targetThresholdX A (y + 1) := by
  classical
  set m : ℕ := max 3 N
  refine Filter.eventually_atTop.mpr ⟨targetThresholdX A m, fun X₀ hX₀ ↦ ?_⟩
  have hex : ∃ y : ℕ, m ≤ y ∧ X₀ < targetThresholdX A (y + 1) := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_targetThresholdX_atTop hA).eventually (Filter.eventually_gt_atTop X₀))
    exact ⟨max m M, le_max_left _ _, hM (max m M + 1) (by omega)⟩
  set y : ℕ := Nat.find hex
  have hy_spec : m ≤ y ∧ X₀ < targetThresholdX A (y + 1) := Nat.find_spec hex
  refine ⟨y, hy_spec.1, ?_, hy_spec.2⟩
  rcases eq_or_lt_of_le hy_spec.1 with hmy_eq | hmy
  · rw [← hmy_eq]; exact hX₀
  · have hprev_not := Nat.find_min hex (Nat.sub_lt (by omega : 0 < y) one_pos)
    push Not at hprev_not
    have hprev_ge : m ≤ y - 1 := by omega
    have hlt := hprev_not hprev_ge
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ y)] at hlt

/-- Uniform interval lower bound across `[targetThresholdX A y, targetThresholdX A (y + 1)]`:
assuming `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`, `Nat.Coprime a.natAbs ν`,
opposite parity `OppositeParity a ν`, and `ε > 0`, eventually for `y : ℕ`, every
`X₀ ∈ Set.Icc (targetThresholdX A y) (targetThresholdX A (y + 1))` satisfies
`X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ fixedGcdCarmichaelCount ν X₀ a`. -/
theorem eventually_fixedGcdCarmichaelCount_interval_ge {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (hpar : OppositeParity a ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℕ in Filter.atTop,
      ∀ X₀ ∈ Set.Icc (targetThresholdX A y) (targetThresholdX A (y + 1)),
        X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ (fixedGcdCarmichaelCount ν X₀ a : ℝ) := by
  classical
  have ha_par : a % 2 ≠ (ν : ℤ) % 2 := by
    rcases oppositeParity_iff.mp hpar with ⟨hea, hoν⟩ | ⟨hoa, heν⟩
    · have h1 : a % 2 = 0 := by rw [Int.even_iff] at hea; exact hea
      have h2 : (ν : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hoν
      omega
    · have h1 : a % 2 = 1 := by rw [Int.odd_iff] at hoa; exact hoa
      have h2 : (ν : ℤ) % 2 = 0 := by exact_mod_cast Nat.even_iff.mp heν
      omega
  have hA0 : 0 ≤ A := by linarith
  set η : ℝ := min (ε / 8) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  set δ : ℝ := min (ε / (4 * (2 + ε))) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  filter_upwards
    [eventually_two_le_modulusL hA hHB,
     eventually_davenportConstant_fullModulus_lt_exp hA hHB hν ha haν,
     eventually_coprime_constructedPrimeSet_fullModulus 1 hA hHB hν ha haν,
     eventually_coprime_constructedPrimeSet_fullModulus 2 hA hHB hν ha haν,
     eventually_constructedPrimeP_spec hA hHB hν ha haν (by norm_num : (0 : ℝ) < 1),
     eventually_constructedPrimeP_le_targetThresholdX_inv_log hA hHB hν ha haν
       (by norm_num : (0 : ℝ) < 1),
     eventually_card_constructedPrimeSetP₁_ge hA hHB hν ha haν ha_par hη,
     eventually_card_constructedPrimeSetP₂_ge hA hHB hν ha haν ha_par hη,
     eventually_constructedPrimeSetP₁_element_bounds hA0 hν ha (by norm_num : (0 : ℝ) < 1),
     eventually_constructedPrimeSetP₂_element_bounds hA0 hν ha (by norm_num : (0 : ℝ) < 1),
     eventually_interval_err_helpers (η₂ := η) hA hη hη,
     eventually_iterLogRatio_interval_ge hA0 hδ,
     Filter.eventually_ge_atTop 72]
    with y hL2 hs_exp hcop₁ hcop₂ hP hP_ub hcard₁ hcard₂ hbnds₁ hbnds₂ herr hiter hy72
  obtain ⟨hL₁_2, hL₂_2⟩ := hL2
  obtain ⟨hP_prime, _, _, hk₃_1, hP_eq, _, _⟩ := hP
  obtain ⟨hP_le_Pub, _⟩ := hP_ub
  obtain ⟨herr1, hexp_lt, hpow_lt, hratio_half, herr_log⟩ := herr
  obtain ⟨hXy_exp3, hiter_ge⟩ := hiter
  have hy28 : 28 ≤ y := by omega
  have hy3 : 3 ≤ y := by omega
  have hy1 : 1 ≤ y := by omega
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hy3R : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
  have hy1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have hlog1 : 1 < Real.log (y : ℝ) := one_lt_log_of_three_le hy3
  have hlog_pos : 0 < Real.log (y : ℝ) := zero_lt_one.trans hlog1
  have hll_1 : 1 < Real.log (Real.log (y : ℝ)) := one_lt_llog_of_twenty_eight_le hy28
  have hll_pos : 0 < Real.log (Real.log (y : ℝ)) := zero_lt_one.trans hll_1
  have hM'_pos : 0 < fullModulus A y ν a := fullModulus_pos hν hk₃_1
  have : NeZero (fullModulus A y ν a) := ⟨hM'_pos.ne'⟩
  set s : ℕ := CommGroup.davenportConstant (ZMod (fullModulus A y ν a))ˣ
  have hs1 : 1 ≤ s := CommGroup.davenportConstant_pos (ZMod (fullModulus A y ν a))ˣ
  set Sy : ℝ := (Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))
  set P_ub : ℝ := Real.exp (2 * (y : ℝ) ^ (Real.log (y : ℝ)) * Sy)
  set B : ℝ := (y : ℝ) ^ ((y : ℝ) * Real.log (y : ℝ) +
    (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ))
  have hPub_pos : 0 < P_ub := Real.exp_pos _
  have hlog_Pub : Real.log P_ub = 2 * (y : ℝ) ^ (Real.log (y : ℝ)) * Sy := Real.log_exp _
  have hB1 : 1 ≤ B := Real.one_le_rpow hy1R (by positivity)
  have hB_pos : 0 < B := by linarith
  have hlog_B : Real.log B =
      (y : ℝ) * (Real.log (y : ℝ)) ^ 2 + (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) := by
    dsimp [B]; rw [Real.log_rpow hy_pos]; field_simp [hlog_pos.ne']
  have hlog_B_pos : 0 < Real.log B := by rw [hlog_B]; positivity
  have hSy_pos : 0 < Sy := by positivity
  have hlog_B_ge_Sy : (y : ℝ) * Sy ≤ Real.log B := by
    rw [hlog_B]; dsimp [Sy]
    have hyll_nn : 0 ≤ (y : ℝ) * Real.log (Real.log (y : ℝ)) := by positivity
    nlinarith only [hyll_nn]
  have hlog_B_le_2Sy : Real.log B ≤ 2 * (y : ℝ) * Sy := by
    rw [hlog_B]; dsimp [Sy]
    have hll_le_log : Real.log (Real.log (y : ℝ)) ≤ Real.log (y : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith only [hlog1])
    have hll_le_sq : Real.log (Real.log (y : ℝ)) ≤ (Real.log (y : ℝ)) ^ 2 := by
      nlinarith only [hll_le_log, hlog1]
    have hy_nn : 0 ≤ (y : ℝ) := hy_pos.le
    have hA_nn : 0 ≤ A := hA0
    have hll_nn : 0 ≤ Real.log (Real.log (y : ℝ)) := hll_pos.le
    have hterm1 : (y : ℝ) * Real.log (Real.log (y : ℝ)) ≤ (y : ℝ) * (Real.log (y : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hll_le_sq hy_nn
    have hterm2 : 2 * A * (y : ℝ) * Real.log (Real.log (y : ℝ)) ≤
        4 * A * (y : ℝ) * Real.log (Real.log (y : ℝ)) := by
      have : 0 ≤ A * (y : ℝ) * Real.log (Real.log (y : ℝ)) := by positivity
      linarith only [this]
    linarith only [hterm1, hterm2]
  have hlog_Xy : Real.log (targetThresholdX A y) =
      2 * (y : ℝ) ^ (y + 1) * Sy + Real.log P_ub := by
    dsimp [Sy]
    rw [targetThresholdX_eq_real, log_targetThresholdXReal hy3R, hlog_Pub,
      show ((y : ℝ) + 1 : ℝ) = ((y + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hlog_Xy_ge : 2 * (y : ℝ) ^ (y + 1) * Sy ≤ Real.log (targetThresholdX A y) := by
    have hPub_nn : 0 ≤ Real.log P_ub := by rw [hlog_Pub]; positivity
    linarith only [hlog_Xy, hPub_nn]
  have hXy_pos : 0 < targetThresholdX A y := by
    rw [targetThresholdX_eq_real]; exact targetThresholdXReal_pos hy_pos
  have hXy1_pos : 0 < targetThresholdX A (y + 1) := by
    rw [targetThresholdX_eq_real]; exact targetThresholdXReal_pos (by positivity)
  intro X₀ ⟨hXy_le, hX₀_le_Xy1⟩
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le hXy_pos hXy_le
  have hX₀_exp3 : Real.exp (Real.exp (Real.exp 1)) < X₀ := lt_of_lt_of_le hXy_exp3 hXy_le
  have hlogX₀_diff : 2 * (y : ℝ) ^ (y + 1) * Sy ≤ Real.log X₀ - Real.log P_ub := by
    have hle := Real.log_le_log hXy_pos hXy_le
    linarith only [hle, hlog_Xy]
  have harg_nn : 0 ≤ (Real.log X₀ - Real.log P_ub) / (2 * Real.log B) :=
    div_nonneg (by linarith only [hlogX₀_diff,
      show 0 ≤ 2 * (y : ℝ) ^ (y + 1) * Sy by positivity]) (mul_pos two_pos hlog_B_pos).le
  set t : ℕ := Nat.floor ((Real.log X₀ - Real.log P_ub) / (2 * Real.log B))
  have ht_ge_half : (y : ℝ) ^ y / 2 ≤ (Real.log X₀ - Real.log P_ub) / (2 * Real.log B) := by
    have h1 : (y : ℝ) ^ y / 2 * (2 * Real.log B) ≤ Real.log X₀ - Real.log P_ub := by
      calc (y : ℝ) ^ y / 2 * (2 * Real.log B) = (y : ℝ) ^ y * Real.log B := by ring
        _ ≤ (y : ℝ) ^ y * (2 * (y : ℝ) * Sy) := mul_le_mul_of_nonneg_left hlog_B_le_2Sy
            (by positivity)
        _ = 2 * (y : ℝ) ^ (y + 1) * Sy := by rw [pow_succ]; ring
        _ ≤ Real.log X₀ - Real.log P_ub := hlogX₀_diff
    rwa [le_div_iff₀ (by positivity)]
  have hs_lt_t : s < t := by
    have hlt_floor : (y : ℝ) ^ y / 2 - 1 < (t : ℝ) := by
      linarith only [Nat.sub_one_lt_floor ((Real.log X₀ - Real.log P_ub) / (2 * Real.log B)),
        ht_ge_half]
    change (s : ℝ) < Real.exp (y : ℝ) at hs_exp
    have hs_lt_tR : (s : ℝ) < (t : ℝ) := by linarith only [hs_exp, hexp_lt, hlt_floor]
    exact_mod_cast hs_lt_tR
  have ht_le_y2 : (t : ℝ) ≤ (y : ℝ) ^ (y + 2) := by
    have ht_fl := Nat.floor_le harg_nn
    have hlog_X₀_le : Real.log X₀ ≤ Real.log (targetThresholdX A (y + 1)) :=
      Real.log_le_log hX₀_pos hX₀_le_Xy1
    have hPub_nn : 0 ≤ Real.log P_ub := by rw [hlog_Pub]; positivity
    have hsucc_le : Real.log (targetThresholdX A (y + 1)) ≤ 144 * (y : ℝ) ^ (y + 2) * Sy :=
      log_targetThresholdX_succ_le hA0 hy28
    have hnum_le : Real.log X₀ - Real.log P_ub ≤ 144 * (y : ℝ) ^ (y + 2) * Sy := by
      linarith only [hPub_nn, hlog_X₀_le, hsucc_le]
    have hdiv_le : (Real.log X₀ - Real.log P_ub) / (2 * Real.log B) ≤ 72 * (y : ℝ) ^ (y + 1) := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.log X₀ - Real.log P_ub ≤ 144 * (y : ℝ) ^ (y + 2) * Sy := hnum_le
        _ = 72 * (y : ℝ) ^ (y + 1) * (2 * ((y : ℝ) * Sy)) := by rw [pow_succ]; ring
        _ ≤ 72 * (y : ℝ) ^ (y + 1) * (2 * Real.log B) := by gcongr
    have h72 : 72 * (y : ℝ) ^ (y + 1) ≤ (y : ℝ) ^ (y + 2) := by
      have hy72R : (72 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy72
      have hpow_nn : 0 ≤ (y : ℝ) ^ (y + 1) := by positivity
      calc 72 * (y : ℝ) ^ (y + 1)
          ≤ (y : ℝ) * (y : ℝ) ^ (y + 1) := mul_le_mul_of_nonneg_right hy72R hpow_nn
        _ = (y : ℝ) ^ (y + 2) := by rw [show y + 2 = (y + 1) + 1 by ring, pow_succ]; ring
    exact ht_fl.trans (hdiv_le.trans h72)
  set E_v : ℝ := (y : ℝ) * Real.log (y : ℝ) - (2 + η) * (y : ℝ) * Real.log (Real.log (y : ℝ))
  have ht_lt_v1 : t < (constructedPrimeSetP₁ A y ν a).card := by
    have : (t : ℝ) < ((constructedPrimeSetP₁ A y ν a).card : ℝ) :=
      ht_le_y2.trans_lt (hpow_lt.trans_le hcard₁.2)
    exact_mod_cast this
  have ht_lt_v2 : t < (constructedPrimeSetP₂ A y ν a).card := by
    have : (t : ℝ) < ((constructedPrimeSetP₂ A y ν a).card : ℝ) :=
      ht_le_y2.trans_lt (hpow_lt.trans_le hcard₂.2)
    exact_mod_cast this
  have hP_prod_le : (constructedPrimeP A y ν a : ℝ) * (B ^ t) * (B ^ t) ≤ X₀ := by
    have h1 : (t : ℝ) * (2 * Real.log B) ≤ Real.log X₀ - Real.log P_ub :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.log B)).mp (Nat.floor_le harg_nn)
    have hexp_le : P_ub * B ^ t * B ^ t ≤ X₀ := by
      have hlog_lhs : Real.log (P_ub * B ^ t * B ^ t) =
          Real.log P_ub + (t : ℝ) * (2 * Real.log B) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul hPub_pos.ne' (by positivity), Real.log_pow]
        ring
      have h2 := Real.exp_le_exp.mpr
        (by linarith only [h1, hlog_lhs] : Real.log (P_ub * B ^ t * B ^ t) ≤ Real.log X₀)
      rwa [Real.exp_log (by positivity), Real.exp_log hX₀_pos] at h2
    change (constructedPrimeP A y ν a : ℝ) ≤ P_ub at hP_le_Pub
    calc (constructedPrimeP A y ν a : ℝ) * B ^ t * B ^ t
        ≤ P_ub * B ^ t * B ^ t := by gcongr
      _ ≤ X₀ := hexp_le
  have hcard_mul := card_mul_carmichaelFactorFamily_le_fixedGcdCarmichaelCount
    hy1 hL₁_2 hL₂_2 hν hP_prime hk₃_1 hP_eq hP_prod_le
  have hF₁ := pow_div_le_card_carmichaelFactorFamily 1 (B := B) (X := B ^ t) hM'_pos hcop₁
    hs_lt_t ht_lt_v1 (fun p hp ↦ (hbnds₁ p hp).2) hB1 le_rfl
  have hF₂ := pow_div_le_card_carmichaelFactorFamily 2 (B := B) (X := B ^ t) hM'_pos hcop₂
    hs_lt_t ht_lt_v2 (fun p hp ↦ (hbnds₂ p hp).2) hB1 le_rfl
  simp only [ite_true] at hF₁
  have hne21 : (2 : ℕ) ≠ 1 := by decide
  simp only [hne21, ite_false] at hF₂
  set v₁ : ℕ := (constructedPrimeSetP₁ A y ν a).card
  set v₂ : ℕ := (constructedPrimeSetP₂ A y ν a).card
  set A₁ : ℝ := (v₁ : ℝ) ^ (t - s) / (t : ℝ) ^ t
  set A₂ : ℝ := (v₂ : ℝ) ^ (t - s) / (t : ℝ) ^ t
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := by
    exact_mod_cast lt_trans (lt_trans (Nat.zero_lt_of_lt hs1) hs_lt_t) ht_lt_v1
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := by
    exact_mod_cast lt_trans (lt_trans (Nat.zero_lt_of_lt hs1) hs_lt_t) ht_lt_v2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_trans (Nat.zero_lt_of_lt hs1) hs_lt_t
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₂_pos : 0 < A₂ := by dsimp [A₂]; positivity
  have hlog_t : Real.log (t : ℝ) ≤ ((y : ℝ) + 2) * Real.log (y : ℝ) := by
    have h1 := Real.log_le_log ht_pos ht_le_y2
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h1
  have hE_v_pos : 0 ≤ E_v := by
    have h1y : 1 ≤ (y : ℝ) ^ E_v := by
      have h1 : (y : ℝ) ^ (y + 2) ≤ (y : ℝ) ^ E_v := hpow_lt.le
      have h2 : (1 : ℝ) ≤ (y : ℝ) ^ (y + 2) := by exact_mod_cast one_le_pow₀ (by omega : 1 ≤ y)
      exact h2.trans h1
    by_contra hneg
    have hlt1 : (y : ℝ) ^ E_v < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < y))
        (by linarith only [hneg])
    linarith only [h1y, hlt1]
  have hEv_le : E_v ≤ (y : ℝ) * Real.log (y : ℝ) := by
    have hnn : 0 ≤ (2 + η) * (y : ℝ) * Real.log (Real.log (y : ℝ)) := by positivity
    dsimp [E_v]; linarith only [hnn]
  have hlogA_lb : ∀ {v : ℕ}, (y : ℝ) ^ E_v ≤ (v : ℝ) → (0 : ℝ) < (v : ℝ) →
      (t : ℝ) * (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) -
        (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
      Real.log ((v : ℝ) ^ (t - s) / (t : ℝ) ^ t) := by
    intro v hv_lb hv_pos
    rw [Real.log_div (pow_pos hv_pos _).ne' (pow_pos ht_pos _).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub hs_lt_t.le]
    have hlogv : E_v * Real.log (y : ℝ) ≤ Real.log (v : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) hv_lb
      rwa [Real.log_rpow hy_pos] at h
    have hts_nn : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
      have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs_lt_t.le
      linarith only [this]
    have h1 : ((t : ℝ) - (s : ℝ)) * (E_v * Real.log (y : ℝ)) ≤
        ((t : ℝ) - (s : ℝ)) * Real.log (v : ℝ) :=
      mul_le_mul_of_nonneg_left hlogv hts_nn
    rw [sub_mul] at h1
    have h2 : (t : ℝ) * Real.log (t : ℝ) ≤ (t : ℝ) * (((y : ℝ) + 2) * Real.log (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_t ht_pos.le
    have h3 : (s : ℝ) * (E_v * Real.log (y : ℝ)) ≤
        (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) := by
      have h3' : (s : ℝ) * (E_v * Real.log (y : ℝ)) ≤
          (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ) * Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hEv_le hlog_pos.le) (Nat.cast_nonneg s)
      linarith only [h3', show (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ) * Real.log (y : ℝ)) =
        (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) by ring]
    have hmul_sub : (t : ℝ) * (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) =
        (t : ℝ) * (E_v * Real.log (y : ℝ)) - (t : ℝ) * (((y : ℝ) + 2) * Real.log (y : ℝ)) := by
      ring
    linarith only [h1, h2, h3, hmul_sub]
  have hlogA₁ := hlogA_lb hcard₁.2 hv₁_pos
  have hlogA₂ := hlogA_lb hcard₂.2 hv₂_pos
  set r : ℝ := Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hcoef_ge : (1 - (2 + 2 * η) * r) * Real.log B ≤
      E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ) := by
    have hdiff_eq : Real.log B - (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) =
        (2 + η) * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) +
          ((2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) +
            ((y : ℝ) + 2) * Real.log (y : ℝ)) := by
      rw [hlog_B]; dsimp [E_v]; ring
    have hdiff_le : Real.log B - (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) ≤
        (2 + 2 * η) * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) := by
      linarith only [hdiff_eq, herr1]
    have hmul_B : (2 + 2 * η) * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) ≤
        (2 + 2 * η) * r * Real.log B := by
      have h1 : (2 + 2 * η) * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) =
          (2 + 2 * η) * r * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2) := by
        dsimp [r]; field_simp [hlog_pos.ne']
      have h2 : (y : ℝ) * (Real.log (y : ℝ)) ^ 2 ≤ Real.log B := by
        rw [hlog_B]
        have hnn : 0 ≤ (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ)) := by positivity
        linarith only [hnn]
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsub_mul : (1 - (2 + 2 * η) * r) * Real.log B =
        Real.log B - (2 + 2 * η) * r * Real.log B := by ring
    linarith only [hdiff_le, hmul_B, hsub_mul]
  have h1_half : 0 ≤ 1 - (2 + 2 * η) * r := by
    change (2 + η + η) * r ≤ 1 / 2 at hratio_half
    linarith only [hratio_half]
  have h2t_logB : Real.log X₀ - Real.log P_ub - 2 * Real.log B ≤ 2 * (t : ℝ) * Real.log B := by
    have h1 : (Real.log X₀ - Real.log P_ub) / (2 * Real.log B) - 1 < (t : ℝ) :=
      Nat.sub_one_lt_floor _
    have h2 : Real.log X₀ - Real.log P_ub - 2 * Real.log B < (t : ℝ) * (2 * Real.log B) := by
      have hmul := mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * Real.log B)
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity : 2 * Real.log B ≠ 0)] at hmul
    linarith only [h2, show (t : ℝ) * (2 * Real.log B) = 2 * (t : ℝ) * Real.log B by ring]
  have hErr_le : Real.log P_ub + 2 * Real.log B +
      2 * (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
      η * Real.log X₀ * r := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hlogX_ge : Real.log (targetThresholdX A y) ≤ Real.log X₀ :=
      Real.log_le_log hXy_pos hXy_le
    change (s : ℝ) < Real.exp (y : ℝ) at hs_exp
    have hs_term : 2 * (s : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
        2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) := by
      gcongr
    have hlog_Pub_eq : Real.log P_ub = 2 * (y : ℝ) ^ (Real.log (y : ℝ)) * Sy := hlog_Pub
    have h2logB_eq : 2 * Real.log B = 2 * ((y : ℝ) * (Real.log (y : ℝ)) ^ 2 +
        (2 * A + 1) * (y : ℝ) * Real.log (Real.log (y : ℝ))) := by rw [hlog_B]
    have h3 : η * (2 * (y : ℝ) ^ (y + 1) * Sy) * r ≤ η * Real.log X₀ * r := by
      have hle' : 2 * (y : ℝ) ^ (y + 1) * Sy ≤ Real.log X₀ := hlog_Xy_ge.trans hlogX_ge
      gcongr
    have herr_log' : Real.log P_ub + 2 * Real.log B +
        2 * Real.exp (y : ℝ) * ((y : ℝ) * Real.log (y : ℝ)) * Real.log (y : ℝ) ≤
        η * (2 * (y : ℝ) ^ (y + 1) * Sy) * r := by
      rw [hlog_Pub, hlog_B]; exact herr_log
    linarith only [herr_log', hs_term, h3]
  have hlog_prod_ge : (1 - (2 + 3 * η) * r) * Real.log X₀ ≤ Real.log (A₁ * A₂) := by
    rw [Real.log_mul hA₁_pos.ne' hA₂_pos.ne']
    have hmul_c : (t : ℝ) * ((1 - (2 + 2 * η) * r) * Real.log B) ≤
        (t : ℝ) * (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoef_ge ht_pos.le
    have hmul_c2 : (1 - (2 + 2 * η) * r) * (2 * (t : ℝ) * Real.log B) ≤
        2 * (t : ℝ) * (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) := by
      calc (1 - (2 + 2 * η) * r) * (2 * (t : ℝ) * Real.log B)
          = 2 * ((t : ℝ) * ((1 - (2 + 2 * η) * r) * Real.log B)) := by ring
        _ ≤ 2 * ((t : ℝ) * (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ))) := by
            linarith only [hmul_c]
        _ = 2 * (t : ℝ) * (E_v * Real.log (y : ℝ) - ((y : ℝ) + 2) * Real.log (y : ℝ)) := by ring
    have hmul_b : (1 - (2 + 2 * η) * r) * Real.log X₀ -
          (1 - (2 + 2 * η) * r) * (Real.log P_ub + 2 * Real.log B) ≤
        (1 - (2 + 2 * η) * r) * (2 * (t : ℝ) * Real.log B) := by
      have h1 := mul_le_mul_of_nonneg_left h2t_logB h1_half
      have h2 : (1 - (2 + 2 * η) * r) * (Real.log X₀ - Real.log P_ub - 2 * Real.log B) =
          (1 - (2 + 2 * η) * r) * Real.log X₀ -
            (1 - (2 + 2 * η) * r) * (Real.log P_ub + 2 * Real.log B) := by ring
      linarith only [h1, h2]
    have hP_drop : (1 - (2 + 2 * η) * r) * (Real.log P_ub + 2 * Real.log B) ≤
        Real.log P_ub + 2 * Real.log B := by
      have hle1 : 1 - (2 + 2 * η) * r ≤ 1 := by
        have hnn : 0 ≤ (2 + 2 * η) * r := by positivity
        linarith only [hnn]
      have hPub_nn : 0 ≤ Real.log P_ub := by rw [hlog_Pub]; positivity
      have hnn : 0 ≤ Real.log P_ub + 2 * Real.log B := by linarith only [hPub_nn, hlog_B_pos]
      exact (mul_le_mul_of_nonneg_right hle1 hnn).trans_eq (one_mul _)
    have hr_bound : (1 - (2 + 3 * η) * r) * Real.log X₀ =
        (1 - (2 + 2 * η) * r) * Real.log X₀ - η * Real.log X₀ * r := by ring
    change _ ≤ Real.log A₁ at hlogA₁
    change _ ≤ Real.log A₂ at hlogA₂
    linarith only [hlogA₁, hlogA₂, hmul_c2, hmul_b, hP_drop, hErr_le, hr_bound]
  have hiter_X₀ : (1 - δ) * r ≤ iterLogRatio X₀ := by
    have hlog_X₀_ge : Real.log (targetThresholdX A y) ≤ Real.log X₀ :=
      Real.log_le_log hXy_pos hXy_le
    have hlog2_X₀_ge : Real.log (Real.log (targetThresholdX A y)) ≤ Real.log (Real.log X₀) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hXy_exp3; rw [Real.log_exp] at h1
      exact Real.log_le_log (lt_trans (Real.exp_pos _) h1) hlog_X₀_ge
    have hlog3_X₀_ge : Real.log (Real.log (Real.log (targetThresholdX A y))) ≤
        Real.log (Real.log (Real.log X₀)) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hXy_exp3; rw [Real.log_exp] at h1
      have h2 := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      exact Real.log_le_log (lt_trans (Real.exp_pos _) h2) hlog2_X₀_ge
    have hlog3_Xy_pos : 0 < Real.log (Real.log (Real.log (targetThresholdX A y))) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hXy_exp3; rw [Real.log_exp] at h1
      have h2 := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      have h3 := Real.log_lt_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
      linarith only [h3]
    have hlog3_X₀_pos : 0 < Real.log (Real.log (Real.log X₀)) :=
      hlog3_Xy_pos.trans_le hlog3_X₀_ge
    have hlog4_ge : Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) ≤
        Real.log (Real.log (Real.log (Real.log X₀))) :=
      Real.log_le_log hlog3_Xy_pos hlog3_X₀_ge
    have hlog3_le : Real.log (Real.log (Real.log X₀)) ≤
        Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) := by
      have h1 : Real.log X₀ ≤ Real.log (targetThresholdX A (y + 1)) :=
        Real.log_le_log hX₀_pos hX₀_le_Xy1
      have hlogX₀_pos : 0 < Real.log X₀ := by
        have hXy_log_pos : 0 < 2 * (y : ℝ) ^ (y + 1) * Sy := by positivity
        linarith only [hXy_log_pos, hlog_Xy_ge, Real.log_le_log hXy_pos hXy_le]
      have hlog2X₀_pos : 0 < Real.log (Real.log X₀) := by
        have h1' := Real.log_lt_log (Real.exp_pos _) hX₀_exp3; rw [Real.log_exp] at h1'
        have h2' := Real.log_lt_log (Real.exp_pos _) h1'; rw [Real.log_exp] at h2'
        exact lt_trans (Real.exp_pos _) h2'
      exact Real.log_le_log hlog2X₀_pos (Real.log_le_log hlogX₀_pos h1)
    have hdiv_mono :
        Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
            Real.log (Real.log (Real.log (targetThresholdX A (y + 1)))) ≤
          iterLogRatio X₀ := by
      rw [iterLogRatio_def]
      have hnum_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) := by
        have h1 := Real.log_lt_log (Real.exp_pos _) hXy_exp3; rw [Real.log_exp] at h1
        have h2 := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
        have h3 := Real.log_lt_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
        exact Real.log_nonneg h3.le
      calc Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
              Real.log (Real.log (Real.log (targetThresholdX A (y + 1))))
          ≤ Real.log (Real.log (Real.log (Real.log (targetThresholdX A y)))) /
              Real.log (Real.log (Real.log X₀)) :=
            div_le_div_of_nonneg_left hnum_nn hlog3_X₀_pos hlog3_le
        _ ≤ Real.log (Real.log (Real.log (Real.log X₀))) / Real.log (Real.log (Real.log X₀)) :=
            div_le_div_of_nonneg_right hlog4_ge hlog3_X₀_pos.le
    change (1 - δ) * r ≤ _ at hiter_ge
    exact hiter_ge.trans hdiv_mono
  have hcoef_cmp : 2 + 3 * η ≤ (2 + ε) * (1 - δ) := by
    have h1 : 3 * η ≤ 3 * (ε / 8) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have h2 : (2 + ε) * δ ≤ (2 + ε) * (ε / (4 * (2 + ε))) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h3 : (2 + ε) * (ε / (4 * (2 + ε))) = ε / 4 := by
      have hne : (2 + ε) ≠ 0 := by positivity
      field_simp [hne]
    have h4 : (2 + ε) * (1 - δ) = 2 + ε - (2 + ε) * δ := by ring
    linarith only [h1, h2, h3, h4, hε]
  have hlogX₀_nn : 0 ≤ Real.log X₀ := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hX₀_exp3; rw [Real.log_exp] at h1
    exact (lt_trans (Real.exp_pos _) h1).le
  have hexp_cmp : (1 - (2 + ε) * iterLogRatio X₀) * Real.log X₀ ≤ Real.log (A₁ * A₂) := by
    have h1 : (2 + 3 * η) * r ≤ (2 + ε) * iterLogRatio X₀ :=
      calc (2 + 3 * η) * r ≤ ((2 + ε) * (1 - δ)) * r := mul_le_mul_of_nonneg_right hcoef_cmp hr_nn
        _ = (2 + ε) * ((1 - δ) * r) := by ring
        _ ≤ (2 + ε) * iterLogRatio X₀ := mul_le_mul_of_nonneg_left hiter_X₀ (by positivity)
    have hsub1 : 1 - (2 + ε) * iterLogRatio X₀ ≤ 1 - (2 + 3 * η) * r := by linarith only [h1]
    have h2 : (1 - (2 + ε) * iterLogRatio X₀) * Real.log X₀ ≤
        (1 - (2 + 3 * η) * r) * Real.log X₀ :=
      mul_le_mul_of_nonneg_right hsub1 hlogX₀_nn
    exact h2.trans hlog_prod_ge
  have hrpow_le : X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ A₁ * A₂ := by
    rw [Real.rpow_def_of_pos hX₀_pos, mul_comm, ← Real.exp_log (mul_pos hA₁_pos hA₂_pos)]
    exact Real.exp_le_exp.mpr hexp_cmp
  have hprod_le : A₁ * A₂ ≤ (fixedGcdCarmichaelCount ν X₀ a : ℝ) := by
    have h12 : A₁ * A₂ ≤ ((carmichaelFactorFamily 1 A y ν a (B ^ t)).card : ℝ) *
        ((carmichaelFactorFamily 2 A y ν a (B ^ t)).card : ℝ) :=
      mul_le_mul hF₁ hF₂ hA₂_pos.le (Nat.cast_nonneg _)
    have h3 : ((carmichaelFactorFamily 1 A y ν a (B ^ t)).card : ℝ) *
        ((carmichaelFactorFamily 2 A y ν a (B ^ t)).card : ℝ) ≤
        (fixedGcdCarmichaelCount ν X₀ a : ℝ) := by
      exact_mod_cast hcard_mul
    exact h12.trans h3
  exact hrpow_le.trans hprod_le

end Papers.arxiv_2607_02738

end
