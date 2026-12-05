module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunghyeon Jo, "An Improved Upper Bound for
   Multicolour Ramsey Numbers", arXiv:2609.04596, https://arxiv.org/abs/2609.04596. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04596.OffDiagonalInduction
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed

/-!
# Main Diagonal and Off-Diagonal Multicolour Ramsey Bounds

This module specializes the flexible off-diagonal induction of `OffDiagonalInduction` at the
filter order `d = max 3 ⌈(1/2) log(2r)⌉` to establish the main results of Sunghyeon Jo,
"An Improved Upper Bound for Multicolour Ramsey Numbers" (`arXiv:2609.04596`).

## Main declarations

- `Papers.arxiv_2609_04596.filterOrderOpt`: the optimal root-filter order
  `d = max 3 ⌈(1/2) log(2r)⌉`.
- `Papers.arxiv_2609_04596.offdiag_ramsey_bound`: off-diagonal multicolour Ramsey upper bound
  `R(k) ≤ ⌈exp(H(k) - c ψ(k) / (r log^2(2r)) + C r log^4(2r))⌉`.
- `Papers.arxiv_2609_04596.diagonal_ramsey_improved`: diagonal multicolour Ramsey upper bound
  `R_r(k) ≤ r^(r k) exp(-c k / (r log^2(2r)))` for `k ≥ K r^2 log^6(2r)`.
- `Papers.arxiv_2609_04596.offdiag_ramsey_limsup`: asymptotic off-diagonal exponent saving
  `limsup_{n → ∞} (1/n) log R(⌈α_1 n⌉, ..., ⌈α_r n⌉) ≤ H(α) - c (2 α_min - α_max) / (r log^2(2r))`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{thm:offdiag}`, `\eqref{eq:offdiag}` (Section 1 and Section 4): `filterOrderOpt`,
  `offdiag_ramsey_bound`.
- `\label{thm:main}` (Section 1 and Section 4): `diagonal_ramsey_improved`.
- `\label{cor:offdiag}` (Section 4): `offdiag_ramsey_limsup`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_04596

/-! ### 1. Optimal Filter Order `d = max 3 ⌈(1/2) log(2r)⌉` and Scale Estimates -/

section FilterOrderEstimates

/-- Optimal root-filter order `d = max 3 ⌈(1/2) log(2r)⌉`. -/
noncomputable def filterOrderOpt (r : ℕ) : ℕ :=
  max 3 (Nat.ceil ((1 / 2 : ℝ) * Real.log (2 * (r : ℝ))))

/-- Definitional unfolding of `filterOrderOpt`. -/
lemma filterOrderOpt_def (r : ℕ) :
    filterOrderOpt r = max 3 (Nat.ceil ((1 / 2 : ℝ) * Real.log (2 * (r : ℝ)))) := rfl

private lemma three_le_filterOrderOpt (r : ℕ) : 3 ≤ filterOrderOpt r :=
  le_max_left _ _

private lemma filterOrderOpt_le_max (r : ℕ) :
    (filterOrderOpt r : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))) := by
  rw [filterOrderOpt_def]
  set c : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.log (2 * (r : ℝ)))
  by_cases hc : c ≤ 3
  · have hmax : max 3 c = 3 := max_eq_left hc
    rw [hmax]; norm_num
  · have hc4 : 4 ≤ c := by omega
    have hmax : max 3 c = c := max_eq_right (by omega)
    rw [hmax]
    have hhalf : 3 < (1 / 2 : ℝ) * Real.log (2 * (r : ℝ)) := by
      by_contra hle; push Not at hle
      have : c ≤ 3 := Nat.ceil_le.mpr (by exact_mod_cast hle)
      omega
    have hlt : (c : ℝ) < (1 / 2 : ℝ) * Real.log (2 * (r : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    exact le_max_of_le_right (by linarith)

private lemma half_log_le_filterOrderOpt (r : ℕ) :
    (1 / 2 : ℝ) * Real.log (2 * (r : ℝ)) ≤ (filterOrderOpt r : ℝ) := by
  rw [filterOrderOpt_def]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)

private lemma filterOrderOpt_le_three_log {r : ℕ} (hr : 2 ≤ r) :
    (filterOrderOpt r : ℝ) ≤ 3 * Real.log (2 * (r : ℝ)) := by
  have hlog := log_two_mul_r_ge_one hr
  have hmax := filterOrderOpt_le_max r
  exact hmax.trans (max_le (by linarith) (by linarith))

private lemma one_div_filterOrderOpt_sub_one_le {r : ℕ} (hr : 2 ≤ r) :
    1 / ((filterOrderOpt r : ℝ) - 1) ≤ 3 / Real.log (2 * (r : ℝ)) := by
  set d : ℕ := filterOrderOpt r
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast three_le_filterOrderOpt r
  have hlog_pos : 0 < Real.log (2 * (r : ℝ)) := lt_of_lt_of_le zero_lt_one (log_two_mul_r_ge_one hr)
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  by_cases h6 : Real.log (2 * (r : ℝ)) ≤ 6
  · calc 1 / ((d : ℝ) - 1)
        ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      _ = 3 / 6 := by norm_num
      _ ≤ 3 / Real.log (2 * (r : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hlog_pos h6
  · push Not at h6
    have hd_half := half_log_le_filterOrderOpt r
    have hd_sub_ge : (1 / 3 : ℝ) * Real.log (2 * (r : ℝ)) ≤ (d : ℝ) - 1 := by
      have h1 : (2 / 3 : ℝ) * (d : ℝ) ≤ (d : ℝ) - 1 := by linarith
      linarith
    calc 1 / ((d : ℝ) - 1)
        ≤ 1 / ((1 / 3 : ℝ) * Real.log (2 * (r : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hd_sub_ge
      _ = 3 / Real.log (2 * (r : ℝ)) := by ring

private lemma rpow_inv_filterOrderOpt_le_exp {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx1 : 1 ≤ x) (hx2r : x ≤ 2 * (r : ℝ)) :
    x ^ (1 / ((filterOrderOpt r : ℝ) - 1)) ≤ Real.exp 3 := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlog_pos : 0 < Real.log (2 * (r : ℝ)) := lt_of_lt_of_le zero_lt_one (log_two_mul_r_ge_one hr)
  have hlog_x_le : Real.log x ≤ Real.log (2 * (r : ℝ)) := Real.log_le_log hx_pos hx2r
  rw [Real.rpow_def_of_pos hx_pos]
  refine Real.exp_le_exp.mpr ?_
  calc Real.log x * (1 / ((filterOrderOpt r : ℝ) - 1))
      ≤ Real.log (2 * (r : ℝ)) * (3 / Real.log (2 * (r : ℝ))) :=
        mul_le_mul hlog_x_le (one_div_filterOrderOpt_sub_one_le hr)
          (div_nonneg zero_le_one (by
            have : (3 : ℝ) ≤ filterOrderOpt r := by exact_mod_cast three_le_filterOrderOpt r
            linarith))
          hlog_pos.le
    _ = 3 := mul_div_cancel₀ 3 hlog_pos.ne'

private lemma rpow_mul_inv_filterOrderOpt_le_exp {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx1 : 1 ≤ x) (hx2r : x ≤ 2 * (r : ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    x ^ (c / ((filterOrderOpt r : ℝ) - 1)) ≤ Real.exp (3 * c) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h1 := rpow_inv_filterOrderOpt_le_exp hr hx1 hx2r
  have hpow : (x ^ (1 / ((filterOrderOpt r : ℝ) - 1))) ^ c ≤ (Real.exp 3) ^ c :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) h1 hc
  rw [← Real.rpow_mul hx_pos.le, one_div_mul_eq_div, ← Real.exp_mul] at hpow
  exact hpow

private lemma log_two_r_d_le_two_r_sq {r d : ℕ} (hr : 2 ≤ r) (hd3 : 3 ≤ d)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ)))) :
    Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ (2 * (r : ℝ)) ^ 2 := by
  have h2r_ge4 : (4 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * r)
  have hlog_le : Real.log (2 * (r : ℝ)) ≤ 2 * (r : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  calc Real.log (2 * (r : ℝ) * (d : ℝ))
      ≤ 2 * Real.log (2 * (r : ℝ)) := log_two_r_d_le_two_log_two_r hr hd3 hd_max
    _ ≤ 2 * (2 * (r : ℝ)) := by linarith
    _ ≤ (2 * (r : ℝ)) * (2 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * (r : ℝ)) ^ 2 := (sq _).symm

private lemma rpow_log_two_r_d_le_exp {r : ℕ} (hr : 2 ≤ r) {c : ℝ} (hc : 0 ≤ c) :
    (Real.log (2 * (r : ℝ) * (filterOrderOpt r : ℝ))) ^ (c / ((filterOrderOpt r : ℝ) - 1)) ≤
      Real.exp (6 * c) := by
  set d : ℕ := filterOrderOpt r
  have hd3 : 3 ≤ d := three_le_filterOrderOpt r
  have hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))) := filterOrderOpt_le_max r
  have hell_ge1 : 1 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := (log_two_r_d_gt_one hr hd3).le
  have hell_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) := lt_of_lt_of_le zero_lt_one hell_ge1
  have hell_le : Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ (2 * (r : ℝ)) ^ 2 :=
    log_two_r_d_le_two_r_sq hr hd3 hd_max
  have h1 : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (c / ((d : ℝ) - 1)) ≤
      ((2 * (r : ℝ)) ^ 2) ^ (c / ((d : ℝ) - 1)) := by
    refine Real.rpow_le_rpow hell_pos.le hell_le ?_
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    exact div_nonneg hc (by linarith)
  have h2r_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
  have h2 : ((2 * (r : ℝ)) ^ 2) ^ (c / ((d : ℝ) - 1)) ≤ Real.exp (6 * c) := by
    rw [← Real.rpow_natCast (2 * (r : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    have hmul : ((2 : ℕ) : ℝ) * (c / ((d : ℝ) - 1)) = (2 * c) / ((d : ℝ) - 1) := by
      push_cast; ring
    rw [hmul]
    have h3 := rpow_mul_inv_filterOrderOpt_le_exp hr h2r_ge1 le_rfl (c := 2 * c) (by positivity)
    rwa [show 3 * (2 * c) = 6 * c by ring] at h3
  exact h1.trans h2

private lemma thetaRD_opt_lower {C₀ : ℝ} (hC₀ : 0 < C₀) {r : ℕ} (hr : 2 ≤ r) :
    (paramB C₀ / (9 * Real.exp 21)) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) ≤
      thetaRD C₀ r (filterOrderOpt r) := by
  set d : ℕ := filterOrderOpt r
  have hd3 : 3 ≤ d := three_le_filterOrderOpt r
  have hd3r : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))) := filterOrderOpt_le_max r
  have hd2r : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast d_le_two_mul_r hr hd_max
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hr_rpow : (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ (r : ℝ) * Real.exp 3 := by
    have hsplit : (d : ℝ) / ((d : ℝ) - 1) = 1 + 1 / ((d : ℝ) - 1) := by
      field_simp [hd_sub_pos.ne']; ring
    rw [hsplit, Real.rpow_add hr_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (rpow_inv_filterOrderOpt_le_exp hr hr1 (by linarith)) hr_pos.le
  have hd_rpow : (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) ≤
      9 * (Real.log (2 * (r : ℝ))) ^ 2 * Real.exp 6 := by
    have hsplit : 2 * (d : ℝ) / ((d : ℝ) - 1) = 2 + 2 / ((d : ℝ) - 1) := by
      field_simp [hd_sub_pos.ne']; ring
    rw [hsplit, Real.rpow_add hd_pos, Real.rpow_two]
    have hd_sq : (d : ℝ) ^ 2 ≤ 9 * (Real.log (2 * (r : ℝ))) ^ 2 := by
      calc (d : ℝ) ^ 2 ≤ (3 * Real.log (2 * (r : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hd_pos.le (filterOrderOpt_le_three_log hr) 2
        _ = 9 * (Real.log (2 * (r : ℝ))) ^ 2 := by ring
    have hd_e := rpow_mul_inv_filterOrderOpt_le_exp hr hd1 hd2r (c := 2) (by norm_num)
    rw [show (3 : ℝ) * 2 = 6 by norm_num] at hd_e
    exact mul_le_mul hd_sq hd_e (Real.rpow_nonneg hd_pos.le _) (by positivity)
  have hell_rpow : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) ≤
      Real.exp 12 := by
    have h := rpow_log_two_r_d_le_exp hr (c := 2) (by norm_num)
    rwa [show (6 : ℝ) * 2 = 12 by norm_num] at h
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hden_le : (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) ≤
      9 * Real.exp 21 * ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by
    have hlog2rd_nn : 0 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) :=
      zero_le_one.trans (log_two_r_d_gt_one hr hd3).le
    have hexp_nn : 0 ≤ Real.exp 12 := (Real.exp_pos _).le
    have h1 := mul_le_mul (mul_le_mul hr_rpow hd_rpow (by positivity) (by positivity))
      hell_rpow (Real.rpow_nonneg hlog2rd_nn _) (by positivity)
    have hexp_mul : Real.exp 3 * Real.exp 6 * Real.exp 12 = Real.exp 21 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    calc _ ≤ ((r : ℝ) * Real.exp 3) * (9 * (Real.log (2 * (r : ℝ))) ^ 2 * Real.exp 6) *
          Real.exp 12 := h1
      _ = 9 * (Real.exp 3 * Real.exp 6 * Real.exp 12) *
            ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by ring
      _ = 9 * Real.exp 21 * ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by rw [hexp_mul]
  have hlog2rd_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (log_two_r_d_gt_one hr hd3).le
  have hden_lhs_pos : 0 < (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by positivity
  rw [thetaRD_def]
  calc (paramB C₀ / (9 * Real.exp 21)) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)
      = paramB C₀ / (9 * Real.exp 21 * ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (paramB_pos hC₀).le hden_lhs_pos hden_le

private lemma thetaRD_opt_upper {C₀ : ℝ} (hC₀ : 0 < C₀) {r : ℕ} (hr : 2 ≤ r) :
    thetaRD C₀ r (filterOrderOpt r) ≤ 4 * paramB C₀ / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by
  set d : ℕ := filterOrderOpt r
  have hd3 : 3 ≤ d := three_le_filterOrderOpt r
  have hd3r : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd_ge : (1 / 2 : ℝ) * Real.log (2 * (r : ℝ)) ≤ (d : ℝ) := half_log_le_filterOrderOpt r
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hell_ge1 : 1 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := (log_two_r_d_gt_one hr hd3).le
  have hr_ge : (r : ℝ) ≤ (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    conv_lhs => rw [← Real.rpow_one (r : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hr1 ((one_le_div hd_sub_pos).mpr (by linarith))
  have hd_ge_sq : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) := by
    rw [← Real.rpow_two (d : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    rw [le_div_iff₀ hd_sub_pos]; nlinarith
  have hell_ge_1 : 1 ≤ (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_le_rpow hell_ge1 (by positivity)
  have hd_sq_ge : (1 / 4 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2 ≤ (d : ℝ) ^ 2 := by
    calc (1 / 4 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2
        = ((1 / 2 : ℝ) * Real.log (2 * (r : ℝ))) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd_ge 2
  have hden_ge : (1 / 4 : ℝ) * ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) ≤
      (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) * (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
    calc (1 / 4 : ℝ) * ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)
        = (r : ℝ) * ((1 / 4 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hr_ge (hd_sq_ge.trans hd_ge_sq) (by positivity)
          (by positivity)) hell_ge_1 zero_le_one (by positivity)
  rw [thetaRD_def]
  calc paramB C₀ / ((r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) * (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)))
      ≤ paramB C₀ / ((1 / 4 : ℝ) * ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)) :=
        div_le_div_of_nonneg_left (paramB_pos hC₀).le (by positivity) hden_ge
    _ = 4 * paramB C₀ / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by ring

private lemma calTRD_opt_upper {r : ℕ} (hr : 2 ≤ r) :
    calTRD r (filterOrderOpt r) ≤
      324 * Real.exp 66 * (r : ℝ) ^ 2 * (Real.log (2 * (r : ℝ))) ^ 6 := by
  set d : ℕ := filterOrderOpt r
  have hd3 : 3 ≤ d := three_le_filterOrderOpt r
  have hd3r : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))) := filterOrderOpt_le_max r
  have hd2r : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast d_le_two_mul_r hr hd_max
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hell_ge1 : 1 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := (log_two_r_d_gt_one hr hd3).le
  have hell_pos : 0 < Real.log (2 * (r : ℝ) * (d : ℝ)) := lt_of_lt_of_le zero_lt_one hell_ge1
  have hell_le_2log : Real.log (2 * (r : ℝ) * (d : ℝ)) ≤ 2 * Real.log (2 * (r : ℝ)) :=
    log_two_r_d_le_two_log_two_r hr hd3 hd_max
  have hr_exp_le : (2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2 ≤ 2 + 5 / ((d : ℝ) - 1) := by
    rw [div_le_iff₀ (sq_pos_of_pos hd_sub_pos)]
    have hmul : (2 + 5 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) ^ 2 =
        2 * ((d : ℝ) - 1) ^ 2 + 5 * ((d : ℝ) - 1) := by
      field_simp [hd_sub_pos.ne']
    rw [hmul]; nlinarith
  have hd_exp_le : 2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2 ≤
      4 + 7 / ((d : ℝ) - 1) := by
    rw [div_le_iff₀ (sq_pos_of_pos hd_sub_pos)]
    have hmul : (4 + 7 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) ^ 2 =
        4 * ((d : ℝ) - 1) ^ 2 + 7 * ((d : ℝ) - 1) := by
      field_simp [hd_sub_pos.ne']
    rw [hmul]; nlinarith
  have hell_exp_le : 2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2 ≤ 2 + 5 / ((d : ℝ) - 1) := by
    rw [div_le_iff₀ (sq_pos_of_pos hd_sub_pos)]
    have hmul : (2 + 5 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) ^ 2 =
        2 * ((d : ℝ) - 1) ^ 2 + 5 * ((d : ℝ) - 1) := by
      field_simp [hd_sub_pos.ne']
    rw [hmul]; nlinarith
  have hr_term : (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) ≤
      (r : ℝ) ^ 2 * Real.exp 15 := by
    calc (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2)
        ≤ (r : ℝ) ^ (2 + 5 / ((d : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hr1 hr_exp_le
      _ = (r : ℝ) ^ 2 * (r : ℝ) ^ (5 / ((d : ℝ) - 1)) := by
          rw [Real.rpow_add hr_pos, Real.rpow_two]
      _ ≤ (r : ℝ) ^ 2 * Real.exp 15 := by
          gcongr
          have h := rpow_mul_inv_filterOrderOpt_le_exp hr hr1 (by linarith) (c := 5) (by norm_num)
          rwa [show (3 : ℝ) * 5 = 15 by norm_num] at h
  have hd_term : (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) ≤
      81 * (Real.log (2 * (r : ℝ))) ^ 4 * Real.exp 21 := by
    have hd4 : (d : ℝ) ^ 4 ≤ 81 * (Real.log (2 * (r : ℝ))) ^ 4 := by
      calc (d : ℝ) ^ 4 ≤ (3 * Real.log (2 * (r : ℝ))) ^ 4 :=
            pow_le_pow_left₀ hd_pos.le (filterOrderOpt_le_three_log hr) 4
        _ = 81 * (Real.log (2 * (r : ℝ))) ^ 4 := by ring
    calc (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2)
        ≤ (d : ℝ) ^ (4 + 7 / ((d : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hd1 hd_exp_le
      _ = (d : ℝ) ^ 4 * (d : ℝ) ^ (7 / ((d : ℝ) - 1)) := by
          rw [Real.rpow_add hd_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ 81 * (Real.log (2 * (r : ℝ))) ^ 4 * Real.exp 21 := by
          have h := rpow_mul_inv_filterOrderOpt_le_exp hr hd1 hd2r (c := 7) (by norm_num)
          rw [show (3 : ℝ) * 7 = 21 by norm_num] at h
          exact mul_le_mul hd4 h (Real.rpow_nonneg hd_pos.le _) (by positivity)
  have hell_term : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) ≤
      4 * (Real.log (2 * (r : ℝ))) ^ 2 * Real.exp 30 := by
    have hlog2r_nn : 0 ≤ Real.log (2 * (r : ℝ)) := zero_le_one.trans (log_two_mul_r_ge_one hr)
    have hl2 : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 ≤ 4 * (Real.log (2 * (r : ℝ))) ^ 2 := by
      calc (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2
          ≤ (2 * Real.log (2 * (r : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hell_pos.le hell_le_2log 2
        _ = 4 * (Real.log (2 * (r : ℝ))) ^ 2 := by ring
    calc (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2)
        ≤ (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 + 5 / ((d : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hell_ge1 hell_exp_le
      _ = (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ 2 *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (5 / ((d : ℝ) - 1)) := by
          rw [Real.rpow_add hell_pos, Real.rpow_two]
      _ ≤ 4 * (Real.log (2 * (r : ℝ))) ^ 2 * Real.exp 30 := by
          have h := rpow_log_two_r_d_le_exp hr (c := 5) (by norm_num)
          rw [show (6 : ℝ) * 5 = 30 by norm_num] at h
          exact mul_le_mul hl2 h (Real.rpow_nonneg hell_pos.le _) (by positivity)
  have hexp66 : Real.exp 15 * Real.exp 21 * Real.exp 30 = Real.exp 66 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [calTRD_def]
  calc (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) *
        (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) *
        (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2)
      ≤ ((r : ℝ) ^ 2 * Real.exp 15) * (81 * (Real.log (2 * (r : ℝ))) ^ 4 * Real.exp 21) *
          (4 * (Real.log (2 * (r : ℝ))) ^ 2 * Real.exp 30) :=
        mul_le_mul (mul_le_mul hr_term hd_term (by positivity) (by positivity)) hell_term
          (by positivity) (by positivity)
    _ = 324 * (Real.exp 15 * Real.exp 21 * Real.exp 30) * (r : ℝ) ^ 2 *
          (Real.log (2 * (r : ℝ))) ^ 6 := by ring
    _ = 324 * Real.exp 66 * (r : ℝ) ^ 2 * (Real.log (2 * (r : ℝ))) ^ 6 := by rw [hexp66]

private lemma thetaRD_mul_calTRD_opt_upper {C₀ : ℝ} (hC₀ : 0 < C₀) {r : ℕ} (hr : 2 ≤ r) :
    thetaRD C₀ r (filterOrderOpt r) * calTRD r (filterOrderOpt r) ≤
      1296 * paramB C₀ * Real.exp 66 * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by
  have hd3 : 3 ≤ filterOrderOpt r := three_le_filterOrderOpt r
  have hθ_pos := thetaRD_pos hC₀ hr hd3
  have hT_pos := calTRD_pos hr hd3
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hexp_pos : 0 < Real.exp 66 := Real.exp_pos _
  calc thetaRD C₀ r (filterOrderOpt r) * calTRD r (filterOrderOpt r)
      ≤ (4 * paramB C₀ / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)) *
          (324 * Real.exp 66 * (r : ℝ) ^ 2 * (Real.log (2 * (r : ℝ))) ^ 6) :=
        mul_le_mul (thetaRD_opt_upper hC₀ hr) (calTRD_opt_upper hr) hT_pos.le
          (div_nonneg (mul_nonneg (by norm_num) (paramB_pos hC₀).le)
            (mul_nonneg hr_pos.le (sq_nonneg _)))
    _ = 1296 * paramB C₀ * Real.exp 66 * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by
        field_simp [hr_pos.ne', (by linarith : Real.log (2 * (r : ℝ)) ≠ 0)]; ring

end FilterOrderEstimates

/-! ### 2. Main Off-Diagonal, Diagonal, and Asymptotic Ramsey Bounds -/

section MainResults

/-- **Off-diagonal multicolour Ramsey upper bound**: assuming
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`, there exist absolute constants
`c, C > 0` such that for every `r ≥ 2` and every positive integer vector `k : Fin r → ℕ`,
`R(k) ≤ ⌈exp(H(k) - c ψ(k) / (r log^2(2r)) + C r log^4(2r))⌉`. -/
theorem offdiag_ramsey_bound
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ), (∀ i, 1 ≤ k i) →
        SimpleGraph.multicolorCliqueRamsey k ≤
          Nat.ceil (Real.exp (ramseyEntropy (fun i ↦ (k i : ℝ)) -
            c * @ramseyPotential r ⟨by omega⟩ (fun i ↦ (k i : ℝ)) /
                ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) +
            C * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hflex⟩ := offdiag_ramsey_flex hYM
  have hB_pos : 0 < paramB (yangMaoConst hYM) := paramB_pos (yangMaoConst_pos hYM)
  refine ⟨c₀ * (paramB (yangMaoConst hYM) / (9 * Real.exp 21)),
    C₀ * (1296 * paramB (yangMaoConst hYM) * Real.exp 66), ?_, ?_, ?_⟩
  · exact mul_pos hc₀ (div_pos hB_pos (by positivity))
  · exact mul_pos hC₀ (mul_pos (mul_pos (by norm_num) hB_pos) (Real.exp_pos _))
  · intro r hr k hk
    let _ : NeZero r := ⟨by omega⟩
    set d : ℕ := filterOrderOpt r
    have hd3 : 3 ≤ d := three_le_filterOrderOpt r
    have hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))) := filterOrderOpt_le_max r
    obtain ⟨A, _, hA_ub, hbound⟩ := hflex hr hd3 hd_max
    have hlog2r_ge1 := log_two_mul_r_ge_one hr
    have hθ_lb := thetaRD_opt_lower (yangMaoConst_pos hYM) hr
    have hψ_nn : 0 ≤ ramseyPotential (fun i ↦ (k i : ℝ)) := ramseyPotential_nonneg _
    have hsav : c₀ * (paramB (yangMaoConst hYM) / (9 * Real.exp 21)) *
          ramseyPotential (fun i ↦ (k i : ℝ)) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) ≤
        c₀ * thetaRD (yangMaoConst hYM) r d * ramseyPotential (fun i ↦ (k i : ℝ)) := by
      calc c₀ * (paramB (yangMaoConst hYM) / (9 * Real.exp 21)) *
              ramseyPotential (fun i ↦ (k i : ℝ)) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)
          = c₀ * ((paramB (yangMaoConst hYM) / (9 * Real.exp 21)) /
              ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)) *
              ramseyPotential (fun i ↦ (k i : ℝ)) := by ring
        _ ≤ c₀ * thetaRD (yangMaoConst hYM) r d * ramseyPotential (fun i ↦ (k i : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hθ_lb hc₀.le) hψ_nn
    have hA_le : A ≤ C₀ * (1296 * paramB (yangMaoConst hYM) * Real.exp 66) * (r : ℝ) *
        (Real.log (2 * (r : ℝ))) ^ 4 := by
      calc A ≤ C₀ * thetaRD (yangMaoConst hYM) r d * calTRD r d := hA_ub
        _ = C₀ * (thetaRD (yangMaoConst hYM) r d * calTRD r d) := by ring
        _ ≤ C₀ * (1296 * paramB (yangMaoConst hYM) * Real.exp 66 * (r : ℝ) *
              (Real.log (2 * (r : ℝ))) ^ 4) :=
            mul_le_mul_of_nonneg_left (thetaRD_mul_calTRD_opt_upper (yangMaoConst_pos hYM) hr)
              hC₀.le
        _ = C₀ * (1296 * paramB (yangMaoConst hYM) * Real.exp 66) * (r : ℝ) *
              (Real.log (2 * (r : ℝ))) ^ 4 := by ring
    exact (hbound k hk).trans (Nat.ceil_mono (Real.exp_le_exp.mpr (by linarith)))

/-- **Improved diagonal multicolour Ramsey upper bound**: assuming
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`, there exist absolute constants
`c, K > 0` such that for every `r ≥ 2` and every `k ≥ K r^2 log^6(2r)`,
`R_r(k) ≤ r^(r k) exp(-c k / (r log^2(2r)))`. -/
theorem diagonal_ramsey_improved
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    ∃ (c K : ℝ), 0 < c ∧ 0 < K ∧
      ∀ {r k : ℕ}, 2 ≤ r →
        K * (r : ℝ) ^ 2 * (Real.log (2 * (r : ℝ))) ^ 6 ≤ (k : ℝ) →
        (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) : ℝ) ≤
          (r : ℝ) ^ (r * k) *
            Real.exp (-c * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hoff⟩ := offdiag_ramsey_bound hYM
  set c : ℝ := min (c₀ / 2) (1 / 4 : ℝ)
  set K : ℝ := max 1 ((2 * C₀ + 1) / (c₀ / 2))
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have hc_le_half : c ≤ c₀ / 2 := min_le_left _ _
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  refine ⟨c, K, hc_pos, hK_pos, ?_⟩
  intro r k hr hk_ge
  let _ : NeZero r := ⟨by omega⟩
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    calc (4 : ℝ) ≤ 1 * (2 : ℝ) ^ 2 * 1 ^ 6 := by norm_num
      _ ≤ K * (r : ℝ) ^ 2 * (Real.log (2 * (r : ℝ))) ^ 6 := by gcongr
      _ ≤ (k : ℝ) := hk_ge
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have hR_le := hoff hr (fun _ : Fin r ↦ k) (fun _ ↦ hk1)
  have hEnt_const :
      ramseyEntropy (fun _ : Fin r ↦ (k : ℝ)) = (r : ℝ) * (k : ℝ) * Real.log (r : ℝ) :=
    ramseyEntropy_const (k : ℝ)
  have hPot_const : ramseyPotential (fun _ : Fin r ↦ (k : ℝ)) = (k : ℝ) := by
    rw [ramseyPotential_const]; exact max_eq_left (Nat.cast_nonneg k)
  set E : ℝ := (r : ℝ) * (k : ℝ) * Real.log (r : ℝ) -
      c₀ * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) +
      C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4
  set E' : ℝ := (r : ℝ) * (k : ℝ) * Real.log (r : ℝ) -
      c * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)
  have hE_margin : E + Real.log 2 ≤ E' := by
    have hK_mul : 2 * C₀ + 1 ≤ (c₀ / 2) * K := by
      have h1 : (2 * C₀ + 1) / (c₀ / 2) ≤ K := le_max_right _ _
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hc_diff : c₀ / 2 ≤ c₀ - c := by linarith
    have hc_diff_nn : 0 ≤ c₀ - c := by linarith
    have hden_pos : 0 < (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2 := by positivity
    have hstep1 : (2 * C₀ + 1) * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 ≤
        (c₀ - c) * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by
      calc (2 * C₀ + 1) * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4
          ≤ ((c₀ / 2) * K) * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by gcongr
        _ = (c₀ / 2) * (K * (r : ℝ) ^ 2 * (Real.log (2 * (r : ℝ))) ^ 6) /
              ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by
            field_simp [hr_pos.ne', (by linarith : Real.log (2 * (r : ℝ)) ≠ 0)]
        _ ≤ (c₀ - c) * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by
            gcongr
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hr_log_ge2 : 2 ≤ (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by
      calc (2 : ℝ) = 2 * 1 ^ 4 := by norm_num
        _ ≤ (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by gcongr
    have hC0_nn : 0 ≤ C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by positivity
    have hcomb : C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 + Real.log 2 ≤
        (2 * C₀ + 1) * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by
      calc C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 + Real.log 2
          ≤ C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 +
              1 * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by linarith
        _ ≤ (2 * C₀ + 1) * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by linarith
    have hsub_eq : c₀ * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) -
        c * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) =
        (c₀ - c) * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by ring
    dsimp only [E, E']
    linarith [hcomb.trans hstep1, hsub_eq]
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h12 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg] at h12
    have h_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [← inv_inv (2 : ℝ), lt_inv_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h12
    have hlt := Real.log_lt_log (Real.exp_pos _) h_half
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hE'_ge : Real.log 2 ≤ E' := by
    have hlogr : 1 / 2 ≤ Real.log (r : ℝ) := hlog2.trans (Real.log_le_log (by norm_num) hr2)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h1 : (k : ℝ) ≤ (r : ℝ) * (k : ℝ) * Real.log (r : ℝ) := by
      calc (k : ℝ) = 2 * (k : ℝ) * (1 / 2) := by ring
        _ ≤ (r : ℝ) * (k : ℝ) * Real.log (r : ℝ) := by gcongr
    have h2 : c * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) ≤ (1 / 8 : ℝ) * (k : ℝ) := by
      calc c * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)
          ≤ (1 / 4 : ℝ) * (k : ℝ) / (2 * 1 ^ 2) := by gcongr
        _ = (1 / 8 : ℝ) * (k : ℝ) := by ring
    dsimp only [E']; linarith
  have hy_ge2 : 2 ≤ Real.exp E' := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp E' := Real.exp_le_exp.mpr hE'_ge
  have hx_le_half : Real.exp E ≤ Real.exp E' / 2 := by
    have h1 := Real.exp_le_exp.mpr hE_margin
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    linarith
  have hceil_le : (Nat.ceil (Real.exp E) : ℝ) ≤ Real.exp E' := by
    have hlt : (Nat.ceil (Real.exp E) : ℝ) < Real.exp E + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith
  have hR_real : (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) : ℝ) ≤ Real.exp E' := by
    have h1 : (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) : ℝ) ≤
        (Nat.ceil (Real.exp E) : ℝ) := by
      exact_mod_cast (by simpa only [hEnt_const, hPot_const] using hR_le)
    exact h1.trans hceil_le
  have hexp_eq : Real.exp E' =
      (r : ℝ) ^ (r * k) * Real.exp (-c * (k : ℝ) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)) := by
    have hpow : (r : ℝ) ^ (r * k) = Real.exp ((r : ℝ) * (k : ℝ) * Real.log (r : ℝ)) := by
      calc (r : ℝ) ^ (r * k)
          = (Real.exp (Real.log (r : ℝ))) ^ (r * k) := by rw [Real.exp_log hr_pos]
        _ = Real.exp ((r * k : ℕ) * Real.log (r : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((r : ℝ) * (k : ℝ) * Real.log (r : ℝ)) := by push_cast; ring_nf
    dsimp only [E']
    rw [sub_eq_add_neg, Real.exp_add, hpow]
    congr 1; ring_nf
  exact hR_real.trans_eq hexp_eq

private lemma multicolorCliqueRamsey_ge_one {r : ℕ} [NeZero r] {k : Fin r → ℕ}
    (hk : ∀ i, 1 ≤ k i) : 1 ≤ SimpleGraph.multicolorCliqueRamsey k := by
  by_contra h0
  have hle0 : SimpleGraph.multicolorCliqueRamsey k ≤ 0 := by omega
  rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff] at hle0
  obtain ⟨j, ⟨f⟩⟩ := hle0 default
  exact Fin.elim0 (f ⟨0, hk j⟩)

/-- **Asymptotic off-diagonal Ramsey exponent saving**: assuming
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`, there exists an absolute constant
`c > 0` such that for every `r ≥ 2` and every `α : Fin r → ℝ` with `∀ i, 0 < α i` and
`max_i α_i < 2 min_i α_i`,
`limsup_{n → ∞} (1/n) log R(⌈α_1 n⌉, ..., ⌈α_r n⌉) ≤ H(α) - c (2 α_min - α_max) / (r log^2(2r))`.
-/
theorem offdiag_ramsey_limsup
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {r : ℕ} (hr : 2 ≤ r) (α : Fin r → ℝ),
        (∀ i, 0 < α i) →
        @maxCoord r ⟨by omega⟩ α < 2 * @minCoord r ⟨by omega⟩ α →
        Filter.limsup (fun n : ℕ ↦
          (1 / (n : ℝ)) * Real.log
            (SimpleGraph.multicolorCliqueRamsey
              (fun i ↦ Nat.ceil (α i * (n : ℝ))) : ℝ))
          Filter.atTop ≤
            ramseyEntropy α -
              c * (2 * @minCoord r ⟨by omega⟩ α - @maxCoord r ⟨by omega⟩ α) /
                ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hoff⟩ := offdiag_ramsey_bound hYM
  refine ⟨min c₀ (1 / 4 : ℝ), lt_min hc₀ (by norm_num), ?_⟩
  set c : ℝ := min c₀ (1 / 4 : ℝ)
  have hc_le_c0 : c ≤ c₀ := min_le_left _ _
  have hc_le_q : c ≤ 1 / 4 := min_le_right _ _
  have hc_pos : 0 < c := lt_min hc₀ (by norm_num)
  intro r hr α hα_pos hα_bal
  let _ : NeZero r := ⟨by omega⟩
  set u : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * Real.log
      (SimpleGraph.multicolorCliqueRamsey (fun i ↦ Nat.ceil (α i * (n : ℝ))) : ℝ)
  set L : ℝ := ramseyEntropy α -
    c * (2 * minCoord α - maxCoord α) / ((r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2)
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [u]
    · have hk1 : ∀ i, 1 ≤ Nat.ceil (α i * (n : ℝ)) := fun i ↦
        Nat.one_le_ceil_iff.mpr (mul_pos (hα_pos i) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)))
      have hR1 : (1 : ℝ) ≤ (SimpleGraph.multicolorCliqueRamsey
          (fun i ↦ Nat.ceil (α i * (n : ℝ))) : ℝ) := by
        exact_mod_cast multicolorCliqueRamsey_ge_one hk1
      exact mul_nonneg (by positivity) (Real.log_nonneg hR1)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0) (Filter.Eventually.of_forall hu_nn).frequently
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcoord : ∀ i : Fin r, Filter.Tendsto
      (fun n : ℕ ↦ (Nat.ceil (α i * (n : ℝ)) : ℝ) / (n : ℝ)) Filter.atTop (nhds (α i)) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro δ hδ
    refine ⟨Nat.ceil (1 / δ) + 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hceil_ge : α i * (n : ℝ) ≤ (Nat.ceil (α i * (n : ℝ)) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (α i * (n : ℝ)) : ℝ) < α i * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_pos (hα_pos i) hn_pos).le
    have hdiff_nn : 0 ≤ (Nat.ceil (α i * (n : ℝ)) : ℝ) / (n : ℝ) - α i := by
      rw [sub_nonneg, le_div_iff₀ hn_pos]; exact hceil_ge
    have hdiff_lt : (Nat.ceil (α i * (n : ℝ)) : ℝ) / (n : ℝ) - α i < 1 / (n : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
      calc (Nat.ceil (α i * (n : ℝ)) : ℝ) < α i * (n : ℝ) + 1 := hceil_lt
        _ = (1 / (n : ℝ) + α i) * (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hn_gt_inv : 1 / (n : ℝ) < δ := by
      have hN_gt : 1 / δ < (n : ℝ) := by
        calc 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (1 / δ) + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ hδ).mp hN_gt
      linarith
    rw [Real.dist_eq, abs_of_nonneg hdiff_nn]
    exact hdiff_lt.trans hn_gt_inv
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ramseyEntropy (fun i ↦ (Nat.ceil (α i * (n : ℝ)) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (ramseyEntropy α)) :=
    ramseyEntropy_continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcoord)
  have hEv_ent : ∀ᶠ n : ℕ in Filter.atTop,
      ramseyEntropy (fun i ↦ (Nat.ceil (α i * (n : ℝ)) : ℝ) / (n : ℝ)) <
        ramseyEntropy α + ε / 2 :=
    htend.eventually (Iio_mem_nhds (by linarith))
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h12 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg] at h12
    have h_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [← inv_inv (2 : ℝ), lt_inv_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h12
    have hlt := Real.log_lt_log (Real.exp_pos _) h_half
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hlog_r : 1 / 2 ≤ Real.log (r : ℝ) := hlog2.trans (Real.log_le_log (by norm_num) hr2)
  set D : ℝ := (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2
  have hD_ge2 : 2 ≤ D := by
    calc (2 : ℝ) = 2 * 1 ^ 2 := by norm_num
      _ ≤ (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 2 := by gcongr
  set errConst : ℝ := c / D + C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 + Real.log 2
  have herr_nn : 0 ≤ errConst := by
    have : 0 ≤ Real.log 2 := by linarith
    positivity
  set N₂ : ℕ := Nat.ceil (2 * errConst / ε) + 1
  have hEv_bound : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ L + ε := by
    rw [Filter.eventually_atTop] at hEv_ent ⊢
    obtain ⟨N₁, hN₁⟩ := hEv_ent
    refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_N2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let kn : Fin r → ℕ := fun i ↦ Nat.ceil (α i * (n : ℝ))
    have hkn1 : ∀ i, 1 ≤ kn i := fun i ↦
      Nat.one_le_ceil_iff.mpr (mul_pos (hα_pos i) hn_pos)
    have hR1 : (1 : ℝ) ≤ (SimpleGraph.multicolorCliqueRamsey kn : ℝ) := by
      exact_mod_cast multicolorCliqueRamsey_ge_one hkn1
    have hR_ub := hoff hr kn hkn1
    set E : ℝ := ramseyEntropy (fun i ↦ (kn i : ℝ)) -
      c₀ * ramseyPotential (fun i ↦ (kn i : ℝ)) / D +
      C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4
    have hEnt_lb : minCoord (fun i ↦ (kn i : ℝ)) * Real.log (r : ℝ) ≤
        ramseyEntropy (fun i ↦ (kn i : ℝ)) := by
      let kf : Fin r → ℝ := fun i ↦ (kn i : ℝ)
      have hkf_pos : ∀ i, 0 < kf i := fun i ↦ Nat.cast_pos.mpr (hkn1 i)
      have hB_pos : 0 < ∑ j, kf j := Finset.sum_pos (fun j _ ↦ hkf_pos j) Finset.univ_nonempty
      rw [ramseyEntropy_eq_sum_log_div hkf_pos]
      have hterm : ∀ i : Fin r, kf i * Real.log ((∑ j, kf j) / kf i) ≥ 0 := fun i ↦ by
        refine mul_nonneg (hkf_pos i).le (Real.log_nonneg ?_)
        rw [one_le_div (hkf_pos i)]
        exact Finset.single_le_sum (fun j _ ↦ (hkf_pos j).le) (Finset.mem_univ i)
      obtain ⟨i₀, hi₀⟩ := exists_minCoord_eq kf
      have hsingle : kf i₀ * Real.log ((∑ j, kf j) / kf i₀) ≤
          ∑ i, kf i * Real.log ((∑ j, kf j) / kf i) :=
        Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ i₀)
      have hratio : (r : ℝ) ≤ (∑ j, kf j) / kf i₀ := by
        rw [le_div_iff₀ (hkf_pos i₀)]
        calc (r : ℝ) * kf i₀ = ∑ _j : Fin r, kf i₀ := by simp
          _ ≤ ∑ j : Fin r, kf j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [hi₀]; exact minCoord_le kf j
      have hr_pos : (0 : ℝ) < r := by positivity
      calc minCoord kf * Real.log (r : ℝ)
          = kf i₀ * Real.log (r : ℝ) := by rw [hi₀]
        _ ≤ kf i₀ * Real.log ((∑ j, kf j) / kf i₀) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos hratio) (hkf_pos i₀).le
        _ ≤ ∑ i, kf i * Real.log ((∑ j, kf j) / kf i) := hsingle
    set E₁ : ℝ := ramseyEntropy (fun i ↦ (kn i : ℝ)) -
      c * ramseyPotential (fun i ↦ (kn i : ℝ)) / D +
      C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4
    have hE_le_E1 : E ≤ E₁ := by
      have hψ_nn : 0 ≤ ramseyPotential (fun i ↦ (kn i : ℝ)) := ramseyPotential_nonneg _
      have hdiv : c * ramseyPotential (fun i ↦ (kn i : ℝ)) / D ≤
          c₀ * ramseyPotential (fun i ↦ (kn i : ℝ)) / D := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        exact mul_le_mul_of_nonneg_right hc_le_c0 hψ_nn
      dsimp only [E, E₁]; linarith
    have hE1_nn : 0 ≤ E₁ := by
      have hm_nn : 0 ≤ minCoord (fun i ↦ (kn i : ℝ)) :=
        le_minCoord_iff.mpr fun i ↦ Nat.cast_nonneg _
      have hψ_nn : 0 ≤ ramseyPotential (fun i ↦ (kn i : ℝ)) := ramseyPotential_nonneg _
      have hψ_le : ramseyPotential (fun i ↦ (kn i : ℝ)) ≤ minCoord (fun i ↦ (kn i : ℝ)) :=
        ramseyPotential_le_minCoord fun i ↦ Nat.cast_nonneg _
      have h1 : c * ramseyPotential (fun i ↦ (kn i : ℝ)) / D ≤
          (1 / 8 : ℝ) * minCoord (fun i ↦ (kn i : ℝ)) := by
        calc c * ramseyPotential (fun i ↦ (kn i : ℝ)) / D
            ≤ (1 / 4 : ℝ) * minCoord (fun i ↦ (kn i : ℝ)) / 2 := by gcongr
          _ = (1 / 8 : ℝ) * minCoord (fun i ↦ (kn i : ℝ)) := by ring
      have h2 : (1 / 8 : ℝ) * minCoord (fun i ↦ (kn i : ℝ)) ≤
          minCoord (fun i ↦ (kn i : ℝ)) * Real.log (r : ℝ) := by
        calc (1 / 8 : ℝ) * minCoord (fun i ↦ (kn i : ℝ))
            ≤ minCoord (fun i ↦ (kn i : ℝ)) * (1 / 2) := by linarith
          _ ≤ minCoord (fun i ↦ (kn i : ℝ)) * Real.log (r : ℝ) := by gcongr
      have hC0_nn : 0 ≤ C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 := by positivity
      dsimp only [E₁]; linarith [hEnt_lb]
    have hR_lt_exp : (SimpleGraph.multicolorCliqueRamsey kn : ℝ) < Real.exp (E₁ + Real.log 2) := by
      have hR_ceil : (SimpleGraph.multicolorCliqueRamsey kn : ℝ) ≤ (Nat.ceil (Real.exp E) : ℝ) := by
        exact_mod_cast hR_ub
      have hceil_lt : (Nat.ceil (Real.exp E) : ℝ) < Real.exp E + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      have hexp_le : Real.exp E ≤ Real.exp E₁ := Real.exp_le_exp.mpr hE_le_E1
      have h1_le : 1 ≤ Real.exp E₁ := Real.one_le_exp hE1_nn
      have h2_eq : 2 * Real.exp E₁ = Real.exp (E₁ + Real.log 2) := by
        rw [Real.exp_add E₁ (Real.log 2), Real.exp_log (by norm_num)]; ring
      linarith
    have hlogR_le : Real.log (SimpleGraph.multicolorCliqueRamsey kn : ℝ) ≤ E₁ + Real.log 2 := by
      have hlt := Real.log_lt_log (by linarith) hR_lt_exp
      rw [Real.log_exp] at hlt
      exact hlt.le
    have hEnt_scale : (1 / (n : ℝ)) * ramseyEntropy (fun i ↦ (kn i : ℝ)) ≤
        ramseyEntropy α + ε / 2 := by
      have hhom : (1 / (n : ℝ)) * ramseyEntropy (fun i ↦ (kn i : ℝ)) =
          ramseyEntropy (fun i ↦ (kn i : ℝ) / (n : ℝ)) := by
        rw [← ramseyEntropy_homog (1 / (n : ℝ)) (fun i ↦ (kn i : ℝ))]
        congr 1; ext i; ring
      rw [hhom]
      exact (hN₁ n hn_N1).le
    have hpot_lb : (n : ℝ) * (2 * minCoord α - maxCoord α) - 1 ≤
        ramseyPotential (fun i ↦ (kn i : ℝ)) := by
      have hmin_kn : (n : ℝ) * minCoord α ≤ minCoord (fun i ↦ (kn i : ℝ)) := by
        rw [le_minCoord_iff]; intro i
        calc (n : ℝ) * minCoord α ≤ (n : ℝ) * α i :=
              mul_le_mul_of_nonneg_left (minCoord_le α i) hn_pos.le
          _ = α i * (n : ℝ) := by ring
          _ ≤ (kn i : ℝ) := Nat.le_ceil _
      have hmax_kn : maxCoord (fun i ↦ (kn i : ℝ)) ≤ (n : ℝ) * maxCoord α + 1 := by
        rw [maxCoord_le_iff]; intro i
        have hlt : (kn i : ℝ) < α i * (n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (mul_pos (hα_pos i) hn_pos).le
        have hle : α i * (n : ℝ) ≤ (n : ℝ) * maxCoord α := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_maxCoord α i) hn_pos.le
        linarith
      calc (n : ℝ) * (2 * minCoord α - maxCoord α) - 1
          ≤ 2 * minCoord (fun i ↦ (kn i : ℝ)) - maxCoord (fun i ↦ (kn i : ℝ)) := by linarith
        _ ≤ ramseyPotential (fun i ↦ (kn i : ℝ)) := le_max_left _ _
    have herr_scale : errConst / (n : ℝ) ≤ ε / 2 := by
      have hN2_gt : 2 * errConst / ε < (n : ℝ) := by
        calc 2 * errConst / ε ≤ (Nat.ceil (2 * errConst / ε) : ℝ) := Nat.le_ceil _
          _ < (N₂ : ℝ) := by exact_mod_cast Nat.lt_succ_self _
          _ ≤ (n : ℝ) := by exact_mod_cast hn_N2
      have hdiv : errConst / (n : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hn_pos]
        have hmul := (div_lt_iff₀ hε).mp hN2_gt
        linarith
      exact hdiv.le
    have hu_eq : u n = (1 / (n : ℝ)) * Real.log (SimpleGraph.multicolorCliqueRamsey kn : ℝ) := rfl
    have hmul_le : u n ≤ (1 / (n : ℝ)) * (E₁ + Real.log 2) := by
      rw [hu_eq]; exact mul_le_mul_of_nonneg_left hlogR_le (by positivity)
    have hexp_split : (1 / (n : ℝ)) * (E₁ + Real.log 2) =
        (1 / (n : ℝ)) * ramseyEntropy (fun i ↦ (kn i : ℝ)) -
          c * (ramseyPotential (fun i ↦ (kn i : ℝ)) / (n : ℝ)) / D +
          (C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 + Real.log 2) / (n : ℝ) := by
      dsimp only [E₁]; ring
    have hpot_div : (2 * minCoord α - maxCoord α) - 1 / (n : ℝ) ≤
        ramseyPotential (fun i ↦ (kn i : ℝ)) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hid : ((2 * minCoord α - maxCoord α) - 1 / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * (2 * minCoord α - maxCoord α) - 1 := by
        field_simp [hn_pos.ne']
      linarith [hpot_lb, hid]
    have hsav_scale : c * (2 * minCoord α - maxCoord α) / D - (c / D) / (n : ℝ) ≤
        c * (ramseyPotential (fun i ↦ (kn i : ℝ)) / (n : ℝ)) / D := by
      have h1 : c * ((2 * minCoord α - maxCoord α) - 1 / (n : ℝ)) / D ≤
          c * (ramseyPotential (fun i ↦ (kn i : ℝ)) / (n : ℝ)) / D := by gcongr
      have hid : c * ((2 * minCoord α - maxCoord α) - 1 / (n : ℝ)) / D =
          c * (2 * minCoord α - maxCoord α) / D - (c / D) / (n : ℝ) := by ring
      linarith
    have herr_eq : (c / D) / (n : ℝ) +
        (C₀ * (r : ℝ) * (Real.log (2 * (r : ℝ))) ^ 4 + Real.log 2) / (n : ℝ) =
        errConst / (n : ℝ) := by
      dsimp only [errConst]; ring
    dsimp only [L]
    linarith [hmul_le, hexp_split, hEnt_scale, hsav_scale, herr_eq, herr_scale]
  exact Filter.limsup_le_of_le hcob hEv_bound

end MainResults

end Papers.arxiv_2609_04596
