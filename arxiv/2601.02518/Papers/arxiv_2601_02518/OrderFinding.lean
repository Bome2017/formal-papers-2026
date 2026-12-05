module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.DyadicWalk
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Diffusion Order-Finding Theorem and Rounding Rule

Formalization of Section 4.2 (, ,
, and ) of Cadavid, Hoyos, Jorgenson, Smajlović,
and Vélez (`arXiv:2601.02518v1`), together with concrete non-degenerate order-finding witnesses
at `N = 21` and `N = 299 = 13 * 23`.

## Main declarations

- `Papers.arxiv_2601_02518.abs_dyadicHeatKernel_one_sub_inv_orderOf_le_pow`,
  `Papers.arxiv_2601_02518.abs_dyadicHeatKernel_one_sub_inv_orderOf_le`,
  `Papers.arxiv_2601_02518.eq_orderOf_of_abs_dyadicHeatKernel_sub_inv_le`,
  `Papers.arxiv_2601_02518.existsUnique_orderOf_of_dyadicHeatKernel`: main diffusion
  order-finding theorem showing `|p_n(1) - 1 / orderOf b| ≤ 1 / (4 * N ^ 2)` for
  `n ≥ 4 * (Nat.log 2 N + 2) * (log_2 N + 2)`.
- `Papers.arxiv_2601_02518.abs_inv_dyadicHeatKernel_one_sub_orderOf_le`,
  `Papers.arxiv_2601_02518.round_inv_dyadicHeatKernel_one_eq_orderOf`,
  `Papers.arxiv_2601_02518.round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound`: rounding
  rule recovering `orderOf b` as `round (1 / p_n(1))`.
- `Papers.arxiv_2601_02518.witness_N21_b4`,
  `Papers.arxiv_2601_02518.witness_N299_b3`: concrete non-degenerate order-finding witnesses.

## Source correspondence

Corresponds to Section 4.2 of `main_Jan1_PH_final.tex`
(`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

/-! ### Main diffusion order-finding theorem and rounding rule -/

/-- Deviation bound at the identity in terms of the spectral gap factor
`(1 - 1 / (2 * (M + 1))) ^ n`. -/
theorem abs_dyadicHeatKernel_one_sub_inv_orderOf_le_pow {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) (n : ℕ) :
    |dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)| ≤
      (1 - 1 / (2 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1))) ^ n := by
  set r := orderOf b
  set M := Nat.log 2 N + 1
  have hr_pos : 0 < r := orderOf_pos b
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hM : r < 2 ^ M := orderOf_lt_two_pow_log_succ hN b
  rw [dyadicHeatKernel_one_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr_pos,
    dyadicHalfLazyEig_zero, one_pow, mul_add, mul_one, add_sub_cancel_left]
  rw [abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (dyadicHalfLazyEig_mem_Icc _ _ _).1 n))]
  have hbase_nn : 0 ≤ 1 - 1 / (2 * ((M : ℝ) + 1)) := by
    have hdiv : 1 / (2 * ((M : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hsum_le :
      ∑ k ∈ Finset.Ico 1 r, (dyadicHalfLazyEig r M k) ^ n ≤
        (r : ℝ) * (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n := by
    calc ∑ k ∈ Finset.Ico 1 r, (dyadicHalfLazyEig r M k) ^ n
        ≤ ∑ _k ∈ Finset.Ico 1 r, (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact pow_le_pow_left₀ (dyadicHalfLazyEig_mem_Icc _ _ _).1
              (dyadicHalfLazyEig_le_sub_inv hM hk.1 hk.2) n
      _ = ((r - 1 : ℕ) : ℝ) * (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le r 1) (pow_nonneg hbase_nn n)
  calc (1 / (r : ℝ)) * ∑ k ∈ Finset.Ico 1 r, (dyadicHalfLazyEig r M k) ^ n
      ≤ (1 / (r : ℝ)) * ((r : ℝ) * (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n := by field_simp [hr_posR.ne']

/-- Main diffusion accuracy bound: for `1 < N` and
`n ≥ 4 * (M + 1) * (log_2 N + 2)` where `M = Nat.log 2 N + 1`, the heat kernel at the identity
approximates `1 / orderOf b` to within `1 / (4 * N ^ 2)`. -/
theorem abs_dyadicHeatKernel_one_sub_inv_orderOf_le {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) {n : ℕ}
    (hn : 4 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    |dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)| ≤ 1 / (4 * (N : ℝ) ^ 2) := by
  set M := Nat.log 2 N + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
  have hbase_nn : 0 ≤ 1 - 1 / (2 * ((M : ℝ) + 1)) := by
    have hdiv : 1 / (2 * ((M : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hpow_exp :
      (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n ≤ Real.exp (-((n : ℝ) / (2 * ((M : ℝ) + 1)))) := by
    calc (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n
        ≤ (Real.exp (-(1 / (2 * ((M : ℝ) + 1))))) ^ n :=
          pow_le_pow_left₀ hbase_nn
            (by linarith [Real.add_one_le_exp (-(1 / (2 * ((M : ℝ) + 1))))]) n
      _ = Real.exp ((n : ℝ) * (-(1 / (2 * ((M : ℝ) + 1))))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-((n : ℝ) / (2 * ((M : ℝ) + 1)))) := by congr 1; ring
  have hlog_le : Real.log (N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have hlog2_le : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN.le)
    nlinarith
  have hexp_arg : -((n : ℝ) / (2 * ((M : ℝ) + 1))) ≤ -(2 * Real.log (N : ℝ) + 4) := by
    have hdiv : 2 * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ) / (2 * ((M : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 4 := by
    have h4 : Real.exp (-4) = (Real.exp (-1)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h4]
    have hlt : (Real.exp (-1)) ^ 4 < (1 / 2 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.exp_neg_one_lt_half (Real.exp_pos _).le (by norm_num)
    linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
  calc |dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)|
      ≤ (1 - 1 / (2 * ((M : ℝ) + 1))) ^ n :=
        abs_dyadicHeatKernel_one_sub_inv_orderOf_le_pow hN b n
    _ ≤ Real.exp (-((n : ℝ) / (2 * ((M : ℝ) + 1)))) := hpow_exp
    _ ≤ Real.exp (-(2 * Real.log (N : ℝ) + 4)) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (-4) * Real.exp (-(2 * Real.log (N : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (-4) * (1 / (N : ℝ) ^ 2) := by
        congr 1
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by
          norm_num, Real.exp_nat_mul, Real.exp_log hNpos, one_div]
    _ ≤ (1 / 4) * (1 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hexp_neg4 (by positivity)
    _ = 1 / (4 * (N : ℝ) ^ 2) := by ring

private lemma one_div_N_sq_le_abs_inv_sub_inv {N a b : ℕ}
    (ha1 : 1 ≤ a) (haN : a ≤ N) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hab : a ≠ b) :
    1 / (N : ℝ) ^ 2 ≤ |1 / (a : ℝ) - 1 / (b : ℝ)| := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha1)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hb1)
  have haN' : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
  have hbN' : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
  have hab_diff : (1 : ℝ) ≤ |(b : ℝ) - (a : ℝ)| := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  have hrew : |1 / (a : ℝ) - 1 / (b : ℝ)| = |(b : ℝ) - (a : ℝ)| / ((a : ℝ) * (b : ℝ)) := by
    rw [show 1 / (a : ℝ) - 1 / (b : ℝ) = ((b : ℝ) - (a : ℝ)) / ((a : ℝ) * (b : ℝ)) by
      field_simp [ha_pos.ne', hb_pos.ne'], abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
  rw [hrew]
  have hab_le : (a : ℝ) * (b : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul haN' hbN' hb_pos.le (le_trans ha_pos.le haN')
  calc 1 / (N : ℝ) ^ 2
      ≤ 1 / ((a : ℝ) * (b : ℝ)) := one_div_le_one_div_of_le (mul_pos ha_pos hb_pos) hab_le
    _ ≤ |(b : ℝ) - (a : ℝ)| / ((a : ℝ) * (b : ℝ)) :=
        div_le_div_of_nonneg_right hab_diff (mul_pos ha_pos hb_pos).le

/-- Uniqueness of the integer order recovered from `dyadicHeatKernel N b n 1`: any `r' ∈ [1, N]`
whose reciprocal lies within `1 / (4 * N ^ 2)` of `dyadicHeatKernel N b n 1` equals `orderOf b`. -/
theorem eq_orderOf_of_abs_dyadicHeatKernel_sub_inv_le {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) {n r' : ℕ}
    (hn : 4 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ))
    (hr1 : 1 ≤ r') (hrN : r' ≤ N)
    (hclose : |dyadicHeatKernel N b n 1 - 1 / (r' : ℝ)| ≤ 1 / (4 * (N : ℝ) ^ 2)) :
    r' = orderOf b := by
  by_contra hne
  have hsep := one_div_N_sq_le_abs_inv_sub_inv hr1 hrN (orderOf_pos b)
    (orderOf_lt_of_one_lt hN b).le hne
  have hmain := abs_dyadicHeatKernel_one_sub_inv_orderOf_le hN b hn
  have htri : |1 / (r' : ℝ) - 1 / (orderOf b : ℝ)| ≤
      |dyadicHeatKernel N b n 1 - 1 / (r' : ℝ)| +
        |dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)| := by
    rw [show 1 / (r' : ℝ) - 1 / (orderOf b : ℝ) =
      -(dyadicHeatKernel N b n 1 - 1 / (r' : ℝ)) +
        (dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)) by ring]
    simpa only [abs_neg] using abs_add_le
      (-(dyadicHeatKernel N b n 1 - 1 / (r' : ℝ)))
      (dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
    positivity
  have hlt : 1 / (2 * (N : ℝ) ^ 2) < 1 / (N : ℝ) ^ 2 :=
    one_div_lt_one_div_of_lt hNpos (by linarith)
  have hsum : 1 / (4 * (N : ℝ) ^ 2) + 1 / (4 * (N : ℝ) ^ 2) = 1 / (2 * (N : ℝ) ^ 2) := by ring
  linarith

/-- Diffusion order-finding theorem: for `1 < N` and
`n ≥ 4 * (Nat.log 2 N + 2) * (log_2 N + 2)`, the multiplicative order `orderOf b` is the unique
integer `r' ∈ [1, N]` whose reciprocal lies within `1 / (4 * N ^ 2)` of
`dyadicHeatKernel N b n 1`. -/
theorem existsUnique_orderOf_of_dyadicHeatKernel {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) {n : ℕ}
    (hn : 4 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    ∃! r' : ℕ, 1 ≤ r' ∧ r' ≤ N ∧
      |dyadicHeatKernel N b n 1 - 1 / (r' : ℝ)| ≤ 1 / (4 * (N : ℝ) ^ 2) := by
  refine ⟨orderOf b, ⟨orderOf_pos b, (orderOf_lt_of_one_lt hN b).le,
    abs_dyadicHeatKernel_one_sub_inv_orderOf_le hN b hn⟩, ?_⟩
  rintro r' ⟨hr1, hrN, hclose⟩
  exact eq_orderOf_of_abs_dyadicHeatKernel_sub_inv_le hN b hn hr1 hrN hclose

/-- Reciprocal error bound: if `|p_n(1) - 1 / orderOf b| ≤ 1 / (4 * N ^ 2)` with `1 < N`, then
`|1 / p_n(1) - orderOf b| ≤ 1 / 3`. -/
theorem abs_inv_dyadicHeatKernel_one_sub_orderOf_le {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) {n : ℕ}
    (hclose : |dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)| ≤ 1 / (4 * (N : ℝ) ^ 2)) :
    |1 / dyadicHeatKernel N b n 1 - (orderOf b : ℝ)| ≤ 1 / 3 := by
  set r := orderOf b
  set p := dyadicHeatKernel N b n 1
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast orderOf_pos b
  have hr_le : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (orderOf_lt_of_one_lt hN b).le
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hp_lo : 3 / (4 * (N : ℝ)) < p := by
    have hdiff : 1 / (r : ℝ) - p ≤ 1 / (4 * (N : ℝ) ^ 2) := by
      linarith [(abs_sub_le_iff.mp hclose).2]
    have h1 : 1 / (N : ℝ) ≤ 1 / (r : ℝ) := one_div_le_one_div_of_le hr_posR hr_le
    have hsub : 1 / (N : ℝ) - 1 / (4 * (N : ℝ) ^ 2) - 3 / (4 * (N : ℝ)) =
        ((N : ℝ) - 1) / (4 * (N : ℝ) ^ 2) := by field_simp [hN_pos.ne']; ring
    have hpos : 0 < ((N : ℝ) - 1) / (4 * (N : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  have hp_pos : 0 < p := lt_trans (by positivity) hp_lo
  have hrew : 1 / p - (r : ℝ) = (r : ℝ) * (1 / (r : ℝ) - p) / p := by
    field_simp [hp_pos.ne', hr_posR.ne']
  rw [hrew, abs_div, abs_mul, abs_of_pos hr_posR, abs_of_pos hp_pos, abs_sub_comm]
  have hnum : (r : ℝ) * |p - 1 / (r : ℝ)| ≤ (N : ℝ) * (1 / (4 * (N : ℝ) ^ 2)) :=
    mul_le_mul hr_le hclose (abs_nonneg _) hN_pos.le
  calc (r : ℝ) * |p - 1 / (r : ℝ)| / p
      ≤ (N : ℝ) * (1 / (4 * (N : ℝ) ^ 2)) / (3 / (4 * (N : ℝ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) hp_lo.le
    _ = 1 / 3 := by field_simp [hN_pos.ne']

/-- Rounding rule: if `|dyadicHeatKernel N b n 1 - 1 / orderOf b| ≤ 1 / (4 * N ^ 2)` with
`1 < N`, then `round (1 / dyadicHeatKernel N b n 1) = orderOf b`. -/
theorem round_inv_dyadicHeatKernel_one_eq_orderOf {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) {n : ℕ}
    (hclose : |dyadicHeatKernel N b n 1 - 1 / (orderOf b : ℝ)| ≤ 1 / (4 * (N : ℝ) ^ 2)) :
    round (1 / dyadicHeatKernel N b n 1) = (orderOf b : ℤ) := by
  have habs := abs_sub_le_iff.mp (abs_inv_dyadicHeatKernel_one_sub_orderOf_le hN b hclose)
  rw [round_eq_iff, Set.mem_Ico]
  push_cast
  constructor <;> linarith

/-- Combined diffusion rounding rule directly from the step bound
`n ≥ 4 * (Nat.log 2 N + 2) * (log_2 N + 2)`. -/
theorem round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound {N : ℕ} (hN : 1 < N) [NeZero N]
    (b : (ZMod N)ˣ) {n : ℕ}
    (hn : 4 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (N : ℝ) + 2) ≤ (n : ℝ)) :
    round (1 / dyadicHeatKernel N b n 1) = (orderOf b : ℤ) :=
  round_inv_dyadicHeatKernel_one_eq_orderOf hN b
    (abs_dyadicHeatKernel_one_sub_inv_orderOf_le hN b hn)

/-! ### Concrete intended-domain witnesses -/

/-- Concrete intended-domain witness (`N = 21`, `b = 4`, `orderOf b = 3`): the hypotheses of
diffusion order finding are jointly inhabited and yield `orderOf b = 3`. -/
theorem witness_N21_b4 :
    ∃ (b : (ZMod 21)ˣ), orderOf b = 3 ∧
      ∀ n : ℕ, 4 * (((Nat.log 2 21 + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (21 : ℝ) + 2) ≤ (n : ℝ) →
        round (1 / dyadicHeatKernel 21 b n 1) = 3 := by
  let b : (ZMod 21)ˣ := Units.mkOfMulEqOne (4 : ZMod 21) 16 (by decide)
  have hord : orderOf b = 3 := by
    have hpow : b ^ 3 = 1 := by ext; change (4 : ZMod 21) ^ 3 = 1; decide
    have hne1 : b ^ 1 ≠ 1 := fun h ↦ absurd (congrArg Units.val (by simpa using h)) (by decide)
    have hne2 : b ^ 2 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
    have hpos : 0 < orderOf b := orderOf_pos b
    have hle : orderOf b ≤ 3 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hpow)
    interval_cases h : orderOf b
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne1
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne2
    · rfl
  refine ⟨b, hord, fun n hn ↦ ?_⟩
  simpa [hord] using round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound
    (N := 21) (by norm_num) b hn

/-- Concrete intended-domain witness (`N = 299 = 13 * 23`, `b = 3`, `orderOf b = 33`): the
hypotheses of diffusion order finding are jointly inhabited on a nontrivial composite modulus. -/
theorem witness_N299_b3 :
    ∃ (b : (ZMod 299)ˣ), orderOf b = 33 ∧
      ∀ n : ℕ, 4 * (((Nat.log 2 299 + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (299 : ℝ) + 2) ≤ (n : ℝ) →
        round (1 / dyadicHeatKernel 299 b n 1) = 33 := by
  let b : (ZMod 299)ˣ := Units.mkOfMulEqOne (3 : ZMod 299) 100 (by decide)
  have hord : orderOf b = 33 := by
    have hpow : b ^ 33 = 1 := by ext; change (3 : ZMod 299) ^ 33 = 1; decide
    have hne1 : b ^ 1 ≠ 1 := fun h ↦ absurd (congrArg Units.val (by simpa using h)) (by decide)
    have hne3 : b ^ 3 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
    have hne11 : b ^ 11 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
    have hmem : orderOf b ∈ Nat.divisors 33 :=
      Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hpow, by norm_num⟩
    have hdivs : Nat.divisors 33 = {1, 3, 11, 33} := by decide
    rw [hdivs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne1
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne3
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne11
    · exact h
  refine ⟨b, hord, fun n hn ↦ ?_⟩
  simpa [hord] using round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound
    (N := 299) (by norm_num) b hn

end Papers.arxiv_2601_02518
