module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Zejun Huang, Qifan Wang,
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   arXiv:2606.20043, https://arxiv.org/abs/2606.20043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical and Numerical Estimates for Symmetric Differences of Intersecting Families

Harmonic-sum, logarithmic, and exponential inequalities supporting Sections 3 and 4 of
L. Feng, Z. Huang, Q. Wang, and Y. Wu, *Improved bound on symmetric differences of intersecting
families* (`arXiv:2606.20043`), proved under standard Lean axioms.

## Main declarations

- `harmonic_sum_ge_log_div`: lower bound `log ((b + 1) / a) ≤ ∑ i ∈ Icc a b, 1 / i`.
- `section3_eps_bound`, `two_mul_le_third_exp_sqrt`, `inv_exp_half_sqrt_lt_sixth`,
  `section3_claim4_exp_bound`: quantitative bounds for the large-`n` regime `n ≥ 60 k^(3/2)`.
- `lemma_le5_M_gt_four`, `lemma_le5_part1`, `lemma_le5_part2`, `lemma_le5_part3`, `lemma_le5`:
  the four analytical estimates of Lemma 4.3 (`\ref{le5}`) for the logarithmic regime
  `100 ln k ≤ C < 60 √k`.
-/

namespace Papers.arxiv_2606_20043

public section

/-! ### Elementary Numerical Helpers -/

private theorem sqrt_ge_seven {k : ℕ} (hk : 50 ≤ k) : (7 : ℝ) ≤ Real.sqrt k := by
  have hk' : (49 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 49 ≤ k)
  calc
    (7 : ℝ) = Real.sqrt (7 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt 49 := by norm_num
    _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk'

private theorem log_50_gt : (39 / 10 : ℝ) < Real.log 50 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp4 : Real.exp 4 < 55 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    have hpow : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 4 < 55 by norm_num]
  have h10 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
    linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
  have hprod : Real.exp (39 / 10) * Real.exp (1 / 10) = Real.exp 4 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1 / 10) := Real.exp_pos _
  nlinarith

private theorem log_k_gt {k : ℕ} (hk : 50 ≤ k) : (39 / 10 : ℝ) < Real.log (k : ℝ) := by
  have hk' : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact lt_of_lt_of_le log_50_gt (Real.log_le_log (by norm_num) hk')

private theorem log_480_lt : Real.log 480 < 618 / 100 := by
  have h480 : (480 : ℝ) = (2 : ℝ) ^ (9 : ℕ) * (15 / 16 : ℝ) := by norm_num
  rw [h480, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hfrac : Real.log (15 / 16 : ℝ) ≤ 15 / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  push_cast
  linarith

private theorem log_164640_lt : Real.log 164640 < 1211 / 100 := by
  have hval : (164640 : ℝ) = (2 : ℝ) ^ (18 : ℕ) * (164640 / 262144 : ℝ) := by norm_num
  rw [hval, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hfrac : Real.log (164640 / 262144 : ℝ) ≤ 164640 / 262144 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  push_cast
  linarith

private theorem log_164640_ge_three : (3 : ℝ) ≤ Real.log 164640 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
  linarith [show (2.7182818286 : ℝ) ^ 3 < 164640 by norm_num]

private theorem exp_seven_gt : (1095 : ℝ) < Real.exp 7 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h7]
  have hpow : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
    pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  linarith [show (1095 : ℝ) < (2.7182818283 : ℝ) ^ 7 by norm_num]

private theorem floor_half_sub_one_ge {C : ℝ} (hC : 4 ≤ C) :
    C / 2 - 2 ≤ ((Nat.floor (C / 2) - 1 : ℕ) : ℝ) := by
  have h2 : (2 : ℕ) ≤ Nat.floor (C / 2) := Nat.le_floor (by norm_num; linarith)
  have h1 : 1 ≤ Nat.floor (C / 2) := by omega
  rw [Nat.cast_sub h1, Nat.cast_one]
  linarith [Nat.lt_floor_add_one (C / 2)]

private theorem floor_div_thirty_gt {C : ℝ} (hC : 120 < C) :
    C / 40 < (Nat.floor (C / 30) : ℝ) := by
  linarith [Nat.lt_floor_add_one (C / 30)]

private theorem choose_le_pow_real (n j : ℕ) : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by
  have hnat : n.choose j ≤ n ^ j := by
    have h1 : n.choose j ≤ n.descFactorial j := by
      have hfac : 1 ≤ j.factorial := Nat.factorial_pos j
      have hmul : n.descFactorial j = j.factorial * n.choose j :=
        Nat.descFactorial_eq_factorial_mul_choose n j
      calc
        n.choose j = 1 * n.choose j := (Nat.one_mul _).symm
        _ ≤ j.factorial * n.choose j := Nat.mul_le_mul_right _ hfac
        _ = n.descFactorial j := hmul.symm
    exact le_trans h1 (Nat.descFactorial_le_pow n j)
  exact_mod_cast hnat

private theorem geom_odd_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (J N : ℕ) :
    ∑ j ∈ (Finset.Icc 1 N).filter (J < ·), q ^ (2 * j - 1) ≤ 2 * q ^ (2 * J + 1) := by
  have hset :
      (Finset.Icc 1 N).filter (J < ·) = (Finset.range (N - J)).image (fun m => J + 1 + m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hjN⟩, hjJ⟩
      exact ⟨j - (J + 1), by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, Finset.sum_image]
  · have hterm : ∀ m ∈ Finset.range (N - J),
        q ^ (2 * (J + 1 + m) - 1) = q ^ (2 * J + 1) * (q ^ 2) ^ m := by
      intro m _
      have hexp : 2 * (J + 1 + m) - 1 = 2 * J + 1 + 2 * m := by omega
      rw [hexp, pow_add, pow_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
    have hq2_le : q ^ 2 ≤ 1 / 4 := by nlinarith
    have hq2_ne : q ^ 2 ≠ 1 := by linarith
    rw [geom_sum_eq hq2_ne]
    have hgeom : ((q ^ 2) ^ (N - J) - 1) / (q ^ 2 - 1) ≤ 2 := by
      have hden : 0 < 1 - q ^ 2 := by linarith
      have hrew : ((q ^ 2) ^ (N - J) - 1) / (q ^ 2 - 1) =
          (1 - (q ^ 2) ^ (N - J)) / (1 - q ^ 2) := by
        field_simp
        ring
      rw [hrew, div_le_iff₀ hden]
      have hpow_nonneg : 0 ≤ (q ^ 2) ^ (N - J) := pow_nonneg hq2_nonneg _
      nlinarith
    have hbase : 0 ≤ q ^ (2 * J + 1) := pow_nonneg hq0 _
    nlinarith
  · intro m₁ _ m₂ _ h
    dsimp at h
    omega

/-! ### Harmonic Sum Lower Bound -/

/-- The harmonic sum over `[a, b]` is at least `log ((b + 1) / a)`. -/
theorem harmonic_sum_ge_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ i ∈ Finset.Icc a b, (1 : ℝ) / (i : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hstep : Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ≤
        ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have heq : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 = 1 / (a : ℝ) := by
      push_cast
      field_simp
      ring
    linarith
  | succ m hm ih =>
    have hnotmem : m + 1 ∉ Finset.Icc a m := by
      simp [Finset.mem_Icc]
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsplit :
        Real.log (((m + 1 + 1 : ℕ) : ℝ) / (a : ℝ)) =
          Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) +
            Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hstep :
        Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
      have h2 : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 =
          1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

/-! ### Large-Range Analytical Estimates -/

/-- Concentration error bound in the large-`n` regime `n ≥ 60 k √k` with `k ≥ 50`. -/
theorem section3_eps_bound {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)) :
    (2 * Real.sqrt (2 * Real.log (8 * (n : ℝ))) + Real.sqrt (8 * Real.log 2)) /
      Real.sqrt ((Nat.floor ((n : ℝ) / (k : ℝ) / 2) - 1 : ℕ) : ℝ) <
      (9 / 10 : ℝ) - 3 / ((n : ℝ) / (k : ℝ)) := by
  set C : ℝ := (n : ℝ) / (k : ℝ)
  set s : ℝ := Real.sqrt (k : ℝ)
  set C₀ : ℝ := 60 * s
  set t : ℝ := ((Nat.floor (C / 2) - 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs_ge : 7 ≤ s := sqrt_ge_seven hk
  have hs_pos : 0 < s := by linarith
  have hC₀_ge : 420 ≤ C₀ := by dsimp [C₀]; linarith
  have hC_ge_C₀ : C₀ ≤ C := by
    rw [le_div_iff₀ hk_pos]
    dsimp [C₀]
    linarith
  have hC_ge : 420 ≤ C := le_trans hC₀_ge hC_ge_C₀
  have hCk : C * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  have ht_ge : C / 2 - 2 ≤ t := floor_half_sub_one_ge (by linarith)
  have ht_ge_208 : 208 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hC₀_half : 208 ≤ C₀ / 2 - 2 := by linarith
  have hC_half_pos : 0 < C / 2 - 2 := by linarith
  have hC₀_half_pos : 0 < C₀ / 2 - 2 := by linarith
  -- Step 1: reduce C ≥ C₀ to C₀ via u = C / C₀ ≥ 1
  set u : ℝ := C / C₀
  have hu_ge : 1 ≤ u := (one_le_div (by linarith)).mpr hC_ge_C₀
  have h8n : 8 * (n : ℝ) = (8 * C₀ * (k : ℝ)) * u := by
    rw [← hCk]
    dsimp [u]
    field_simp
  have hk_sq : (k : ℝ) = s ^ 2 := (Real.sq_sqrt hk_pos.le).symm
  have h8C₀k_eq : 8 * C₀ * (k : ℝ) = 480 * s ^ 3 := by
    dsimp [C₀]
    rw [hk_sq]
    ring
  have h8C₀k_ge : (164640 : ℝ) ≤ 8 * C₀ * (k : ℝ) := by
    rw [h8C₀k_eq]
    have : (7 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs_ge 3
    nlinarith
  have hlog_base_ge : (3 : ℝ) ≤ Real.log (8 * C₀ * (k : ℝ)) :=
    le_trans log_164640_ge_three (Real.log_le_log (by norm_num) h8C₀k_ge)
  have hlog_u : Real.log (8 * (n : ℝ)) ≤ u * Real.log (8 * C₀ * (k : ℝ)) := by
    rw [h8n, Real.log_mul (by linarith) (by linarith)]
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have hden_u : u * (C₀ / 2 - 2) ≤ C / 2 - 2 := by
    have hCu : u * C₀ = C := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hratio_C : Real.log (8 * (n : ℝ)) / t ≤ Real.log (8 * C₀ * (k : ℝ)) / (C₀ / 2 - 2) := by
    have h1 : Real.log (8 * (n : ℝ)) / t ≤ Real.log (8 * (n : ℝ)) / (C / 2 - 2) := by
      have hlog_nonneg : 0 ≤ Real.log (8 * (n : ℝ)) :=
        Real.log_nonneg (by nlinarith [hCk])
      exact div_le_div_of_nonneg_left hlog_nonneg hC_half_pos ht_ge
    have h2 : Real.log (8 * (n : ℝ)) / (C / 2 - 2) ≤
        (u * Real.log (8 * C₀ * (k : ℝ))) / (u * (C₀ / 2 - 2)) := by
      have hnum_nonneg : 0 ≤ u * Real.log (8 * C₀ * (k : ℝ)) := by nlinarith
      exact le_trans
        (div_le_div_of_nonneg_right hlog_u hC_half_pos.le)
        (div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_u)
    have h3 : (u * Real.log (8 * C₀ * (k : ℝ))) / (u * (C₀ / 2 - 2)) =
        Real.log (8 * C₀ * (k : ℝ)) / (C₀ / 2 - 2) :=
      mul_div_mul_left _ _ (by linarith)
    linarith
  -- Step 2: reduce s ≥ 7 to 7 via v = s / 7 ≥ 1
  set v : ℝ := s / 7
  have hv_ge : 1 ≤ v := by dsimp [v]; linarith
  have h480s3 : 8 * C₀ * (k : ℝ) = 164640 * v ^ 3 := by
    rw [h8C₀k_eq]
    dsimp [v]
    ring
  have hlog_v : Real.log (8 * C₀ * (k : ℝ)) ≤ v * Real.log 164640 := by
    rw [h480s3, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h164 := log_164640_ge_three
    push_cast
    nlinarith
  have hden_v : v * 208 ≤ C₀ / 2 - 2 := by
    dsimp [C₀, v]
    nlinarith
  have hratio_7 : Real.log (8 * C₀ * (k : ℝ)) / (C₀ / 2 - 2) ≤ Real.log 164640 / 208 := by
    have h1 : Real.log (8 * C₀ * (k : ℝ)) / (C₀ / 2 - 2) ≤
        (v * Real.log 164640) / (v * 208) := by
      have hnum_nonneg : 0 ≤ v * Real.log 164640 := by linarith [log_164640_ge_three]
      exact le_trans
        (div_le_div_of_nonneg_right hlog_v hC₀_half_pos.le)
        (div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_v)
    have h2 : (v * Real.log 164640) / (v * 208) = Real.log 164640 / 208 :=
      mul_div_mul_left _ _ (by linarith)
    linarith
  -- Step 3: numerical comparison
  have hterm1 :
      Real.sqrt (2 * Real.log (8 * (n : ℝ))) / Real.sqrt t < 342 / 1000 := by
    have hlog_nonneg : 0 ≤ Real.log (8 * (n : ℝ)) :=
      Real.log_nonneg (by nlinarith [hCk])
    rw [← Real.sqrt_div (by positivity)]
    have hinside : 2 * Real.log (8 * (n : ℝ)) / t < (342 / 1000 : ℝ) ^ 2 := by
      have hcomb : Real.log (8 * (n : ℝ)) / t ≤ Real.log 164640 / 208 :=
        le_trans hratio_C hratio_7
      have h164 := log_164640_lt
      have hmul : 2 * Real.log (8 * (n : ℝ)) / t = 2 * (Real.log (8 * (n : ℝ)) / t) := by ring
      rw [hmul]
      linarith
    calc
      Real.sqrt (2 * Real.log (8 * (n : ℝ)) / t)
        < Real.sqrt ((342 / 1000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 342 / 1000 := Real.sqrt_sq (by norm_num)
  have hterm2 : Real.sqrt (8 * Real.log 2) / Real.sqrt t < 164 / 1000 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← Real.sqrt_div (by positivity)]
    have hinside : 8 * Real.log 2 / t < (164 / 1000 : ℝ) ^ 2 := by
      have hdiv : 8 * Real.log 2 / t ≤ 8 * Real.log 2 / 208 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) ht_ge_208
      have h2 := Real.log_two_lt_d9
      linarith
    calc
      Real.sqrt (8 * Real.log 2 / t)
        < Real.sqrt ((164 / 1000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 164 / 1000 := Real.sqrt_sq (by norm_num)
  have hsplit :
      (2 * Real.sqrt (2 * Real.log (8 * (n : ℝ))) + Real.sqrt (8 * Real.log 2)) /
        Real.sqrt t =
        2 * (Real.sqrt (2 * Real.log (8 * (n : ℝ))) / Real.sqrt t) +
          Real.sqrt (8 * Real.log 2) / Real.sqrt t := by
    ring
  have h3C : 3 / C ≤ 3 / 420 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hC_ge
  linarith

/-- For `k ≥ 50`, we have `2 k / exp (√k) ≤ 1 / 3`. -/
theorem two_mul_le_third_exp_sqrt {k : ℕ} (hk : 50 ≤ k) :
    (2 * (k : ℝ)) / Real.exp (Real.sqrt k) ≤ 1 / 3 := by
  rw [div_le_iff₀ (Real.exp_pos _)]
  set s : ℝ := Real.sqrt (k : ℝ)
  have hs_ge : 7 ≤ s := sqrt_ge_seven hk
  set u : ℝ := s - 7
  have hu : 0 ≤ u := by linarith
  have hk_sq : (k : ℝ) = (7 + u) ^ 2 := by
    have h1 : s = 7 + u := by dsimp [u]; ring
    rw [← h1, Real.sq_sqrt (by positivity)]
  have hexp_u : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have h2 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← h2]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hexp_s : Real.exp 7 * Real.exp u = Real.exp s := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  have h7 := exp_seven_gt
  rw [hk_sq, ← hexp_s]
  have hprod : 1095 * (1 + u / 2) ^ 2 ≤ Real.exp 7 * Real.exp u :=
    mul_le_mul h7.le hexp_u (sq_nonneg _) (Real.exp_pos 7).le
  nlinarith

/-- For `k ≥ 50`, we have `1 / exp (√k / 2) < 1 / 6`. -/
theorem inv_exp_half_sqrt_lt_sixth {k : ℕ} (hk : 50 ≤ k) :
    1 / Real.exp (Real.sqrt k / 2) < 1 / 6 := by
  rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have hs_ge : 7 ≤ Real.sqrt (k : ℝ) := sqrt_ge_seven hk
  have hhalf : Real.exp (7 / 2) ≤ Real.exp (Real.sqrt (k : ℝ) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsq : (Real.exp (7 / 2)) ^ 2 = Real.exp 7 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have h6 : (6 : ℝ) < Real.exp (7 / 2) := by
    have h7 := exp_seven_gt
    nlinarith [Real.exp_pos (7 / 2 : ℝ)]
  linarith

/-- Exponential factor comparison used in the large-range shadow-to-level estimate. -/
theorem section3_claim4_exp_bound {n k t : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)) (ht : t ≤ k - 1) :
    Real.sqrt k ≤ (Real.sqrt k - 2) * Real.log (((n - k - t : ℕ) : ℝ) / ((k + t : ℕ) : ℝ)) := by
  have hs_ge : 7 ≤ Real.sqrt (k : ℝ) := sqrt_ge_seven hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_ge : 420 * (k : ℝ) ≤ (n : ℝ) := by nlinarith
  have ht_le : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : t ≤ k)
  have hkt_le_n : k + t ≤ n := by
    have h1 : (2 * k : ℝ) ≤ (n : ℝ) := by linarith
    have h2 : 2 * k ≤ n := by exact_mod_cast h1
    omega
  have hsub_cast : ((n - k - t : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - (t : ℝ) := by
    have h1 : k ≤ n := by omega
    have h2 : t ≤ n - k := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
  have hkt_pos : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by positivity
  have hkt_le : ((k + t : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    push_cast
    linarith
  have hnum_ge : 418 * (k : ℝ) ≤ ((n - k - t : ℕ) : ℝ) := by
    rw [hsub_cast]
    linarith
  have hquot_ge : (209 : ℝ) ≤ ((n - k - t : ℕ) : ℝ) / ((k + t : ℕ) : ℝ) := by
    rw [le_div_iff₀ hkt_pos]
    nlinarith
  have hlog_ge_two : (2 : ℝ) ≤ Real.log (((n - k - t : ℕ) : ℝ) / ((k + t : ℕ) : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    have hpow : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 2 < 209 by norm_num]
  have hs_half : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (k : ℝ) - 2 := by linarith
  nlinarith

/-! ### Logarithmic-Range Analytical Estimates -/

/-- Lower bound `4 < log (C / 3)` when `k ≥ 50` and `100 log k ≤ C`. -/
theorem lemma_le5_M_gt_four {k : ℕ} {C : ℝ} (hk : 50 ≤ k)
    (hC_lo : 100 * Real.log k ≤ C) :
    4 < Real.log (C / 3) := by
  have hL : (39 / 10 : ℝ) < Real.log (k : ℝ) := log_k_gt hk
  have hC : 390 < C := by linarith
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h4]
  have hpow : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
  linarith [show (2.7182818286 : ℝ) ^ 4 < 130 by norm_num]

/-- Concentration error bound in the logarithmic regime `100 log k ≤ C < 60 √k`. -/
theorem lemma_le5_part1 {k : ℕ} {C : ℝ} (hk : 50 ≤ k)
    (hC_lo : 100 * Real.log k ≤ C) (hC_hi : C < 60 * Real.sqrt k) :
    (2 * Real.sqrt (2 * Real.log (8 * C * (k : ℝ))) + Real.sqrt (8 * Real.log 2)) /
      Real.sqrt ((Nat.floor (C / 2) - 1 : ℕ) : ℝ) < 88 / 100 := by
  set L : ℝ := Real.log (k : ℝ)
  set t : ℝ := ((Nat.floor (C / 2) - 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL_gt : (39 / 10 : ℝ) < L := log_k_gt hk
  have hC_gt : 390 < C := by linarith
  have ht_ge : C / 2 - 2 ≤ t := floor_half_sub_one_ge (by linarith)
  have ht_ge_L : 50 * L - 2 ≤ t := by linarith
  have ht_ge_193 : 193 < t := by linarith
  have ht_pos : 0 < t := by linarith
  have h8Ck_lt : 8 * C * (k : ℝ) < 480 * (k : ℝ) * Real.sqrt k := by
    have : 8 * C < 8 * (60 * Real.sqrt k) := by linarith
    nlinarith
  have hlog_8Ck : 2 * Real.log (8 * C * (k : ℝ)) < 2 * (618 / 100 : ℝ) + 3 * L := by
    have h1 : Real.log (8 * C * (k : ℝ)) ≤ Real.log (480 * (k : ℝ) * Real.sqrt k) :=
      Real.log_le_log (by positivity) h8Ck_lt.le
    have h2 : Real.log (480 * (k : ℝ) * Real.sqrt k) =
        Real.log 480 + L + L / 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hk_pos.ne', Real.log_sqrt hk_pos.le]
    have h480 := log_480_lt
    linarith
  -- Scale by w = L / (39 / 10) > 1
  set w : ℝ := L / (39 / 10)
  have hw_gt : 1 < w := by dsimp [w]; linarith
  have hL_eq : L = (39 / 10) * w := by dsimp [w]; ring
  have hnum_w : 2 * (618 / 100 : ℝ) + 3 * L ≤ (2406 / 100 : ℝ) * w := by
    rw [hL_eq]
    nlinarith
  have hden_w : 193 * w ≤ t := by
    have : 193 * w ≤ 50 * L - 2 := by
      rw [hL_eq]
      nlinarith
    linarith
  have hlog_nonneg : 0 ≤ Real.log (8 * C * (k : ℝ)) :=
    Real.log_nonneg (by nlinarith [show (50 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hterm1 : Real.sqrt (2 * Real.log (8 * C * (k : ℝ))) / Real.sqrt t < 354 / 1000 := by
    rw [← Real.sqrt_div (by positivity)]
    have hinside : 2 * Real.log (8 * C * (k : ℝ)) / t < (354 / 1000 : ℝ) ^ 2 := by
      have h1 : 2 * Real.log (8 * C * (k : ℝ)) / t < ((2406 / 100 : ℝ) * w) / (193 * w) := by
        have ha : 2 * Real.log (8 * C * (k : ℝ)) / t < ((2406 / 100 : ℝ) * w) / t :=
          div_lt_div_of_pos_right (lt_of_lt_of_le hlog_8Ck hnum_w) ht_pos
        have hb : ((2406 / 100 : ℝ) * w) / t ≤ ((2406 / 100 : ℝ) * w) / (193 * w) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_w
        exact lt_of_lt_of_le ha hb
      have h2 : ((2406 / 100 : ℝ) * w) / (193 * w) = (2406 / 100 : ℝ) / 193 :=
        mul_div_mul_right _ _ (by linarith)
      linarith [show (2406 / 100 : ℝ) / 193 < (354 / 1000 : ℝ) ^ 2 by norm_num]
    calc
      Real.sqrt (2 * Real.log (8 * C * (k : ℝ)) / t)
        < Real.sqrt ((354 / 1000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 354 / 1000 := Real.sqrt_sq (by norm_num)
  have hterm2 : Real.sqrt (8 * Real.log 2) / Real.sqrt t < 17 / 100 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← Real.sqrt_div (by positivity)]
    have hinside : 8 * Real.log 2 / t < (17 / 100 : ℝ) ^ 2 := by
      have hdiv : 8 * Real.log 2 / t ≤ 8 * Real.log 2 / 193 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) ht_ge_193.le
      have h2 := Real.log_two_lt_d9
      linarith
    calc
      Real.sqrt (8 * Real.log 2 / t)
        < Real.sqrt ((17 / 100 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 17 / 100 := Real.sqrt_sq (by norm_num)
  have hsplit :
      (2 * Real.sqrt (2 * Real.log (8 * C * (k : ℝ))) + Real.sqrt (8 * Real.log 2)) /
        Real.sqrt t =
        2 * (Real.sqrt (2 * Real.log (8 * C * (k : ℝ))) / Real.sqrt t) +
          Real.sqrt (8 * Real.log 2) / Real.sqrt t := by
    ring
  linarith

/-- Decay bound `2 k (3 / C) ^ (h - 2) < 1 / 8` for `h ≥ ⌊C / 30⌋`. -/
theorem lemma_le5_part2 {k : ℕ} {C h : ℝ} (hk : 50 ≤ k)
    (hC_lo : 100 * Real.log k ≤ C) (hh_lo : (Nat.floor (C / 30) : ℝ) ≤ h) :
    2 * (k : ℝ) * (3 / C) ^ (h - 2) < 1 / 8 := by
  set L : ℝ := Real.log (k : ℝ)
  set M : ℝ := Real.log (C / 3)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL_gt : (39 / 10 : ℝ) < L := log_k_gt hk
  have hC_gt : 390 < C := by linarith
  have hM_gt : 4 < M := lemma_le5_M_gt_four hk hC_lo
  have hh_gt_C40 : C / 40 < h := lt_of_lt_of_le (floor_div_thirty_gt (by linarith)) hh_lo
  have hh_ge_L : 5 / 2 * L < h := by linarith
  have hq_pos : 0 < 3 / C := by positivity
  have hq_exp : 3 / C = Real.exp (-M) := by
    rw [Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
  have hlhs : 2 * (k : ℝ) * (3 / C) ^ (h - 2) =
      Real.exp (Real.log 2 + L - (h - 2) * M) := by
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    have hk_eq : (k : ℝ) = Real.exp L := (Real.exp_log hk_pos).symm
    calc
      2 * (k : ℝ) * (3 / C) ^ (h - 2)
        = Real.exp (Real.log 2) * Real.exp L * (Real.exp (-M)) ^ (h - 2) := by
          rw [← h2, ← hk_eq, ← hq_exp]
      _ = Real.exp (Real.log 2) * Real.exp L * Real.exp (-M * (h - 2)) := by
          rw [← Real.exp_mul]
      _ = Real.exp (Real.log 2 + L + -M * (h - 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (Real.log 2 + L - (h - 2) * M) := by
          congr 1; ring
  have hrhs : (1 / 8 : ℝ) = Real.exp (-(3 * Real.log 2)) := by
    rw [Real.exp_neg, show 3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by norm_num)]
    norm_num
  rw [hlhs, hrhs, Real.exp_lt_exp]
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hkey : ((5 / 2) * L - 2) * 4 < ((5 / 2) * L - 2) * M := by nlinarith
  have hkey2 : ((5 / 2) * L - 2) * M < (h - 2) * M := by nlinarith
  linarith

/-- Mixed geometric-binomial tail bound in the logarithmic regime. -/
theorem lemma_le5_part3 {k : ℕ} {C h : ℝ} (hk : 50 ≤ k)
    (hC_lo : 100 * Real.log k ≤ C) (hh_lo : (Nat.floor (C / 30) : ℝ) ≤ h) :
    ∑ j ∈ Finset.Icc 1 (k - 1),
      min (Real.exp (4 * h / C) * (3 / C) ^ (2 * j - 1))
        (((2 * k).choose j : ℝ) * (3 / C) ^ (h + (j : ℝ) - 2)) < 1 / 8 := by
  set L : ℝ := Real.log (k : ℝ)
  set M : ℝ := Real.log (C / 3)
  set q : ℝ := 3 / C
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL_gt : (39 / 10 : ℝ) < L := log_k_gt hk
  have hC_gt : 390 < C := by linarith
  have hM_gt : 4 < M := lemma_le5_M_gt_four hk hC_lo
  have hh_gt_C40 : C / 40 < h := lt_of_lt_of_le (floor_div_thirty_gt (by linarith)) hh_lo
  have hh_ge_L : 5 / 2 * L < h := by linarith
  have hh_pos : 0 < h := by linarith
  have hq_pos : 0 < q := by positivity
  have hq_le_half : q ≤ 1 / 2 := by
    dsimp [q]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hq_exp : q = Real.exp (-M) := by
    dsimp [q]
    rw [Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
  have hexp_16 : (1 / 16 : ℝ) = Real.exp (-(4 * Real.log 2)) := by
    rw [Real.exp_neg, show 4 * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by norm_num)]
    norm_num
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  set J : ℕ := Nat.floor (h * M / (4 * L))
  -- Split Finset.Icc 1 (k - 1) into j ≤ J and J < j
  set S₁ : Finset ℕ := (Finset.Icc 1 (k - 1)).filter (· ≤ J)
  set S₂ : Finset ℕ := (Finset.Icc 1 (k - 1)).filter (J < ·)
  have hsplit_sum :
      ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 (k - 1), f j =
        (∑ j ∈ S₁, f j) + (∑ j ∈ S₂, f j) := by
    intro f
    have hnot : (Finset.Icc 1 (k - 1)).filter (fun j => ¬ j ≤ J) = S₂ := by
      congr 1
      ext j
      simp
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit_sum]
  -- Part A: sum over j ∈ S₁ is < 1 / 16
  have hS₁_lt :
      ∑ j ∈ S₁,
        min (Real.exp (4 * h / C) * q ^ (2 * j - 1))
          (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2)) < 1 / 16 := by
    have hterm_le : ∀ j ∈ S₁,
        min (Real.exp (4 * h / C) * q ^ (2 * j - 1))
          (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2)) ≤
          Real.exp (2 * M - 3 / 4 * h * M) := by
      intro j hj
      have hjJ : j ≤ J := (Finset.mem_filter.mp hj).2
      have hmin := min_le_right (Real.exp (4 * h / C) * q ^ (2 * j - 1))
        (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2))
      have hchoose : ((2 * k).choose j : ℝ) ≤ (2 * (k : ℝ)) ^ j := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_le_pow_real (2 * k) j
      have hrpow_split : q ^ (h + (j : ℝ) - 2) = q ^ j * Real.exp (-(h - 2) * M) := by
        rw [hq_exp, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      have h2kq : (2 * (k : ℝ)) ^ j * q ^ j ≤ (k : ℝ) ^ j := by
        rw [← mul_pow]
        have h2q : 2 * (k : ℝ) * q ≤ (k : ℝ) := by
          have : 2 * q ≤ 1 := by linarith
          nlinarith
        exact pow_le_pow_left₀ (by positivity) h2q j
      have hkj_exp : (k : ℝ) ^ j = Real.exp ((j : ℝ) * L) := by
        rw [← Real.exp_log hk_pos, ← Real.exp_nat_mul]
      have hj_le_real : (j : ℝ) ≤ h * M / (4 * L) := by
        have h1 : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
        have h2 : (J : ℝ) ≤ h * M / (4 * L) := Nat.floor_le (by positivity)
        exact le_trans h1 h2
      have hjL : (j : ℝ) * L ≤ h * M / 4 := by
        have hL_pos : 0 < L := by linarith
        have := mul_le_mul_of_nonneg_right hj_le_real hL_pos.le
        have hsimp : h * M / (4 * L) * L = h * M / 4 := by
          field_simp
        linarith
      calc
        min (Real.exp (4 * h / C) * q ^ (2 * j - 1))
            (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2))
          ≤ ((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2) := hmin
        _ ≤ (2 * (k : ℝ)) ^ j * q ^ (h + (j : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg hq_pos.le _)
        _ = ((2 * (k : ℝ)) ^ j * q ^ j) * Real.exp (-(h - 2) * M) := by
            rw [hrpow_split]; ring
        _ ≤ (k : ℝ) ^ j * Real.exp (-(h - 2) * M) :=
            mul_le_mul_of_nonneg_right h2kq (Real.exp_pos _).le
        _ = Real.exp ((j : ℝ) * L + -(h - 2) * M) := by
            rw [hkj_exp, ← Real.exp_add]
        _ ≤ Real.exp (2 * M - 3 / 4 * h * M) :=
            Real.exp_le_exp.mpr (by linarith)
    have hsum_le :
        ∑ j ∈ S₁,
          min (Real.exp (4 * h / C) * q ^ (2 * j - 1))
            (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2)) ≤
          (S₁.card : ℝ) * Real.exp (2 * M - 3 / 4 * h * M) := by
      calc
        ∑ j ∈ S₁, _ ≤ ∑ _j ∈ S₁, Real.exp (2 * M - 3 / 4 * h * M) :=
          Finset.sum_le_sum hterm_le
        _ = (S₁.card : ℝ) * Real.exp (2 * M - 3 / 4 * h * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S₁.card : ℝ) ≤ (k : ℝ) := by
      have hsub : S₁.card ≤ (Finset.Icc 1 (k - 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hicc : (Finset.Icc 1 (k - 1)).card = k - 1 := by simp
      have hnat : S₁.card ≤ k := by omega
      exact_mod_cast hnat
    have hprod_le :
        (S₁.card : ℝ) * Real.exp (2 * M - 3 / 4 * h * M) ≤
          Real.exp (L + 2 * M - 3 / 4 * h * M) := by
      have hk_exp : (k : ℝ) = Real.exp L := (Real.exp_log hk_pos).symm
      calc
        (S₁.card : ℝ) * Real.exp (2 * M - 3 / 4 * h * M)
          ≤ (k : ℝ) * Real.exp (2 * M - 3 / 4 * h * M) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        _ = Real.exp (L + 2 * M - 3 / 4 * h * M) := by
            rw [hk_exp, ← Real.exp_add]
            congr 1
            ring
    have hexp_lt : Real.exp (L + 2 * M - 3 / 4 * h * M) < 1 / 16 := by
      rw [hexp_16, Real.exp_lt_exp]
      have h1 : (15 / 8) * L * M < (3 / 4) * h * M := by nlinarith
      have h2 : ((15 / 8) * L - 2) * 4 < ((15 / 8) * L - 2) * M := by nlinarith
      linarith
    exact lt_of_le_of_lt (le_trans hsum_le hprod_le) hexp_lt
  -- Part B: sum over j ∈ S₂ is < 1 / 16
  have hS₂_lt :
      ∑ j ∈ S₂,
        min (Real.exp (4 * h / C) * q ^ (2 * j - 1))
          (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2)) < 1 / 16 := by
    have hsum_min :
        ∑ j ∈ S₂,
          min (Real.exp (4 * h / C) * q ^ (2 * j - 1))
            (((2 * k).choose j : ℝ) * q ^ (h + (j : ℝ) - 2)) ≤
          Real.exp (4 * h / C) * ∑ j ∈ S₂, q ^ (2 * j - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => min_le_left _ _
    have htail : ∑ j ∈ S₂, q ^ (2 * j - 1) ≤ 2 * q ^ (2 * J + 1) :=
      geom_odd_tail_le hq_pos.le hq_le_half J (k - 1)
    have hJ_gt : h * M / (2 * L) - 1 < ((2 * J + 1 : ℕ) : ℝ) := by
      have hfl : h * M / (4 * L) < (J : ℝ) + 1 := Nat.lt_floor_add_one (h * M / (4 * L))
      have hdouble : h * M / (2 * L) = 2 * (h * M / (4 * L)) := by ring
      push_cast
      linarith
    have hbound :
        Real.exp (4 * h / C) * (2 * q ^ (2 * J + 1)) < 1 / 16 := by
      have hlhs :
          Real.exp (4 * h / C) * (2 * q ^ (2 * J + 1)) =
            Real.exp (Real.log 2 + 4 * h / C - ((2 * J + 1 : ℕ) : ℝ) * M) := by
        have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        calc
          Real.exp (4 * h / C) * (2 * q ^ (2 * J + 1))
            = Real.exp (4 * h / C) * (Real.exp (Real.log 2) * (Real.exp (-M)) ^ (2 * J + 1)) := by
              rw [← h2, ← hq_exp]
          _ = Real.exp (4 * h / C) *
                (Real.exp (Real.log 2) * Real.exp (((2 * J + 1 : ℕ) : ℝ) * -M)) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (4 * h / C + (Real.log 2 + ((2 * J + 1 : ℕ) : ℝ) * -M)) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ = Real.exp (Real.log 2 + 4 * h / C - ((2 * J + 1 : ℕ) : ℝ) * M) := by
              congr 1; ring
      rw [hlhs, hexp_16, Real.exp_lt_exp]
      have hstep1 :
          Real.log 2 + 4 * h / C - ((2 * J + 1 : ℕ) : ℝ) * M <
            Real.log 2 + M + h * (4 / C - M ^ 2 / (2 * L)) := by
        have hmul : (h * M / (2 * L) - 1) * M < ((2 * J + 1 : ℕ) : ℝ) * M := by nlinarith
        have heq1 : (h * M / (2 * L) - 1) * M = h * (M ^ 2 / (2 * L)) - M := by ring
        have heq2 : h * (4 / C - M ^ 2 / (2 * L)) = 4 * h / C - h * (M ^ 2 / (2 * L)) := by ring
        linarith
      have hcoeff_neg : 4 / C - M ^ 2 / (2 * L) < 0 := by
        have h1 : 4 / C ≤ 4 / (100 * L) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) hC_lo
        have h2 : 8 / L < M ^ 2 / (2 * L) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          have hM2 : 16 < M ^ 2 := by nlinarith
          nlinarith
        have h3 : 4 / (100 * L) < 8 / L := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          linarith
        linarith
      have hstep2 :
          h * (4 / C - M ^ 2 / (2 * L)) < (C / 40) * (4 / C - M ^ 2 / (2 * L)) := by
        nlinarith
      have hstep3 :
          (C / 40) * (4 / C - M ^ 2 / (2 * L)) = 1 / 10 - C * (M ^ 2 / (80 * L)) := by
        field_simp
        ring
      have hstep4 : (5 / 4 : ℝ) * M ^ 2 ≤ C * (M ^ 2 / (80 * L)) := by
        have hmul := mul_le_mul_of_nonneg_right hC_lo
          (show 0 ≤ M ^ 2 / (80 * L) by positivity)
        have hsimp : (100 * L) * (M ^ 2 / (80 * L)) = (5 / 4 : ℝ) * M ^ 2 := by
          have hL_ne : L ≠ 0 := by linarith
          field_simp
          ring
        linarith
      have hquad : 16 < (5 / 4 : ℝ) * M ^ 2 - M := by nlinarith
      linarith
    exact lt_of_le_of_lt
      (le_trans hsum_min (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le)) hbound
  linarith

/-- Combined analytical estimates in the logarithmic regime `100 log k ≤ C < 60 √k`. -/
theorem lemma_le5 {k : ℕ} {C : ℝ} (hk : 50 ≤ k)
    (hC_lo : 100 * Real.log k ≤ C) (hC_hi : C < 60 * Real.sqrt k) :
    4 < Real.log (C / 3) ∧
      (2 * Real.sqrt (2 * Real.log (8 * C * (k : ℝ))) + Real.sqrt (8 * Real.log 2)) /
        Real.sqrt ((Nat.floor (C / 2) - 1 : ℕ) : ℝ) < 88 / 100 ∧
      (∀ h : ℝ, (Nat.floor (C / 30) : ℝ) ≤ h → h ≤ (k : ℝ) + 1 →
        2 * (k : ℝ) * (3 / C) ^ (h - 2) < 1 / 8) ∧
      (∀ h : ℝ, (Nat.floor (C / 30) : ℝ) ≤ h → h ≤ (k : ℝ) + 1 →
        ∑ j ∈ Finset.Icc 1 (k - 1),
          min (Real.exp (4 * h / C) * (3 / C) ^ (2 * j - 1))
            (((2 * k).choose j : ℝ) * (3 / C) ^ (h + (j : ℝ) - 2)) < 1 / 8) :=
  ⟨lemma_le5_M_gt_four hk hC_lo,
   lemma_le5_part1 hk hC_lo hC_hi,
   fun _ hh_lo _ => lemma_le5_part2 hk hC_lo hh_lo,
   fun _ hh_lo _ => lemma_le5_part3 hk hC_lo hh_lo⟩

end

end Papers.arxiv_2606_20043
