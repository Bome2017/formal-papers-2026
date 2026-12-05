module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "A Rigorous Proof of a Ramanujan
   Machine Identity for $-π/4$ via Exact Recurrence Solving", arXiv:2601.08461 (v2),
   https://arxiv.org/abs/2601.08461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08461.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Recurrence Solution, Wronskian Telescoping, and Convergence

This module formalizes Sections 1–3 and Section 4 (Steps 1–2) of Chao Wang,
*A Rigorous Proof of a Ramanujan Machine Identity for $-\pi/4$ via Exact Recurrence Solving*
(`arXiv:2601.08461v2`, `amsart_minus_pi4.tex`):

- Initial partial numerators/denominators and three-term continuant recurrences for
  `ramanujanPiGCF`, together with signed `ℤ`-indexed convergent sequences `ramanujanPiNumSeqZ`
  and `ramanujanPiDenSeqZ`.
- Exact closed-form denominator formula (`ramanujanPiDenSeq_closed_form`,
  `ramanujanPiGCF_dens_closed_form_all`, `ramanujanPiGCF_dens_closed_form`) and nonvanishing.
- Discrete Wronskian product identity, telescoping convergent difference identity
  `ramanujanPiGCF_convs_sub_eq_telescopingTerm`, and `ramanujanPiGCF_convs_eq_sum_telescopingTerm`.
- Ratio test (`telescopingTerm_ratio`, `tendsto_telescopingTerm_ratio`), absolute convergence
  (`summable_norm_telescopingTerm`, `summable_telescopingTerm`), limit-series representations
  (`tendsto_ramanujanPiGCF_convs_tsum`, `tendsto_ramanujanPiGCF_convs_tsum_one`), and
  super-exponential denominator growth (`tendsto_ramanujanPiGCF_dens_div_pow_atTop`).
-/

public section

namespace Papers.arxiv_2601_08461

noncomputable section

/-! ### 1. Initial Values, Continuant Recurrences, and Signed Double Factorials -/

/-- Partial numerator $a_3 = -2$. -/
theorem ramanujanPiNum_three : ramanujanPiNum 3 = -2 := by
  rw [ramanujanPiNum_of_three_le (by omega)]
  norm_num

/-- Partial numerator $a_4 = -9$. -/
theorem ramanujanPiNum_four : ramanujanPiNum 4 = -9 := by
  rw [ramanujanPiNum_of_three_le (by omega)]
  norm_num

/-- Partial numerator $a_5 = -20$. -/
theorem ramanujanPiNum_five : ramanujanPiNum 5 = -20 := by
  rw [ramanujanPiNum_of_three_le (by omega)]
  norm_num

/-- Partial denominator $b_1 = -1$. -/
@[simp]
theorem ramanujanPiDen_one : ramanujanPiDen 1 = -1 := by
  rw [ramanujanPiDen_of_one_le (by omega)]
  norm_num

/-- Partial denominator $b_2 = -4$. -/
@[simp]
theorem ramanujanPiDen_two : ramanujanPiDen 2 = -4 := by
  rw [ramanujanPiDen_of_one_le (by omega)]
  norm_num

/-- Partial denominator $b_3 = -7$. -/
@[simp]
theorem ramanujanPiDen_three : ramanujanPiDen 3 = -7 := by
  rw [ramanujanPiDen_of_one_le (by omega)]
  norm_num

/-- Partial denominator $b_4 = -10$. -/
@[simp]
theorem ramanujanPiDen_four : ramanujanPiDen 4 = -10 := by
  rw [ramanujanPiDen_of_one_le (by omega)]
  norm_num

/-- Partial denominator $b_5 = -13$. -/
@[simp]
theorem ramanujanPiDen_five : ramanujanPiDen 5 = -13 := by
  rw [ramanujanPiDen_of_one_le (by omega)]
  norm_num

/-- Zeroth continuant numerator $p_0 = 0$. -/
theorem ramanujanPiGCF_nums_zero : ramanujanPiGCF.nums 0 = 0 := by
  rw [GenContFract.zeroth_num_eq_h, ramanujanPiGCF_h]

/-- Zeroth continuant denominator $q_0 = 1$. -/
theorem ramanujanPiGCF_dens_zero : ramanujanPiGCF.dens 0 = 1 :=
  GenContFract.zeroth_den_eq_one

/-- First continuant numerator $p_1 = 1$. -/
@[simp]
theorem ramanujanPiGCF_nums_one : ramanujanPiGCF.nums 1 = 1 := by
  rw [GenContFract.first_num_eq (ramanujanPiGCF_s_get? 0), ramanujanPiGCF_h, ramanujanPiNum_one]
  ring

/-- First continuant denominator $q_1 = -1$. -/
@[simp]
theorem ramanujanPiGCF_dens_one : ramanujanPiGCF.dens 1 = -1 := by
  rw [GenContFract.first_den_eq (ramanujanPiGCF_s_get? 0), ramanujanPiDen_one]

/-- Three-term recurrence $p_{n+2} = b_{n+2} p_{n+1} + a_{n+2} p_n$ for continuant numerators. -/
theorem ramanujanPiGCF_nums_recurrence (n : ℕ) :
    ramanujanPiGCF.nums (n + 2) =
      ramanujanPiDen (n + 2) * ramanujanPiGCF.nums (n + 1) +
        ramanujanPiNum (n + 2) * ramanujanPiGCF.nums n :=
  GenContFract.nums_recurrence (ramanujanPiGCF_s_get? (n + 1)) rfl rfl

/-- Three-term recurrence $q_{n+2} = b_{n+2} q_{n+1} + a_{n+2} q_n$ for continuant denominators. -/
theorem ramanujanPiGCF_dens_recurrence (n : ℕ) :
    ramanujanPiGCF.dens (n + 2) =
      ramanujanPiDen (n + 2) * ramanujanPiGCF.dens (n + 1) +
        ramanujanPiNum (n + 2) * ramanujanPiGCF.dens n :=
  GenContFract.dens_recurrence (ramanujanPiGCF_s_get? (n + 1)) rfl rfl

/-- Second continuant numerator $p_2 = -4$. -/
@[simp]
theorem ramanujanPiGCF_nums_two : ramanujanPiGCF.nums 2 = -4 := by
  rw [ramanujanPiGCF_nums_recurrence 0, ramanujanPiGCF_nums_one, ramanujanPiGCF_nums_zero,
    ramanujanPiDen_two, ramanujanPiNum_two]
  norm_num

/-- Second continuant denominator $q_2 = 5$. -/
@[simp]
theorem ramanujanPiGCF_dens_two : ramanujanPiGCF.dens 2 = 5 := by
  rw [ramanujanPiGCF_dens_recurrence 0, ramanujanPiGCF_dens_one, ramanujanPiGCF_dens_zero,
    ramanujanPiDen_two, ramanujanPiNum_two]
  norm_num

/-- Consistency of $(-1)!! = 1$ with $(k - 2)!! = k!! / k$ at $k = 1$. -/
theorem oddDoubleFactorialZ_neg_one_eq_div :
    oddDoubleFactorialZ (-1) = oddDoubleFactorialZ 1 / 1 := by
  rw [oddDoubleFactorialZ_neg_one, oddDoubleFactorialZ_of_neg_one_le (by omega),
    Int.doubleFactorial_one]
  norm_num

/-- Consistency of $(-3)!! = -1$ with $(k - 2)!! = k!! / k$ at $k = -1$. -/
theorem oddDoubleFactorialZ_neg_three_eq_div :
    oddDoubleFactorialZ (-3) = oddDoubleFactorialZ (-1) / (-1) := by
  rw [oddDoubleFactorialZ_neg_three, oddDoubleFactorialZ_neg_one]
  norm_num

/-- Recurrence $(k + 2)!! = (k + 2) \cdot k!!$ for `oddDoubleFactorialZ` valid for all
$k \ge -3$ with $k \ne -2$ (note that at $k = -2$, $0!! = 1 \ne 0 \cdot (-2)!!$). -/
theorem oddDoubleFactorialZ_add_two {k : ℤ} (hk : -3 ≤ k) (hkne : k ≠ -2) :
    oddDoubleFactorialZ (k + 2) = ((k : ℝ) + 2) * oddDoubleFactorialZ k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [show (-3 : ℤ) + 2 = -1 by norm_num, oddDoubleFactorialZ_neg_one,
      oddDoubleFactorialZ_neg_three]
    norm_num
  · have hk1 : -1 ≤ k := by omega
    have hk2 : -1 ≤ k + 2 := by omega
    rw [oddDoubleFactorialZ_of_neg_one_le hk1, oddDoubleFactorialZ_of_neg_one_le hk2]
    exact Int.cast_doubleFactorial_add_two hk1

/-- Nonvanishing of `(2n - 3)!!` under `oddDoubleFactorialZ` for all $n \ge 0$. -/
theorem oddDoubleFactorialZ_two_mul_sub_three_ne_zero (n : ℕ) :
    oddDoubleFactorialZ (2 * (n : ℤ) - 3) ≠ 0 := by
  rcases n with _ | n
  · rw [show 2 * ((0 : ℕ) : ℤ) - 3 = -3 by norm_num, oddDoubleFactorialZ_neg_three]
    norm_num
  · have hge : -1 ≤ 2 * ((n + 1 : ℕ) : ℤ) - 3 := by omega
    rw [oddDoubleFactorialZ_of_neg_one_le hge]
    exact Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)

/-- Nonvanishing of `(2n - 5)!!` under `oddDoubleFactorialZ` for all $n \ge 1$. -/
theorem oddDoubleFactorialZ_two_mul_sub_five_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    oddDoubleFactorialZ (2 * (n : ℤ) - 5) ≠ 0 := by
  have hm : 2 * (n : ℤ) - 5 = 2 * ((n - 1 : ℕ) : ℤ) - 3 := by omega
  rw [hm]
  exact oddDoubleFactorialZ_two_mul_sub_three_ne_zero (n - 1)

/-! ### 2. Signed `ℤ`-Indexed Convergent Sequences -/

/-- Signed `ℤ`-indexed continuant numerator sequence extending `p_n` with $p_{-1} = 1$. -/
def ramanujanPiNumSeqZ (n : ℤ) : ℝ :=
  if n < 0 then 1 else ramanujanPiGCF.nums n.toNat

theorem ramanujanPiNumSeqZ_def (n : ℤ) :
    ramanujanPiNumSeqZ n = if n < 0 then 1 else ramanujanPiGCF.nums n.toNat := by
  unfold ramanujanPiNumSeqZ; rfl

@[simp]
theorem ramanujanPiNumSeqZ_neg_one : ramanujanPiNumSeqZ (-1) = 1 := by
  rw [ramanujanPiNumSeqZ_def]
  simp

@[simp]
theorem ramanujanPiNumSeqZ_zero : ramanujanPiNumSeqZ 0 = 0 := by
  rw [ramanujanPiNumSeqZ_def]
  simp

@[simp]
theorem ramanujanPiNumSeqZ_natCast (n : ℕ) :
    ramanujanPiNumSeqZ (n : ℤ) = ramanujanPiGCF.nums n := by
  rw [ramanujanPiNumSeqZ_def]
  have hnot : ¬ (n : ℤ) < 0 := by omega
  simp [hnot]

/-- Fundamental recurrence for `ramanujanPiNumSeqZ` valid for all $n \ge 1$. -/
theorem ramanujanPiNumSeqZ_recurrence {n : ℤ} (hn : 1 ≤ n) :
    ramanujanPiNumSeqZ n =
      ramanujanPiDen n.toNat * ramanujanPiNumSeqZ (n - 1) +
        ramanujanPiNum n.toNat * ramanujanPiNumSeqZ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [ramanujanPiNumSeqZ_def]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m + 2 : ℕ) := ⟨(n - 2).toNat, by omega⟩
    subst hm
    have hm1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
    have hm2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hm1, hm2, ramanujanPiNumSeqZ_natCast, ramanujanPiNumSeqZ_natCast,
      ramanujanPiNumSeqZ_natCast, Int.toNat_natCast]
    exact ramanujanPiGCF_nums_recurrence m

/-- Signed `ℤ`-indexed continuant denominator sequence extending `q_n` with $q_{-1} = 0$. -/
def ramanujanPiDenSeqZ (n : ℤ) : ℝ :=
  if n < 0 then 0 else ramanujanPiGCF.dens n.toNat

theorem ramanujanPiDenSeqZ_def (n : ℤ) :
    ramanujanPiDenSeqZ n = if n < 0 then 0 else ramanujanPiGCF.dens n.toNat := by
  unfold ramanujanPiDenSeqZ; rfl

@[simp]
theorem ramanujanPiDenSeqZ_neg_one : ramanujanPiDenSeqZ (-1) = 0 := by
  rw [ramanujanPiDenSeqZ_def]
  simp

@[simp]
theorem ramanujanPiDenSeqZ_zero : ramanujanPiDenSeqZ 0 = 1 := by
  rw [ramanujanPiDenSeqZ_def]
  simp

@[simp]
theorem ramanujanPiDenSeqZ_natCast (n : ℕ) :
    ramanujanPiDenSeqZ (n : ℤ) = ramanujanPiGCF.dens n := by
  rw [ramanujanPiDenSeqZ_def]
  have hnot : ¬ (n : ℤ) < 0 := by omega
  simp [hnot]

/-- Fundamental recurrence for `ramanujanPiDenSeqZ` valid for all $n \ge 1$. -/
theorem ramanujanPiDenSeqZ_recurrence {n : ℤ} (hn : 1 ≤ n) :
    ramanujanPiDenSeqZ n =
      ramanujanPiDen n.toNat * ramanujanPiDenSeqZ (n - 1) +
        ramanujanPiNum n.toNat * ramanujanPiDenSeqZ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [ramanujanPiDenSeqZ_def]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m + 2 : ℕ) := ⟨(n - 2).toNat, by omega⟩
    subst hm
    have hm1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
    have hm2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hm1, hm2, ramanujanPiDenSeqZ_natCast, ramanujanPiDenSeqZ_natCast,
      ramanujanPiDenSeqZ_natCast, Int.toNat_natCast]
    exact ramanujanPiGCF_dens_recurrence m

/-! ### 3. Exact Closed Form for the Denominator Sequence -/

/-- Exact closed form $q_n = (-1)^n (2n - 3)!! (n^2 + n - 1)$ for any solution of the
denominator recurrence with $q_{-1} = 0$ and $q_0 = 1$. -/
theorem ramanujanPiDenSeq_closed_form {q : ℤ → ℝ} (hqm1 : q (-1) = 0) (hq0 : q 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      q (n : ℤ) = ramanujanPiDen n * q ((n : ℤ) - 1) + ramanujanPiNum n * q ((n : ℤ) - 2))
    (n : ℕ) :
    q (n : ℤ) =
      (-1 : ℝ) ^ n * oddDoubleFactorialZ (2 * (n : ℤ) - 3) * ((n : ℝ) ^ 2 + (n : ℝ) - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · rw [Nat.cast_zero, hq0]
      norm_num
    · have h1 := hrec 1 (by omega)
      rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num,
        ramanujanPiDen_one, ramanujanPiNum_one, hq0, hqm1] at h1
      rw [h1]
      norm_num
    · have h2 := hrec 2 (by omega)
      have ih1 := ih 1 (by omega)
      rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by norm_num,
        show ((2 : ℕ) : ℤ) - 2 = 0 by norm_num, ramanujanPiDen_two, ramanujanPiNum_two,
        ih1, hq0] at h2
      rw [h2, show 2 * ((1 : ℕ) : ℤ) - 3 = -1 by norm_num,
        show 2 * ((2 : ℕ) : ℤ) - 3 = ((1 : ℕ) : ℤ) by norm_num,
        oddDoubleFactorialZ_neg_one, oddDoubleFactorialZ_natCast 1]
      norm_num [Nat.doubleFactorial]
    · have h3 := hrec (m + 3) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih2 := ih (m + 2) (by omega)
      have hm1 : ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) := by omega
      have hm2 : ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) := by omega
      rw [hm1, hm2, ih2, ih1, ramanujanPiDen_of_one_le (by omega),
        ramanujanPiNum_of_three_le (by omega)] at h3
      have hk1 : (2 * ((m + 2 : ℕ) : ℤ) - 3) = (2 * ((m + 1 : ℕ) : ℤ) - 3) + 2 := by omega
      have hk2 : (2 * ((m + 3 : ℕ) : ℤ) - 3) = (2 * ((m + 2 : ℕ) : ℤ) - 3) + 2 := by omega
      have hdf1 : oddDoubleFactorialZ (2 * ((m + 2 : ℕ) : ℤ) - 3) =
          (((2 * ((m + 1 : ℕ) : ℤ) - 3 : ℤ) : ℝ) + 2) *
            oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3) := by
        rw [hk1]
        exact oddDoubleFactorialZ_add_two (by omega) (by omega)
      have hdf2 : oddDoubleFactorialZ (2 * ((m + 3 : ℕ) : ℤ) - 3) =
          (((2 * ((m + 2 : ℕ) : ℤ) - 3 : ℤ) : ℝ) + 2) *
            oddDoubleFactorialZ (2 * ((m + 2 : ℕ) : ℤ) - 3) := by
        rw [hk2]
        exact oddDoubleFactorialZ_add_two (by omega) (by omega)
      rw [h3, hdf2, hdf1]
      push_cast
      ring

/-- Closed form for `ramanujanPiGCF.dens n` valid uniformly for all $n \ge 0$. -/
theorem ramanujanPiGCF_dens_closed_form_all (n : ℕ) :
    ramanujanPiGCF.dens n =
      (-1 : ℝ) ^ n * oddDoubleFactorialZ (2 * (n : ℤ) - 3) * ((n : ℝ) ^ 2 + (n : ℝ) - 1) := by
  have hrec : ∀ k : ℕ, 1 ≤ k →
      ramanujanPiDenSeqZ (k : ℤ) =
        ramanujanPiDen k * ramanujanPiDenSeqZ ((k : ℤ) - 1) +
          ramanujanPiNum k * ramanujanPiDenSeqZ ((k : ℤ) - 2) := by
    intro k hk
    have h := ramanujanPiDenSeqZ_recurrence (n := (k : ℤ)) (by exact_mod_cast hk)
    simpa only [Int.toNat_natCast] using h
  have hmain := ramanujanPiDenSeq_closed_form ramanujanPiDenSeqZ_neg_one
    ramanujanPiDenSeqZ_zero hrec n
  simpa only [ramanujanPiDenSeqZ_natCast] using hmain

/-- Closed form for `ramanujanPiGCF.dens n` using `Nat.doubleFactorial` for $n \ge 1$. -/
theorem ramanujanPiGCF_dens_closed_form {n : ℕ} (hn : 1 ≤ n) :
    ramanujanPiGCF.dens n =
      (-1 : ℝ) ^ n * ((n : ℝ) ^ 2 + (n : ℝ) - 1) * (((2 * n - 3).doubleFactorial : ℕ) : ℝ) := by
  rw [ramanujanPiGCF_dens_closed_form_all n]
  have hge : -1 ≤ 2 * (n : ℤ) - 3 := by omega
  rw [oddDoubleFactorialZ_of_neg_one_le hge]
  have hdf : Int.doubleFactorial (2 * (n : ℤ) - 3) = (2 * n - 3).doubleFactorial := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · have hcast : 2 * (n : ℤ) - 3 = ((2 * n - 3 : ℕ) : ℤ) := by omega
      rw [hcast, Int.doubleFactorial_natCast]
  rw [hdf]
  ring

/-- Nonvanishing of `ramanujanPiGCF.dens n` for all $n \ge 0$. -/
theorem ramanujanPiGCF_dens_ne_zero_all (n : ℕ) : ramanujanPiGCF.dens n ≠ 0 := by
  rw [ramanujanPiGCF_dens_closed_form_all n]
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdf : oddDoubleFactorialZ (2 * (n : ℤ) - 3) ≠ 0 :=
    oddDoubleFactorialZ_two_mul_sub_three_ne_zero n
  have hquad : (n : ℝ) ^ 2 + (n : ℝ) - 1 ≠ 0 := by
    rcases n with _ | m
    · norm_num
    · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  exact mul_ne_zero (mul_ne_zero hpow hdf) hquad

/-- Nonvanishing of `ramanujanPiGCF.dens n` for $n \ge 1$. -/
theorem ramanujanPiGCF_dens_ne_zero {n : ℕ} (hn : 1 ≤ n) : ramanujanPiGCF.dens n ≠ 0 := by
  rw [ramanujanPiGCF_dens_closed_form hn]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hquad : (n : ℝ) ^ 2 + (n : ℝ) - 1 ≠ 0 := by nlinarith
  have hdf : (((2 * n - 3).doubleFactorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  exact mul_ne_zero (mul_ne_zero hpow hquad) hdf

/-! ### 4. Discrete Wronskian, Telescoping, and Partial Sums -/

/-- One-step recurrence $W_n = -a_n W_{n-1}$ for the discrete Wronskian of two solutions. -/
theorem discreteWronskian_recurrence {a b u v : ℤ → ℝ}
    (hu : ∀ n : ℤ, 1 ≤ n → u n = b n * u (n - 1) + a n * u (n - 2))
    (hv : ∀ n : ℤ, 1 ≤ n → v n = b n * v (n - 1) + a n * v (n - 2))
    {n : ℤ} (hn : 1 ≤ n) :
    discreteWronskian u v n = -a n * discreteWronskian u v (n - 1) := by
  rw [discreteWronskian_def, discreteWronskian_def, hu n hn, hv n hn]
  have hsub : n - 1 - 1 = n - 2 := by ring
  rw [hsub]
  ring

/-- Product formula $W_n = (-1)^{n-1} W_1 \prod_{k=2}^{n} a_k$ for $n \ge 1$. -/
theorem discreteWronskian_eq_prod {a b u v : ℤ → ℝ}
    (hu : ∀ n : ℤ, 1 ≤ n → u n = b n * u (n - 1) + a n * u (n - 2))
    (hv : ∀ n : ℤ, 1 ≤ n → v n = b n * v (n - 1) + a n * v (n - 2))
    {n : ℕ} (hn : 1 ≤ n) :
    discreteWronskian u v n =
      (-1 : ℝ) ^ (n - 1) * discreteWronskian u v 1 * ∏ k ∈ Finset.Icc 2 n, a k := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hrec := discreteWronskian_recurrence hu hv (n := (k + 1 : ℤ)) (by omega)
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast, hrec]
    have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
    rw [hsub, ih, Finset.prod_Icc_succ_top (by omega)]
    have hpow : (-1 : ℝ) ^ (k + 1 - 1) = -((-1 : ℝ) ^ (k - 1)) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    push_cast
    ring

/-- Initial discrete Wronskian value $W_1 = p_1 q_0 - p_0 q_1 = 1$. -/
theorem ramanujanPiGCF_wronskian_one :
    discreteWronskian ramanujanPiNumSeqZ ramanujanPiDenSeqZ 1 = 1 := by
  rw [discreteWronskian_def]
  have h10 : (1 : ℤ) - 1 = 0 := rfl
  rw [h10, ramanujanPiNumSeqZ_zero, ramanujanPiDenSeqZ_zero]
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, ramanujanPiNumSeqZ_natCast, ramanujanPiDenSeqZ_natCast,
    ramanujanPiGCF_nums_one, ramanujanPiGCF_dens_one]
  norm_num

/-- Wronskian product identity for `(p_n, q_n)` and $n \ge 1$. -/
theorem ramanujanPiGCF_wronskian_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    ramanujanPiGCF.nums n * ramanujanPiGCF.dens (n - 1) -
      ramanujanPiGCF.nums (n - 1) * ramanujanPiGCF.dens n =
        (-1 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.Icc 2 n, ramanujanPiNum k := by
  have hu : ∀ k : ℤ, 1 ≤ k →
      ramanujanPiNumSeqZ k =
        ramanujanPiDen k.toNat * ramanujanPiNumSeqZ (k - 1) +
          ramanujanPiNum k.toNat * ramanujanPiNumSeqZ (k - 2) :=
    fun k hk ↦ ramanujanPiNumSeqZ_recurrence hk
  have hv : ∀ k : ℤ, 1 ≤ k →
      ramanujanPiDenSeqZ k =
        ramanujanPiDen k.toNat * ramanujanPiDenSeqZ (k - 1) +
          ramanujanPiNum k.toNat * ramanujanPiDenSeqZ (k - 2) :=
    fun k hk ↦ ramanujanPiDenSeqZ_recurrence hk
  have hprod := discreteWronskian_eq_prod hu hv hn
  rw [ramanujanPiGCF_wronskian_one, mul_one, discreteWronskian_def] at hprod
  have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub, ramanujanPiNumSeqZ_natCast, ramanujanPiDenSeqZ_natCast,
    ramanujanPiNumSeqZ_natCast, ramanujanPiDenSeqZ_natCast] at hprod
  simpa only [Int.toNat_natCast] using hprod

/-- Evaluation of $\prod_{k=2}^{n} a_k = (-1)^{n-2} (n-1)! (2n-5)!!$ for $n \ge 2$. -/
theorem prod_ramanujanPiNum {n : ℕ} (hn : 2 ≤ n) :
    ∏ k ∈ Finset.Icc 2 n, ramanujanPiNum k =
      (-1 : ℝ) ^ (n - 2) * ((n - 1).factorial : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 5) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, ramanujanPiNum_of_three_le (by omega)]
    have hpow : (-1 : ℝ) ^ (k + 1 - 2) = -((-1 : ℝ) ^ (k - 2)) := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
      ring
    have hfac : ((k + 1 - 1).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show k - 1 + 1 = k by omega]
    have hkdf : (2 * ((k + 1 : ℕ) : ℤ) - 5) = (2 * (k : ℤ) - 5) + 2 := by omega
    have hdf : oddDoubleFactorialZ (2 * ((k + 1 : ℕ) : ℤ) - 5) =
        (((2 * (k : ℤ) - 5 : ℤ) : ℝ) + 2) * oddDoubleFactorialZ (2 * (k : ℤ) - 5) := by
      rw [hkdf]
      exact oddDoubleFactorialZ_add_two (by omega) (by omega)
    rw [hpow, hfac, hdf]
    push_cast
    ring

/-- Signed Wronskian formula $p_n q_{n-1} - p_{n-1} q_n = -(n-1)! (2n-5)!!$ for $n \ge 2$. -/
theorem ramanujanPiGCF_wronskian_signed {n : ℕ} (hn : 2 ≤ n) :
    ramanujanPiGCF.nums n * ramanujanPiGCF.dens (n - 1) -
      ramanujanPiGCF.nums (n - 1) * ramanujanPiGCF.dens n =
        -(((n - 1).factorial : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 5)) := by
  rw [ramanujanPiGCF_wronskian_eq_prod (by omega), prod_ramanujanPiNum hn]
  have hpow : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 2) = -1 := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    have hsq : (-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-1 : ℝ) * hsq
  calc
    (-1 : ℝ) ^ (n - 1) *
        ((-1 : ℝ) ^ (n - 2) * ((n - 1).factorial : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 5))
      = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 2)) *
          (((n - 1).factorial : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 5)) := by ring
    _ = -(((n - 1).factorial : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 5)) := by
        rw [hpow]
        ring

/-- Product $q_n q_{n-1}$ of consecutive continuant denominators for $n \ge 1$. -/
theorem ramanujanPiGCF_dens_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    ramanujanPiGCF.dens n * ramanujanPiGCF.dens (n - 1) =
      -(oddDoubleFactorialZ (2 * (n : ℤ) - 3) * oddDoubleFactorialZ (2 * (n : ℤ) - 5) *
        ((n : ℝ) ^ 2 + (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 1)) := by
  rw [ramanujanPiGCF_dens_closed_form_all n, ramanujanPiGCF_dens_closed_form_all (n - 1)]
  have hsub1 : 2 * ((n - 1 : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 5 := by omega
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    norm_num
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) = -1 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-1 : ℝ) * hsq
  rw [hsub1, hcast1]
  linear_combination
    (oddDoubleFactorialZ (2 * (n : ℤ) - 3) * oddDoubleFactorialZ (2 * (n : ℤ) - 5) *
      ((n : ℝ) ^ 2 + (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 1)) * hpow

/-- Initial telescoping term $D_1 = -1$. -/
@[simp]
theorem telescopingTerm_one : telescopingTerm 1 = -1 := by
  rw [telescopingTerm_of_one_le (by omega)]
  norm_num

/-- Second telescoping term $D_2 = 1 / 5$. -/
theorem telescopingTerm_two : telescopingTerm 2 = 1 / 5 := by
  rw [telescopingTerm_of_one_le (by omega)]
  have h2 : (2 * ((2 : ℕ) : ℤ) - 3) = (1 : ℕ) := by norm_num
  rw [h2, oddDoubleFactorialZ_natCast]
  norm_num

/-- Telescoping convergent difference $p_n / q_n - p_{n-1} / q_{n-1} = D_n$ for all $n \ge 1$. -/
theorem ramanujanPiGCF_convs_sub_eq_telescopingTerm {n : ℕ} (hn : 1 ≤ n) :
    ramanujanPiGCF.convs n - ramanujanPiGCF.convs (n - 1) = telescopingTerm n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.sub_self, GenContFract.conv_eq_num_div_den, ramanujanPiGCF_nums_one,
      ramanujanPiGCF_dens_one, ramanujanPiGCF_nums_zero, ramanujanPiGCF_dens_zero,
      telescopingTerm_one]
    norm_num
  · have hn2 : 2 ≤ n := hgt
    rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den]
    have hdn : ramanujanPiGCF.dens n ≠ 0 := ramanujanPiGCF_dens_ne_zero hn
    have hdp : ramanujanPiGCF.dens (n - 1) ≠ 0 := ramanujanPiGCF_dens_ne_zero_all (n - 1)
    have hdiff :
        ramanujanPiGCF.nums n / ramanujanPiGCF.dens n -
            ramanujanPiGCF.nums (n - 1) / ramanujanPiGCF.dens (n - 1) =
          (ramanujanPiGCF.nums n * ramanujanPiGCF.dens (n - 1) -
            ramanujanPiGCF.nums (n - 1) * ramanujanPiGCF.dens n) /
              (ramanujanPiGCF.dens n * ramanujanPiGCF.dens (n - 1)) := by
      field_simp
    rw [hdiff, ramanujanPiGCF_wronskian_signed hn2, ramanujanPiGCF_dens_mul_pred hn,
      telescopingTerm_of_one_le hn]
    have hdf5 : oddDoubleFactorialZ (2 * (n : ℤ) - 5) ≠ 0 :=
      oddDoubleFactorialZ_two_mul_sub_five_ne_zero hn
    have hdf3 : oddDoubleFactorialZ (2 * (n : ℤ) - 3) ≠ 0 :=
      oddDoubleFactorialZ_two_mul_sub_three_ne_zero n
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hq1 : (n : ℝ) ^ 2 + (n : ℝ) - 1 ≠ 0 := by nlinarith
    have hq2 : (n : ℝ) ^ 2 - (n : ℝ) - 1 ≠ 0 := by nlinarith
    field_simp

/-- Partial-sum representation of the $N$-th convergent via telescoping terms. -/
theorem ramanujanPiGCF_convs_eq_sum_telescopingTerm (N : ℕ) :
    ramanujanPiGCF.convs N = ∑ n ∈ Finset.Icc 1 N, telescopingTerm n := by
  induction N with
  | zero =>
    rw [GenContFract.zeroth_conv_eq_h, ramanujanPiGCF_h]
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hsub := ramanujanPiGCF_convs_sub_eq_telescopingTerm (n := N + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsub
    linarith

/-! ### 5. Ratio Test, Absolute Convergence, and Minimality -/

/-- Strict positivity $D_n > 0$ for all $n \ge 2$. -/
theorem telescopingTerm_pos {n : ℕ} (hn : 2 ≤ n) : 0 < telescopingTerm n := by
  rw [telescopingTerm_of_one_le (by omega)]
  have hge : -1 ≤ 2 * (n : ℤ) - 3 := by omega
  rw [oddDoubleFactorialZ_of_neg_one_le hge]
  have hdf : 0 < (Int.doubleFactorial (2 * (n : ℤ) - 3) : ℝ) :=
    Nat.cast_pos.mpr (Int.doubleFactorial_pos _)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq1 : 0 < (n : ℝ) ^ 2 + (n : ℝ) - 1 := by nlinarith
  have hq2 : 0 < (n : ℝ) ^ 2 - (n : ℝ) - 1 := by nlinarith
  positivity

/-- Nonvanishing $D_n \ne 0$ for all $n \ge 1$. -/
theorem telescopingTerm_ne_zero {n : ℕ} (hn : 1 ≤ n) : telescopingTerm n ≠ 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [telescopingTerm_one]
    norm_num
  · exact (telescopingTerm_pos hgt).ne'

/-- Exact ratio formula $D_n / D_{n-1}$ for $n \ge 4$. -/
theorem telescopingTerm_ratio {n : ℕ} (hn : 4 ≤ n) :
    telescopingTerm n / telescopingTerm (n - 1) =
      ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) /
        ((2 * (n : ℝ) - 3) * ((n : ℝ) ^ 2 + (n : ℝ) - 1)) := by
  rw [telescopingTerm_of_one_le (by omega), telescopingTerm_of_one_le (by omega)]
  have hfac : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega)]
    norm_num
  have hsub2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hkf : 2 * (n : ℤ) - 3 = (2 * ((n - 1 : ℕ) : ℤ) - 3) + 2 := by omega
  have hdf : oddDoubleFactorialZ (2 * (n : ℤ) - 3) =
      (2 * (n : ℝ) - 3) * oddDoubleFactorialZ (2 * ((n - 1 : ℕ) : ℤ) - 3) := by
    rw [hkf, oddDoubleFactorialZ_add_two (by omega) (by omega), hsub2]
    push_cast
    ring
  rw [hfac, hdf, hcast, show n - 1 - 1 = n - 2 by omega]
  have hdfp : oddDoubleFactorialZ (2 * ((n - 1 : ℕ) : ℤ) - 3) ≠ 0 :=
    oddDoubleFactorialZ_two_mul_sub_three_ne_zero (n - 1)
  have hfacp : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq3 : ((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 1) - 1 ≠ 0 := by nlinarith
  have hq4 : ((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) - 1 ≠ 0 := by nlinarith
  field_simp
  have ha1 : (n : ℝ) * 2 - 3 ≠ 0 := by linarith
  have ha2 : (n : ℝ) * ((n : ℝ) + 1) - 1 ≠ 0 := by nlinarith
  have ha3 : (n : ℝ) * ((n : ℝ) - 1) - 1 ≠ 0 := by nlinarith
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero ha1 ha2) ha3) (mul_ne_zero ha1 ha2)]
  ring

/-- Ratio limit $\lim_{n \to \infty} D_n / D_{n-1} = 1 / 2$. -/
theorem tendsto_telescopingTerm_ratio :
    Filter.Tendsto (fun n : ℕ ↦ telescopingTerm n / telescopingTerm (n - 1))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hlim :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 - 1 / (n : ℝ)) * (1 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) /
            ((2 - 3 / (n : ℝ)) * (1 + 1 / (n : ℝ) - 1 / (n : ℝ) ^ 2)))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have h3 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 3
    have hsq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_div_pow 1 2 (by norm_num)
    have hnum :
        Filter.Tendsto
          (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2))
          Filter.atTop (nhds ((1 - 0) * (1 - 0 + 0))) :=
      (tendsto_const_nhds.sub h1).mul ((tendsto_const_nhds.sub h3).add hsq)
    have hden :
        Filter.Tendsto
          (fun n : ℕ ↦ (2 - 3 / (n : ℝ)) * (1 + 1 / (n : ℝ) - 1 / (n : ℝ) ^ 2))
          Filter.atTop (nhds ((2 - 0) * (1 + 0 - 0))) :=
      (tendsto_const_nhds.sub h3).mul ((tendsto_const_nhds.add h1).sub hsq)
    have hdiv :
        Filter.Tendsto
          (fun n : ℕ ↦
            ((1 - 1 / (n : ℝ)) * (1 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) /
              ((2 - 3 / (n : ℝ)) * (1 + 1 / (n : ℝ) - 1 / (n : ℝ) ^ 2)))
          Filter.atTop (nhds (((1 - 0) * (1 - 0 + 0)) / ((2 - 0) * (1 + 0 - 0)))) :=
      hnum.div hden (by norm_num)
    rw [show ((1 - (0 : ℝ)) * (1 - 0 + 0)) / ((2 - 0) * (1 + 0 - 0)) = 1 / 2 by norm_num] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  rw [telescopingTerm_ratio hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Absolute summability $\sum_{n=0}^{\infty} \|D_n\| < \infty$. -/
theorem summable_norm_telescopingTerm : Summable fun n : ℕ ↦ ‖telescopingTerm n‖ := by
  have hshift :
      Filter.Tendsto (fun n : ℕ ↦ telescopingTerm (n + 1) / telescopingTerm n)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h := tendsto_telescopingTerm_ratio.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.add_sub_cancel] using h
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      telescopingTerm (n + 1) / telescopingTerm n < (3 / 4 : ℝ) :=
    hshift.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let N := max N0 2
  have hstep : ∀ k : ℕ, telescopingTerm (k + N + 1) ≤ (3 / 4 : ℝ) * telescopingTerm (k + N) := by
    intro k
    have hpos : 0 < telescopingTerm (k + N) := telescopingTerm_pos (by omega)
    have hlt := hN0 (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
    exact (div_lt_iff₀ hpos).mp hlt |>.le
  have hbound : ∀ k : ℕ, ‖telescopingTerm (k + N)‖ ≤ (3 / 4 : ℝ) ^ k * telescopingTerm N := by
    intro k
    have hpos : 0 < telescopingTerm (k + N) := telescopingTerm_pos (by omega)
    rw [Real.norm_of_nonneg hpos.le]
    have hgeom := le_geom (u := fun j ↦ telescopingTerm (j + N)) (c := (3 / 4 : ℝ))
      (by norm_num) k (fun j _ ↦ by simpa [Nat.add_right_comm] using hstep j)
    simpa [Nat.zero_add] using hgeom
  have hsum_shift : Summable fun k : ℕ ↦ ‖telescopingTerm (k + N)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  exact (summable_nat_add_iff N).mp hsum_shift

/-- Summability $\sum_{n=0}^{\infty} D_n$ of the telescoping series. -/
theorem summable_telescopingTerm : Summable telescopingTerm :=
  summable_norm_telescopingTerm.of_norm

/-- Convergence of `ramanujanPiGCF.convs` to the infinite series $\sum_{n=0}^{\infty} D_n$. -/
theorem tendsto_ramanujanPiGCF_convs_tsum :
    Filter.Tendsto ramanujanPiGCF.convs Filter.atTop (nhds (∑' n : ℕ, telescopingTerm n)) := by
  have hsum := summable_telescopingTerm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine hsum.congr fun N ↦ ?_
  simp only [Function.comp_def, ramanujanPiGCF_convs_eq_sum_telescopingTerm]
  have hsplit : Finset.Icc 1 N = (Finset.range (N + 1)).erase 0 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hsplit, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos N)),
    telescopingTerm_zero, sub_zero]

/-- Shifting the index of $\sum_{n=0}^{\infty} D_n$ to start at $n = 1$ since $D_0 = 0$. -/
theorem telescopingTerm_tsum_succ_eq_tsum :
    (∑' n : ℕ, telescopingTerm (n + 1)) = ∑' n : ℕ, telescopingTerm n := by
  have h := summable_telescopingTerm.tsum_eq_zero_add
  rw [telescopingTerm_zero, zero_add] at h
  exact h.symm

/-- Convergence of `ramanujanPiGCF.convs` to $\sum_{n=1}^{\infty} D_n$. -/
theorem tendsto_ramanujanPiGCF_convs_tsum_one :
    Filter.Tendsto ramanujanPiGCF.convs Filter.atTop
      (nhds (∑' n : ℕ, telescopingTerm (n + 1))) := by
  rw [telescopingTerm_tsum_succ_eq_tsum]
  exact tendsto_ramanujanPiGCF_convs_tsum

/-- Super-exponential denominator growth: $|q_n| / c^n \to +\infty$ for every $c > 0$. -/
theorem tendsto_ramanujanPiGCF_dens_div_pow_atTop (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ |ramanujanPiGCF.dens n| / c ^ n) Filter.atTop Filter.atTop := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * c + 1)
  let N := max M 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNc : 2 * c + 1 < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left _ _)
  let v : ℕ → ℝ := fun k ↦ |ramanujanPiGCF.dens (k + N)| / c ^ (k + N)
  have hv0 : 0 < v 0 := by
    dsimp [v]
    rw [zero_add]
    have hne : ramanujanPiGCF.dens N ≠ 0 := ramanujanPiGCF_dens_ne_zero_all N
    positivity
  have hstep : ∀ k : ℕ, 2 * v k ≤ v (k + 1) := by
    intro k
    dsimp [v]
    set m := k + N
    have hm2 : 2 ≤ m := le_trans hN2 (Nat.le_add_left _ _)
    have hmc : 2 * c ≤ 2 * (m : ℝ) - 1 := by
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left N k
      linarith
    have hdf_pos : 0 < oddDoubleFactorialZ (2 * (m : ℤ) - 3) := by
      rw [oddDoubleFactorialZ_of_neg_one_le (by omega)]
      exact Nat.cast_pos.mpr (Int.doubleFactorial_pos _)
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hq_pos : 0 < (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith
    have hdm : |ramanujanPiGCF.dens m| =
        oddDoubleFactorialZ (2 * (m : ℤ) - 3) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
      rw [ramanujanPiGCF_dens_closed_form_all m, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos hdf_pos, abs_of_pos hq_pos]
    have hdm1 : |ramanujanPiGCF.dens (m + 1)| =
        oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3) *
          (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) - 1) := by
      rw [ramanujanPiGCF_dens_closed_form_all (m + 1), abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      have hdf1_pos : 0 < oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3) := by
        rw [oddDoubleFactorialZ_of_neg_one_le (by omega)]
        exact Nat.cast_pos.mpr (Int.doubleFactorial_pos _)
      have hm1R : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
      have hq1_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) - 1 := by nlinarith
      rw [abs_of_pos hdf1_pos, abs_of_pos hq1_pos]
    have hdf_step : oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3) =
        (2 * (m : ℝ) - 1) * oddDoubleFactorialZ (2 * (m : ℤ) - 3) := by
      rw [show 2 * ((m + 1 : ℕ) : ℤ) - 3 = (2 * (m : ℤ) - 3) + 2 by omega,
        oddDoubleFactorialZ_add_two (by omega) (by omega)]
      push_cast
      ring
    have hq_le : (m : ℝ) ^ 2 + (m : ℝ) - 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      nlinarith
    have hmul : 2 * c * |ramanujanPiGCF.dens m| ≤ |ramanujanPiGCF.dens (m + 1)| := by
      rw [hdm, hdm1, hdf_step]
      have h1 : 2 * c * oddDoubleFactorialZ (2 * (m : ℤ) - 3) ≤
          (2 * (m : ℝ) - 1) * oddDoubleFactorialZ (2 * (m : ℤ) - 3) :=
        mul_le_mul_of_nonneg_right hmc hdf_pos.le
      calc
        2 * c * (oddDoubleFactorialZ (2 * (m : ℤ) - 3) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))
          = (2 * c * oddDoubleFactorialZ (2 * (m : ℤ) - 3)) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
            ring
        _ ≤ ((2 * (m : ℝ) - 1) * oddDoubleFactorialZ (2 * (m : ℤ) - 3)) *
              (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) - 1) :=
            mul_le_mul h1 hq_le hq_pos.le (by nlinarith)
    rw [show k + 1 + N = m + 1 by omega, pow_succ]
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hc m) (by positivity)]
    calc
      2 * |ramanujanPiGCF.dens m| * (c ^ m * c) = (2 * c * |ramanujanPiGCF.dens m|) * c ^ m := by
        ring
      _ ≤ |ramanujanPiGCF.dens (m + 1)| * c ^ m := mul_le_mul_of_nonneg_right hmul (pow_pos hc m).le
  have hlim := tendsto_atTop_of_geom_le hv0 (by norm_num : (1 : ℝ) < 2) hstep
  exact (Filter.tendsto_add_atTop_iff_nat N).mp hlim

end

end Papers.arxiv_2601_08461
