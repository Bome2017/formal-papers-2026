module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.FlatTesting
public import Papers.arxiv_2605_22813.OnlineAdversary
public import Papers.arxiv_2605_22813.SemiSampleLifted
public import Papers.arxiv_2605_22813.SemiSampleRM

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online-Manipulation-Resilient Testers for Reed–Muller and Lifted Codes (Sections 6.2 & 6.4)

This module formalizes the main online-testing theorems of Sections 6.2 and 6.4
(`main.tex:1423-1476, 1499-1538`) of `arXiv:2605.22813`:

## Main results

* `rm_online_erasure_tester`: **Theorem 6.4** (`thm: rm online erasure test`, `main.tex:1423-1452`).
* `rm_online_corruption_tester`: **Theorem 6.5** (`main.tex:1455-1476`).
* `lifted_online_erasure_tester`: **Theorem 6.8** (`thm: lifted t online erasure tester`,
  `main.tex:1510-1522`).
* `lifted_online_corruption_tester`: **Theorem 6.9** (`thm: lifted t online corruption tester`,
  `main.tex:1526-1538`).
* `rm_online_erasure_tester_binary_deg_one` and `rm_online_corruption_tester_binary_deg_one`:
  unconditional non-vacuity witnesses instantiating Theorems 6.4 and 6.5 on $\mathrm{RM}[n, 2, 1]$.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset

section RMOnlineTesters

variable {F : Type*} [Field F] [Fintype F]

/-- Squared query-count decay: for any `0 < c` and `28 * d + 3 * c + 42 ≤ k`,
`(rmQueryCount F k d)^2 / q^k ≤ q^(-c)` (used to control `t * s_k^2 / q^k` in `main.tex:1449`). -/
theorem rmQueryCount_sq_div_pow_le {c : ℝ} (hc : 0 < c) {k d : ℕ}
    (hk : 28 * (d : ℝ) + 3 * c + 42 ≤ (k : ℝ)) :
    (rmQueryCount F k d : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ k ≤ (Fintype.card F : ℝ) ^ (-c) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hchoose_le_two_pow : ∀ m r : ℕ, Nat.choose m r ≤ 2 ^ m := fun m r ↦ by
    by_cases hr : r ≤ m
    · calc Nat.choose m r ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ m := Nat.sum_range_choose m
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  -- Step ratio of `(choose (d + m) d)^2 / q^m`
  have hstep_sq : ∀ m : ℕ,
      ((Nat.choose (d + (m + 1)) d : ℝ) ^ 2 / q ^ (m + 1)) =
        ((Nat.choose (d + m) d : ℝ) ^ 2 / q ^ m) *
          ((1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ^ 2) := by
    intro m
    have hnat : (m + 1) * Nat.choose (d + m + 1) d = (d + m + 1) * Nat.choose (d + m) d := by
      have h := Nat.add_one_mul_choose_eq (d + m) m
      have hc1 : Nat.choose (d + m + 1) (m + 1) = Nat.choose (d + m + 1) d := by
        have := Nat.choose_symm_add (a := d) (b := m + 1)
        simpa [Nat.add_assoc] using this.symm
      have hc2 : Nat.choose (d + m) m = Nat.choose (d + m) d :=
        (Nat.choose_symm_add (a := d) (b := m)).symm
      rw [hc1, hc2] at h
      rw [Nat.mul_comm (m + 1)]
      exact h.symm
    have hcast : ((m : ℝ) + 1) * (Nat.choose (d + (m + 1)) d : ℝ) =
        ((d : ℝ) + (m : ℝ) + 1) * (Nat.choose (d + m) d : ℝ) := by
      have h' : ((m + 1) * Nat.choose (d + (m + 1)) d : ℕ) =
          ((d + m + 1) * Nat.choose (d + m) d : ℕ) := by simpa [Nat.add_assoc] using hnat
      exact_mod_cast h'
    have hqm : q ^ m ≠ 0 := ne_of_gt (pow_pos hqpos m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hqne : q ≠ 0 := ne_of_gt hqpos
    rw [pow_succ]
    field_simp
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hcast
    rw [mul_pow, mul_pow] at hsq
    calc
      (Nat.choose (d + (m + 1)) d : ℝ) ^ 2 * q ^ m * q * ((m : ℝ) + 1) ^ 2
        = q ^ m * q * (((m : ℝ) + 1) ^ 2 * (Nat.choose (d + (m + 1)) d : ℝ) ^ 2) := by ring
      _ = q ^ m * q * (((d : ℝ) + (m : ℝ) + 1) ^ 2 * (Nat.choose (d + m) d : ℝ) ^ 2) := by rw [hsq]
      _ = q ^ (m + 1) * (Nat.choose (d + m) d : ℝ) ^ 2 * ((m : ℝ) + 1 + (d : ℝ)) ^ 2 := by
          rw [pow_succ]; ring
  have hiter : ∀ (k₀ : ℕ) (r : ℝ), 0 ≤ r →
      (∀ m ≥ k₀, (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ r) →
      ∀ z : ℕ, (Nat.choose (d + (k₀ + z)) d : ℝ) ^ 2 / q ^ (k₀ + z) ≤
        ((Nat.choose (d + k₀) d : ℝ) ^ 2 / q ^ k₀) * r ^ z := by
    intro k₀ r hr hstep z
    induction z with
    | zero => simp
    | succ z ih =>
      have hk1 : k₀ + (z + 1) = (k₀ + z) + 1 := by omega
      rw [hk1, hstep_sq (k₀ + z), pow_succ]
      calc
        ((Nat.choose (d + (k₀ + z)) d : ℝ) ^ 2 / q ^ (k₀ + z)) *
            ((1 / q) * (1 + (d : ℝ) / (((k₀ + z : ℕ) : ℝ) + 1)) ^ 2)
          ≤ (((Nat.choose (d + k₀) d : ℝ) ^ 2 / q ^ k₀) * r ^ z) * r :=
            mul_le_mul ih (hstep (k₀ + z) (by omega)) (by positivity) (by positivity)
        _ = ((Nat.choose (d + k₀) d : ℝ) ^ 2 / q ^ k₀) * (r ^ z * r) := by ring
  -- Step bound for `m ≥ 4 * d`: `(1 / q) * (1 + d / (m + 1))^2 ≤ q ^ (-1/3)` for ALL `q ≥ 2`!
  have hr_step : ∀ m ≥ 4 * d,
      (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ q ^ (-(1 / 3 : ℝ)) := by
    intro m hm
    have hdm : (d : ℝ) / ((m : ℝ) + 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hmR : (4 : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h2516 : (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ (25 / 16 : ℝ) / q := by
      have hsq : (1 + (d : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / q)
      linarith [show (1 / q) * (5 / 4 : ℝ) ^ 2 = (25 / 16 : ℝ) / q by ring]
    have hcube : ((25 / 16 : ℝ) / q) ^ (3 : ℝ) ≤ (q ^ (-(1 / 3 : ℝ))) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul hqpos.le, show -(1 / 3 : ℝ) * 3 = (-1 : ℝ) by ring, Real.rpow_neg_one,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        div_le_iff₀ (pow_pos hqpos 3), show q⁻¹ * q ^ 3 = q ^ 2 by field_simp]
      nlinarith
    have hr := Real.rpow_le_rpow (by positivity) hcube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (3 : ℝ) * (1 / 3) = 1 by ring, Real.rpow_one, Real.rpow_one] at hr
    exact h2516.trans hr
  have hk_ge4d : 4 * d ≤ k := by
    have : ((4 * d : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let z : ℕ := k - 4 * d
  have hkz : k = 4 * d + z := by omega
  have hit := hiter (4 * d) (q ^ (-(1 / 3 : ℝ))) (by positivity) hr_step z
  rw [← hkz] at hit
  -- Tighter bound `rmQueryCount F k d ≤ 100 * q^(d + 1) * choose (d + k) d` (for all `q ≥ 2`).
  have hs_le' : (rmQueryCount F k d : ℝ) ≤ 100 * q ^ (d + 1) * (Nat.choose (d + k) d : ℝ) := by
    have hncard_pos : (0 : ℝ) < ((rmCode F d k).ncard : ℝ) := by
      have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
    have hlog_le : Real.log ((rmCode F d k).ncard : ℝ) ≤
        (Nat.choose (d + k) d : ℝ) * Real.log q := by
      have hnc := ncard_rmCode_le (F := F) k d
      rw [Nat.add_comm k d] at hnc
      calc
        Real.log ((rmCode F d k).ncard : ℝ)
          ≤ Real.log (q ^ Nat.choose (d + k) d) :=
            Real.log_le_log hncard_pos (by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hnc)
        _ = (Nat.choose (d + k) d : ℝ) * Real.log q := Real.log_pow q _
    have hinv_δ : (rmDelta F d)⁻¹ ≤ q ^ d := by
      rw [rmDelta_eq]
      rw [← Real.rpow_neg hqpos.le, neg_div, neg_neg, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hlog_q : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hqpos
    have hch_ge1 : (1 : ℝ) ≤ (Nat.choose (d + k) d : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d ≤ d + k)
    have hqd1 : (1 : ℝ) ≤ q ^ d := one_le_pow₀ (by linarith)
    have hceil_lt : (rmQueryCount F k d : ℝ) <
        100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d + 2 := by
      rw [rmQueryCount_eq]
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 100 * Real.log ((rmCode F d k).ncard : ℝ) /
          rmDelta F d by
        refine div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ?_)) (rmDelta_pos d).le
        have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne')
      push_cast; linarith
    have h1 : 100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d ≤
        100 * (q - 1) * q ^ d * (Nat.choose (d + k) d : ℝ) := by
      rw [div_eq_mul_inv]
      have hle : Real.log ((rmCode F d k).ncard : ℝ) ≤ (Nat.choose (d + k) d : ℝ) * (q - 1) :=
        hlog_le.trans (mul_le_mul_of_nonneg_left hlog_q (Nat.cast_nonneg _))
      have := mul_le_mul (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 100)) hinv_δ
        (inv_nonneg.mpr (rmDelta_pos d).le)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (d + k) d)])
      linarith
    rw [pow_succ]; nlinarith
  have h10000 : (10000 : ℝ) ≤ q ^ 14 := by
    calc (10000 : ℝ) ≤ 2 ^ 14 := by norm_num
      _ ≤ q ^ 14 := pow_le_pow_left₀ (by norm_num) hq2 14
  -- Actually `10000 * q^(2d + 2) * choose(5d, d)^2 / q^(4d) ≤ q^(8d + 16)`?
  -- Wait: `10000 * q^(2d + 2) / q^(4d) * (2^(5d))^2 = 10000 * q^(2 - 2d) * 2^(10d) ≤ q^(8d + 16)`
  -- Wait: `4d + 3*(8d + 16) = 28d + 48`, slightly > 42! Let's check `q = 2` vs `q ≥ 3`:
  -- For `q = 2`: `s_k ≤ 100 * 2^d * choose` (no `+1`!), so `10000 * 2^(2d) / 2^(4d) * 2^(10d) ≤
  -- 2^(8d + 14)` (`4d + 3*(8d+14) = 28d + 42`!)
  -- For `q ≥ 3`: `10000 ≤ 3^9 ≤ q^9`, so `10000 * q^(2d+2) / q^(4d) * q^(10d) ≤ q^(8d + 11)` (`4d +
  -- 3*(8d+11) = 28d + 33 ≤ 28d + 42`!)
  have hbase : (rmQueryCount F k d : ℝ) ^ 2 / q ^ k ≤
      q ^ ((8 * d + 14 : ℕ) : ℝ) * (q ^ (-(1 / 3 : ℝ))) ^ z := by
    by_cases hq_eq2 : Fintype.card F = 2
    · have hqval : q = 2 := by simp [q, hq_eq2]
      have hδ_eq : rmDelta F d = (2 : ℝ) ^ (-(d : ℝ)) := by
        rw [rmDelta_eq, hq_eq2]; norm_num
      have hinv_δ : (rmDelta F d)⁻¹ = (2 : ℝ) ^ d := by
        rw [hδ_eq, ← Real.rpow_neg (by norm_num), neg_neg, Real.rpow_natCast]
      have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hncard_pos : (0 : ℝ) < ((rmCode F d k).ncard : ℝ) := by
        have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
      have hlog_le : Real.log ((rmCode F d k).ncard : ℝ) ≤
          (Nat.choose (d + k) d : ℝ) * Real.log 2 := by
        have hnc := ncard_rmCode_le (F := F) k d
        rw [Nat.add_comm k d, hq_eq2] at hnc
        calc
          Real.log ((rmCode F d k).ncard : ℝ)
            ≤ Real.log ((2 : ℝ) ^ Nat.choose (d + k) d) :=
              Real.log_le_log hncard_pos (by exact_mod_cast hnc)
          _ = (Nat.choose (d + k) d : ℝ) * Real.log 2 := Real.log_pow 2 _
      have hch_ge1 : (1 : ℝ) ≤ (Nat.choose (d + k) d : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : d ≤ d + k)
      have hceil_lt : (rmQueryCount F k d : ℝ) <
          100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d + 2 := by
        rw [rmQueryCount_eq]
        have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 100 * Real.log ((rmCode F d k).ncard : ℝ) /
            rmDelta F d by
          refine div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ?_)) (rmDelta_pos d).le
          have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne')
        push_cast; linarith
      have hs2 : (rmQueryCount F k d : ℝ) ≤ 100 * (2 : ℝ) ^ d * (Nat.choose (d + k) d : ℝ) := by
        have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have h1 : 100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d ≤
            100 * (0.7 : ℝ) * (2 : ℝ) ^ d * (Nat.choose (d + k) d : ℝ) := by
          rw [div_eq_mul_inv, hinv_δ]
          have hle : Real.log ((rmCode F d k).ncard : ℝ) ≤ (Nat.choose (d + k) d : ℝ) * 0.7 :=
            hlog_le.trans (mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _))
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 100))
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
          linarith
        nlinarith
      have hch5 : (Nat.choose (d + 4 * d) d : ℝ) ≤ (2 : ℝ) ^ (5 * d) := by
        have := hchoose_le_two_pow (5 * d) d
        have h5 : d + 4 * d = 5 * d := by omega
        rw [h5]; exact_mod_cast this
      have hb0 : (100 * (2 : ℝ) ^ d) ^ 2 * ((Nat.choose (d +
        4 * d) d : ℝ) ^ 2 / (2 : ℝ) ^ (4 * d)) ≤
          (2 : ℝ) ^ ((8 * d + 14 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have hsq5 : (Nat.choose (d + 4 * d) d : ℝ) ^ 2 ≤ (2 : ℝ) ^ (10 * d) := by
          calc (Nat.choose (d + 4 * d) d : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (5 * d)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hch5 2
            _ = (2 : ℝ) ^ (10 * d) := by rw [← pow_mul]; congr 1; omega
        have h1 : (100 * (2 : ℝ) ^ d) ^ 2 * ((Nat.choose (d +
          4 * d) d : ℝ) ^ 2 / (2 : ℝ) ^ (4 * d)) ≤
            ((2 : ℝ) ^ 14 * (2 : ℝ) ^ (2 * d)) * ((2 : ℝ) ^ (10 * d) / (2 : ℝ) ^ (4 * d)) := by
          refine mul_le_mul ?_ (div_le_div_of_nonneg_right hsq5 (by positivity))
            (by positivity) (by positivity)
          rw [mul_pow, ← pow_mul, show d * 2 = 2 * d by omega]
          have h100 : (100 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 14 := by norm_num
          exact mul_le_mul_of_nonneg_right h100 (by positivity)
        have h2 : ((2 : ℝ) ^ 14 * (2 : ℝ) ^ (2 * d)) * ((2 : ℝ) ^ (10 * d) / (2 : ℝ) ^ (4 * d)) =
            (2 : ℝ) ^ (8 * d + 14) := by
          have h10 : (2 : ℝ) ^ (10 * d) = (2 : ℝ) ^ (6 * d) * (2 : ℝ) ^ (4 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [h10, mul_div_cancel_right₀ _ (by positivity)]
          rw [show ((2 : ℝ) ^ 14 * (2 : ℝ) ^ (2 * d)) * (2 : ℝ) ^ (6 * d) =
              (2 : ℝ) ^ (14 + 2 * d + 6 * d) by rw [pow_add, pow_add]]
          congr 1; omega
        linarith
      rw [hqval] at hit ⊢
      calc
        (rmQueryCount F k d : ℝ) ^ 2 / (2 : ℝ) ^ k
          ≤ (100 * (2 : ℝ) ^ d) ^ 2 * ((Nat.choose (d + k) d : ℝ) ^ 2 / (2 : ℝ) ^ k) := by
            rw [← mul_div_assoc, ← mul_pow]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs2 2)
              (by positivity)
        _ ≤ (100 * (2 : ℝ) ^ d) ^ 2 * (((Nat.choose (d + 4 * d) d : ℝ) ^ 2 / (2 : ℝ) ^ (4 * d)) *
              ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ z) :=
            mul_le_mul_of_nonneg_left hit (by positivity)
        _ = ((100 * (2 : ℝ) ^ d) ^ 2 * ((Nat.choose (d + 4 * d) d : ℝ) ^ 2 / (2 : ℝ) ^ (4 * d))) *
              ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ z := by ring
        _ ≤ (2 : ℝ) ^ ((8 * d + 14 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ z :=
            mul_le_mul_of_nonneg_right hb0 (by positivity)
    · have hq3_nat : 3 ≤ Fintype.card F := by have := card_field_ge_two F; omega
      have hq3 : (3 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq3_nat
      have hch5 : (Nat.choose (d + 4 * d) d : ℝ) ≤ q ^ (5 * d) := by
        have := hchoose_le_two_pow (5 * d) d
        have h5 : d + 4 * d = 5 * d := by omega
        rw [h5]
        calc (Nat.choose (5 * d) d : ℝ) ≤ (2 : ℝ) ^ (5 * d) := by exact_mod_cast this
          _ ≤ q ^ (5 * d) := pow_le_pow_left₀ (by norm_num) hq2 (5 * d)
      have hb0 : (100 * q ^ (d + 1)) ^ 2 * ((Nat.choose (d + 4 * d) d : ℝ) ^ 2 / q ^ (4 * d)) ≤
          q ^ ((8 * d + 14 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have hsq5 : (Nat.choose (d + 4 * d) d : ℝ) ^ 2 ≤ q ^ (10 * d) := by
          calc (Nat.choose (d + 4 * d) d : ℝ) ^ 2 ≤ (q ^ (5 * d)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hch5 2
            _ = q ^ (10 * d) := by rw [← pow_mul]; congr 1; omega
        have h100 : (100 : ℝ) ^ 2 ≤ q ^ 9 := by
          calc (100 : ℝ) ^ 2 ≤ 3 ^ 9 := by norm_num
            _ ≤ q ^ 9 := pow_le_pow_left₀ (by norm_num) hq3 9
        have h1 : (100 * q ^ (d + 1)) ^ 2 * ((Nat.choose (d + 4 * d) d : ℝ) ^ 2 / q ^ (4 * d)) ≤
            (q ^ 9 * q ^ (2 * d + 2)) * (q ^ (10 * d) / q ^ (4 * d)) := by
          refine mul_le_mul ?_ (div_le_div_of_nonneg_right hsq5 (by positivity))
            (by positivity) (by positivity)
          rw [mul_pow, ← pow_mul, show (d + 1) * 2 = 2 * d + 2 by omega]
          exact mul_le_mul_of_nonneg_right h100 (by positivity)
        have h2 : (q ^ 9 * q ^ (2 * d + 2)) * (q ^ (10 * d) / q ^ (4 * d)) = q ^ (8 * d + 11) := by
          have h10 : q ^ (10 * d) = q ^ (6 * d) * q ^ (4 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [h10, mul_div_cancel_right₀ _ (by positivity), ← pow_add, ← pow_add]
          congr 1; omega
        have h3 : q ^ (8 * d + 11) ≤ q ^ (8 * d + 14) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      calc
        (rmQueryCount F k d : ℝ) ^ 2 / q ^ k
          ≤ (100 * q ^ (d + 1)) ^ 2 * ((Nat.choose (d + k) d : ℝ) ^ 2 / q ^ k) := by
            rw [← mul_div_assoc, ← mul_pow]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le' 2)
              (by positivity)
        _ ≤ (100 * q ^ (d + 1)) ^ 2 * (((Nat.choose (d + 4 * d) d : ℝ) ^ 2 / q ^ (4 * d)) *
              (q ^ (-(1 / 3 : ℝ))) ^ z) :=
            mul_le_mul_of_nonneg_left hit (by positivity)
        _ = ((100 * q ^ (d + 1)) ^ 2 * ((Nat.choose (d + 4 * d) d : ℝ) ^ 2 / q ^ (4 * d))) *
              (q ^ (-(1 / 3 : ℝ))) ^ z := by ring
        _ ≤ q ^ ((8 * d + 14 : ℕ) : ℝ) * (q ^ (-(1 / 3 : ℝ))) ^ z :=
            mul_le_mul_of_nonneg_right hb0 (by positivity)
  have hpow_z : (q ^ (-(1 / 3 : ℝ))) ^ z = q ^ (-(z : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; congr 1; ring
  calc
    (rmQueryCount F k d : ℝ) ^ 2 / q ^ k
      ≤ q ^ ((8 * d + 14 : ℕ) : ℝ) * q ^ (-(z : ℝ) / 3) := by rw [← hpow_z]; exact hbase
    _ = q ^ (((8 * d + 14 : ℕ) : ℝ) + -(z : ℝ) / 3) := (Real.rpow_add hqpos _ _).symm
    _ ≤ q ^ (-c) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hzR : (k : ℝ) = 4 * (d : ℝ) + (z : ℝ) := by exact_mod_cast hkz
        push_cast; linarith

/-- Helper bounding `t * Q^2 / q^k ≤ 1 / 5` for the repeated RM semi-sample tester under
`k ≥ 28 * d + 3 * cKM + 3 * max 0 (Real.logb q (max 1 (t / ε^2))) + 150`. -/
private theorem rm_online_hitting_le {k d : ℕ} {cKM ε t : ℝ}
    (hcKM : 0 ≤ cKM) (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t)
    (hk : 28 * (d : ℝ) + 3 * cKM +
      3 * max 0 (Real.logb (Fintype.card F : ℝ) (max 1 (t / ε ^ 2))) + 150 ≤ (k : ℝ)) :
    let s := rmQueryCount F k d
    let R := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
    (((R * s : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k ≤ 1 / 5 := by
  intro s R
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp only [s]; rw [rmQueryCount_eq]; positivity
  set L : ℝ := max 0 (Real.logb q (max 1 (t / ε ^ 2)))
  have hL_nn : 0 ≤ L := le_max_left _ _
  -- `t / ε^2 ≤ q ^ L` and `t ≤ q ^ L` (since `ε ≤ 1`)
  have hte2_le : t / ε ^ 2 ≤ q ^ L := by
    have h1 : t / ε ^ 2 ≤ max 1 (t / ε ^ 2) := le_max_right _ _
    have h2 : max 1 (t / ε ^ 2) = q ^ Real.logb q (max 1 (t / ε ^ 2)) :=
      (Real.rpow_logb hqpos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).symm
    have h3 : q ^ Real.logb q (max 1 (t / ε ^ 2)) ≤ q ^ L :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
    linarith
  have ht_le : t ≤ q ^ L := by
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : t ≤ t / ε ^ 2 := le_div_self ht (by positivity) hε2
    exact h1.trans hte2_le
  -- `R * s ≤ 24 / ε + 385 * s`, so `(R * s)^2 ≤ 1152 / ε^2 + 296450 * s^2`
  have hRs_le : ((R * s : ℕ) : ℝ) ≤ 24 / ε + 385 * (s : ℝ) := by
    have hR_lt : (R : ℝ) < 24 / ((s : ℝ) * ε) + 385 := by
      unfold R
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 / ((s : ℝ) * ε) by positivity)
      push_cast; linarith
    have hmul : ((R * s : ℕ) : ℝ) ≤ (24 / ((s : ℝ) * ε) + 385) * (s : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hR_lt.le hs_pos.le
    have hrew : (24 / ((s : ℝ) * ε) + 385) * (s : ℝ) = 24 / ε + 385 * (s : ℝ) := by
      field_simp
    linarith
  have hRs_sq : ((R * s : ℕ) : ℝ) ^ 2 ≤ 1152 / ε ^ 2 + 296450 * (s : ℝ) ^ 2 := by
    have h1 : ((R * s : ℕ) : ℝ) ^ 2 ≤ (24 / ε + 385 * (s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hRs_le 2
    have h2 : (24 / ε + 385 * (s : ℝ)) ^ 2 ≤ 2 * (24 / ε) ^ 2 + 2 * (385 * (s : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (24 / ε - 385 * (s : ℝ))]
    have h3 : 2 * (24 / ε) ^ 2 + 2 * (385 * (s : ℝ)) ^ 2 = 1152 / ε ^ 2 + 296450 * (s : ℝ) ^ 2 := by
      ring
    linarith
  -- Term 1: `1152 * (t / ε^2) / q^k ≤ 1 / 10` (since `k ≥ L + 14`)
  have hterm1 : (1152 / ε ^ 2) * t / q ^ k ≤ 1 / 10 := by
    have h1 : (1152 / ε ^ 2) * t = 1152 * (t / ε ^ 2) := by ring
    rw [h1]
    have h2 : 1152 * (t / ε ^ 2) / q ^ k ≤ 1152 * q ^ L / q ^ k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hte2_le (by norm_num)) hqk_pos.le
    have hq_exp : q ^ L / q ^ k = q ^ (L - (k : ℝ)) := by
      rw [← Real.rpow_natCast q k, ← Real.rpow_sub hqpos]
    have h3 : q ^ (L - (k : ℝ)) ≤ (2 : ℝ) ^ (-(14 : ℝ)) := by
      have ha : q ^ (L - (k : ℝ)) ≤ q ^ (-(14 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hb : q ^ (-(14 : ℝ)) ≤ (2 : ℝ) ^ (-(14 : ℝ)) := by
        rw [Real.rpow_neg hqpos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq2 (by norm_num))
      exact ha.trans hb
    have h4 : 1152 * (2 : ℝ) ^ (-(14 : ℝ)) ≤ 1 / 10 := by
      rw [Real.rpow_neg (by norm_num), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    calc
      1152 * (t / ε ^ 2) / q ^ k ≤ 1152 * q ^ L / q ^ k := h2
      _ = 1152 * (q ^ L / q ^ k) := by ring
      _ = 1152 * q ^ (L - (k : ℝ)) := by rw [hq_exp]
      _ ≤ 1152 * (2 : ℝ) ^ (-(14 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 1 / 10 := h4
  -- Term 2: `296450 * s^2 * t / q^k ≤ 1 / 10` via `rmQueryCount_sq_div_pow_le` with `c = L + 25`
  have hterm2 : 296450 * (s : ℝ) ^ 2 * t / q ^ k ≤ 1 / 10 := by
    have hsq := rmQueryCount_sq_div_pow_le (F := F) (c := L + 25) (by positivity) (k := k) (d := d)
      (by linarith)
    have h1 : 296450 * (s : ℝ) ^ 2 * t / q ^ k = 296450 * t * ((s : ℝ) ^ 2 / q ^ k) := by ring
    rw [h1]
    have h2 : 296450 * t * ((s : ℝ) ^ 2 / q ^ k) ≤ 296450 * q ^ L * q ^ (-(L + 25)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by norm_num)) hsq (by positivity) (by positivity)
    have h3 : q ^ L * q ^ (-(L + 25)) = q ^ (-(25 : ℝ)) := by
      rw [← Real.rpow_add hqpos]; congr 1; ring
    have h4 : q ^ (-(25 : ℝ)) ≤ (2 : ℝ) ^ (-(25 : ℝ)) := by
      rw [Real.rpow_neg hqpos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq2 (by norm_num))
    have h5 : 296450 * (2 : ℝ) ^ (-(25 : ℝ)) ≤ 1 / 10 := by
      rw [Real.rpow_neg (by norm_num), show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    calc
      296450 * t * ((s : ℝ) ^ 2 / q ^ k)
        ≤ 296450 * q ^ L * q ^ (-(L + 25)) := h2
      _ = 296450 * q ^ (-(25 : ℝ)) := by rw [mul_assoc, h3]
      _ ≤ 296450 * (2 : ℝ) ^ (-(25 : ℝ)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ 1 / 10 := h5
  have hcomb : ((R * s : ℕ) : ℝ) ^ 2 * t / q ^ k ≤
      (1152 / ε ^ 2) * t / q ^ k + 296450 * (s : ℝ) ^ 2 * t / q ^ k := by
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRs_sq ht) hqk_pos.le
  linarith

/-- **Theorem 6.4** (`thm: rm online erasure test`, `main.tex:1423-1452`):
Optimal 1-sided-error online-erasure-resilient tester for $\mathrm{RM}[n, q, d]$ against any
$t$-online budget-managing erasure adversary, using `Q ≤ 24 / ε + 385 * s_k` queries (with
`s_k ≤ 100 * q^{t_{q,d}} * (e * (d + k) / d)^d` for `d ≥ 1`). -/
theorem rm_online_erasure_tester {n k d : ℕ} {cKM ε t : ℝ}
    (hcKM : 0 ≤ cKM) (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t)
    (hk : 28 * (d : ℝ) + 3 * cKM +
      3 * max 0 (Real.logb (Fintype.card F : ℝ) (max 1 (t / ε ^ 2))) + 150 ≤ (k : ℝ))
    (hkn : k ≤ n)
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (rmCode F d m) (testingDim F d)
        (fun δ ↦ (Fintype.card F : ℝ) ^ (-cKM) *
          min 1 ((Fintype.card F : ℝ) ^ testingDim F d * δ))) :
    ∃ (Q : ℕ) (T : RandOnlineTester (Fin n → F) (Option F) Q),
      IsOneSidedOnlineErasureTester T (rmCode F d n) ε t ∧
      (Q : ℝ) ≤ 24 / ε + 385 * (rmQueryCount F k d : ℝ) ∧
      (1 ≤ d → (rmQueryCount F k d : ℝ) ≤
        100 * (Fintype.card F : ℝ) ^ testingDim F d *
          (Real.exp 1 * (1 + (k : ℝ) / (d : ℝ))) ^ d) := by
  set s := rmQueryCount F k d
  set R := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
  have hs1 : 1 ≤ s := by dsimp only [s]; rw [rmQueryCount_eq]; omega
  have hk_rm : 8 * (d : ℝ) + 3 * cKM + 150 ≤ (k : ℝ) := by
    have : 0 ≤ max 0 (Real.logb (Fintype.card F : ℝ) (max 1 (t / ε ^ 2))) := le_max_left _ _
    linarith
  have hrm := semiSample_soundness_rm hcKM hk_rm hkn hLT
  have hhit := rm_online_hitting_le (F := F) hcKM hε hε1 ht hk
  refine ⟨R * s, erasureSemiSampleTester hkn hs1 (rmCode F d n),
    erasureSemiSampleTester_valid hkn hs1 hε ht (fun f hfar ↦ hrm.2.1 f ε hfar) hhit, ?_, ?_⟩
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hR_lt : (R : ℝ) < 24 / ((s : ℝ) * ε) + 385 := by
      unfold R
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 / ((s : ℝ) * ε) by positivity)
      push_cast; linarith
    have hmul : ((R * s : ℕ) : ℝ) ≤ (24 / ((s : ℝ) * ε) + 385) * (s : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hR_lt.le hs_pos.le
    have hrew : (24 / ((s : ℝ) * ε) + 385) * (s : ℝ) = 24 / ε + 385 * (s : ℝ) := by field_simp
    linarith
  · intro hd1
    have hch_symm : Nat.choose (d + k) k = Nat.choose (k + d) d := by
      rw [Nat.add_comm k d]; exact (Nat.choose_symm_add (a := d) (b := k)).symm
    have h1 := rmQueryCount_le_choose (F := F) k d
    rw [hch_symm] at h1
    have h2 := choose_le_exp_div_pow k hd1
    have hrew : Real.exp 1 * ((k : ℝ) + (d : ℝ)) / (d : ℝ) =
        Real.exp 1 * (1 + (k : ℝ) / (d : ℝ)) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    rw [hrew] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Theorem 6.5** (`main.tex:1455-1476`):
Optimal 2-sided-error online-corruption-resilient tester for $\mathrm{RM}[n, q, d]$ against any
$t$-online budget-managing corruption adversary, with the same query complexity bound. -/
theorem rm_online_corruption_tester {n k d : ℕ} {cKM ε t : ℝ}
    (hcKM : 0 ≤ cKM) (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t)
    (hk : 28 * (d : ℝ) + 3 * cKM +
      3 * max 0 (Real.logb (Fintype.card F : ℝ) (max 1 (t / ε ^ 2))) + 150 ≤ (k : ℝ))
    (hkn : k ≤ n)
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (rmCode F d m) (testingDim F d)
        (fun δ ↦ (Fintype.card F : ℝ) ^ (-cKM) *
          min 1 ((Fintype.card F : ℝ) ^ testingDim F d * δ))) :
    ∃ (Q : ℕ) (T : RandOnlineTester (Fin n → F) F Q),
      IsOnlineCorruptionTester T (rmCode F d n) ε t ∧
      (Q : ℝ) ≤ 24 / ε + 385 * (rmQueryCount F k d : ℝ) ∧
      (1 ≤ d → (rmQueryCount F k d : ℝ) ≤
        100 * (Fintype.card F : ℝ) ^ testingDim F d *
          (Real.exp 1 * (1 + (k : ℝ) / (d : ℝ))) ^ d) := by
  set s := rmQueryCount F k d
  set R := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
  have hs1 : 1 ≤ s := by dsimp only [s]; rw [rmQueryCount_eq]; omega
  have hk_rm : 8 * (d : ℝ) + 3 * cKM + 150 ≤ (k : ℝ) := by
    have : 0 ≤ max 0 (Real.logb (Fintype.card F : ℝ) (max 1 (t / ε ^ 2))) := le_max_left _ _
    linarith
  have hrm := semiSample_soundness_rm hcKM hk_rm hkn hLT
  have hhit := rm_online_hitting_le (F := F) hcKM hε hε1 ht hk
  refine ⟨R * s, corruptionSemiSampleTester hkn hs1 (rmCode F d n),
    corruptionSemiSampleTester_valid hkn hs1 hε ht (fun f hfar ↦ hrm.2.1 f ε hfar) hhit, ?_, ?_⟩
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hR_lt : (R : ℝ) < 24 / ((s : ℝ) * ε) + 385 := by
      unfold R
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 / ((s : ℝ) * ε) by positivity)
      push_cast; linarith
    have hmul : ((R * s : ℕ) : ℝ) ≤ (24 / ((s : ℝ) * ε) + 385) * (s : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hR_lt.le hs_pos.le
    have hrew : (24 / ((s : ℝ) * ε) + 385) * (s : ℝ) = 24 / ε + 385 * (s : ℝ) := by field_simp
    linarith
  · intro hd1
    have hch_symm : Nat.choose (d + k) k = Nat.choose (k + d) d := by
      rw [Nat.add_comm k d]; exact (Nat.choose_symm_add (a := d) (b := k)).symm
    have h1 := rmQueryCount_le_choose (F := F) k d
    rw [hch_symm] at h1
    have h2 := choose_le_exp_div_pow k hd1
    have hrew : Real.exp 1 * ((k : ℝ) + (d : ℝ)) / (d : ℝ) =
        Real.exp 1 * (1 + (k : ℝ) / (d : ℝ)) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    rw [hrew] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Unconditional Non-Vacuity Witness for Theorem 6.4**:
For any `n ≥ 190`, `ε = 1 / 4`, and erasure rate `t = 1`, binary degree-1 Reed–Muller code
$\mathrm{RM}[n, 2, 1]$ admits a 1-sided-error online-erasure-resilient tester unconditionally. -/
theorem rm_online_erasure_tester_binary_deg_one {n : ℕ} (hn : 200 ≤ n) :
    ∃ (Q : ℕ) (T : RandOnlineTester (Fin n → ZMod 2) (Option (ZMod 2)) Q),
      IsOneSidedOnlineErasureTester T (rmCode (ZMod 2) 1 n) (1 / 4) 1 := by
  have hlog : Real.logb (Fintype.card (ZMod 2) : ℝ) (max 1 ((1 : ℝ) / (1 / 4 : ℝ) ^ 2)) = 4 := by
    rw [ZMod.card 2]
    norm_num
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  obtain ⟨Q, T, hT, _, _⟩ := rm_online_erasure_tester (F := ZMod 2) (n := n) (k := 200) (d := 1)
    (cKM := 3) (ε := 1 / 4) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hlog]; norm_num) hn (fun m hm _ ↦ rm_binary_deg_one_subspace_test (by omega))
  exact ⟨Q, T, hT⟩

/-- **Unconditional Non-Vacuity Witness for Theorem 6.5**:
For any `n ≥ 200`, `ε = 1 / 4`, and corruption rate `t = 1`, $\mathrm{RM}[n, 2, 1]$ admits a
2-sided-error online-corruption-resilient tester unconditionally. -/
theorem rm_online_corruption_tester_binary_deg_one {n : ℕ} (hn : 200 ≤ n) :
    ∃ (Q : ℕ) (T : RandOnlineTester (Fin n → ZMod 2) (ZMod 2) Q),
      IsOnlineCorruptionTester T (rmCode (ZMod 2) 1 n) (1 / 4) 1 := by
  have hlog : Real.logb (Fintype.card (ZMod 2) : ℝ) (max 1 ((1 : ℝ) / (1 / 4 : ℝ) ^ 2)) = 4 := by
    rw [ZMod.card 2]
    norm_num
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  obtain ⟨Q, T, hT, _, _⟩ := rm_online_corruption_tester (F := ZMod 2) (n := n) (k := 200) (d := 1)
    (cKM := 3) (ε := 1 / 4) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hlog]; norm_num) hn (fun m hm _ ↦ rm_binary_deg_one_subspace_test (by omega))
  exact ⟨Q, T, hT⟩

end RMOnlineTesters

section LiftedOnlineTesters

variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem 6.8** (`thm: lifted t online erasure tester`, `main.tex:1510-1522`):
1-sided-error $t$-online-erasure-resilient tester for a lifted affine-invariant code
$\mathcal{C}_n = \mathcal{C}^{r \nearrow n}$ using $Q \le 24/\varepsilon + 385 Q_k$ queries,
whenever the repetition query budget satisfies `t * (24 / ε + 385 * Q_k)^2 / q^k ≤ 1 / 5` (in
particular whenever `1 / Q_k ≤ ε` and `Q_k^2 * t / q^k ≤ 1 / 10^6`). -/
theorem lifted_online_erasure_tester {r k n : ℕ} {C : Set ((Fin r → F) → F)}
    (hC : IsAffineInvariant C) (hrk : r + 1 ≤ k) (hkn : k ≤ n)
    {cKM : ℝ}
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (liftedCode C m) r
        (fun δ ↦ (Fintype.card F : ℝ) ^ (-cKM) * min 1 ((Fintype.card F : ℝ) ^ r * δ)))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (liftedCode C j))
    (hγ_small :
      let Qk := liftedQueryCount C k δ₀
      let γ := max (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (Qk : ℝ))
        (max (320 * (Fintype.card F : ℝ) ^ cKM * (Qk : ℝ))
          (40 * (Fintype.card F : ℝ) ^ (cKM + r)))
      γ ≤ (Fintype.card F : ℝ) ^ k / 1000)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (ht_bound : (24 / ε + 385 * (liftedQueryCount C k δ₀ : ℝ)) ^ 2 * t /
        (Fintype.card F : ℝ) ^ k ≤ 1 / 5) :
    ∃ (Q : ℕ) (T : RandOnlineTester (Fin n → F) (Option F) Q),
      IsOneSidedOnlineErasureTester T (liftedCode C n) ε t ∧
      (Q : ℝ) ≤ 24 / ε + 385 * (liftedQueryCount C k δ₀ : ℝ) := by
  set Qk := liftedQueryCount C k δ₀
  set R := Nat.ceil (24 / ((Qk : ℝ) * ε)) + 384
  have hQ1 : 1 ≤ Qk := by dsimp only [Qk]; rw [liftedQueryCount_eq]; omega
  have hQ_pos : (0 : ℝ) < (Qk : ℝ) := Nat.cast_pos.mpr hQ1
  have hlifted := semiSample_soundness_lifted hC hrk hkn hLT hδ₀_pos hδ₀ hγ_small
  have hRQ_le : ((R * Qk : ℕ) : ℝ) ≤ 24 / ε + 385 * (Qk : ℝ) := by
    have hR_lt : (R : ℝ) < 24 / ((Qk : ℝ) * ε) + 385 := by
      unfold R
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 / ((Qk : ℝ) * ε) by positivity)
      push_cast; linarith
    have hmul : ((R * Qk : ℕ) : ℝ) ≤ (24 / ((Qk : ℝ) * ε) + 385) * (Qk : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hR_lt.le hQ_pos.le
    have hrew : (24 / ((Qk : ℝ) * ε) + 385) * (Qk : ℝ) = 24 / ε + 385 * (Qk : ℝ) := by field_simp
    linarith
  have hhit : (((R * Qk : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k ≤ 1 / 5 := by
    have hsq : ((R * Qk : ℕ) : ℝ) ^ 2 ≤ (24 / ε + 385 * (Qk : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hRQ_le 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq ht)
      (card_field_pow_pos F k).le).trans ht_bound
  exact ⟨R * Qk, erasureSemiSampleTester hkn hQ1 (liftedCode C n),
    erasureSemiSampleTester_valid hkn hQ1 hε ht (fun f hfar ↦ hlifted.2 f ε hfar) hhit, hRQ_le⟩

/-- **Theorem 6.9** (`thm: lifted t online corruption tester`, `main.tex:1526-1538`):
2-sided-error $t$-online-corruption-resilient tester for a lifted affine-invariant code
$\mathcal{C}_n = \mathcal{C}^{r \nearrow n}$ using $Q \le 24/\varepsilon + 385 Q_k$ queries. -/
theorem lifted_online_corruption_tester {r k n : ℕ} {C : Set ((Fin r → F) → F)}
    (hC : IsAffineInvariant C) (hrk : r + 1 ≤ k) (hkn : k ≤ n)
    {cKM : ℝ}
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (liftedCode C m) r
        (fun δ ↦ (Fintype.card F : ℝ) ^ (-cKM) * min 1 ((Fintype.card F : ℝ) ^ r * δ)))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (liftedCode C j))
    (hγ_small :
      let Qk := liftedQueryCount C k δ₀
      let γ := max (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (Qk : ℝ))
        (max (320 * (Fintype.card F : ℝ) ^ cKM * (Qk : ℝ))
          (40 * (Fintype.card F : ℝ) ^ (cKM + r)))
      γ ≤ (Fintype.card F : ℝ) ^ k / 1000)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (ht_bound : (24 / ε + 385 * (liftedQueryCount C k δ₀ : ℝ)) ^ 2 * t /
        (Fintype.card F : ℝ) ^ k ≤ 1 / 5) :
    ∃ (Q : ℕ) (T : RandOnlineTester (Fin n → F) F Q),
      IsOnlineCorruptionTester T (liftedCode C n) ε t ∧
      (Q : ℝ) ≤ 24 / ε + 385 * (liftedQueryCount C k δ₀ : ℝ) := by
  set Qk := liftedQueryCount C k δ₀
  set R := Nat.ceil (24 / ((Qk : ℝ) * ε)) + 384
  have hQ1 : 1 ≤ Qk := by dsimp only [Qk]; rw [liftedQueryCount_eq]; omega
  have hQ_pos : (0 : ℝ) < (Qk : ℝ) := Nat.cast_pos.mpr hQ1
  have hlifted := semiSample_soundness_lifted hC hrk hkn hLT hδ₀_pos hδ₀ hγ_small
  have hRQ_le : ((R * Qk : ℕ) : ℝ) ≤ 24 / ε + 385 * (Qk : ℝ) := by
    have hR_lt : (R : ℝ) < 24 / ((Qk : ℝ) * ε) + 385 := by
      unfold R
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 / ((Qk : ℝ) * ε) by positivity)
      push_cast; linarith
    have hmul : ((R * Qk : ℕ) : ℝ) ≤ (24 / ((Qk : ℝ) * ε) + 385) * (Qk : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hR_lt.le hQ_pos.le
    have hrew : (24 / ((Qk : ℝ) * ε) + 385) * (Qk : ℝ) = 24 / ε + 385 * (Qk : ℝ) := by field_simp
    linarith
  have hhit : (((R * Qk : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k ≤ 1 / 5 := by
    have hsq : ((R * Qk : ℕ) : ℝ) ^ 2 ≤ (24 / ε + 385 * (Qk : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hRQ_le 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq ht)
      (card_field_pow_pos F k).le).trans ht_bound
  exact ⟨R * Qk, corruptionSemiSampleTester hkn hQ1 (liftedCode C n),
    corruptionSemiSampleTester_valid hkn hQ1 hε ht (fun f hfar ↦ hlifted.2 f ε hfar) hhit, hRQ_le⟩

end LiftedOnlineTesters

end Papers.arxiv_2605_22813
