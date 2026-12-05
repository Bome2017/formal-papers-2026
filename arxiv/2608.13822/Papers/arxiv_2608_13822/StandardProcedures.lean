module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_13822.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Comparison to Standard Procedures for "Sharp Minimax Theory for Randomized Experiments"

Formalization of Section 4 (`sec:comparison_to_standard_methods`) and the supporting finite-sample
risk calculations and asymptotic expansions in Appendices C and D of `arXiv:2608.13822`:
- `binomialInverseMoment_eq_harmonic_sum`, `binomialInverseMoment_reindexed`, and
  `binomialInverseMoment_asymptotics` (`lemma:binomial_inverse_moment`);
- CRE support size, coincidence of `DIM`, `cHT`, and `HT` on balanced assignments, exact finite-
  population variance decompositions (`experimentRisk_cre_dim`, `experimentRisk_bre_dim`,
  `experimentRisk_bre_ht`, `experimentRisk_bre_cht`), and maximum binary risks
  (`prop:maximum_risks`);
- Admissibility of `(CRE, DIM)` and `(BRE, cHT)` and dominance of `(CRE, DIM)` over `(BRE, DIM)`
  and `(BRE, HT)` (`thm:admissibility_of_procedures`).

## Source correspondence

* `main.tex`:
  - Section 4 (`sec:comparison_to_standard_methods`), lines 265–293;
  - Appendix C (`Proofs for Section 4`), lines 934–1043;
  - Appendix D (`lemma:binomial_inverse_moment`), lines 1084–1113.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_13822

/-! ### Part 1: Binomial Inverse Moment Asymptotics -/

private lemma two_zpow_one_sub (n : ℤ) : (2 : ℝ) ^ (1 - n) = (2 : ℝ) ^ (-n) * 2 := by
  rw [sub_eq_neg_add, zpow_add₀ (by norm_num), zpow_one]

private lemma sum_Ioo_choose {n : ℕ} (hn2 : 2 ≤ n) :
    ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℝ) = (2 : ℝ) ^ n - 2 := by
  have hpart : Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hsum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hpart, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at hsum; linarith

private def binomInvPartialSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) / (j : ℝ)

private lemma binomInvPartialSum_succ (n : ℕ) :
    binomInvPartialSum (n + 1) - binomInvPartialSum n =
      ((2 : ℝ) ^ (n + 1) - 1) / ((n : ℝ) + 1) := by
  have h1 : 1 ≤ n + 1 := by omega
  have hsub : binomInvPartialSum (n + 1) - binomInvPartialSum n =
      ∑ j ∈ Finset.Icc 1 (n + 1), (n.choose (j - 1) : ℝ) / (j : ℝ) := by
    simp only [binomInvPartialSum, Finset.sum_Icc_succ_top h1]
    rw [Nat.choose_self, Nat.add_sub_cancel, Nat.choose_self, add_sub_right_comm,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpas : (n + 1).choose j = n.choose (j - 1) + n.choose j := by
      simpa [Nat.add_sub_cancel] using Nat.choose_eq_choose_pred_add (n := n + 1) (k := j)
        (by omega) (Finset.mem_Icc.mp hj).1
    rw [hpas, Nat.cast_add, add_div]; ring
  have hterm : ∑ j ∈ Finset.Icc 1 (n + 1), (n.choose (j - 1) : ℝ) / (j : ℝ) =
      (∑ j ∈ Finset.Icc 1 (n + 1), ((n + 1).choose j : ℝ)) / ((n : ℝ) + 1) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hmul : ((n : ℝ) + 1) * (n.choose (j - 1) : ℝ) = ((n + 1).choose j : ℝ) * (j : ℝ) := by
      exact_mod_cast show (n + 1) * n.choose (j - 1) = (n + 1).choose j * j by
        have ha := Nat.choose_mul_succ_eq n (j - 1)
        have hb := Nat.choose_succ_right_eq (n + 1) (j - 1)
        rw [show j - 1 + 1 = j by omega] at hb; linarith
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega)) (by positivity)]; linarith
  have hsplit :
      (1 : ℝ) + ∑ j ∈ Finset.Icc 1 (n + 1), ((n + 1).choose j : ℝ) = (2 : ℝ) ^ (n + 1) := by
    have h0 : ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) = (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.sum_range_choose (n + 1)
    rw [show Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one] at h0
    exact h0
  rw [hsub, hterm, show ∑ j ∈ Finset.Icc 1 (n + 1), ((n + 1).choose j : ℝ) =
    (2 : ℝ) ^ (n + 1) - 1 by linarith]

private lemma binomInvPartialSum_eq (n : ℕ) :
    binomInvPartialSum n = ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1) / (k : ℝ) := by
  induction n with
  | zero => simp [binomInvPartialSum]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih]
    have hs := binomInvPartialSum_succ n; push_cast at hs ⊢; linarith

/-- Exact representation of `binomialInverseMoment n` in terms of `∑_{k=1}^n (2^k - 1) / k`. -/
theorem binomialInverseMoment_eq_harmonic_sum {n : ℕ} (hn : 1 ≤ n) :
    binomialInverseMoment n = (2 : ℝ) ^ (-(n : ℤ)) *
        (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1) / (k : ℝ) - 1 / (n : ℝ)) := by
  rw [binomialInverseMoment_def]
  have hioo : Finset.Ioo 0 n = Finset.Icc 1 (n - 1) := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  have hsum_split : binomInvPartialSum n =
      (∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℝ) / (k : ℝ)) + 1 / (n : ℝ) := by
    rw [binomInvPartialSum, ← show n - 1 + 1 = n by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1), show n - 1 + 1 = n by omega,
      ← hioo, Nat.choose_self, Nat.cast_one]
  rw [show ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) / (k : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℝ) / (k : ℝ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← binomInvPartialSum_eq n, hsum_split]; ring

/-- Reindexed representation of `binomialInverseMoment n` isolating the geometric weights `2^{-l}`
and the harmonic-number remainder. -/
theorem binomialInverseMoment_reindexed {n : ℕ} (hn : 1 ≤ n) :
    binomialInverseMoment n =
      ∑ l ∈ Finset.range n, (2 : ℝ) ^ (-(l : ℤ)) / ((n - l : ℕ) : ℝ) -
        (2 : ℝ) ^ (-(n : ℤ)) * ((∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)) + 1 / (n : ℝ)) := by
  rw [binomialInverseMoment_eq_harmonic_sum hn]
  have hsplit : ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1) / (k : ℝ) =
      (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ)) - ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_div _ _ _
  have hbij : (2 : ℝ) ^ (-(n : ℤ)) * ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ) =
      ∑ l ∈ Finset.range n, (2 : ℝ) ^ (-(l : ℤ)) / ((n - l : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).1; omega))
      (fun _ hk₁ _ hk₂ h ↦ by have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun l hl ↦ ⟨n - l, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hl; omega,
        by omega⟩, by have := Finset.mem_range.mp hl; omega⟩)
      fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        rw [show (n - (n - k) : ℕ) = k by omega, mul_div_assoc', ← zpow_natCast (2 : ℝ) k,
          ← zpow_add₀ (by norm_num)]; congr 2; omega
  rw [hsplit]; linarith [hbij]

private lemma two_zpow_neg_succ (m : ℕ) :
    (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * 2 := by
  rw [show (-(m : ℤ)) = -((m + 1 : ℕ) : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]

private lemma sum_range_two_zpow_neg (m : ℕ) :
    ∑ l ∈ Finset.range m, (2 : ℝ) ^ (-(l : ℤ)) = 2 - (2 : ℝ) ^ (-(m : ℤ)) * 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, two_zpow_neg_succ m]; ring

private lemma sum_range_mul_two_zpow_neg (m : ℕ) :
    ∑ l ∈ Finset.range m, (l : ℝ) * (2 : ℝ) ^ (-(l : ℤ)) =
      2 - (2 : ℝ) ^ (-(m : ℤ)) * (2 + 2 * (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, two_zpow_neg_succ m]; push_cast; ring

private lemma pow_four_le_mul_two_pow (m : ℕ) : (m : ℝ) ^ 4 ≤ 25 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 16
    · interval_cases m <;> norm_num
    · have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
      have h1 : ((m : ℝ) + 1) ^ 4 ≤ ((17 / 16 : ℝ) * (m : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h3 : ((17 / 16 : ℝ) * (m : ℝ)) ^ 4 ≤ 2 * (m : ℝ) ^ 4 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      push_cast; rw [pow_succ (2 : ℝ) m]; linarith

private lemma sq_mul_two_zpow_neg_le (l : ℕ) :
    (l : ℝ) ^ 2 * (2 : ℝ) ^ (-(l : ℤ)) ≤ 4 * (3 / 4 : ℝ) ^ l := by
  have hpow : (l : ℝ) ^ 2 ≤ 4 * (3 / 2 : ℝ) ^ l := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      by_cases hl : l < 5
      · interval_cases l <;> norm_num
      · have hl5 : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.le_of_not_lt hl
        have h1 : ((l : ℝ) + 1) ^ 2 ≤ ((6 / 5 : ℝ) * (l : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h3 : ((6 / 5 : ℝ) * (l : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) * (l : ℝ) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        push_cast; rw [pow_succ (3 / 2 : ℝ) l]; linarith
  rw [zpow_neg, zpow_natCast, inv_eq_one_div]
  calc (l : ℝ) ^ 2 * (1 / (2 : ℝ) ^ l) = (l : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ l := by rw [one_div_pow]
    _ ≤ (4 * (3 / 2 : ℝ) ^ l) * ((1 : ℝ) / 2) ^ l := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 4 * (3 / 4 : ℝ) ^ l := by rw [mul_assoc, ← mul_pow]; norm_num

private lemma tail_two_zpow_bound {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (2 : ℝ) ^ (-((n / 2 : ℕ) : ℤ)) ≤ 2025 * (n : ℝ) ^ (-3 : ℤ) := by
  set m := n / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
  have hn4 : (n : ℝ) ^ 4 ≤ 2025 * (2 : ℝ) ^ m := by
    calc (n : ℝ) ^ 4 ≤ (3 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ hn_pos.le h3m 4
      _ ≤ 81 * (25 * (2 : ℝ) ^ m) := by linarith [pow_four_le_mul_two_pow m]
      _ = 2025 * (2 : ℝ) ^ m := by ring
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring]

/-- Second-order asymptotic expansion `a_n = 2/n + 2/n^2 + O(n^{-3})`. -/
theorem binomialInverseMoment_asymptotics :
    (fun n : ℕ ↦ binomialInverseMoment n - (2 / (n : ℝ) + 2 / (n : ℝ) ^ 2)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨15000, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  set m := n / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  let t₁ : ℝ := ∑ l ∈ Finset.range m,
    (2 : ℝ) ^ (-(l : ℤ)) * (l : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n - l : ℕ) : ℝ))
  let t₂ : ℝ := ∑ l ∈ Finset.Ico m n, (2 : ℝ) ^ (-(l : ℤ)) / ((n - l : ℕ) : ℝ)
  let t₃ : ℝ := (2 : ℝ) ^ (-(n : ℤ)) * ((∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)) + 1 / (n : ℝ))
  let t₄ : ℝ := (2 : ℝ) ^ (-(m : ℤ)) * 2 / (n : ℝ)
  let t₅ : ℝ := (2 : ℝ) ^ (-(m : ℤ)) * (2 + 2 * (m : ℝ)) / (n : ℝ) ^ 2
  have hdiff_id : binomialInverseMoment n - (2 / (n : ℝ) + 2 / (n : ℝ) ^ 2) =
      t₁ + t₂ - t₃ - t₄ - t₅ := by
    rw [binomialInverseMoment_reindexed (by omega : 1 ≤ n),
      ← Finset.sum_range_add_sum_Ico _ (Nat.div_le_self n 2)]
    have h2n : 2 / (n : ℝ) = (∑ l ∈ Finset.range m, (2 : ℝ) ^ (-(l : ℤ)) / (n : ℝ)) + t₄ := by
      rw [← Finset.sum_div, sum_range_two_zpow_neg m]; dsimp [t₄]; ring
    have h2n2 : 2 / (n : ℝ) ^ 2 =
        (∑ l ∈ Finset.range m, (l : ℝ) * (2 : ℝ) ^ (-(l : ℤ)) / (n : ℝ) ^ 2) + t₅ := by
      rw [← Finset.sum_div, sum_range_mul_two_zpow_neg m]; dsimp [t₅]; ring
    have hmain : (∑ l ∈ Finset.range m, (2 : ℝ) ^ (-(l : ℤ)) / ((n - l : ℕ) : ℝ)) -
          (∑ l ∈ Finset.range m, (2 : ℝ) ^ (-(l : ℤ)) / (n : ℝ)) -
          (∑ l ∈ Finset.range m, (l : ℝ) * (2 : ℝ) ^ (-(l : ℤ)) / (n : ℝ) ^ 2) = t₁ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_; have := Finset.mem_range.mp hl
      have hnl_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - l)
      field_simp [hn_pos.ne', hnl_pos.ne']; rw [Nat.cast_sub (by omega : l ≤ n)]; ring
    dsimp only [t₂, t₃] at *; linarith [h2n, h2n2, hmain]
  have hb1 : t₁ ≤ 32 * (n : ℝ) ^ (-3 : ℤ) := by
    have hle : t₁ ≤
        (2 / (n : ℝ) ^ 3) * ∑ l ∈ Finset.range m, (l : ℝ) ^ 2 * (2 : ℝ) ^ (-(l : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
      have := Finset.mem_range.mp hl
      have hnl_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - l)
      have hnl_half : (n : ℝ) ≤ 2 * ((n - l : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n - l))
      have hinv : ((n : ℝ) ^ 2 * ((n - l : ℕ) : ℝ))⁻¹ ≤ 2 / (n : ℝ) ^ 3 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (pow_pos hn_pos 2) hnl_pos) (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      rw [div_eq_mul_inv, show (2 / (n : ℝ) ^ 3) * ((l : ℝ) ^ 2 * (2 : ℝ) ^ (-(l : ℤ))) =
          ((2 : ℝ) ^ (-(l : ℤ)) * (l : ℝ) ^ 2) * (2 / (n : ℝ) ^ 3) by ring]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have hgeom : ∑ l ∈ Finset.range m, (3 / 4 : ℝ) ^ l ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) m, div_le_iff_of_neg (by norm_num)]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) m]
    have hsum16 : ∑ l ∈ Finset.range m, (l : ℝ) ^ 2 * (2 : ℝ) ^ (-(l : ℤ)) ≤ 16 :=
      (Finset.sum_le_sum fun l _ ↦ sq_mul_two_zpow_neg_le l).trans <| by
        rw [← Finset.mul_sum]; linarith
    calc t₁ ≤ (2 / (n : ℝ) ^ 3) * 16 := hle.trans (mul_le_mul_of_nonneg_left hsum16 (by positivity))
      _ = 32 * (n : ℝ) ^ (-3 : ℤ) := by rw [zpow_neg, zpow_ofNat]; ring
  have hm_tail := tail_two_zpow_bound hn
  have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hb2 : t₂ ≤ (n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
    (Finset.sum_le_sum fun l hl ↦ by
      have ⟨hl1, hl2⟩ := Finset.mem_Ico.mp hl
      have hnl1 : (1 : ℝ) ≤ ((n - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - l)
      exact (div_le_self (by positivity) hnl1).trans
        (zpow_le_zpow_right₀ (by norm_num) (Int.neg_le_neg (Int.ofNat_le.mpr hl1)))).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - m ≤ n)) hm_pos.le
  have hb3 : t₃ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    have hharm : ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun k hk ↦ div_le_one_of_le₀
        (by exact_mod_cast (Finset.mem_Icc.mp hk).1) (by positivity)).trans (by simp [Nat.card_Icc])
    have h2nm : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (Int.neg_le_neg (Int.ofNat_le.mpr (Nat.div_le_self n 2)))
    calc t₃ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ((n : ℝ) + (n : ℝ)) :=
          mul_le_mul h2nm (add_le_add hharm ((div_le_one_of_le₀ h1le hn_pos.le).trans h1le))
            (by positivity) hm_pos.le
      _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by ring
  have hb4 : t₄ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
    (div_le_self (by positivity) h1le).trans <| by nlinarith [hm_pos, h1le]
  have hb5 : t₅ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    have hm2 : 2 + 2 * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 + 2 * m ≤ 2 * n)
    have hn3 : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ 2 := by nlinarith [h1le]
    rw [show t₅ = (2 : ℝ) ^ (-(m : ℤ)) * (2 + 2 * (m : ℝ)) / (n : ℝ) ^ 2 from rfl,
      div_le_iff₀ (pow_pos hn_pos 2)]
    nlinarith [hm_pos, hm2, hn3]
  have ht1 : 0 ≤ t₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have ht2 : 0 ≤ t₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have ht345 : 0 ≤ t₃ ∧ 0 ≤ t₄ ∧ 0 ≤ t₅ := ⟨by positivity, by positivity, by positivity⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hdiff_id, abs_le]
  constructor <;> linarith

/-! ### Part 2: CRE Support, Finite-Population Variance Decomposition, and Maximum Risks -/

private lemma even_half_cast {n : ℕ} (hne : Even n) : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  rcases hne with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring

private lemma even_sub_half_cast {n : ℕ} (hne : Even n) : ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  rw [Nat.cast_sub (Nat.div_le_self n 2), even_half_cast hne]; ring

private def srsSupport (n n1 : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun a ↦ (Finset.univ.filter fun i ↦ a i).card = n1

private def srsEquivPowerset (n n1 : ℕ) :
    srsSupport n n1 ≃ Finset.powersetCard n1 (Finset.univ : Finset (Fin n)) where
  toFun a := ⟨Finset.univ.filter fun i ↦ a.1 i,
    Finset.mem_powersetCard_univ.mpr (by simpa [srsSupport] using a.2)⟩
  invFun s := ⟨fun i ↦ decide (i ∈ s.1), by
    simpa [srsSupport] using (Finset.mem_powersetCard_univ.mp s.2)⟩
  left_inv a := Subtype.ext <| funext fun i ↦ by simp
  right_inv s := Subtype.ext <| by ext i; simp

private lemma srsSupport_card (n n1 : ℕ) : (srsSupport n n1).card = n.choose n1 := by
  simpa [Finset.card_powersetCard, Finset.card_fin] using Fintype.card_congr (srsEquivPowerset n n1)

private lemma card_fin_filter_lt_half (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2).card = n / 2 :=
  (Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      by simp [Finset.mem_range.mp hk], rfl⟩).trans (Finset.card_range _)

/-- For every `n`, the support of balanced complete randomization is nonempty. -/
theorem creSupport_nonempty (n : ℕ) : (creSupport n).Nonempty := by
  refine ⟨fun i ↦ decide (i.1 < n / 2), ?_⟩
  rw [creSupport_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (Finset.univ.filter fun i : Fin n ↦ decide (i.1 < n / 2) = true) =
      Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2 by ext i; simp, card_fin_filter_lt_half]

/-- Exact cardinality `n.choose (n / 2)` of the CRE support. -/
theorem creSupport_card (n : ℕ) : (creSupport n).card = n.choose (n / 2) := by
  rw [show creSupport n = srsSupport n (n / 2) by rw [creSupport_def]; rfl, srsSupport_card]

private lemma card_filter_not {n : ℕ} (a : Fin n → Bool) :
    (Finset.univ.filter fun i ↦ !a i).card + (Finset.univ.filter fun i ↦ a i).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ !a i)
      (Finset.univ.filter fun i ↦ a i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h2] at h1
  rw [← Finset.card_union_of_disjoint hdisj,
    show (Finset.univ.filter fun i : Fin n ↦ !a i) ∪ (Finset.univ.filter fun i ↦ a i) =
      Finset.univ by ext i; cases a i <;> simp, Finset.card_fin]

/-- Under a balanced `CRE` assignment, `dimEstimator` equals `htEstimator`. -/
theorem dimEstimator_eq_htEstimator_of_mem_creSupport {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    {a : Fin n → Bool} (ha : a ∈ creSupport n) (y : Fin n → ℝ) :
    dimEstimator a y = htEstimator a y := by
  rw [creSupport_def] at ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [dimEstimator_def, htEstimator_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ha, even_half_cast hne, even_sub_half_cast hne, ← sub_div]
  congr 1; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases a i <;> simp

/-- Under a balanced `CRE` assignment, `chtEstimator` equals `htEstimator`. -/
theorem chtEstimator_eq_htEstimator_of_mem_creSupport {n : ℕ} (hne : Even n)
    {a : Fin n → Bool} (ha : a ∈ creSupport n) (y : Fin n → ℝ) :
    chtEstimator a y = htEstimator a y := by
  rw [creSupport_def] at ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [chtEstimator_def, htEstimator_def]; congr 1
  have hdecomp : (∑ i : Fin n, if a i then y i - 1 / 2 else -(y i - 1 / 2)) =
      (∑ i : Fin n, if a i then y i else -y i) +
        ∑ i : Fin n, (1 / 2 - if a i then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases a i <;> · simp; ring
  have hzero : ∑ i : Fin n, (1 / 2 - if a i then (1 : ℝ) else 0) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_boole, ha, even_half_cast hne]; ring
  rw [hdecomp, hzero, add_zero]

/-- Under a balanced `CRE` assignment, `dimEstimator` equals `chtEstimator`. -/
theorem dimEstimator_eq_chtEstimator_of_mem_creSupport {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    {a : Fin n → Bool} (ha : a ∈ creSupport n) (y : Fin n → ℝ) :
    dimEstimator a y = chtEstimator a y :=
  (dimEstimator_eq_htEstimator_of_mem_creSupport hn2 hne ha y).trans
    (chtEstimator_eq_htEstimator_of_mem_creSupport hne ha y).symm

/-- Finite-population sample variance `S_x^2 = (1 / (n - 1)) ∑_i (x_i - x̄)^2`. -/
def finPopVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / n) ^ 2) / ((n : ℝ) - 1)

/-- Definitional unfolding of `finPopVar`. -/
lemma finPopVar_def {n : ℕ} (x : Fin n → ℝ) :
    finPopVar x = (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / n) ^ 2) / ((n : ℝ) - 1) := by
  simp only [finPopVar]

/-- Evaluation of `finPopVar`. -/
@[simp]
lemma finPopVar_apply {n : ℕ} (x : Fin n → ℝ) :
    finPopVar x = (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / n) ^ 2) / ((n : ℝ) - 1) := by
  simp only [finPopVar]

/-- Finite-population sample variance `S_1^2` of treated potential outcomes `Y_i(1)`. -/
def treatedPopVar {n : ℕ} (P : PotentialOutcomes n) : ℝ := finPopVar fun i ↦ (P i).1

/-- Definitional unfolding of `treatedPopVar`. -/
lemma treatedPopVar_def {n : ℕ} (P : PotentialOutcomes n) :
    treatedPopVar P = finPopVar fun i ↦ (P i).1 := by simp only [treatedPopVar]

/-- Finite-population sample variance `S_0^2` of control potential outcomes `Y_i(0)`. -/
def controlPopVar {n : ℕ} (P : PotentialOutcomes n) : ℝ := finPopVar fun i ↦ (P i).2

/-- Definitional unfolding of `controlPopVar`. -/
lemma controlPopVar_def {n : ℕ} (P : PotentialOutcomes n) :
    controlPopVar P = finPopVar fun i ↦ (P i).2 := by simp only [controlPopVar]

/-- Finite-population sample variance `S_τ^2` of unit-level treatment effects `Y_i(1) - Y_i(0)`. -/
def itePopVar {n : ℕ} (P : PotentialOutcomes n) : ℝ := finPopVar fun i ↦ (P i).1 - (P i).2

/-- Definitional unfolding of `itePopVar`. -/
lemma itePopVar_def {n : ℕ} (P : PotentialOutcomes n) :
    itePopVar P = finPopVar fun i ↦ (P i).1 - (P i).2 := by simp only [itePopVar]

private lemma finPopVar_nonneg {n : ℕ} (hn2 : 2 ≤ n) (x : Fin n → ℝ) : 0 ≤ finPopVar x := by
  rw [finPopVar_def]; have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith)

private lemma finPopVar_le_of_mem_Icc {n : ℕ} (hn2 : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) :
    finPopVar x ≤ (n : ℝ) / ((n : ℝ) - 1) * (((∑ j : Fin n, x j) / n) *
      (1 - (∑ j : Fin n, x j) / n)) := by
  rw [finPopVar_def]; set μ := (∑ j : Fin n, x j) / (n : ℝ) with hμ_def
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsum : ∑ i : Fin n, x i = (n : ℝ) * μ := by rw [hμ_def]; field_simp [hn_pos.ne']
  have hsum_sq : ∑ i : Fin n, (x i - μ) ^ 2 = (∑ i : Fin n, x i ^ 2) - (n : ℝ) * μ ^ 2 := by
    simp_rw [show ∀ i, (x i - μ) ^ 2 = x i ^ 2 - (2 * μ) * x i + μ ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hsum]; ring
  have hle_sum : ∑ i : Fin n, x i ^ 2 ≤ ∑ i : Fin n, x i :=
    Finset.sum_le_sum fun i _ ↦ by rcases hx i with ⟨_, _⟩; nlinarith
  rw [hsum_sq, div_le_iff₀ hn1_pos]
  refine (sub_le_sub_right hle_sum _).trans_eq ?_; rw [hsum]; field_simp [hn1_pos.ne']

private lemma finPopVar_le_quarter_of_mem_Icc {n : ℕ} (hn2 : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) :
    finPopVar x ≤ (n : ℝ) / (4 * ((n : ℝ) - 1)) := by
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set μ := (∑ j : Fin n, x j) / (n : ℝ)
  refine (finPopVar_le_of_mem_Icc hn2 x hx).trans <|
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (μ - 1 / 2)] : μ * (1 - μ) ≤ 1 / 4)
      (div_nonneg (by linarith) hn1_pos.le)).trans_eq (by field_simp [hn1_pos.ne'])

private lemma sum_weighted_sq {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (f : α → β → ℝ) :
    ∑ a : α, w a * (∑ i : β, f a i) ^ 2 =
      ∑ i : β, ∑ j : β, ∑ a : α, w a * (f a i * f a j) := by
  have h1 : ∀ a : α, w a * (∑ i : β, f a i) ^ 2 =
      ∑ i : β, ∑ j : β, w a * (f a i * f a j) := fun a ↦ by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma perm_mem_srsSupport {n n1 : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool) :
    (fun k ↦ a (σ k)) ∈ srsSupport n n1 ↔ a ∈ srsSupport n n1 := by
  simp only [srsSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_filter]
  rw [Equiv.sum_comp σ (fun y : Fin n ↦ if a y = true then (1 : ℕ) else 0)]

private def bilinearMoment {n : ℕ} (w : (Fin n → Bool) → ℝ) (g : Bool → ℝ) (i j : Fin n) : ℝ :=
  ∑ a : Fin n → Bool, w a * (g (a i) * g (a j))

private lemma perm_invariant_bilinear_const {n : ℕ} (w : (Fin n → Bool) → ℝ)
    (hw : ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool), w (fun k ↦ a (σ k)) = w a)
    (g : Bool → ℝ) :
    (∀ i₁ i₂ : Fin n, bilinearMoment w g i₁ i₁ = bilinearMoment w g i₂ i₂) ∧
      (∀ {i₁ j₁ i₂ j₂ : Fin n}, i₁ ≠ j₁ → i₂ ≠ j₂ →
        bilinearMoment w g i₁ j₁ = bilinearMoment w g i₂ j₂) := by
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) (k l : Fin n),
      bilinearMoment w g (σ k) (σ l) = bilinearMoment w g k l := fun σ k l ↦ by
    let permA : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun a x ↦ a (σ x), invFun := fun a x ↦ a (σ.symm x),
        left_inv := fun a ↦ funext fun x ↦ by simp, right_inv := fun a ↦ funext fun x ↦ by simp }
    calc bilinearMoment w g (σ k) (σ l)
        = ∑ a : Fin n → Bool, w (permA a) * (g (permA a k) * g (permA a l)) :=
          Finset.sum_congr rfl fun a _ ↦ by simp only [permA, Equiv.coe_fn_mk, hw σ a]
      _ = bilinearMoment w g k l := Equiv.sum_comp permA fun a ↦ w a * (g (a k) * g (a l))
  refine ⟨fun i₁ i₂ ↦ ?_, fun {i₁ j₁ i₂ j₂} h1 h2 ↦ ?_⟩
  · have h := hperm (Equiv.swap i₁ i₂) i₁ i₁; rw [Equiv.swap_apply_left] at h; exact h.symm
  · let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j₁) j₂
    have hi₁ : σ₁ i₁ = i₂ := Equiv.swap_apply_left i₁ i₂
    have hj₁ : σ₁ j₁ ≠ i₂ := fun h ↦ h1 (σ₁.injective (hi₁.trans h.symm))
    rw [← show σ₂ (σ₁ i₁) = i₂ by rw [hi₁]; exact Equiv.swap_apply_of_ne_of_ne hj₁.symm h2,
      ← show σ₂ (σ₁ j₁) = j₂ from Equiv.swap_apply_left (σ₁ j₁) j₂, hperm σ₂, hperm σ₁]

private lemma sum_srsSupport_sq_centered {n n1 : ℕ} (hn1 : 1 ≤ n1) (hln : n1 < n)
    (w : Fin n → ℝ) (hw : ∑ i : Fin n, w i = 0) :
    ∑ a ∈ srsSupport n n1, (∑ i : Fin n, (if a i then (1 : ℝ) else 0) * w i) ^ 2 =
      (n.choose n1 : ℝ) * ((n1 : ℝ) * ((n - n1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, w i ^ 2 := by
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  let wt : (Fin n → Bool) → ℝ := fun a ↦ if a ∈ srsSupport n n1 then 1 else 0
  have hwt : ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool), wt (fun k ↦ a (σ k)) = wt a :=
    fun σ a ↦ by simp only [wt, perm_mem_srsSupport]
  rcases perm_invariant_bilinear_const wt hwt ind with ⟨hdiag, hoff⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let j₀ : Fin n := ⟨1, by omega⟩
  have hij0 : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  set c1 : ℝ := bilinearMoment wt ind i₀ i₀; set c2 : ℝ := bilinearMoment wt ind i₀ j₀
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsum_wt : ∀ f : (Fin n → Bool) → ℝ,
      ∑ a : Fin n → Bool, wt a * f a = ∑ a ∈ srsSupport n n1, f a := fun f ↦ by
    simp only [wt, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hind_sum : ∀ a ∈ srsSupport n n1, ∑ i : Fin n, ind (a i) = (n1 : ℝ) := fun a ha ↦ by
    simp only [srsSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [show (∑ i : Fin n, ind (a i)) = ((Finset.univ.filter fun i ↦ a i).card : ℝ) by
      simp [ind, Finset.sum_boole], ha]
  have hc1 : (n : ℝ) * c1 = (n.choose n1 : ℝ) * (n1 : ℝ) := by
    have h1 : ∑ i : Fin n, bilinearMoment wt ind i i = (n : ℝ) * c1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hdiag i i₀, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, bilinearMoment wt ind i i = (n.choose n1 : ℝ) * (n1 : ℝ) := by
      dsimp only [bilinearMoment]; rw [Finset.sum_comm]
      have hsq : ∀ a : Fin n → Bool,
          ∑ i : Fin n, wt a * (ind (a i) * ind (a i)) = wt a * ∑ i : Fin n, ind (a i) := fun a ↦ by
        rw [← Finset.mul_sum]; refine congrArg (wt a * ·) ?_
        exact Finset.sum_congr rfl fun i _ ↦ by cases a i <;> simp [ind]
      simp_rw [hsq, hsum_wt, Finset.sum_congr rfl hind_sum, Finset.sum_const, srsSupport_card,
        nsmul_eq_mul]
    linarith
  have hquad_form : ∀ v : Fin n → ℝ,
      ∑ a ∈ srsSupport n n1, (∑ i : Fin n, ind (a i) * v i) ^ 2 =
        (c1 - c2) * ∑ i : Fin n, v i ^ 2 + c2 * (∑ i : Fin n, v i) ^ 2 := fun v ↦ by
    rw [← hsum_wt, sum_weighted_sq]
    have ht : ∀ i j : Fin n, ∑ a : Fin n → Bool, wt a * (ind (a i) * v i * (ind (a j) * v j)) =
        (if j = i then (c1 - c2) * v i ^ 2 else 0) + c2 * v i * v j := fun i j ↦ by
      have hm : ∑ a : Fin n → Bool, wt a * (ind (a i) * v i * (ind (a j) * v j)) =
          bilinearMoment wt ind i j * (v i * v j) := by
        dsimp only [bilinearMoment]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hm]; by_cases hji : j = i
      · simp only [hji, ite_true, hdiag i i₀, c1]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), hoff (Ne.symm hji) hij0]; ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [← Finset.mul_sum]; ring
  have htot : (n : ℝ) * c1 + (n : ℝ) * ((n : ℝ) - 1) * c2 = (n.choose n1 : ℝ) * (n1 : ℝ) ^ 2 := by
    have h1 := hquad_form (fun _ ↦ 1)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hind_sum a ha], Finset.sum_const,
      srsSupport_card, nsmul_eq_mul] at h1
    linarith
  have hdiff : c1 - c2 =
      (n.choose n1 : ℝ) * ((n1 : ℝ) * ((n - n1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [← mul_div_assoc, eq_div_iff (mul_pos hn_pos hn1_pos).ne', Nat.cast_sub hln.le,
      show (c1 - c2) * ((n : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) * c1) * ((n : ℝ) - 1) - (n : ℝ) * ((n : ℝ) - 1) * c2 by ring, hc1,
      show (n : ℝ) * ((n : ℝ) - 1) * c2 =
        (n.choose n1 : ℝ) * (n1 : ℝ) ^ 2 - (n.choose n1 : ℝ) * (n1 : ℝ) by linarith]; ring
  simpa [ind, hw, hdiff, mul_assoc] using hquad_form w

private lemma sum_sub_mean_eq_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - (∑ j : Fin n, x j) / n) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]; ring

private lemma sum_srsSupport_dim_sq_eq {n n1 : ℕ} (hn1 : 1 ≤ n1) (hln : n1 < n)
    (P : PotentialOutcomes n) :
    ∑ a ∈ srsSupport n n1, (dimEstimator a (observedOutcome P a) - sate P) ^ 2 =
      (n.choose n1 : ℝ) * ((1 / (n1 : ℝ)) * treatedPopVar P +
        (1 / ((n - n1 : ℕ) : ℝ)) * controlPopVar P - (1 / (n : ℝ)) * itePopVar P) := by
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast hn1
  have hn0_pos : (0 : ℝ) < ((n - n1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - n1)
  have hn_minus1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let μ1 : ℝ := (∑ j : Fin n, (P j).1) / n; let μ0 : ℝ := (∑ j : Fin n, (P j).2) / n
  let y1c : Fin n → ℝ := fun i ↦ (P i).1 - μ1; let y0c : Fin n → ℝ := fun i ↦ (P i).2 - μ0
  let w : Fin n → ℝ := fun i ↦ y1c i / (n1 : ℝ) + y0c i / ((n - n1 : ℕ) : ℝ)
  have hy1c_sum : ∑ i : Fin n, y1c i = 0 := sum_sub_mean_eq_zero (by omega) fun j ↦ (P j).1
  have hy0c_sum : ∑ i : Fin n, y0c i = 0 := sum_sub_mean_eq_zero (by omega) fun j ↦ (P j).2
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, hy1c_sum, hy0c_sum, zero_div, add_zero]
  have hdim_eq : ∀ a ∈ srsSupport n n1,
      dimEstimator a (observedOutcome P a) - sate P =
        ∑ i : Fin n, (if a i then (1 : ℝ) else 0) * w i := fun a ha ↦ by
    simp only [srsSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [dimEstimator_def, sate_def]; dsimp only; rw [ite_eq_right_iff.mpr (by omega), ha]
    have h1 : (∑ i : Fin n, if a i then observedOutcome P a i else 0) =
        (∑ i : Fin n, if a i then y1c i else 0) + (n1 : ℝ) * μ1 := by
      simp_rw [show ∀ i : Fin n, (if a i then observedOutcome P a i else 0) =
          (if a i then y1c i else 0) + (if a i then μ1 else 0) from fun i ↦ by
        cases ha' : a i <;> simp [observedOutcome_apply, y1c, ha'],
        Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ha]
    have h0 : (∑ i : Fin n, if a i then 0 else observedOutcome P a i) =
        ((n - n1 : ℕ) : ℝ) * μ0 - ∑ i : Fin n, (if a i then y0c i else 0) := by
      have hc := card_filter_not a
      have hcard0 : ((Finset.univ.filter fun i : Fin n ↦ !a i).card : ℝ) =
          ((n - n1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (Finset.univ.filter fun i ↦ !a i).card = n - n1)
      simp_rw [show ∀ i : Fin n, (if a i then 0 else observedOutcome P a i) =
          (y0c i - if a i then y0c i else 0) + (if !a i then μ0 else 0) from fun i ↦ by
        cases ha' : a i <;> simp [observedOutcome_apply, y0c, ha'],
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hy0c_sum, zero_sub,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard0]; ring
    have hbool : (∑ i : Fin n, (if a i then (1 : ℝ) else 0) * w i) =
        (∑ i : Fin n, if a i then y1c i else 0) / (n1 : ℝ) +
          (∑ i : Fin n, if a i then y0c i else 0) / ((n - n1 : ℕ) : ℝ) := by
      simp_rw [show ∀ i : Fin n, (if a i then (1 : ℝ) else 0) * w i =
          (if a i then y1c i else 0) / (n1 : ℝ) +
            (if a i then y0c i else 0) / ((n - n1 : ℕ) : ℝ) from fun i ↦ by cases a i <;> simp [w],
        Finset.sum_add_distrib, ← Finset.sum_div]
    rw [h1, h0, show (∑ i : Fin n, ((P i).1 - (P i).2)) / (n : ℝ) = μ1 - μ0 by
      simp only [μ1, μ0, Finset.sum_sub_distrib, sub_div], hbool]
    field_simp [hn1_pos.ne', hn0_pos.ne']; ring
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [hdim_eq a ha],
    sum_srsSupport_sq_centered hn1 hln w hw_sum, mul_assoc]
  congr 1
  have hident : ∀ i : Fin n,
      ((n1 : ℝ) * ((n - n1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * w i ^ 2 =
        (1 / (n1 : ℝ)) * (y1c i ^ 2 / ((n : ℝ) - 1)) +
          (1 / ((n - n1 : ℕ) : ℝ)) * (y0c i ^ 2 / ((n : ℝ) - 1)) -
          (1 / (n : ℝ)) * ((y1c i - y0c i) ^ 2 / ((n : ℝ) - 1)) := fun i ↦ by
    have hnsum : (n1 : ℝ) + ((n - n1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : n1 + (n - n1) = n)
    dsimp only [w]; field_simp [hn_pos.ne', hn1_pos.ne', hn0_pos.ne', hn_minus1_pos.ne']
    rw [← hnsum]; ring
  rw [Finset.mul_sum]; simp_rw [hident, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div]
  have hy_tau : ∀ i : Fin n, y1c i - y0c i = ((P i).1 - (P i).2) -
      (∑ j : Fin n, ((P j).1 - (P j).2)) / (n : ℝ) := fun i ↦ by
    simp only [y1c, y0c, μ1, μ0, Finset.sum_sub_distrib, sub_div]; ring
  simp_rw [hy_tau, treatedPopVar_def, controlPopVar_def, itePopVar_def, finPopVar_def]; rfl

private lemma creDesign_toReal {n : ℕ} (a : Fin n → Bool) :
    (creDesign n a).toReal =
      if a ∈ creSupport n then ((creSupport n).card : ℝ)⁻¹ else 0 := by
  rw [creDesign_apply, ite_eq_left_iff.mpr fun h ↦ absurd (creSupport_nonempty n) h]
  split_ifs <;> simp

/-- Exact finite-population variance decomposition for `(CRE, DIM)` when `n` is even and
`2 ≤ n`. -/
theorem experimentRisk_cre_dim {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) (P : PotentialOutcomes n) :
    experimentRisk (creDesign n) dimEstimator P =
      (2 / (n : ℝ)) * (treatedPopVar P + controlPopVar P) - (1 / (n : ℝ)) * itePopVar P := by
  rw [experimentRisk_def]; simp_rw [creDesign_toReal, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.mul_sum, creSupport_card]
  have heq_sup : creSupport n = srsSupport n (n / 2) := by rw [creSupport_def]; rfl
  rw [heq_sup, sum_srsSupport_dim_sq_eq (by omega : 1 ≤ n / 2) (by omega : n / 2 < n) P]
  have hch_ne : (n.choose (n / 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [inv_mul_cancel_left₀ hch_ne, even_half_cast hne, even_sub_half_cast hne]; ring

private lemma binomialInverseMoment_rev (n : ℕ) :
    binomialInverseMoment n =
      ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) / ((n - k : ℕ) : ℝ) := by
  rw [binomialInverseMoment_def]; refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ by simp only [Finset.mem_Ioo] at hk ⊢; omega)
    (fun _ hk₁ _ hk₂ h ↦ by simp only [Finset.mem_Ioo] at hk₁ hk₂; omega)
    (fun l hl ↦ by
      simp only [Finset.mem_Ioo] at hl
      exact ⟨n - l, by simp only [Finset.mem_Ioo]; omega, by omega⟩)
    fun k hk ↦ by
      simp only [Finset.mem_Ioo] at hk; rw [Nat.choose_symm hk.2.le, show n - (n - k) = k by omega]

private lemma sum_Ioo_two_zpow_choose {n : ℕ} (hn2 : 2 ≤ n) :
    ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) =
      1 - (2 : ℝ) ^ (1 - (n : ℤ)) := by
  have hz1 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num)]; simp
  rw [← Finset.mul_sum, sum_Ioo_choose hn2, mul_sub, hz1, ← two_zpow_one_sub]

/-- Exact finite-population risk decomposition for `(BRE, DIM)` when `2 ≤ n`. -/
theorem experimentRisk_bre_dim {n : ℕ} (hn2 : 2 ≤ n) (P : PotentialOutcomes n) :
    experimentRisk (breDesign n) dimEstimator P =
      binomialInverseMoment n * (treatedPopVar P + controlPopVar P) -
        ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P +
        (2 : ℝ) ^ (1 - (n : ℤ)) * sate P ^ 2 := by
  rw [experimentRisk_def]; simp_rw [breDesign_toReal_apply]; rw [← Finset.mul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun a : Fin n → Bool ↦ (Finset.univ.filter fun i ↦ a i).card)
    (fun a _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by simp))))
    (fun a ↦ (dimEstimator a (observedOutcome P a) - sate P) ^ 2)
  have hpart : Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [← hfib, hpart, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hdeg : ∀ k : ℕ, k = 0 ∨ k = n →
      ∑ a ∈ srsSupport n k, (dimEstimator a (observedOutcome P a) - sate P) ^ 2 = sate P ^ 2 := by
    intro k hk
    have hcard : (srsSupport n k).card = 1 := by
      rw [srsSupport_card]
      rcases hk with rfl | rfl <;> simp
    rcases Finset.card_eq_one.mp hcard with ⟨ak, hak⟩
    have hm := hak ▸ Finset.mem_singleton_self ak
    simp only [srsSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rw [hak, Finset.sum_singleton, dimEstimator_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hk.elim (fun e ↦ Or.inl (hm.trans e))
      (fun e ↦ Or.inr (hm.trans e))) h]; ring
  have hioo : (2 : ℝ) ^ (-(n : ℤ)) * ∑ n1 ∈ Finset.Ioo 0 n,
        ∑ a ∈ srsSupport n n1, (dimEstimator a (observedOutcome P a) - sate P) ^ 2 =
      binomialInverseMoment n * (treatedPopVar P + controlPopVar P) -
        ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P := by
    rw [Finset.sum_congr rfl fun n1 hn1 ↦
      sum_srsSupport_dim_sq_eq (Finset.mem_Ioo.mp hn1).1 (Finset.mem_Ioo.mp hn1).2 P,
      Finset.mul_sum]
    have hterm : ∀ n1 ∈ Finset.Ioo 0 n,
        (2 : ℝ) ^ (-(n : ℤ)) * ((n.choose n1 : ℝ) * ((1 / (n1 : ℝ)) * treatedPopVar P +
          (1 / ((n - n1 : ℕ) : ℝ)) * controlPopVar P - (1 / (n : ℝ)) * itePopVar P)) =
          ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose n1 : ℝ) / (n1 : ℝ)) * treatedPopVar P +
            ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose n1 : ℝ) / ((n - n1 : ℕ) : ℝ)) * controlPopVar P -
            ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose n1 : ℝ) / (n : ℝ)) * itePopVar P := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← binomialInverseMoment_def,
      ← binomialInverseMoment_rev n, ← Finset.sum_div, sum_Ioo_two_zpow_choose hn2]; ring
  change (2 : ℝ) ^ (-(n : ℤ)) * ((∑ a ∈ srsSupport n 0, _) +
    ((∑ a ∈ srsSupport n n, _) + ∑ n1 ∈ Finset.Ioo 0 n, ∑ a ∈ srsSupport n n1, _)) = _
  rw [hdeg 0 (Or.inl rfl), hdeg n (Or.inr rfl), ← add_assoc, mul_add, hioo, ← two_mul,
    mul_comm (2 : ℝ) (sate P ^ 2), ← mul_assoc, mul_right_comm _ (sate P ^ 2) 2,
    ← two_zpow_one_sub]; ring

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private def designSecondMoment {n : ℕ} (A : Design n) (i j : Fin n) : ℝ :=
  bilinearMoment (fun a ↦ (A a).toReal) radSign i j

private lemma designSecondMoment_diag {n : ℕ} (A : Design n) (i : Fin n) :
    designSecondMoment A i i = 1 := by
  simp only [designSecondMoment, bilinearMoment]
  simp_rw [show ∀ a : Fin n → Bool, radSign (a i) * radSign (a i) = 1 from fun a ↦ by
    cases a i <;> simp [radSign], mul_one]
  have hsum : ∑ a : Fin n → Bool, A a = 1 := (tsum_fintype _).symm.trans (PMF.tsum_coe A)
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top A _), hsum, ENNReal.toReal_one]

private lemma designSecondMoment_bre {n : ℕ} (i j : Fin n) :
    designSecondMoment (breDesign n) i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [designSecondMoment_diag]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), designSecondMoment, bilinearMoment]
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun a k ↦ if k = i then !a k else a k
        invFun := fun a k ↦ if k = i then !a k else a k
        left_inv := fun a ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
        right_inv := fun a ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk] }
    have hflip : ∑ a : Fin n → Bool,
          (breDesign n (flip a)).toReal * (radSign (flip a i) * radSign (flip a j)) =
        -(∑ a : Fin n → Bool, (breDesign n a).toReal * (radSign (a i) * radSign (a j))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [breDesign_toReal_apply, breDesign_toReal_apply,
        show radSign (flip a i) = -radSign (a i) by cases ha : a i <;> simp [flip, radSign, ha],
        show radSign (flip a j) = radSign (a j) by simp [flip, Ne.symm hij]]; ring
    linarith [Equiv.sum_comp flip
      (fun a ↦ (breDesign n a).toReal * (radSign (a i) * radSign (a j)))]

private lemma experimentRisk_quad_rep {n : ℕ} (A : Design n) (τHat : Estimator n)
    (P : PotentialOutcomes n) (u : Fin n → ℝ)
    (hrep : ∀ a : Fin n → Bool, τHat a (observedOutcome P a) - sate P =
      (∑ i : Fin n, radSign (a i) * u i) / (n : ℝ)) :
    experimentRisk A τHat P =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, u i * u j * designSecondMoment A i j := by
  rw [experimentRisk_def,
    show ∑ a : Fin n → Bool, (A a).toReal * (τHat a (observedOutcome P a) - sate P) ^ 2 =
      (1 / (n : ℝ) ^ 2) * ∑ a : Fin n → Bool,
        (A a).toReal * (∑ i : Fin n, radSign (a i) * u i) ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hrep a, div_pow]; ring]
  congr 1; rw [sum_weighted_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [designSecondMoment, bilinearMoment, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma htEstimator_rep {n : ℕ} (hn1 : 1 ≤ n) (P : PotentialOutcomes n) (a : Fin n → Bool) :
    htEstimator a (observedOutcome P a) - sate P =
      (∑ i : Fin n, radSign (a i) * ((P i).1 + (P i).2)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htEstimator_def, sate_def]
  rw [← show (∑ i : Fin n, if a i then observedOutcome P a i else -observedOutcome P a i) * 2 -
      ∑ i : Fin n, ((P i).1 - (P i).2) = ∑ i : Fin n, radSign (a i) * ((P i).1 + (P i).2) by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      cases ha : a i <;> simp [observedOutcome_apply, radSign, ha] <;> ring]
  field_simp [hn_ne]

private lemma chtEstimator_rep {n : ℕ} (hn1 : 1 ≤ n) (P : PotentialOutcomes n) (a : Fin n → Bool) :
    chtEstimator a (observedOutcome P a) - sate P =
      (∑ i : Fin n, radSign (a i) * ((P i).1 + (P i).2 - 1)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chtEstimator_def, sate_def]
  have heq : (∑ i : Fin n, if a i then observedOutcome P a i - 1 / 2
        else -(observedOutcome P a i - 1 / 2)) * 2 - ∑ i : Fin n, ((P i).1 - (P i).2) =
      ∑ i : Fin n, radSign (a i) * ((P i).1 + (P i).2 - 1) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      cases ha : a i <;> simp [observedOutcome_apply, radSign, ha] <;> ring
  have hsub : ∀ X Y : ℝ, X / ((n : ℝ) / 2) - Y / (n : ℝ) = (X * 2 - Y) / (n : ℝ) :=
    fun X Y ↦ by field_simp [hn_ne]
  rw [hsub, heq]

private lemma experimentRisk_bre_quad {n : ℕ} (τHat : Estimator n) (P : PotentialOutcomes n)
    (u : Fin n → ℝ)
    (hrep : ∀ a : Fin n → Bool, τHat a (observedOutcome P a) - sate P =
      (∑ i : Fin n, radSign (a i) * u i) / (n : ℝ)) :
    experimentRisk (breDesign n) τHat P = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, u i ^ 2 := by
  rw [experimentRisk_quad_rep (breDesign n) τHat P u hrep]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [designSecondMoment_bre, sq]

/-- Exact risk formula for `(BRE, HT)` when `1 ≤ n`. -/
theorem experimentRisk_bre_ht {n : ℕ} (hn1 : 1 ≤ n) (P : PotentialOutcomes n) :
    experimentRisk (breDesign n) htEstimator P =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ((P i).1 + (P i).2) ^ 2 :=
  experimentRisk_bre_quad htEstimator P (fun i ↦ (P i).1 + (P i).2) (htEstimator_rep hn1 P)

/-- Exact risk formula for `(BRE, cHT)` when `1 ≤ n`. -/
theorem experimentRisk_bre_cht {n : ℕ} (hn1 : 1 ≤ n) (P : PotentialOutcomes n) :
    experimentRisk (breDesign n) chtEstimator P =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ((P i).1 + (P i).2 - 1) ^ 2 :=
  experimentRisk_bre_quad chtEstimator P (fun i ↦ (P i).1 + (P i).2 - 1) (chtEstimator_rep hn1 P)

private lemma binaryOutcomes_nonempty (n : ℕ) :
    Nonempty {P : PotentialOutcomes n // IsBinaryOutcomes P} :=
  ⟨⟨fun _ ↦ (0, 0), (isBinaryOutcomes_iff _).mpr fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩⟩⟩

private lemma binaryOutcomes_bddAbove {n : ℕ} (A : Design n) (τHat : Estimator n) :
    BddAbove (Set.range fun P : {P : PotentialOutcomes n // IsBinaryOutcomes P} ↦
      experimentRisk A τHat P.1) := by
  have : Finite {P : PotentialOutcomes n // IsBinaryOutcomes P} := finite_binaryOutcomes n
  exact (Set.finite_range _).bddAbove

private lemma isBinaryOutcomes_mem_Icc {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) (i : Fin n) :
    (P i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (P i).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]

private lemma popVar_half_split_witness {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    finPopVar (fun i : Fin n ↦ if i.1 < n / 2 then (1 : ℝ) else 0) =
      (n : ℝ) / (4 * ((n : ℝ) - 1)) := by
  rw [finPopVar_def]
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmean : (∑ j : Fin n, if j.1 < n / 2 then (1 : ℝ) else 0) / (n : ℝ) = 1 / 2 := by
    rw [Finset.sum_boole, card_fin_filter_lt_half, even_half_cast hne]; field_simp [hn_pos.ne']
  rw [hmean]; simp_rw [show ∀ i : Fin n, ((if i.1 < n / 2 then (1 : ℝ) else 0) - 1 / 2) ^ 2 =
    1 / 4 from fun i ↦ by split_ifs <;> norm_num, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]

private lemma binaryMaxRisk_half_split_witness {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    let P₀ : PotentialOutcomes n := fun i ↦ if i.1 < n / 2 then (1, 1) else (0, 0)
    IsBinaryOutcomes P₀ ∧ treatedPopVar P₀ = (n : ℝ) / (4 * ((n : ℝ) - 1)) ∧
      controlPopVar P₀ = (n : ℝ) / (4 * ((n : ℝ) - 1)) ∧ itePopVar P₀ = 0 ∧ sate P₀ = 0 := by
  intro P₀
  have hdiff0 : ∀ i : Fin n, (P₀ i).1 - (P₀ i).2 = 0 := fun i ↦ by dsimp [P₀]; split_ifs <;> ring
  have heq : (fun i : Fin n ↦ (P₀ i).1) = (fun i : Fin n ↦ if i.1 < n / 2 then (1 : ℝ) else 0) ∧
      (fun i : Fin n ↦ (P₀ i).2) = (fun i : Fin n ↦ if i.1 < n / 2 then (1 : ℝ) else 0) :=
    ⟨funext fun i ↦ by dsimp [P₀]; split_ifs <;> rfl,
     funext fun i ↦ by dsimp [P₀]; split_ifs <;> rfl⟩
  refine ⟨(isBinaryOutcomes_iff P₀).mpr fun i ↦ by dsimp [P₀]; split_ifs <;> simp,
    by rw [treatedPopVar_def, heq.1, popVar_half_split_witness hn2 hne],
    by rw [controlPopVar_def, heq.2, popVar_half_split_witness hn2 hne],
    by simp [itePopVar_def, hdiff0], by simp [hdiff0]⟩

/-- Maximum binary risk of `(CRE, DIM)` for even `n ≥ 2` is `1 / (n - 1)`. -/
theorem binaryMaxRisk_cre_dim {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    binaryMaxRisk (creDesign n) dimEstimator = 1 / ((n : ℝ) - 1) := by
  have : Nonempty {P : PotentialOutcomes n // IsBinaryOutcomes P} := binaryOutcomes_nonempty n
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [binaryMaxRisk_def]; refine le_antisymm (ciSup_le fun ⟨P, hP⟩ ↦ ?_) ?_
  · rw [experimentRisk_cre_dim hn2 hne P, treatedPopVar_def, controlPopVar_def]
    have hS1 := finPopVar_le_quarter_of_mem_Icc hn2 (fun i ↦ (P i).1) fun i ↦
      (isBinaryOutcomes_mem_Icc hP i).1
    have hS0 := finPopVar_le_quarter_of_mem_Icc hn2 (fun i ↦ (P i).2) fun i ↦
      (isBinaryOutcomes_mem_Icc hP i).2
    have hStau : 0 ≤ itePopVar P := by rw [itePopVar_def]; exact finPopVar_nonneg hn2 _
    have hle : (2 / (n : ℝ)) * (finPopVar (fun i ↦ (P i).1) + finPopVar (fun i ↦ (P i).2)) -
        (1 / (n : ℝ)) * itePopVar P ≤
      (2 / (n : ℝ)) * ((n : ℝ) / (4 * ((n : ℝ) - 1)) + (n : ℝ) / (4 * ((n : ℝ) - 1))) -
        (1 / (n : ℝ)) * 0 := by gcongr
    exact hle.trans_eq (by field_simp [hn_pos.ne', hn1_pos.ne']; ring)
  · rcases binaryMaxRisk_half_split_witness hn2 hne with ⟨hbin, h1, h0, htau, _⟩
    let P₀ : PotentialOutcomes n := fun i ↦ if i.1 < n / 2 then (1, 1) else (0, 0)
    have hrisk : experimentRisk (creDesign n) dimEstimator P₀ = 1 / ((n : ℝ) - 1) := by
      rw [experimentRisk_cre_dim hn2 hne P₀, h1, h0, htau]
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    exact hrisk ▸ le_ciSup (binaryOutcomes_bddAbove (creDesign n) dimEstimator) ⟨P₀, hbin⟩

private lemma binaryMaxRisk_sum_sq_eq {n : ℕ} (hn : 1 ≤ n) (A : Design n) (τHat : Estimator n)
    (g : ℝ × ℝ → ℝ) (C : ℝ)
    (hrisk : ∀ P : PotentialOutcomes n,
      experimentRisk A τHat P = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (g (P i)) ^ 2)
    (hle : ∀ P : PotentialOutcomes n, IsBinaryOutcomes P → ∀ i : Fin n, (g (P i)) ^ 2 ≤ C)
    (P₀ : PotentialOutcomes n) (hP₀ : IsBinaryOutcomes P₀)
    (hatt : ∀ i : Fin n, (g (P₀ i)) ^ 2 = C) :
    binaryMaxRisk A τHat = C / (n : ℝ) := by
  have : Nonempty {P : PotentialOutcomes n // IsBinaryOutcomes P} := binaryOutcomes_nonempty n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [binaryMaxRisk_def]; refine le_antisymm (ciSup_le fun ⟨P, hP⟩ ↦ ?_) ?_
  · rw [hrisk P]
    have hsum : (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (g (P i)) ^ 2 ≤
        (1 / (n : ℝ) ^ 2) * ∑ _i : Fin n, C := by gcongr with i _; exact hle P hP i
    refine hsum.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  · have hrisk0 : experimentRisk A τHat P₀ = C / (n : ℝ) := by
      rw [hrisk P₀]; simp_rw [hatt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    exact hrisk0 ▸ le_ciSup (binaryOutcomes_bddAbove A τHat) ⟨P₀, hP₀⟩

/-- Maximum binary risk of `(BRE, HT)` for `1 ≤ n` is `4 / n`. -/
theorem binaryMaxRisk_bre_ht {n : ℕ} (hn : 1 ≤ n) :
    binaryMaxRisk (breDesign n) htEstimator = 4 / (n : ℝ) :=
  binaryMaxRisk_sum_sq_eq hn (breDesign n) htEstimator (fun p ↦ p.1 + p.2) 4
    (experimentRisk_bre_ht hn)
    (fun P hP i ↦ by
      rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> norm_num [h1, h2])
    (fun _ ↦ (1, 1)) ((isBinaryOutcomes_iff _).mpr fun _ ↦ ⟨Or.inr rfl, Or.inr rfl⟩)
    (fun _ ↦ by norm_num)

/-- Maximum binary risk of `(BRE, cHT)` for `1 ≤ n` is `1 / n`. -/
theorem binaryMaxRisk_bre_cht {n : ℕ} (hn : 1 ≤ n) :
    binaryMaxRisk (breDesign n) chtEstimator = 1 / (n : ℝ) :=
  binaryMaxRisk_sum_sq_eq hn (breDesign n) chtEstimator (fun p ↦ p.1 + p.2 - 1) 1
    (experimentRisk_bre_cht hn)
    (fun P hP i ↦ by
      rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> norm_num [h1, h2])
    (fun _ ↦ (1, 1)) ((isBinaryOutcomes_iff _).mpr fun _ ↦ ⟨Or.inr rfl, Or.inr rfl⟩)
    (fun _ ↦ by norm_num)

private lemma binomialInverseMoment_nonneg (n : ℕ) : 0 ≤ binomialInverseMoment n := by
  rw [binomialInverseMoment_def]; exact Finset.sum_nonneg fun k _ ↦ by positivity

private lemma two_pow_one_sub_le_mul_binom {n : ℕ} (hn2 : 2 ≤ n) :
    (2 : ℝ) ^ (1 - (n : ℤ)) ≤ (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2) := by
  have hterm : (2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ≤ binomialInverseMoment n := by
    rw [binomialInverseMoment_def]; simpa [Nat.choose_one_right] using
      Finset.single_le_sum (f := fun k ↦ (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) / (k : ℝ))
        (fun k _ ↦ by positivity) (show 1 ∈ Finset.Ioo 0 n by simp only [Finset.mem_Ioo]; omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hquad : 2 * (2 * (n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ) - 2), two_zpow_one_sub]
  have h1 := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)))
  have h2 := mul_le_mul_of_nonneg_left hterm (by linarith : (0 : ℝ) ≤ (n : ℝ))
  nlinarith [show (2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ 2 = (n : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ)) by
    ring]

/-- Exact maximum binary risk of `(BRE, DIM)` for even `n ≥ 2`. -/
theorem binaryMaxRisk_bre_dim_exact {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    binaryMaxRisk (breDesign n) dimEstimator =
      (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2) := by
  have : Nonempty {P : PotentialOutcomes n // IsBinaryOutcomes P} := binaryOutcomes_nonempty n
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [binaryMaxRisk_def]; refine le_antisymm (ciSup_le fun ⟨P, hP⟩ ↦ ?_) ?_
  · rw [experimentRisk_bre_dim hn2 P]
    set μ1 := (∑ j : Fin n, (P j).1) / (n : ℝ); set μ0 := (∑ j : Fin n, (P j).2) / (n : ℝ)
    have htau : sate P = μ1 - μ0 := by
      rw [sate_def]; simp only [μ1, μ0, Finset.sum_sub_distrib, sub_div]
    have hS12 : treatedPopVar P + controlPopVar P ≤
        (n : ℝ) / (2 * ((n : ℝ) - 1)) * (1 - sate P ^ 2) := by
      rw [treatedPopVar_def, controlPopVar_def]
      have h1 := finPopVar_le_of_mem_Icc hn2 (fun i ↦ (P i).1) fun i ↦
        (isBinaryOutcomes_mem_Icc hP i).1
      have h0 := finPopVar_le_of_mem_Icc hn2 (fun i ↦ (P i).2) fun i ↦
        (isBinaryOutcomes_mem_Icc hP i).2
      have hmu_le : μ1 * (1 - μ1) + μ0 * (1 - μ0) ≤ (1 / 2 : ℝ) * (1 - sate P ^ 2) := by
        rw [htau]; nlinarith [sq_nonneg ((μ1 + μ0) / 2 - 1 / 2)]
      have h2 := mul_le_mul_of_nonneg_left hmu_le (div_nonneg hn_pos.le hn1_pos.le)
      rw [show (n : ℝ) / ((n : ℝ) - 1) * ((1 / 2 : ℝ) * (1 - sate P ^ 2)) =
        (n : ℝ) / (2 * ((n : ℝ) - 1)) * (1 - sate P ^ 2) by field_simp [hn1_pos.ne']] at h2
      linarith
    have hterm_tau : 0 ≤ ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)))
        hn_pos.le) (by rw [itePopVar_def]; exact finPopVar_nonneg hn2 _)
    have htau_sq_le : sate P ^ 2 ≤ 1 := by
      have habs : |sate P| ≤ 1 := by
        rw [sate_def, abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp)
        rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]
      nlinarith [abs_le.mp habs]
    set K := (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2)
    have hdom : (2 : ℝ) ^ (1 - (n : ℤ)) ≤ K := two_pow_one_sub_le_mul_binom hn2
    have h1 := mul_le_mul_of_nonneg_left hS12 (binomialInverseMoment_nonneg n)
    have h2 : (2 : ℝ) ^ (1 - (n : ℤ)) * sate P ^ 2 ≤ K * sate P ^ 2 := by gcongr
    have h3 : binomialInverseMoment n * ((n : ℝ) / (2 * ((n : ℝ) - 1)) * (1 - sate P ^ 2)) =
        K * (1 - sate P ^ 2) := by dsimp [K]; ring
    linarith
  · rcases binaryMaxRisk_half_split_witness hn2 hne with ⟨hbin, h1, h0, htau, hs⟩
    let P₀ : PotentialOutcomes n := fun i ↦ if i.1 < n / 2 then (1, 1) else (0, 0)
    have hrisk : experimentRisk (breDesign n) dimEstimator P₀ =
        (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2) := by
      rw [experimentRisk_bre_dim hn2 P₀, h1, h0, htau, hs]; field_simp [hn1_pos.ne']; ring
    exact hrisk ▸ le_ciSup (binaryOutcomes_bddAbove (breDesign n) dimEstimator) ⟨P₀, hbin⟩

/-- Second-order asymptotic expansion `sup R_n(BRE, DIM) = 1/n + 2/n^2 + O(n^{-3})` along even
`n`. -/
theorem binaryMaxRisk_bre_dim_asymptotics :
    (fun n : ℕ ↦ binaryMaxRisk (breDesign n) dimEstimator - (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2))
      =O[Filter.atTop ⊓ Filter.principal {n : ℕ | Even n}] fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ) := by
  have hbdd : (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) - 2)) =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)), norm_one, one_mul,
        div_le_one (by linarith)]; linarith⟩⟩
  have h1 : (fun n : ℕ ↦ ((n : ℝ) / (2 * (n : ℝ) - 2)) *
        (binomialInverseMoment n - (2 / (n : ℝ) + 2 / (n : ℝ) ^ 2))) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ) := by simpa using hbdd.mul binomialInverseMoment_asymptotics
  have h2 : (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ) :=
    Asymptotics.isBigO_iff.mpr ⟨4, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), zpow_neg,
        zpow_ofNat, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]⟩⟩
  have hcomb : (fun n : ℕ ↦ (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2) -
        (1 / (n : ℝ) + 2 / (n : ℝ) ^ 2)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ) := by
    refine (h1.add h2).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
      show 2 * (n : ℝ) - 2 ≠ 0 by linarith]; ring
  refine (hcomb.mono inf_le_left).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [(Filter.eventually_ge_atTop 2).filter_mono inf_le_left,
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hn ↦ hn)] with n hn2 hne
  rw [binaryMaxRisk_bre_dim_exact hn2 hne]

/-! ### Part 3: Admissibility and Dominance of Standard Procedures -/

private lemma experimentRisk_cre_dim_eq_cht {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    (P : PotentialOutcomes n) :
    experimentRisk (creDesign n) dimEstimator P = experimentRisk (creDesign n) chtEstimator P := by
  rw [experimentRisk_def, experimentRisk_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ creSupport n
  · rw [dimEstimator_eq_chtEstimator_of_mem_creSupport hn2 hne ha]
  · rw [creDesign_toReal]; simp [ha]

private lemma experimentRisk_cre_dim_eq_ht {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    (P : PotentialOutcomes n) :
    experimentRisk (creDesign n) dimEstimator P = experimentRisk (creDesign n) htEstimator P := by
  rw [experimentRisk_def, experimentRisk_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ creSupport n
  · rw [dimEstimator_eq_htEstimator_of_mem_creSupport hn2 hne ha]
  · rw [creDesign_toReal]; simp [ha]

private lemma sum_two_coord_quad {n : ℕ} (B : Design n) {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    ∑ k : Fin n, ∑ l : Fin n,
      (if k = i then (1 : ℝ) else if k = j then s else 0) *
        (if l = i then (1 : ℝ) else if l = j then s else 0) * designSecondMoment B k l =
      1 + s ^ 2 + 2 * s * designSecondMoment B i j := by
  have hsym : designSecondMoment B j i = designSecondMoment B i j := by
    simp only [designSecondMoment, bilinearMoment, mul_comm (radSign _) (radSign _)]
  have hcol : ∀ f : Fin n → ℝ,
      ∑ l : Fin n, (if l = i then (1 : ℝ) else if l = j then s else 0) * f l = f i + s * f j :=
    fun f ↦ by
      have ht : ∀ l : Fin n, (if l = i then (1 : ℝ) else if l = j then s else 0) * f l =
          (if l = i then f i else 0) + (if l = j then s * f j else 0) := fun l ↦ by
        by_cases hli : l = i
        · simp [hli, hij]
        · by_cases hlj : l = j
          · subst hlj; simp [hij.symm]
          · simp [hli, hlj]
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [mul_assoc, ← Finset.mul_sum, hcol, designSecondMoment_diag, hsym]; ring

private lemma isAdmissible_cht_of_design {n : ℕ} (hn1 : 1 ≤ n) (A : Design n) :
    IsAdmissibleProcedure A chtEstimator := by
  rw [isAdmissibleProcedure_iff]; rintro ⟨A', τ', hdom⟩
  rw [dominates_iff] at hdom; rcases hdom with ⟨hle, P₀, hP₀, hlt⟩
  have h_est_eq : ∀ (a : Fin n → Bool), 0 < (A' a).toReal →
      ∀ (y : Fin n → ℝ), (∀ i : Fin n, y i = 0 ∨ y i = 1) → τ' a y = chtEstimator a y := by
    intro a ha y hy
    let Pay : PotentialOutcomes n := fun i ↦ if a i then (y i, 1 - y i) else (1 - y i, y i)
    have hbin : IsBinaryOutcomes Pay := (isBinaryOutcomes_iff Pay).mpr fun i ↦ by
      dsimp [Pay]; rcases hy i with hi | hi <;> cases a i <;> simp [hi]
    have hzero : experimentRisk A chtEstimator Pay = 0 := by
      rw [experimentRisk_quad_rep A chtEstimator Pay _ (chtEstimator_rep hn1 Pay)]
      simp [show ∀ i : Fin n, (Pay i).1 + (Pay i).2 - 1 = 0 from fun i ↦ by
        dsimp [Pay]; split_ifs <;> ring]
    have hle_pay : experimentRisk A' τ' Pay ≤ 0 := (hle Pay hbin).trans_eq hzero
    have hterm0 : (A' a).toReal * (τ' a (observedOutcome Pay a) - sate Pay) ^ 2 = 0 := by
      rw [experimentRisk_def] at hle_pay
      have hnn : ∀ b : Fin n → Bool,
          0 ≤ (A' b).toReal * (τ' b (observedOutcome Pay b) - sate Pay) ^ 2 :=
        fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      linarith [hnn a, Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ a)]
    have hobs : observedOutcome Pay a = y := by
      ext i; rw [observedOutcome_apply]; cases hai : a i <;> simp [Pay, hai]
    have hdiff0 : τ' a y - sate Pay = 0 :=
      hobs ▸ sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left ha.ne')
    have hsate : sate Pay = chtEstimator a y := by
      rw [sate_def, chtEstimator_def]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (∑ i : Fin n, ((Pay i).1 - (Pay i).2)) =
          2 * ∑ i : Fin n, if a i then y i - 1 / 2 else -(y i - 1 / 2) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by cases hai : a i <;> simp [Pay, hai] <;> ring]
      field_simp [hn_ne]
    linarith
  have hrisk_eq_cht : ∀ P : PotentialOutcomes n, IsBinaryOutcomes P →
      experimentRisk A' τ' P = experimentRisk A' chtEstimator P := fun P hP ↦ by
    rw [experimentRisk_def, experimentRisk_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : 0 < (A' a).toReal
    · rw [h_est_eq a ha (observedOutcome P a) fun i ↦ by
        rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1, h2⟩
        rw [observedOutcome_apply]; cases a i <;> assumption]
    · simp [le_antisymm (not_lt.mp ha) ENNReal.toReal_nonneg]
  have hquad_le : ∀ u : Fin n → ℝ, (∀ i : Fin n, u i = -1 ∨ u i = 0 ∨ u i = 1) →
      ∑ i : Fin n, ∑ j : Fin n, u i * u j * designSecondMoment A' i j ≤
        ∑ i : Fin n, ∑ j : Fin n, u i * u j * designSecondMoment A i j := fun u hu ↦ by
    let Pu : PotentialOutcomes n := fun i ↦
      if u i = 1 then (1, 1) else if u i = -1 then (0, 0) else (1, 0)
    have hbin : IsBinaryOutcomes Pu := (isBinaryOutcomes_iff Pu).mpr fun i ↦ by
      dsimp [Pu]; split_ifs <;> simp
    have hu_eq : ∀ i : Fin n, (Pu i).1 + (Pu i).2 - 1 = u i := fun i ↦ by
      rcases hu i with h | h | h <;> simp [Pu, h]; norm_num
    have hle_u := (hrisk_eq_cht Pu hbin) ▸ hle Pu hbin
    rw [experimentRisk_quad_rep A' chtEstimator Pu _ (chtEstimator_rep hn1 Pu),
      experimentRisk_quad_rep A chtEstimator Pu _ (chtEstimator_rep hn1 Pu)] at hle_u
    have hn_sq_pos : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    simpa [hu_eq] using le_of_mul_le_mul_left hle_u hn_sq_pos
  have hcov_eq : ∀ i j : Fin n, designSecondMoment A' i j = designSecondMoment A i j := by
    intro i j; by_cases hij : i = j
    · subst hij; rw [designSecondMoment_diag, designSecondMoment_diag]
    · have hpos := hquad_le (fun k ↦ if k = i then 1 else if k = j then 1 else 0)
        fun _ ↦ by split_ifs <;> simp
      have hneg := hquad_le (fun k ↦ if k = i then 1 else if k = j then -1 else 0)
        fun _ ↦ by split_ifs <;> simp
      rw [sum_two_coord_quad A' hij 1, sum_two_coord_quad A hij 1] at hpos
      rw [sum_two_coord_quad A' hij (-1), sum_two_coord_quad A hij (-1)] at hneg; linarith
  have hP0_eq : experimentRisk A' τ' P₀ = experimentRisk A chtEstimator P₀ := by
    rw [hrisk_eq_cht P₀ hP₀,
      experimentRisk_quad_rep A' chtEstimator P₀ _ (chtEstimator_rep hn1 P₀),
      experimentRisk_quad_rep A chtEstimator P₀ _ (chtEstimator_rep hn1 P₀)]
    simp_rw [hcov_eq]
  linarith

/-- `(CRE, DIM)` is admissible over binary outcomes for all even `n ≥ 2`. -/
theorem isAdmissible_cre_dim {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    IsAdmissibleProcedure (creDesign n) dimEstimator := by
  have hadm := isAdmissible_cht_of_design (by omega : 1 ≤ n) (creDesign n)
  rw [isAdmissibleProcedure_iff] at hadm ⊢
  intro ⟨A', τ', hdom⟩; rw [dominates_iff] at hdom; rcases hdom with ⟨hle, P₀, hP₀, hlt⟩
  exact hadm ⟨A', τ', (dominates_iff _ _ _ _).mpr ⟨fun P hP ↦
    (hle P hP).trans_eq (experimentRisk_cre_dim_eq_cht hn2 hne P), P₀, hP₀,
    hlt.trans_eq (experimentRisk_cre_dim_eq_cht hn2 hne P₀)⟩⟩

/-- `(BRE, cHT)` is admissible over binary outcomes for all `n ≥ 1`. -/
theorem isAdmissible_bre_cht {n : ℕ} (hn1 : 1 ≤ n) :
    IsAdmissibleProcedure (breDesign n) chtEstimator :=
  isAdmissible_cht_of_design hn1 (breDesign n)

private lemma designSecondMoment_cre {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) {i j : Fin n} :
    designSecondMoment (creDesign n) i j = if i = j then 1 else -1 / ((n : ℝ) - 1) := by
  by_cases hij : i = j
  · subst hij; simp [designSecondMoment_diag]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    have hzero : ∑ i' : Fin n, ∑ j' : Fin n, designSecondMoment (creDesign n) i' j' = 0 := by
      rw [show (∑ i' : Fin n, ∑ j' : Fin n, designSecondMoment (creDesign n) i' j') =
          ∑ a : Fin n → Bool, (creDesign n a).toReal * (∑ i' : Fin n, radSign (a i')) ^ 2 from
        (sum_weighted_sq _ _).symm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a ∈ creSupport n
      · rw [creSupport_def] at ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hs : ∑ i' : Fin n, radSign (a i') = 0 := by
          have h1 : ∀ i' : Fin n, radSign (a i') = 2 * (if a i' then (1 : ℝ) else 0) - 1 :=
            fun i' ↦ by cases a i' <;> norm_num [radSign]
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, ha,
            even_half_cast hne, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        rw [hs]; ring
      · rw [creDesign_toReal]; simp [ha]
    have hinv : ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool),
        (creDesign n (fun k ↦ a (σ k))).toReal = (creDesign n a).toReal := fun σ a ↦ by
      have hmem : (fun k ↦ a (σ k)) ∈ creSupport n ↔ a ∈ creSupport n := by
        rw [creSupport_def]; exact perm_mem_srsSupport σ a
      rw [creDesign_toReal, creDesign_toReal]; by_cases ha : a ∈ creSupport n <;> simp [ha, hmem]
    rcases perm_invariant_bilinear_const (fun a ↦ (creDesign n a).toReal) hinv radSign with
      ⟨_, hconst⟩
    set c := designSecondMoment (creDesign n) i j
    have hrow : ∀ i' : Fin n,
        ∑ j' : Fin n, designSecondMoment (creDesign n) i' j' = 1 + ((n : ℝ) - 1) * c := fun i' ↦ by
      have ht : ∀ j' : Fin n, designSecondMoment (creDesign n) i' j' =
          c + (if j' = i' then 1 - c else 0) := fun j' ↦ by
        by_cases hji : j' = i'
        · simp only [hji, ite_true, designSecondMoment_diag]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
            show designSecondMoment (creDesign n) i' j' = c from hconst (Ne.symm hji) hij]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hzero
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlin : 1 + ((n : ℝ) - 1) * c = 0 := (mul_eq_zero.mp hzero).resolve_left (by linarith)
    rw [eq_div_iff (by linarith)]; linarith

/-- `(CRE, DIM)` dominates `(BRE, HT)` on binary outcomes for all even `n ≥ 2`. -/
theorem cre_dim_dominates_bre_ht {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    Dominates (creDesign n) dimEstimator (breDesign n) htEstimator := by
  rw [dominates_iff]
  have hn1 : 1 ≤ n := by omega
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiff : ∀ P : PotentialOutcomes n,
      experimentRisk (breDesign n) htEstimator P - experimentRisk (creDesign n) dimEstimator P =
        (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
          ((∑ i : Fin n, ((P i).1 + (P i).2)) ^ 2 - ∑ i : Fin n, ((P i).1 + (P i).2) ^ 2) := by
    intro P; let u : Fin n → ℝ := fun i ↦ (P i).1 + (P i).2
    rw [experimentRisk_cre_dim_eq_ht hn2 hne P,
      experimentRisk_quad_rep (breDesign n) htEstimator P u (htEstimator_rep hn1 P),
      experimentRisk_quad_rep (creDesign n) htEstimator P u (htEstimator_rep hn1 P)]
    have hbre : ∑ i : Fin n, ∑ j : Fin n, u i * u j * designSecondMoment (breDesign n) i j =
        ∑ i : Fin n, u i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [designSecondMoment_bre, sq]
    have hcre : ∑ i : Fin n, ∑ j : Fin n, u i * u j * designSecondMoment (creDesign n) i j =
        ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i : Fin n, u i ^ 2) -
          (1 / ((n : ℝ) - 1)) * (∑ i : Fin n, u i) ^ 2 := by
      have ht : ∀ i j : Fin n, u i * u j * designSecondMoment (creDesign n) i j =
          (if i = j then ((n : ℝ) / ((n : ℝ) - 1)) * u i ^ 2 else 0) -
            (1 / ((n : ℝ) - 1)) * (u i * u j) := fun i j ↦ by
        rw [designSecondMoment_cre hn2 hne]; by_cases hij : i = j
        · subst hij; simp only [ite_true]; field_simp [hn1_pos.ne']
        · simp [hij]; ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hbre, hcre]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  refine ⟨fun P hP ↦ ?_, fun _ ↦ (1, 1),
      (isBinaryOutcomes_iff _).mpr fun _ ↦ ⟨Or.inr rfl, Or.inr rfl⟩, ?_⟩
  · have hu_nn : ∀ i : Fin n, 0 ≤ (P i).1 + (P i).2 := fun i ↦ by
      rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]
    have hsq_le : ∑ i : Fin n, ((P i).1 + (P i).2) ^ 2 ≤
        (∑ i : Fin n, ((P i).1 + (P i).2)) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ i)) (hu_nn i)
    linarith [hdiff P, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)))
      (sub_nonneg.mpr hsq_le)]
  · have hdiff0 := hdiff (fun _ ↦ (1, 1))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hdiff0
    have hpos : (0 : ℝ) < (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
        (((n : ℝ) * (1 + 1)) ^ 2 - (n : ℝ) * (1 + 1) ^ 2) :=
      mul_pos (by positivity) (sub_pos.mpr (by nlinarith))
    linarith

private lemma two_div_lt_binomialInverseMoment {n : ℕ} (hn4 : 4 ≤ n) :
    2 / (n : ℝ) < binomialInverseMoment n := by
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsym : 2 * binomialInverseMoment n =
      ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) *
        (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) := by
    rw [two_mul]; nth_rw 1 [binomialInverseMoment_def]; rw [binomialInverseMoment_rev n,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) *
    (((n : ℝ) - 2 * (k : ℝ)) ^ 2 / ((n : ℝ) * (k : ℝ) * ((n - k : ℕ) : ℝ)))
  have hrew : ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) *
        (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) =
      4 / (n : ℝ) - (2 : ℝ) ^ (1 - (n : ℤ)) * (4 / (n : ℝ)) + ∑ k ∈ Finset.Ioo 0 n, f k := by
    have ht : ∀ k ∈ Finset.Ioo 0 n,
        (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) * (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) =
          (4 / (n : ℝ)) * ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ)) + f k := fun k hk ↦ by
      have hk' := Finset.mem_Ioo.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk'.1
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
      dsimp only [f]; field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne']
      rw [Nat.cast_sub hk'.2.le]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Ioo_two_zpow_choose (by omega : 2 ≤ n)]; ring
  have hpair : f 1 + f (n - 1) ≤ ∑ k ∈ Finset.Ioo 0 n, f k := by
    have hsub : ({1, n - 1} : Finset ℕ) ⊆ Finset.Ioo 0 n := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo] at hk ⊢
      rcases hk with rfl | rfl <;> omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
      change 0 ≤ f k; dsimp [f]; positivity
    rwa [Finset.sum_pair (by omega : (1 : ℕ) ≠ n - 1)] at hle
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hf1 : f 1 = (2 : ℝ) ^ (-(n : ℤ)) * (((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 1)) := by
    dsimp [f]; rw [Nat.choose_one_right, Nat.cast_one, hsub1]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hfn1 : f (n - 1) = (2 : ℝ) ^ (-(n : ℤ)) * (((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 1)) := by
    have hch : n.choose (n - 1) = n := by
      rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
    dsimp [f]; rw [hch, hsub1, show n - (n - 1) = 1 by omega, Nat.cast_one]
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hstrict : (4 / (n : ℝ)) < ((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 1) := by
    rw [div_lt_div_iff₀ hn_pos hn1_pos]; nlinarith [sq_nonneg ((n : ℝ) - 4)]
  have hlt := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 - (n : ℤ)))
  have hkeep : (2 : ℝ) ^ (1 - (n : ℤ)) * (((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Ioo 0 n, f k := by rw [two_zpow_one_sub]; linarith [hf1, hfn1, hpair]
  have hmain : 4 / (n : ℝ) < 2 * binomialInverseMoment n := by
    rw [hsym, hrew]; linarith [lt_of_lt_of_le hlt hkeep]
  linarith [show (4 : ℝ) / (n : ℝ) = 2 * (2 / (n : ℝ)) by ring]

/-- `(CRE, DIM)` dominates `(BRE, DIM)` on binary outcomes for all even `n ≥ 4`. -/
theorem cre_dim_dominates_bre_dim {n : ℕ} (hn4 : 4 ≤ n) (hne : Even n) :
    Dominates (creDesign n) dimEstimator (breDesign n) dimEstimator := by
  have hn2 : 2 ≤ n := by omega
  have hdiff : ∀ P : PotentialOutcomes n,
      experimentRisk (breDesign n) dimEstimator P -
          experimentRisk (creDesign n) dimEstimator P =
        (binomialInverseMoment n - 2 / (n : ℝ)) * (treatedPopVar P + controlPopVar P) +
          ((2 : ℝ) ^ (1 - (n : ℤ)) / (n : ℝ)) * itePopVar P +
          (2 : ℝ) ^ (1 - (n : ℤ)) * sate P ^ 2 := fun P ↦ by
    rw [experimentRisk_bre_dim hn2 P, experimentRisk_cre_dim hn2 hne P]; ring
  rw [dominates_iff]; refine ⟨fun P _ ↦ ?_, ?_⟩
  · have hpos1 : 0 ≤ binomialInverseMoment n - 2 / (n : ℝ) :=
      sub_nonneg.mpr (two_div_lt_binomialInverseMoment hn4).le
    have hS1 : 0 ≤ treatedPopVar P := by rw [treatedPopVar_def]; exact finPopVar_nonneg hn2 _
    have hS0 : 0 ≤ controlPopVar P := by rw [controlPopVar_def]; exact finPopVar_nonneg hn2 _
    have hStau : 0 ≤ itePopVar P := by rw [itePopVar_def]; exact finPopVar_nonneg hn2 _
    have hnn : 0 ≤ experimentRisk (breDesign n) dimEstimator P -
        experimentRisk (creDesign n) dimEstimator P := by rw [hdiff P]; positivity
    linarith
  · rcases binaryMaxRisk_half_split_witness hn2 hne with ⟨hbin, h1, h0, htau, hs⟩
    let P₀ : PotentialOutcomes n := fun i ↦ if i.1 < n / 2 then (1, 1) else (0, 0)
    refine ⟨P₀, hbin, ?_⟩
    have hdiff0 := hdiff P₀; rw [h1, h0, htau, hs] at hdiff0
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hpos : 0 < (binomialInverseMoment n - 2 / (n : ℝ)) *
          ((n : ℝ) / (4 * ((n : ℝ) - 1)) + (n : ℝ) / (4 * ((n : ℝ) - 1))) :=
      mul_pos (sub_pos.mpr (two_div_lt_binomialInverseMoment hn4)) (by positivity)
    linarith

/-- Full characterization of admissibility and dominance among the standard procedures `(CRE, DIM)`,
`(BRE, cHT)`, `(BRE, DIM)`, and `(BRE, HT)` for all even `n ≥ 4`. -/
theorem admissibility_of_procedures {n : ℕ} (hn4 : 4 ≤ n) (hne : Even n) :
    IsAdmissibleProcedure (creDesign n) dimEstimator ∧
      IsAdmissibleProcedure (breDesign n) chtEstimator ∧
      Dominates (creDesign n) dimEstimator (breDesign n) dimEstimator ∧
      Dominates (creDesign n) dimEstimator (breDesign n) htEstimator ∧
      ¬ IsAdmissibleProcedure (breDesign n) dimEstimator ∧
      ¬ IsAdmissibleProcedure (breDesign n) htEstimator := by
  have hn2 : 2 ≤ n := by omega
  have hdom_dim := cre_dim_dominates_bre_dim hn4 hne
  have hdom_ht := cre_dim_dominates_bre_ht hn2 hne
  refine ⟨isAdmissible_cre_dim hn2 hne, isAdmissible_bre_cht (by omega : 1 ≤ n), hdom_dim,
    hdom_ht, ?_, ?_⟩
  · rw [isAdmissibleProcedure_iff, not_not]; exact ⟨creDesign n, dimEstimator, hdom_dim⟩
  · rw [isAdmissibleProcedure_iff, not_not]; exact ⟨creDesign n, dimEstimator, hdom_ht⟩

end Papers.arxiv_2608_13822
