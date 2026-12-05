module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Counting Identities and Asymptotic Bounds

This module provides exact `Fintype` cardinality identities for bounded-size subsets and
function-valued sigma types over `Fin n`, together with elementary binomial-sum and
polynomial-versus-exponential bounds used in Section 4 of *Even smaller universal posets*
(`arXiv:2607.12980` by József Balogh, Ramon I. Garcia, and Marcelo Sales), all proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12980.card_finset_card_eq`,
  `Papers.arxiv_2607_12980.card_finset_card_le`,
  `Papers.arxiv_2607_12980.card_sigma_finset_card_le_fun_fin`,
  `Papers.arxiv_2607_12980.card_finset_subset_le`: exact `Fintype` and `Finset` cardinality
  identities for subsets of `Fin n` of exact or bounded size and finite maps out of them.
* `Papers.arxiv_2607_12980.sum_choose_le_two_rpow`,
  `Papers.arxiv_2607_12980.sum_choose_mul_three_pow_le_two_rpow`: elementary Chernoff-style
  exponential upper bounds on truncated binomial sums $\sum_{i \le \alpha n} \binom{n}{i}$ and
  $\sum_{z \le \alpha n} \binom{n}{z} 3^z$.
* `Papers.arxiv_2607_12980.linear_mul_le_two_rpow`,
  `Papers.arxiv_2607_12980.const_le_two_rpow`,
  `Papers.arxiv_2607_12980.three_pow_le_two_pow_two_mul`: asymptotic dominance of $2^{\beta n}$
  over linear functions and constants, plus the elementary bound $3^k \le 2^{2k}$.

## Source correspondence

Labels refer to `EvenSmallerUniversalPosets.tex`
(`arXiv:2607.12980`), Section 4:
* `\label{eq:number_templates}` (lines 511–515): template count bound using
  `const_le_two_rpow` and `three_pow_le_two_pow_two_mul`.
* `\label{eq:choices_S1}` (lines 613–615), `\label{eq:caseA}` (lines 649–650), `\label{eq:caseB}`
  (line 696), and lines 710–718: subset/sigma counting and asymptotic bounds via
  `card_finset_card_le`, `card_sigma_finset_card_le_fun_fin`, `sum_choose_le_two_rpow`,
  `sum_choose_mul_three_pow_le_two_rpow`, and `linear_mul_le_two_rpow`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2607_12980

/-! ### Exact Fintype Cardinality Identities -/

section SubsetCounting

/-- The number of `i`-element subsets of `Fin n` equals `n.choose i`. -/
theorem card_finset_card_eq (n i : ℕ) :
    Fintype.card {S : Finset (Fin n) // #S = i} = n.choose i := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun S : Finset (Fin n) ↦ #S = i) =
      (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_finset_filter_card_le (n m : ℕ) :
    #(Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ m) =
      ∑ i ∈ Finset.range (m + 1), n.choose i := by
  have hdecomp : (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ m) =
      (Finset.range (m + 1)).biUnion fun i ↦
        (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp [Finset.mem_powersetCard, Finset.mem_range]
  rw [hdecomp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    have hi : #S = i := (Finset.mem_powersetCard.1 hSi).2
    have hj : #S = j := (Finset.mem_powersetCard.1 hSj).2
    exact hij (hi.symm.trans hj)

/-- The number of subsets of `Fin n` of cardinality at most `m` equals
`∑ i ∈ Finset.range (m + 1), n.choose i`. -/
theorem card_finset_card_le (n m : ℕ) :
    Fintype.card {S : Finset (Fin n) // #S ≤ m} =
      ∑ i ∈ Finset.range (m + 1), n.choose i := by
  rw [Fintype.card_subtype]
  exact card_finset_filter_card_le n m

/-- Finset-level variant of `card_finset_card_le`. -/
theorem card_finset_subset_le (n m : ℕ) :
    #{S : Finset (Fin n) | #S ≤ m} = ∑ i ∈ Finset.range (m + 1), n.choose i :=
  card_finset_filter_card_le n m

/-- The cardinality of the sigma type pairing each subset `Z ⊆ Fin n` of size at most `m` with
functions `Z.1 → Fin c` equals `∑ z ∈ Finset.range (m + 1), n.choose z * c ^ z`. -/
theorem card_sigma_finset_card_le_fun_fin (n m c : ℕ) :
    Fintype.card (Σ Z : {Z : Finset (Fin n) // #Z ≤ m}, Z.1 → Fin c) =
      ∑ z ∈ Finset.range (m + 1), n.choose z * c ^ z := by
  rw [Fintype.card_sigma]
  have hfun : ∀ Z : {Z : Finset (Fin n) // #Z ≤ m},
      Fintype.card (Z.1 → Fin c) = c ^ #Z.1 := by
    intro Z
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  simp_rw [hfun]
  have hmaps : ∀ Z ∈ (Finset.univ : Finset {Z : Finset (Fin n) // #Z ≤ m}),
      #Z.1 ∈ Finset.range (m + 1) := by
    intro Z _
    exact Finset.mem_range.2 (Nat.lt_succ_of_le Z.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzle : z ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hz)
  have hsum : (∑ Z ∈ (Finset.univ : Finset {Z : Finset (Fin n) // #Z ≤ m}) with #Z.1 = z,
      c ^ #Z.1) =
      ∑ Z ∈ (Finset.univ : Finset {Z : Finset (Fin n) // #Z ≤ m}) with #Z.1 = z, c ^ z := by
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    rw [(Finset.mem_filter.1 hZ).2]
  rw [hsum, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_subtype (fun Z : {Z : Finset (Fin n) // #Z ≤ m} ↦ #Z.1 = z)]
  have heq : Fintype.card {Z : {Z : Finset (Fin n) // #Z ≤ m} // #Z.1 = z} =
      Fintype.card {S : Finset (Fin n) // #S = z} := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun Z ↦ ⟨Z.1.1, Z.2⟩
        invFun := fun S ↦ ⟨⟨S.1, S.2.le.trans hzle⟩, S.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, card_finset_card_eq]

end SubsetCounting

/-! ### Elementary Binomial-Sum and Exponential Bounds -/

section Asymptotics

private theorem sum_choose_mul_pow_le_two_rpow {c β : ℝ} (hc : 1 ≤ c) (hβ : 0 < β) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧
      ∀ (n m : ℕ), (m : ℝ) ≤ α * (n : ℝ) →
        (∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hβ2 : 0 < β / 2 := half_pos hβ
  have hpow2 : (1 : ℝ) < (2 : ℝ) ^ (β / 2) := Real.one_lt_rpow one_lt_two hβ2
  let x : ℝ := min (1 / 2 : ℝ) (((2 : ℝ) ^ (β / 2) - 1) / c)
  have hx_pos : 0 < x := by
    refine lt_min (by norm_num) ?_
    exact div_pos (sub_pos.2 hpow2) hc_pos
  have hx_le_half : x ≤ 1 / 2 := min_le_left _ _
  have hx_le_one : x ≤ 1 := le_trans hx_le_half (by norm_num)
  have h1cx : 1 + c * x ≤ (2 : ℝ) ^ (β / 2) := by
    have hx_bound : x ≤ ((2 : ℝ) ^ (β / 2) - 1) / c := min_le_right _ _
    have hcx : c * x ≤ (2 : ℝ) ^ (β / 2) - 1 := (le_div_iff₀' hc_pos).1 hx_bound
    linarith
  have h2_le_invx : 2 ≤ 1 / x := by
    rw [le_div_iff₀ hx_pos]
    linarith
  have h1_lt_invx : 1 < 1 / x := lt_of_lt_of_le one_lt_two h2_le_invx
  have hlog_invx : 0 < Real.log (1 / x) := Real.log_pos h1_lt_invx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α : ℝ := min (1 / 2 : ℝ) ((β / 2) * Real.log 2 / Real.log (1 / x))
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos (mul_pos hβ2 hlog2) hlog_invx)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_log : α * Real.log (1 / x) ≤ (β / 2) * Real.log 2 := by
    exact (le_div_iff₀ hlog_invx).1 (min_le_right _ _)
  have hinvx_rpow_le : (1 / x) ^ α ≤ (2 : ℝ) ^ (β / 2) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one h1_lt_invx),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨α, hα_pos, hα_half, fun n m hm ↦ ?_⟩
  have hm_le_n_real : (m : ℝ) ≤ (n : ℝ) := by
    calc (m : ℝ) ≤ α * (n : ℝ) := hm
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hα_half (Nat.cast_nonneg n)
      _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  have hm_le_n : m ≤ n := Nat.cast_le.1 hm_le_n_real
  have hxm_pos : 0 < x ^ m := pow_pos hx_pos m
  have hterm_le : ∀ z ∈ Finset.range (m + 1),
      x ^ m * ((n.choose z : ℝ) * c ^ z) ≤ (n.choose z : ℝ) * (c * x) ^ z := by
    intro z hz
    have hzm : z ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hz)
    have hpow_le : x ^ m ≤ x ^ z := pow_le_pow_of_le_one hx_pos.le hx_le_one hzm
    have hcoeff : 0 ≤ (n.choose z : ℝ) * c ^ z := by positivity
    calc x ^ m * ((n.choose z : ℝ) * c ^ z)
        ≤ x ^ z * ((n.choose z : ℝ) * c ^ z) := mul_le_mul_of_nonneg_right hpow_le hcoeff
      _ = (n.choose z : ℝ) * (c * x) ^ z := by rw [mul_pow]; ring
  have hsum_le : x ^ m * (∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z) ≤
      (2 : ℝ) ^ ((β / 2) * (n : ℝ)) := by
    calc x ^ m * (∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z)
        = ∑ z ∈ Finset.range (m + 1), x ^ m * ((n.choose z : ℝ) * c ^ z) := Finset.mul_sum ..
      _ ≤ ∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * (c * x) ^ z :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ z ∈ Finset.range (n + 1), (n.choose z : ℝ) * (c * x) ^ z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.succ_le_succ hm_le_n)
          · intro z _ _
            positivity
      _ = ∑ z ∈ Finset.range (n + 1), (c * x) ^ z * (1 : ℝ) ^ (n - z) * (n.choose z : ℝ) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
      _ = (c * x + 1) ^ n := (add_pow (c * x) 1 n).symm
      _ = (1 + c * x) ^ n := by rw [add_comm]
      _ ≤ ((2 : ℝ) ^ (β / 2)) ^ n := pow_le_pow_left₀ (by positivity) h1cx n
      _ = (2 : ℝ) ^ ((β / 2) * (n : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (β / 2)) n,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiv : (∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z) ≤
      (1 / x) ^ (m : ℝ) * (2 : ℝ) ^ ((β / 2) * (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hxm_pos.le)
    have hinv_eq : (x ^ m)⁻¹ * (x ^ m * ∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z) =
        ∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z := by
      rw [← mul_assoc, inv_mul_cancel₀ hxm_pos.ne', one_mul]
    rw [hinv_eq] at hmul
    have hpow_inv : (x ^ m)⁻¹ = (1 / x) ^ (m : ℝ) := by
      rw [Real.rpow_natCast, one_div, inv_pow]
    rwa [← hpow_inv]
  have hinvx_m_le : (1 / x) ^ (m : ℝ) ≤ (2 : ℝ) ^ ((β / 2) * (n : ℝ)) := by
    calc (1 / x) ^ (m : ℝ)
        ≤ (1 / x) ^ (α * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1_lt_invx.le hm
      _ = ((1 / x) ^ α) ^ (n : ℝ) :=
          Real.rpow_mul (lt_trans zero_lt_one h1_lt_invx).le α (n : ℝ)
      _ ≤ ((2 : ℝ) ^ (β / 2)) ^ (n : ℝ) :=
          Real.rpow_le_rpow (by positivity) hinvx_rpow_le (Nat.cast_nonneg n)
      _ = (2 : ℝ) ^ ((β / 2) * (n : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc (∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * c ^ z)
      ≤ (1 / x) ^ (m : ℝ) * (2 : ℝ) ^ ((β / 2) * (n : ℝ)) := hdiv
    _ ≤ (2 : ℝ) ^ ((β / 2) * (n : ℝ)) * (2 : ℝ) ^ ((β / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hinvx_m_le (by positivity)
    _ = (2 : ℝ) ^ ((β / 2) * (n : ℝ) + (β / 2) * (n : ℝ)) :=
        (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (β * (n : ℝ)) := by congr 1; ring

/-- For every `β > 0`, there exists `0 < α ≤ 1 / 2` such that for all `n, m : ℕ` with
`m ≤ α * n`, the truncated binomial sum `∑ i ∈ Finset.range (m + 1), (n.choose i : ℝ)` is at
most `(2 : ℝ) ^ (β * n)`. -/
theorem sum_choose_le_two_rpow {β : ℝ} (hβ : 0 < β) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧
      ∀ (n m : ℕ), (m : ℝ) ≤ α * (n : ℝ) →
        (∑ i ∈ Finset.range (m + 1), (n.choose i : ℝ)) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
  obtain ⟨α, hα_pos, hα_half, hbound⟩ :=
    sum_choose_mul_pow_le_two_rpow (c := 1) le_rfl hβ
  refine ⟨α, hα_pos, hα_half, fun n m hm ↦ ?_⟩
  simpa using hbound n m hm

/-- For every `β > 0`, there exists `0 < α ≤ 1 / 2` such that for all `n, m : ℕ` with
`m ≤ α * n`, the weighted binomial sum `∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * 3 ^ z`
is at most `(2 : ℝ) ^ (β * n)`. -/
theorem sum_choose_mul_three_pow_le_two_rpow {β : ℝ} (hβ : 0 < β) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧
      ∀ (n m : ℕ), (m : ℝ) ≤ α * (n : ℝ) →
        (∑ z ∈ Finset.range (m + 1), (n.choose z : ℝ) * (3 : ℝ) ^ z) ≤
          (2 : ℝ) ^ (β * (n : ℝ)) :=
  sum_choose_mul_pow_le_two_rpow (c := 3) (by norm_num) hβ

/-- Every nonnegative linear function `C * (n + 1)` is eventually dominated by
`(2 : ℝ) ^ (β * n)` for any `β > 0`. -/
theorem linear_mul_le_two_rpow {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
  let r : ℝ := (2 : ℝ) ^ β
  have hr : 1 < r := Real.one_lt_rpow one_lt_two hβ
  let c : ℝ := r - 1
  have hc : 0 < c := sub_pos.2 hr
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * C / c ^ 2)
  refine ⟨max 3 N, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 3 N) hn
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_ge_N : 4 * C / c ^ 2 ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hnN)
  have h4C : 4 * C ≤ (n : ℝ) * c ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc)).1 hn_ge_N
  have hlin : C * ((n : ℝ) + 1) ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) - 1) := by linarith
    have h2 : C * ((n : ℝ) + 1) ≤ 2 * C * ((n : ℝ) - 1) := by nlinarith
    have h3 : 2 * C * ((n : ℝ) - 1) ≤ ((n : ℝ) * c ^ 2 / 2) * ((n : ℝ) - 1) := by
      have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by linarith
      have h2C : 2 * C ≤ (n : ℝ) * c ^ 2 / 2 := by linarith
      exact mul_le_mul_of_nonneg_right h2C hn1_nonneg
    linarith
  have hchoose2 : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    Nat.cast_choose_two ℝ n
  have hpow : (n.choose 2 : ℝ) * c ^ 2 ≤ (1 + c) ^ n := by
    have hrhs : (1 + c) ^ n =
        ∑ k ∈ Finset.range (n + 1), c ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
      rw [add_comm, add_pow]
    rw [hrhs]
    have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have hle := Finset.single_le_sum
      (f := fun k ↦ c ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  calc C * ((n : ℝ) + 1)
      ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ^ 2 := hlin
    _ = (n.choose 2 : ℝ) * c ^ 2 := by rw [hchoose2]
    _ ≤ (1 + c) ^ n := hpow
    _ = r ^ n := by simp [c]
    _ = ((2 : ℝ) ^ β) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ (β * (n : ℝ)) := (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) β (n : ℝ)).symm

/-- Every nonnegative constant `C` is eventually dominated by `(2 : ℝ) ^ (β * n)` for any
`β > 0`. -/
theorem const_le_two_rpow {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := linear_mul_le_two_rpow hC hβ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h1 : C ≤ C * ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using mul_le_mul_of_nonneg_left hn1 hC
  exact le_trans h1 (hn₀ n hn)

/-- Elementary power bound: `(3 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k)` for all `k : ℕ`. -/
theorem three_pow_le_two_pow_two_mul (k : ℕ) :
    (3 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := by
  calc (3 : ℝ) ^ k
      ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    _ = ((2 : ℝ) ^ (2 : ℕ)) ^ k := by norm_num
    _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]
    _ = (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast 2 (2 * k)).symm
    _ = (2 : ℝ) ^ (2 * (k : ℝ)) := by push_cast; rfl

end Asymptotics

end Papers.arxiv_2607_12980
