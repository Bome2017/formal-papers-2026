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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.LexCompression
public import Papers.arxiv_2605_22813.PuncturedRM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_22813.Prelims

/-!
# Matching Query Complexity Lower Bound for Online Erasure Testing (Section 6.3, Theorem 6.7)

This module formalizes **Theorem 6.7** (`thm:lower bound for all fields`, `main.tex:1491-1496`) of
`arXiv:2605.22813` (extending Ben-Eliezer–Kelman–Meir–Raskhodnikova 2024, Theorem 1.2, to all
finite fields via **Lemma 6.6** in `PuncturedRM.lean`):

## Main results

* `online_erasure_lower_bound`: **Theorem 6.7** (`main.tex:1491-1496`) for fixed-rate `t`-online
  erasure adversaries — for every finite field `F` of size `q` and degree `d`, there exists
  `n₀ = n₀(d, q)` such that for all `n ≥ n₀`, `ε ∈ (0, 1/3]`, and `t : ℕ`, any `Q`-query
  fixed-rate `t`-online erasure `ε`-tester for $\mathrm{RM}[n, q, d]$ satisfies
  $|M_q^n(t)_{\le d}| \le Q$ (and when $1 \le d$ and $1 \le t \le q^n$,
  $(\lfloor \log_q t \rfloor / d)^d \le Q$).
* `online_erasure_lower_bound_budgetManaging`: corollary of **Theorem 6.7** for budget-managing
  `t`-online erasure testers (`IsOnlineErasureTester`).
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Filter Topology

section RandomFunctionFarness

private theorem exp_neg_third_le : Real.exp (-(1 : ℝ) / 3) ≤ 3 / 4 := by
  have h1 : (4 : ℝ) / 3 ≤ Real.exp ((1 : ℝ) / 3) := by
    linarith [Real.add_one_le_exp ((1 : ℝ) / 3)]
  rw [neg_div, Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) h1
  linarith

private theorem exp_ninth_le : Real.exp ((1 : ℝ) / 9) ≤ 9 / 8 := by
  have h1 : (8 : ℝ) / 9 ≤ Real.exp (-(1 : ℝ) / 9) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 9)]
  have h2 : Real.exp ((1 : ℝ) / 9) = (Real.exp (-(1 : ℝ) / 9))⁻¹ := by
    rw [neg_div, Real.exp_neg, inv_inv]
  rw [h2]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 9) h1
  linarith

/-- Exponential-moment bound on the Hamming ball of relative radius `1/3` around any fixed function
`g : (Fin n → F) → F`. -/
private theorem card_hammingBall_third_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (g : (Fin n → F) → F) :
    ((Finset.univ.filter fun f : (Fin n → F) → F ↦
        (hammingDist f g : ℝ) ≤ ((Fintype.card F ^ n : ℕ) : ℝ) / 3).card : ℝ) ≤
      (63 / 64 : ℝ) ^ (Fintype.card F ^ n) * (Fintype.card ((Fin n → F) → F) : ℝ) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := card_field_ge_two F
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set N := q ^ n
  have hcardX : Fintype.card (Fin n → F) = N := by simp [N, q]
  let c : ℝ := Real.exp (-(1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : c ≤ 3 / 4 := exp_neg_third_le
  let B : Finset ((Fin n → F) → F) :=
    Finset.univ.filter fun f ↦ (hammingDist f g : ℝ) ≤ (N : ℝ) / 3
  -- Express `exp(-hammingDist f g / 3)` as a product over `x : Fin n → F`
  have hexp_prod : ∀ f : (Fin n → F) → F,
      Real.exp (-(hammingDist f g : ℝ) / 3) =
        ∏ x : Fin n → F, if f x = g x then (1 : ℝ) else c := by
    intro f
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hflt : (Finset.univ.filter fun x : Fin n → F ↦ ¬ f x = g x).card = hammingDist f g := rfl
    rw [hflt]
    change Real.exp (-(hammingDist f g : ℝ) / 3) = (Real.exp (-(1 : ℝ) / 3)) ^ hammingDist f g
    rw [← Real.exp_nat_mul]
    congr 1; ring
  -- Evaluate `∑ f, exp(-hammingDist f g / 3)` via `Fintype.prod_sum`
  have hsum_all : ∑ f : (Fin n → F) → F, Real.exp (-(hammingDist f g : ℝ) / 3) =
      (1 + ((q : ℝ) - 1) * c) ^ N := by
    simp_rw [hexp_prod]
    rw [← Fintype.prod_sum (fun (x : Fin n → F) (y : F) ↦ if y = g x then (1 : ℝ) else c)]
    have hinner : ∀ x : Fin n → F,
        ∑ y : F, (if y = g x then (1 : ℝ) else c) = 1 + ((q : ℝ) - 1) * c := fun x ↦ by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have h1 : (Finset.univ.filter fun y : F ↦ y = g x).card = 1 := by
        rw [Finset.filter_eq']; simp
      have h2 : (Finset.univ.filter fun y : F ↦ ¬ y = g x).card = q - 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
          (p := fun y : F ↦ y = g x)
        rw [Finset.card_univ, h1] at htot
        omega
      rw [h1, h2]
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
      rw [hcast]
      norm_num
    simp_rw [hinner]
    rw [Finset.prod_const, Finset.card_univ, hcardX]
  -- Markov inequality on `B`
  have hmarkov : (B.card : ℝ) * Real.exp (-(N : ℝ) / 9) ≤ (1 + ((q : ℝ) - 1) * c) ^ N := by
    calc (B.card : ℝ) * Real.exp (-(N : ℝ) / 9)
        = ∑ _f ∈ B, Real.exp (-(N : ℝ) / 9) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ B, Real.exp (-(hammingDist f g : ℝ) / 3) := by
          refine Finset.sum_le_sum fun f hf ↦ Real.exp_le_exp.mpr ?_
          have hle := (Finset.mem_filter.mp hf).2
          linarith
      _ ≤ ∑ f : (Fin n → F) → F, Real.exp (-(hammingDist f g : ℝ) / 3) :=
          Finset.sum_le_univ_sum_of_nonneg fun f ↦ (Real.exp_pos _).le
      _ = (1 + ((q : ℝ) - 1) * c) ^ N := hsum_all
  have hbase : Real.exp ((1 : ℝ) / 9) * (1 + ((q : ℝ) - 1) * c) ≤ (63 / 64 : ℝ) * (q : ℝ) := by
    have h1 : 1 + ((q : ℝ) - 1) * c ≤ (7 / 8 : ℝ) * (q : ℝ) := by nlinarith
    have h2 : Real.exp ((1 : ℝ) / 9) ≤ 9 / 8 := exp_ninth_le
    have h3 : 0 ≤ 1 + ((q : ℝ) - 1) * c := by nlinarith
    nlinarith
  have hmul_pos : 0 < Real.exp ((N : ℝ) / 9) := Real.exp_pos _
  have hcard_le : (B.card : ℝ) ≤ (Real.exp ((1 : ℝ) / 9) * (1 + ((q : ℝ) - 1) * c)) ^ N := by
    have hstep := mul_le_mul_of_nonneg_right hmarkov hmul_pos.le
    rw [mul_assoc, ← Real.exp_add] at hstep
    have hzero : -(N : ℝ) / 9 + (N : ℝ) / 9 = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at hstep
    have hexpN : Real.exp ((N : ℝ) / 9) = (Real.exp ((1 : ℝ) / 9)) ^ N := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexpN, ← mul_pow, mul_comm (1 + ((q : ℝ) - 1) * c)] at hstep
    exact hstep
  have hpow_le : (Real.exp ((1 : ℝ) / 9) * (1 + ((q : ℝ) - 1) * c)) ^ N ≤
      ((63 / 64 : ℝ) * (q : ℝ)) ^ N := by
    refine pow_le_pow_left₀ ?_ hbase N
    have : 0 ≤ 1 + ((q : ℝ) - 1) * c := by nlinarith
    exact mul_nonneg (Real.exp_pos _).le this
  have hcardAll : (Fintype.card ((Fin n → F) → F) : ℝ) = (q : ℝ) ^ N := by
    rw [Fintype.card_fun, hcardX]
    exact_mod_cast rfl
  rw [hcardAll, ← mul_pow]
  exact hcard_le.trans hpow_le

private theorem choose_add_le_pow (n d : ℕ) : Nat.choose (n + d) d ≤ (n + d) ^ d := by
  have h1 : d.factorial * Nat.choose (n + d) d = (n + d).descFactorial d :=
    (Nat.descFactorial_eq_factorial_mul_choose (n + d) d).symm
  have h2 : (n + d).descFactorial d ≤ (n + d) ^ d := Nat.descFactorial_le_pow (n + d) d
  have h3 : 1 * Nat.choose (n + d) d ≤ d.factorial * Nat.choose (n + d) d :=
    Nat.mul_le_mul_right _ (Nat.factorial_pos d)
  omega

/-- Asymptotic threshold: for fixed `q ≥ 2` and `d : ℕ`, for all sufficiently large `n`,
`q ^ Nat.choose (n + d) d * (63 / 64) ^ (q ^ n) < 1 / 6`. -/
private theorem exists_nat_threshold_far (q d : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (q : ℝ) ^ Nat.choose (n + d) d * (63 / 64 : ℝ) ^ (q ^ n) < 1 / 6 := by
  -- Use `tendsto_pow_const_div_const_pow_of_one_lt d (1 < 2)` to dominate `(n + d)^d` by `2^n`!
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  set C : ℝ := 64 * (4 + (q : ℝ)) * (2 : ℝ) ^ d
  have hC_pos : 0 < C := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend (1 / C) (div_pos one_pos hC_pos)
  refine ⟨max M 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right M 1) hn
  have hmM : M ≤ n + d := le_trans (le_max_left M 1) (by omega)
  have hdist := hM (n + d) hmM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Nat.cast_add] at hdist
  have hpow_dom : 64 * (4 + (q : ℝ)) * ((n + d : ℝ) ^ d) < (2 : ℝ) ^ n := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + d) := by positivity
    have hmul : ((n + d : ℝ) ^ d) / (2 : ℝ) ^ (n + d) * (C * (2 : ℝ) ^ (n + d)) <
        (1 / C) * (C * (2 : ℝ) ^ (n + d)) :=
      mul_lt_mul_of_pos_right hdist (mul_pos hC_pos h2pos)
    have hlhs : ((n + d : ℝ) ^ d) / (2 : ℝ) ^ (n + d) * (C * (2 : ℝ) ^ (n + d)) =
        C * ((n + d : ℝ) ^ d) := by field_simp
    have hrhs : (1 / C) * (C * (2 : ℝ) ^ (n + d)) = (2 : ℝ) ^ (n + d) := by field_simp
    rw [hlhs, hrhs] at hmul
    have h2split : (2 : ℝ) ^ (n + d) = (2 : ℝ) ^ d * (2 : ℝ) ^ n := by rw [pow_add, mul_comm]
    rw [h2split] at hmul
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hmul' : 64 * (4 + (q : ℝ)) * ((n + d : ℝ) ^ d) * (2 : ℝ) ^ d <
        (2 : ℝ) ^ n * (2 : ℝ) ^ d := by
      calc 64 * (4 + (q : ℝ)) * ((n + d : ℝ) ^ d) * (2 : ℝ) ^ d
          = C * ((n + d : ℝ) ^ d) := by simp [C]; ring
        _ < (2 : ℝ) ^ d * (2 : ℝ) ^ n := hmul
        _ = (2 : ℝ) ^ n * (2 : ℝ) ^ d := mul_comm _ _
    exact lt_of_mul_lt_mul_right hmul' h2d_pos.le
  have hnd_ge1 : (1 : ℝ) ≤ (n + d : ℝ) ^ d := by
    have h1 : (1 : ℝ) ≤ (n + d : ℝ) := by exact_mod_cast (show 1 ≤ n + d by omega)
    exact one_le_pow₀ h1
  have hnat_dom : 64 * (3 + q * (n + d) ^ d + 1) ≤ q ^ n := by
    have hreal : (64 * (3 + q * (n + d) ^ d + 1) : ℝ) < (q : ℝ) ^ n := by
      have h2le : (2 : ℝ) ^ n ≤ (q : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) n
      have h1 : (64 * (3 + q * (n + d) ^ d + 1) : ℝ) =
          64 * (4 + (q : ℝ) * ((n + d : ℝ) ^ d)) := by ring
      rw [h1]
      have h2 : 4 + (q : ℝ) * ((n + d : ℝ) ^ d) ≤ (4 + (q : ℝ)) * ((n + d : ℝ) ^ d) := by nlinarith
      linarith
    have hcast : ((64 * (3 + q * (n + d) ^ d + 1) : ℕ) : ℝ) < ((q ^ n : ℕ) : ℝ) := by
      simpa using hreal
    exact Nat.le_of_lt (Nat.cast_lt.mp hcast)
  -- Compare `6 * q ^ choose (n + d) d` with `(64 / 63) ^ (q ^ n)` via `(64 / 63)^64 ≥ 2`!
  have hbern : (2 : ℝ) ≤ (64 / 63 : ℝ) ^ 64 := by
    have h1 : (1 : ℝ) + (64 : ℕ) * (1 / 63 : ℝ) ≤ (1 + (1 / 63 : ℝ)) ^ 64 :=
      one_add_mul_le_pow (by norm_num) 64
    have h2 : (1 : ℝ) + (1 / 63 : ℝ) = 64 / 63 := by norm_num
    rw [h2] at h1
    norm_num at h1 ⊢
  have hq_le_2q : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have hlhs_le : 6 * (q : ℝ) ^ Nat.choose (n + d) d < (2 : ℝ) ^ (3 + q * (n + d) ^ d) := by
    have hch : (q : ℝ) ^ Nat.choose (n + d) d ≤ (q : ℝ) ^ ((n + d) ^ d) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) (choose_add_le_pow n d)
    have hqpow : (q : ℝ) ^ ((n + d) ^ d) ≤ (2 : ℝ) ^ (q * (n + d) ^ d) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hq_le_2q _
    have h6 : (6 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
    rw [pow_add]
    calc 6 * (q : ℝ) ^ Nat.choose (n + d) d
        ≤ 6 * (2 : ℝ) ^ (q * (n + d) ^ d) :=
          mul_le_mul_of_nonneg_left (hch.trans hqpow) (by norm_num)
      _ < (2 : ℝ) ^ 3 * (2 : ℝ) ^ (q * (n + d) ^ d) :=
          mul_lt_mul_of_pos_right h6 (by positivity)
  have hrhs_ge : (2 : ℝ) ^ (3 + q * (n + d) ^ d) ≤ (64 / 63 : ℝ) ^ (q ^ n) := by
    calc (2 : ℝ) ^ (3 + q * (n + d) ^ d)
        ≤ ((64 / 63 : ℝ) ^ 64) ^ (3 + q * (n + d) ^ d) :=
          pow_le_pow_left₀ (by norm_num) hbern _
      _ = (64 / 63 : ℝ) ^ (64 * (3 + q * (n + d) ^ d)) := by rw [← pow_mul]
      _ ≤ (64 / 63 : ℝ) ^ (q ^ n) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  have hstrict : 6 * (q : ℝ) ^ Nat.choose (n + d) d < (64 / 63 : ℝ) ^ (q ^ n) :=
    lt_of_lt_of_le hlhs_le hrhs_ge
  have hinv : (63 / 64 : ℝ) ^ (q ^ n) = ((64 / 63 : ℝ) ^ (q ^ n))⁻¹ := by
    rw [← inv_pow]; congr 1; norm_num
  rw [hinv]
  have hpos : (0 : ℝ) < (64 / 63 : ℝ) ^ (q ^ n) := by positivity
  rw [mul_inv_lt_iff₀ hpos]
  linarith

/-- For every finite field `F` and degree `d`, there exists `n₀(d, q)` such that for all `n ≥ n₀`,
fewer than `1 / 6` of all functions `(Fin n → F) → F` fail to be `(1 / 3)`-far from
`rmCode F d n`. -/
private theorem card_not_isFar_rmCode_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (({f : (Fin n → F) → F | ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)}.ncard : ℕ) : ℝ) <
        (Fintype.card ((Fin n → F) → F) : ℝ) / 6 := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_nat_threshold_far (Fintype.card F) d (card_field_ge_two F)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hncard_eq : {f : (Fin n → F) → F | ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)}.ncard =
      (Finset.univ.filter fun f : (Fin n → F) → F ↦
        ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)).card := by
    have hset : ((Finset.univ.filter fun f : (Fin n → F) → F ↦
        ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)) : Set ((Fin n → F) → F)) =
        {f : (Fin n → F) → F | ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)} := by
      ext f; simp
    rw [← hset, Set.ncard_coe_finset]
  rw [hncard_eq]
  set N := Fintype.card F ^ n
  let Ball (g : (Fin n → F) → F) : Finset ((Fin n → F) → F) :=
    Finset.univ.filter fun f ↦ (hammingDist f g : ℝ) ≤ (N : ℝ) / 3
  let RMfin : Finset ((Fin n → F) → F) :=
    Finset.univ.filter fun g ↦ g ∈ rmCode F d n
  have hsub : (Finset.univ.filter fun f : (Fin n → F) → F ↦
        ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)) ⊆ RMfin.biUnion Ball := by
    intro f hf
    have hnot : ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3) := (Finset.mem_filter.mp hf).2
    rw [isFar_iff] at hnot
    have hlt : distToFamily f (rmCode F d n) < (1 : ℝ) / 3 := not_le.mp hnot
    have hne : (rmCode F d n).Nonempty := ⟨0, Submodule.zero_mem _⟩
    obtain ⟨g, hgRM, hgEq⟩ := exists_closest_in_family f hne
    have hrlt : relHammingDist f g < (1 : ℝ) / 3 := hgEq.symm ▸ hlt
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgRM⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdist := relHammingDist_eq_div f g
    rw [hdist] at hrlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast pow_pos (Fintype.card_pos (α := F)) n
    have hNcast : ((Fintype.card F : ℝ) ^ n) = (N : ℝ) := by simp [N]
    rw [hNcast, div_lt_iff₀ hNpos] at hrlt
    linarith
  have hRMcard : RMfin.card ≤ Fintype.card F ^ Nat.choose (n + d) d := by
    have h1 : RMfin.card = (rmCode F d n).ncard := by
      have hset : (RMfin : Set ((Fin n → F) → F)) = rmCode F d n := by
        ext g; simp [RMfin]
      rw [← hset, Set.ncard_coe_finset]
    rw [h1]
    exact ncard_rmCode_le n d
  have hcard_all_pos : (0 : ℝ) < (Fintype.card ((Fin n → F) → F) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := (Fin n → F) → F)
  calc ((Finset.univ.filter fun f : (Fin n → F) → F ↦
          ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)).card : ℝ)
      ≤ ((RMfin.biUnion Ball).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ g ∈ RMfin, ((Ball g).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ RMfin, ((63 / 64 : ℝ) ^ N * (Fintype.card ((Fin n → F) → F) : ℝ)) :=
        Finset.sum_le_sum fun g _ ↦ card_hammingBall_third_le n g
    _ = (RMfin.card : ℝ) * ((63 / 64 : ℝ) ^ N * (Fintype.card ((Fin n → F) → F) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card F : ℝ) ^ Nat.choose (n + d) d) *
          ((63 / 64 : ℝ) ^ N * (Fintype.card ((Fin n → F) → F) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hRMcard
    _ = ((Fintype.card F : ℝ) ^ Nat.choose (n + d) d * (63 / 64 : ℝ) ^ N) *
          (Fintype.card ((Fin n → F) → F) : ℝ) := by ring
    _ < (1 / 6 : ℝ) * (Fintype.card ((Fin n → F) → F) : ℝ) :=
        mul_lt_mul_of_pos_right (hn₀ n hn) hcard_all_pos
    _ = (Fintype.card ((Fin n → F) → F) : ℝ) / 6 := by ring

end RandomFunctionFarness

section OnlineClosureAdversary

/-- Linear-span evaluation closure of a queried subset `U ⊆ F^n` with respect to `RM[n, q, d]`:
all points `y ∈ F^n` whose evaluation functional lies in the span of `{ev_z | z ∈ U}`, i.e., every
codeword vanishing on `U` also vanishes at `y`. -/
private noncomputable def evalClosure (F : Type*) [Field F] [Fintype F] {n : ℕ} (d : ℕ)
    (U : Finset (Fin n → F)) : Finset (Fin n → F) := by
  classical
  exact Finset.univ.filter fun y : Fin n → F ↦
    ∀ f : Cslib.Code.reedMuller F n d, (∀ z ∈ U, f.1 z = 0) → f.1 y = 0

/-- Recursive state `(U, E)` of the closure-erasing online adversary after `i` queries `h`:
`U` records the linearly independent revealed queries and `E` records the erased points. -/
private noncomputable def closureState (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d t : ℕ) :
    ∀ i : ℕ, (Fin i → (Fin n → F)) → Finset (Fin n → F) × Finset (Fin n → F)
  | 0, _ => (∅, ∅)
  | i + 1, h =>
    let st := closureState F d t i (fun j ↦ h j.castSucc)
    let U := st.1
    let E := st.2
    let x := h (Fin.last i)
    if x ∈ U ∪ E then (U, E)
    else
      let U' := insert x U
      let C' := evalClosure F d U' \ (U' ∪ E)
      if C'.card ≤ t then (U', E ∪ C') else (U', E)

/-- The fixed-rate `t`-online closure erasure adversary for `RM[n, q, d]` on target function `f`. -/
private noncomputable def closureAdv (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d t : ℕ) (f : (Fin n → F) → F) : OnlineAdversary (Fin n → F) (Option F) :=
  fun i h x ↦ if x ∈ (closureState F d t i h).2 then none else some (f x)

variable {F : Type*} [Field F] [Fintype F]

private theorem mem_evalClosure_iff {n d : ℕ} {U : Finset (Fin n → F)} {y : Fin n → F} :
    y ∈ evalClosure F d U ↔
      ∀ f : Cslib.Code.reedMuller F n d, (∀ z ∈ U, f.1 z = 0) → f.1 y = 0 := by
  classical
  unfold evalClosure
  simp

private theorem subset_evalClosure {n d : ℕ} (U : Finset (Fin n → F)) :
    U ⊆ evalClosure F d U := fun x hx ↦
  mem_evalClosure_iff.mpr fun _ hf ↦ hf x hx

private theorem evalClosure_empty {n d : ℕ} :
    evalClosure F d (∅ : Finset (Fin n → F)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 : (fun _ : Fin n → F ↦ (1 : F)) ∈ Cslib.Code.reedMuller F n d := by
    simpa using Cslib.Code.eval_mem_reedMuller (F := F) (m := n) (d := d) (P := 1) (by simp)
  have h0 : (1 : F) = 0 :=
    mem_evalClosure_iff.mp hy ⟨fun _ ↦ 1, h1⟩ fun _ hz ↦ (Finset.notMem_empty _ hz).elim
  exact one_ne_zero h0

/-- By **Lemma 6.6** (`puncturedRM_finrank_ge`), whenever `U.card ≤ Q < |M_q^n(t)_{\le d}|`,
the evaluation closure `evalClosure F d U` has strictly fewer than `t` points. -/
private theorem card_evalClosure_lt {n d t Q : ℕ} {U : Finset (Fin n → F)}
    (hQ : Q < (lexInitialSegmentDeg (Fintype.card F) n t d).card) (hU : U.card ≤ Q) :
    (evalClosure F d U).card < t := by
  by_contra hge
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
  have hker : LinearMap.ker (rmRestrictMap F (d := d) U) ≤
      LinearMap.ker (rmRestrictMap F (d := d) S) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    ext ⟨y, hyS⟩
    have hyC := mem_evalClosure_iff.mp (hSsub hyS)
    exact hyC f fun z hzU ↦ congrFun hf ⟨z, hzU⟩
  have hfin_le : Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) S)) ≤
      Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) U)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (rmRestrictMap F (d := d) S)
    have h2 := LinearMap.finrank_range_add_finrank_ker (rmRestrictMap F (d := d) U)
    have h3 : Module.finrank F (LinearMap.ker (rmRestrictMap F (d := d) U)) ≤
        Module.finrank F (LinearMap.ker (rmRestrictMap F (d := d) S)) :=
      Submodule.finrank_mono hker
    omega
  have hfinU : Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) U)) ≤ U.card := by
    calc Module.finrank F (LinearMap.range (rmRestrictMap F (d := d) U))
        ≤ Module.finrank F (U → F) := Submodule.finrank_le _
      _ = U.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hlem66 := puncturedRM_finrank_ge (F := F) (d := d) S
  rw [hScard] at hlem66
  omega

/-- Adding a point outside `evalClosure F d U` preserves surjectivity of `rmRestrictMap`. -/
private theorem surjective_rmRestrictMap_insert [DecidableEq F] {n d : ℕ}
    {U : Finset (Fin n → F)} {x : Fin n → F}
    (hsurj : Function.Surjective (rmRestrictMap F (d := d) U))
    (hx : x ∉ evalClosure F d U) :
    Function.Surjective (rmRestrictMap F (d := d) (insert x U)) := by
  have hx' := mt mem_evalClosure_iff.mpr hx
  push Not at hx'
  obtain ⟨f₀, hf₀_zero, hf₀_ne⟩ := hx'
  intro v
  obtain ⟨g, hg⟩ := hsurj fun z : U ↦ v ⟨z.1, Finset.mem_insert_of_mem z.2⟩
  let c : F := (v ⟨x, Finset.mem_insert_self x U⟩ - g.1 x) * (f₀.1 x)⁻¹
  refine ⟨g + c • f₀, funext fun ⟨y, hy⟩ ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with hxy | hyU
  · subst hxy
    change g.1 y + c * f₀.1 y = v ⟨y, Finset.mem_insert_self y U⟩
    simp only [c, mul_assoc, inv_mul_cancel₀ hf₀_ne, mul_one, add_sub_cancel]
  · change g.1 y + c * f₀.1 y = v ⟨y, Finset.mem_insert_of_mem hyU⟩
    rw [hf₀_zero y hyU, mul_zero, add_zero]
    exact congrFun hg ⟨y, hyU⟩

variable [DecidableEq F]

private theorem closureState_step_mono {n d t : ℕ} (i : ℕ) (h : Fin (i + 1) → (Fin n → F)) :
    let st := closureState F d t i (fun j ↦ h j.castSucc)
    let st' := closureState F d t (i + 1) h
    st.1 ⊆ st'.1 ∧ st.2 ⊆ st'.2 ∧ (st'.2 \ st.2).card ≤ t := by
  dsimp only [closureState]
  set st := closureState F d t i (fun j ↦ h j.castSucc)
  set x := h (Fin.last i)
  by_cases hx : x ∈ st.1 ∪ st.2
  · simp only [hx, ↓reduceIte, Finset.sdiff_self, Finset.card_empty]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Nat.zero_le t⟩
  · simp only [hx, ↓reduceIte]
    set U' := insert x st.1
    set C' := evalClosure F d U' \ (U' ∪ st.2)
    by_cases hC : C'.card ≤ t
    · simp only [hC, ↓reduceIte]
      refine ⟨Finset.subset_insert _ _, Finset.subset_union_left, ?_⟩
      refine le_trans (Finset.card_le_card ?_) hC
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_union] at hy
      exact hy.1.resolve_left hy.2
    · simp only [hC, ↓reduceIte, Finset.sdiff_self, Finset.card_empty]
      exact ⟨Finset.subset_insert _ _, Finset.Subset.rfl, Nat.zero_le t⟩

private theorem closureAdv_isErasure {n d t : ℕ} (f : (Fin n → F) → F) :
    IsErasureAdversary f (closureAdv F d t f) := by
  classical
  rw [isErasureAdversary_iff]
  refine ⟨fun h ↦ funext fun x ↦ by simp [closureAdv, closureState], fun hist i x ↦ ?_⟩
  have hsub := (closureState_step_mono (F := F) (d := d) (t :=
    t) i (fun j : Fin (i + 1) ↦ hist j.1)).2.1
  by_cases h1 : x ∈ (closureState F d t i (fun j : Fin i ↦ hist j.1)).2
  · right
    have h2 : x ∈ (closureState F d t (i + 1) (fun j : Fin (i + 1) ↦ hist j.1)).2 := hsub h1
    simp [closureAdv, h2]
  · by_cases h2 : x ∈ (closureState F d t (i + 1) (fun j : Fin (i + 1) ↦ hist j.1)).2
    · right; simp [closureAdv, h2]
    · left; simp [closureAdv, h1, h2]

private theorem closureAdv_isFixedRate {n d t : ℕ} (f : (Fin n → F) → F) :
    IsFixedRateAdversary (t : ℝ) (fun x ↦ some (f x)) (closureAdv F d t f) := by
  classical
  rw [isFixedRateAdversary_iff]
  refine ⟨fun h ↦ funext fun x ↦ by simp [closureAdv, closureState], fun hist i ↦ ?_⟩
  have hfloor : Nat.floor (((i : ℝ) + 1) * (t : ℝ)) - Nat.floor ((i : ℝ) * (t : ℝ)) = t := by
    have h1 : ((i : ℝ) + 1) * (t : ℝ) = (((i + 1) * t : ℕ) : ℝ) := by push_cast; ring
    have h2 : (i : ℝ) * (t : ℝ) = ((i * t : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2, Nat.floor_natCast, Nat.floor_natCast, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [hfloor]
  have hstep := closureState_step_mono (F := F) (d := d) (t := t) i (fun j : Fin (i + 1) ↦ hist j.1)
  have hsub_ham : (Finset.univ.filter fun x : Fin n → F ↦
        closureAdv F d t f i (fun j ↦ hist j.1) x ≠
          closureAdv F d t f (i + 1) (fun j ↦ hist j.1) x) ⊆
      (closureState F d t (i + 1) (fun j : Fin (i + 1) ↦ hist j.1)).2 \
        (closureState F d t i (fun j : Fin i ↦ hist j.1)).2 := by
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_sdiff]
    by_cases h1 : x ∈ (closureState F d t i (fun j : Fin i ↦ hist j.1)).2
    · have h2 := hstep.2.1 h1
      simp [closureAdv, h1, h2] at hne
    · refine ⟨?_, h1⟩
      by_contra h2
      simp [closureAdv, h1, h2] at hne
  exact (Finset.card_le_card hsub_ham).trans hstep.2.2

/-- Key invariants of `closureState` whenever `i ≤ Q < |M_q^n(t)_{\le d}|`:
(1) `U.card ≤ i`, (2) `evalClosure F d U ⊆ U ∪ E`, (3) `rmRestrictMap F U` is surjective, and
(4) `Disjoint U E`. -/
private theorem closureState_invariants {n d t Q : ℕ}
    (hQ : Q < (lexInitialSegmentDeg (Fintype.card F) n t d).card) :
    ∀ (i : ℕ) (_hi : i ≤ Q) (h : Fin i → (Fin n → F)),
      let st := closureState F d t i h
      st.1.card ≤ i ∧
        evalClosure F d st.1 ⊆ st.1 ∪ st.2 ∧
        Function.Surjective (rmRestrictMap F (d := d) st.1) ∧
        Disjoint st.1 st.2 := by
  classical
  intro i
  induction i with
  | zero =>
    intro _ _
    dsimp only [closureState]
    refine ⟨le_rfl, ?_, ?_, Finset.disjoint_empty_left _⟩
    · rw [evalClosure_empty]; exact Finset.empty_subset _
    · intro v
      refine ⟨0, funext fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩
  | succ i ih =>
    intro hi h
    obtain ⟨hcard, hclos, hsurj, hdisj⟩ := ih (Nat.le_of_succ_le hi) (fun j ↦ h j.castSucc)
    set st := closureState F d t i (fun j ↦ h j.castSucc)
    set x := h (Fin.last i)
    by_cases hx : x ∈ st.1 ∪ st.2
    · have hst_eq : closureState F d t (i + 1) h = (st.1, st.2) := by
        simp only [closureState, st, x, hx, ↓reduceIte]
      dsimp only
      rw [hst_eq]
      exact ⟨Nat.le_succ_of_le hcard, hclos, hsurj, hdisj⟩
    · set U' := insert x st.1
      have hU'_card : U'.card ≤ i + 1 := by
        have := Finset.card_insert_le x st.1
        change (insert x st.1).card ≤ i + 1
        omega
      have hC_lt : (evalClosure F d U').card < t :=
        card_evalClosure_lt hQ (hU'_card.trans hi)
      set C' := evalClosure F d U' \ (U' ∪ st.2)
      have hC_le : C'.card ≤ t :=
        (Finset.card_le_card Finset.sdiff_subset).trans (Nat.le_of_lt hC_lt)
      have hst_eq : closureState F d t (i + 1) h = (U', st.2 ∪ C') := by
        simp only [closureState, st, x, U', C', hx, hC_le, ↓reduceIte]
      dsimp only
      rw [hst_eq]
      have hx_not_clos : x ∉ evalClosure F d st.1 := fun hmem ↦ hx (hclos hmem)
      refine ⟨hU'_card, ?_, surjective_rmRestrictMap_insert hsurj hx_not_clos, ?_⟩
      · intro y hy
        by_cases hyUE : y ∈ U' ∪ st.2
        · rcases Finset.mem_union.mp hyUE with hyU' | hyE
          · exact Finset.mem_union_left _ hyU'
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hyE)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, hyUE⟩))
      · rw [Finset.disjoint_left]
        intro y hyU' hyEC
        rcases Finset.mem_union.mp hyEC with hyE | hyC
        · rcases Finset.mem_insert.mp hyU' with rfl | hyU
          · exact hx (Finset.mem_union_right _ hyE)
          · exact Finset.disjoint_left.mp hdisj hyU hyE
        · exact (Finset.mem_sdiff.mp hyC).2 (Finset.mem_union_left _ hyU')

end OnlineClosureAdversary

section ExactFiberIndistinguishability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem closureState_U_subset_of_le {n d t Q : ℕ} (h : Fin Q → (Fin n → F)) :
    ∀ {k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ Q),
      (closureState F d t k₁ (fun j ↦ h ⟨j.1, lt_of_lt_of_le j.2 (hk12.trans hk2)⟩)).1 ⊆
        (closureState F d t k₂ (fun j ↦ h ⟨j.1, lt_of_lt_of_le j.2 hk2⟩)).1 := by
  intro k₁ k₂ hk12 hk2
  induction k₂ with
  | zero =>
    have hk1 : k₁ = 0 := Nat.le_zero.mp hk12
    subst hk1
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk12 with rfl | hlt
    · exact Finset.Subset.rfl
    · have h1 := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk2)
      have h2 := (closureState_step_mono (F := F) (d := d) (t := t) k
        (fun j : Fin (k + 1) ↦ h ⟨j.1, lt_of_lt_of_le j.2 hk2⟩)).1
      exact h1.trans h2

private theorem closureState_U_mem_exists_step {n d t Q : ℕ} (h : Fin Q → (Fin n → F)) :
    ∀ (k : ℕ) (hk : k ≤ Q) {x : Fin n → F},
      x ∈ (closureState F d t k (fun j ↦ h ⟨j.1, lt_of_lt_of_le j.2 hk⟩)).1 →
        ∃ (j : ℕ) (hj : j < k),
          h ⟨j, lt_of_lt_of_le hj hk⟩ = x ∧
            x ∉ (closureState F d t j (fun m ↦ h ⟨m.1,
              lt_of_lt_of_le m.2 (hj.le.trans hk)⟩)).2 := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ _ hx
    simp [closureState] at hx
  | succ k ih =>
    intro hk x hx
    dsimp only [closureState] at hx
    simp only [Fin.val_last, Fin.val_castSucc] at hx
    set st := closureState F d t k (fun j ↦ h ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩)
    set q := h ⟨k, hk⟩
    by_cases hq : q ∈ st.1 ∪ st.2
    · simp only [st, q, hq, ↓reduceIte] at hx
      obtain ⟨j, hj, hjeq, hjnot⟩ := ih (Nat.le_of_succ_le hk) hx
      exact ⟨j, Nat.lt_succ_of_lt hj, hjeq, hjnot⟩
    · simp only [st, q, hq, ↓reduceIte] at hx
      have hxU' : x ∈ insert q st.1 := by
        split_ifs at hx <;> exact hx
      rcases Finset.mem_insert.mp hxU' with rfl | hxU
      · exact ⟨k, Nat.lt_succ_self k, rfl, fun hE ↦ hq (Finset.mem_union_right _ hE)⟩
      · obtain ⟨j, hj, hjeq, hjnot⟩ := ih (Nat.le_of_succ_le hk) hxU
        exact ⟨j, Nat.lt_succ_of_lt hj, hjeq, hjnot⟩

private theorem detTranscript_prefix_eq {X Y : Type*} {Q : ℕ} (T : DetOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) :
    ∀ (k : ℕ) (hk : k ≤ Q) (j : Fin k),
      detTranscript T adv k hk j = detTranscript T adv Q le_rfl ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ Q) (k : ℕ) (hkm : k ≤ m) (j : Fin k),
      detTranscript T adv k (hkm.trans hm) j =
        detTranscript T adv m hm ⟨j.1, lt_of_lt_of_le j.2 hkm⟩ by
    intro k hk j
    exact h Q le_rfl k hk j
  intro m hm
  induction m with
  | zero =>
    intro k hkm j
    have hk0 : k = 0 := Nat.le_zero.mp hkm
    subst hk0; exact Fin.elim0 j
  | succ m ih =>
    intro k hkm j
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hk_le : k ≤ m := Nat.le_of_lt_succ hlt
      rw [detTranscript_succ T adv m hm]
      have hcast : (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin (m + 1)) =
          (⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ : Fin m).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hm) k hk_le j

/-- Exact fiber characterization: two functions `f` and `f₀` yield the same `Q`-query transcript
against `closureAdv F d t` if and only if they agree on the revealed independent set `U_τ`. -/
private theorem detTranscript_closureAdv_eq_iff {n d t Q : ℕ}
    (T : DetOnlineTester (Fin n → F) (Option F) Q) (f₀ f : (Fin n → F) → F) :
    let τ := detTranscript T (closureAdv F d t f₀) Q le_rfl
    let Uτ := (closureState F d t Q (fun j ↦ (τ j).1)).1
    detTranscript T (closureAdv F d t f) Q le_rfl = τ ↔ ∀ x ∈ Uτ, f x = f₀ x := by
  classical
  intro τ Uτ
  constructor
  · intro hEq x hxU
    obtain ⟨j, hjQ, hjeq, hjnotE⟩ := closureState_U_mem_exists_step (F := F) (d := d) (t := t)
      (fun m ↦ (τ m).1) Q le_rfl hxU
    have hstep_f :=
      detTranscript_prefix_eq T (closureAdv F d t f) (j + 1) hjQ (Fin.last j)
    have hstep_f0 :=
      detTranscript_prefix_eq T (closureAdv F d t f₀) (j + 1) hjQ (Fin.last j)
    rw [detTranscript_succ T (closureAdv F d t f) j hjQ] at hstep_f
    rw [detTranscript_succ T (closureAdv F d t f₀) j hjQ] at hstep_f0
    dsimp only at hstep_f hstep_f0
    rw [Fin.snoc_last] at hstep_f hstep_f0
    simp only [Fin.val_last] at hstep_f hstep_f0
    have hprev_eq :
        (fun m : Fin j ↦
          (detTranscript T (closureAdv F d t f) j (Nat.le_of_succ_le hjQ) m).1) =
        fun m : Fin j ↦ (τ ⟨m.1, lt_trans m.2 hjQ⟩).1 := by
      ext m
      rw [detTranscript_prefix_eq T (closureAdv F d t f) j (Nat.le_of_succ_le hjQ) m, hEq]
    have hprev0_eq :
        (fun m : Fin j ↦
          (detTranscript T (closureAdv F d t f₀) j (Nat.le_of_succ_le hjQ) m).1) =
        fun m : Fin j ↦ (τ ⟨m.1, lt_trans m.2 hjQ⟩).1 := by
      ext m
      rw [detTranscript_prefix_eq T (closureAdv F d t f₀) j (Nat.le_of_succ_le hjQ) m]
    have hq_f : (detTranscript T (closureAdv F d t f) Q le_rfl ⟨j, hjQ⟩).1 = x := by
      rw [hEq]; exact hjeq
    have hq_f0 : (detTranscript T (closureAdv F d t f₀) Q le_rfl ⟨j, hjQ⟩).1 = x := hjeq
    have h1 : (detTranscript T (closureAdv F d t f) Q le_rfl ⟨j, hjQ⟩).2 = some (f x) := by
      have h2 := congrArg Prod.snd hstep_f.symm
      dsimp only at h2
      have hq1 : T.nextQuery ⟨j,
        hjQ⟩ (detTranscript T (closureAdv F d t f) j (Nat.le_of_succ_le hjQ)) = x := by
        have := congrArg Prod.fst hstep_f.symm; dsimp only at this; rw [← hq_f, this]
      rw [h2, hprev_eq, hq1]
      simp [closureAdv, hjnotE]
    have h0 : (detTranscript T (closureAdv F d t f₀) Q le_rfl ⟨j, hjQ⟩).2 = some (f₀ x) := by
      have h2 := congrArg Prod.snd hstep_f0.symm
      dsimp only at h2
      have hq0 : T.nextQuery ⟨j,
        hjQ⟩ (detTranscript T (closureAdv F d t f₀) j (Nat.le_of_succ_le hjQ)) = x := by
        have := congrArg Prod.fst hstep_f0.symm; dsimp only at this; rw [← hq_f0, this]
      rw [h2, hprev0_eq, hq0]
      simp [closureAdv, hjnotE]
    have hboth : some (f x) = some (f₀ x) := by rw [← h1, hEq, h0]
    exact Option.some.inj hboth
  · intro hagree
    suffices hpref : ∀ (k : ℕ) (hk : k ≤ Q),
        detTranscript T (closureAdv F d t f) k hk =
          detTranscript T (closureAdv F d t f₀) k hk by
      exact hpref Q le_rfl
    intro k
    induction k with
    | zero => intro _; rw [detTranscript_zero, detTranscript_zero]
    | succ k ih =>
      intro hk
      rw [detTranscript_succ, detTranscript_succ]
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [hprev]
      dsimp only
      set prev := detTranscript T (closureAdv F d t f₀) k (Nat.le_of_succ_le hk)
      set q := T.nextQuery ⟨k, hk⟩ prev
      set hk_hist : Fin k → (Fin n → F) := fun j ↦ (prev j).1
      congr 1
      congr 1
      change (if q ∈ (closureState F d t k hk_hist).2 then none else some (f q)) =
        if q ∈ (closureState F d t k hk_hist).2 then none else some (f₀ q)
      by_cases hE : q ∈ (closureState F d t k hk_hist).2
      · simp only [hE, ↓reduceIte]
      · simp only [hE, ↓reduceIte]
        congr 1
        -- Show `q ∈ Uτ`, so `f q = f₀ q`!
        have hhist_eq : hk_hist =
          fun j : Fin k ↦ (τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩).1 := by
          funext j
          exact congrArg Prod.fst (detTranscript_prefix_eq T (closureAdv F d t f₀) k
            (Nat.le_of_succ_le hk) j)
        have hq_eq : q = (τ ⟨k, hk⟩).1 := by
          have hs := detTranscript_prefix_eq T (closureAdv F d t f₀) (k + 1) hk (Fin.last k)
          rw [detTranscript_succ T (closureAdv F d t f₀) k hk] at hs
          dsimp only at hs
          rw [Fin.snoc_last] at hs
          simp only [Fin.val_last] at hs
          exact congrArg Prod.fst hs
        have hq_in_Uk1 : q ∈ (closureState F d t (k + 1)
            (fun j : Fin (k + 1) ↦ (τ ⟨j.1, lt_of_lt_of_le j.2 hk⟩).1)).1 := by
          dsimp only [closureState]
          simp only [Fin.val_last, Fin.val_castSucc]
          rw [← hhist_eq, ← hq_eq]
          by_cases hqUE : q ∈ (closureState F d t k hk_hist).1 ∪ (closureState F d t k hk_hist).2
          · simp only [hqUE, ↓reduceIte]
            exact (Finset.mem_union.mp hqUE).resolve_right hE
          · simp only [hqUE, ↓reduceIte]
            split_ifs <;> exact Finset.mem_insert_self q _
        have hq_in_Uτ : q ∈ Uτ :=
          closureState_U_subset_of_le (F := F) (d := d) (t :=
            t) (fun j ↦ (τ j).1) hk le_rfl hq_in_Uk1
        exact hagree q hq_in_Uτ

/-- Exact fiber-indistinguishability lemma: for any deterministic `Q`-query tester `T` with
`Q < |M_q^n(t)_{\le d}|`, the acceptance rate of `T` against `closureAdv F d t` on uniformly random
codewords of `RM[n, q, d]` equals its acceptance rate on uniformly random functions
`(Fin n → F) → F`. -/
private theorem detRun_avg_rmCode_eq_all {n d t Q : ℕ}
    [Fintype (Cslib.Code.reedMuller F n d)]
    (T : DetOnlineTester (Fin n → F) (Option F) Q)
    (hQ : Q < (lexInitialSegmentDeg (Fintype.card F) n t d).card) :
    ((Finset.univ.filter fun f : Cslib.Code.reedMuller F n d ↦
        detRun T (closureAdv F d t f.1) = true).card : ℝ) /
      (Fintype.card (Cslib.Code.reedMuller F n d) : ℝ) =
    ((Finset.univ.filter fun f : (Fin n → F) → F ↦
        detRun T (closureAdv F d t f) = true).card : ℝ) /
      (Fintype.card ((Fin n → F) → F) : ℝ) := by
  classical
  let All := (Fin n → F) → F
  let RM := Cslib.Code.reedMuller F n d
  let tr (f : All) : Fin Q → (Fin n → F) × Option F := detTranscript T (closureAdv F d t f) Q le_rfl
  let AccTr : Finset (Fin Q → (Fin n → F) × Option F) :=
    (Finset.univ.image tr).filter fun τ ↦ T.decide τ = true
  -- Partition accepting inputs in both `RM` and `All` by their transcript `τ ∈ AccTr`!
  have hpart_RM : (Finset.univ.filter fun f : RM ↦ detRun T (closureAdv F d t f.1) = true).card =
      ∑ τ ∈ AccTr, (Finset.univ.filter fun f : RM ↦ tr f.1 = τ).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, AccTr,
        Finset.mem_image, detRun_eq]
      constructor
      · intro hf
        exact ⟨tr f.1, ⟨⟨f.1, rfl⟩, hf⟩, rfl⟩
      · rintro ⟨τ, ⟨_, hdec⟩, htr⟩
        change T.decide (tr f.1) = true
        rw [htr]; exact hdec
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
  have hpart_All : (Finset.univ.filter fun f : All ↦ detRun T (closureAdv F d t f) = true).card =
      ∑ τ ∈ AccTr, (Finset.univ.filter fun f : All ↦ tr f = τ).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, AccTr,
        Finset.mem_image, detRun_eq]
      constructor
      · intro hf
        exact ⟨tr f, ⟨⟨f, rfl⟩, hf⟩, rfl⟩
      · rintro ⟨τ, ⟨_, hdec⟩, htr⟩
        change T.decide (tr f) = true
        rw [htr]; exact hdec
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
  rw [hpart_RM, hpart_All, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hτ).1
  set U := (closureState F d t Q (fun j ↦ (tr f₀ j).1)).1
  have hsurj : Function.Surjective (rmRestrictMap F (d := d) U) :=
    (closureState_invariants hQ Q le_rfl (fun j ↦ (tr f₀ j).1)).2.2.1
  -- 1. Compute `|(Finset.univ.filter fun f : RM ↦ tr f.1 = tr f₀)|`
  have hRM_fib : Fintype.card (U → F) * (Finset.univ.filter fun f : RM ↦ tr f.1 = tr f₀).card =
      Fintype.card RM := by
    obtain ⟨g₀, hg₀⟩ := hsurj fun x : U ↦ f₀ x.1
    have hbij : (Finset.univ.filter fun f : RM ↦ tr f.1 = tr f₀).card =
        Fintype.card (LinearMap.ker (rmRestrictMap F (d := d) U)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf ↦ ⟨f - g₀, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          have := congrArg Subtype.val h; dsimp only at this; exact sub_left_inj.mp this)
        (fun k _ ↦ ⟨g₀ + k.1, ?_, Subtype.ext (by simp)⟩)
      · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        have hagree := (detTranscript_closureAdv_eq_iff T f₀ f.1).mp (Finset.mem_filter.mp hf).2
        ext x
        rw [hg₀]
        exact hagree x.1 x.2
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (detTranscript_closureAdv_eq_iff T f₀ (g₀ + k.1).1).mpr ?_⟩
        intro x hxU
        have hk0 : rmRestrictMap F (d := d) U k.1 = 0 := LinearMap.mem_ker.mp k.2
        have h1 := congrFun (map_add (rmRestrictMap F (d := d) U) g₀ k.1) ⟨x, hxU⟩
        rw [hg₀, hk0] at h1
        simpa [rmRestrictMap_apply] using h1
    rw [hbij]
    -- `Fintype.card (U → F) * Fintype.card (ker) = Fintype.card RM` by rank-nullity!
    have h1 := LinearMap.finrank_range_add_finrank_ker (rmRestrictMap F (d := d) U)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
    rw [Module.card_eq_pow_finrank (K := F) (V := U → F),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (rmRestrictMap F (d := d) U)),
      Module.card_eq_pow_finrank (K := F) (V := RM), ← pow_add, h1]
  -- 2. Compute `|(Finset.univ.filter fun f : All ↦ tr f = tr f₀)|`
  have hAll_fib : Fintype.card (U → F) * (Finset.univ.filter fun f : All ↦ tr f = tr f₀).card =
      Fintype.card All := by
    let restrictAll : All →ₗ[F] (U → F) :=
      { toFun := fun f x ↦ f x.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsurjAll : Function.Surjective restrictAll := fun v ↦
      ⟨fun x ↦ if hx : x ∈ U then v ⟨x, hx⟩ else 0, funext fun x ↦ by simp [restrictAll, x.2]⟩
    have hbij : (Finset.univ.filter fun f : All ↦ tr f = tr f₀).card =
        Fintype.card (LinearMap.ker restrictAll) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf ↦ ⟨f - f₀, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          have := congrArg Subtype.val h; dsimp only at this; exact sub_left_inj.mp this)
        (fun k _ ↦ ⟨f₀ + k.1, ?_, Subtype.ext (by simp)⟩)
      · rw [LinearMap.mem_ker]
        have hagree := (detTranscript_closureAdv_eq_iff T f₀ f).mp (Finset.mem_filter.mp hf).2
        ext x
        exact sub_eq_zero.mpr (hagree x.1 x.2)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (detTranscript_closureAdv_eq_iff T f₀ (f₀ + k.1)).mpr ?_⟩
        intro x hxU
        have hk0 : k.1 x = 0 := congrFun (LinearMap.mem_ker.mp k.2) ⟨x, hxU⟩
        change f₀ x + k.1 x = f₀ x
        rw [hk0, add_zero]
    rw [hbij]
    have h1 := LinearMap.finrank_range_add_finrank_ker restrictAll
    rw [LinearMap.range_eq_top.mpr hsurjAll, finrank_top] at h1
    rw [Module.card_eq_pow_finrank (K := F) (V := U → F),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker restrictAll),
      Module.card_eq_pow_finrank (K := F) (V := All), ← pow_add, h1]
  have hRM_pos : (Fintype.card RM : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := RM)
  have hAll_pos : (Fintype.card All : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := All)
  have hU_pos : (Fintype.card (U → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := U → F)
  have hRM_R : (Fintype.card (U → F) : ℝ) *
      ((Finset.univ.filter fun f : RM ↦ tr f.1 = tr f₀).card : ℝ) = (Fintype.card RM : ℝ) := by
    exact_mod_cast hRM_fib
  have hAll_R : (Fintype.card (U → F) : ℝ) *
      ((Finset.univ.filter fun f : All ↦ tr f = tr f₀).card : ℝ) = (Fintype.card All : ℝ) := by
    exact_mod_cast hAll_fib
  rw [div_eq_div_iff hRM_pos hAll_pos]
  apply mul_left_cancel₀ hU_pos
  calc (Fintype.card (U → F) : ℝ) *
        (((Finset.univ.filter fun f : RM ↦ tr f.1 = tr f₀).card : ℝ) * (Fintype.card All : ℝ))
      = ((Fintype.card (U → F) : ℝ) *
          ((Finset.univ.filter fun f : RM ↦ tr f.1 = tr f₀).card : ℝ)) *
          (Fintype.card All : ℝ) := by ring
    _ = (Fintype.card RM : ℝ) * (Fintype.card All : ℝ) := by rw [hRM_R]
    _ = (Fintype.card RM : ℝ) * ((Fintype.card (U → F) : ℝ) *
          ((Finset.univ.filter fun f : All ↦ tr f = tr f₀).card : ℝ)) := by rw [← hAll_R]
    _ = (Fintype.card (U → F) : ℝ) *
          (((Finset.univ.filter fun f : All ↦ tr f = tr f₀).card : ℝ) *
            (Fintype.card RM : ℝ)) := by ring

end ExactFiberIndistinguishability

section Theorem67

/-- **Theorem 6.7** (`thm:lower bound for all fields`, `main.tex:1491-1496`), strong fixed-rate
adversary version: for every finite field `F` of size `q` and degree `d : ℕ`, there exists
`n₀ = n₀(d, q)` such that for all `n ≥ n₀`, `ε ∈ (0, 1/3]`, and `t : ℕ`, every `Q`-query
fixed-rate `t`-online erasure `ε`-tester for $\mathrm{RM}[n, q, d]$ must make at least
$|M_q^n(t)_{\le d}|$ queries (and hence at least $(\lfloor \log_q t \rfloor / d)^d$ queries
whenever $1 \le d$ and $1 \le t \le q^n$). -/
theorem online_erasure_lower_bound (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ε : ℝ) (t Q : ℕ)
      (T : RandOnlineTester (Fin n → F) (Option F) Q),
      0 < ε → ε ≤ 1 / 3 →
      IsFixedRateOnlineErasureTester T (rmCode F d n) ε (t : ℝ) →
      (lexInitialSegmentDeg (Fintype.card F) n t d).card ≤ Q ∧
        (1 ≤ d → 1 ≤ t → t ≤ Fintype.card F ^ n →
          ((Nat.log (Fintype.card F) t : ℝ) / (d : ℝ)) ^ d ≤ (Q : ℝ)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := card_not_isFar_rmCode_lt (F := F) d
  refine ⟨n₀, fun n hn ε t Q T _hε_pos hε_le hT ↦ ?_⟩
  rw [isFixedRateOnlineErasureTester_iff] at hT
  have hmain : (lexInitialSegmentDeg (Fintype.card F) n t d).card ≤ Q := by
    by_contra hlt_not
    have hQ : Q < (lexInitialSegmentDeg (Fintype.card F) n t d).card := not_le.mp hlt_not
    let All := (Fin n → F) → F
    let RM := Cslib.Code.reedMuller F n d
    have hRM_pos : (0 : ℝ) < (Fintype.card RM : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := RM)
    have hAll_pos : (0 : ℝ) < (Fintype.card All : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := All)
    -- Step 1: Average acceptance probability on `RM` equals average acceptance probability on
    -- `All`!
    have havg_eq :
        (∑ f : RM, onlineAcceptProb T (closureAdv F d t f.1)) / (Fintype.card RM : ℝ) =
        (∑ f : All, onlineAcceptProb T (closureAdv F d t f)) / (Fintype.card All : ℝ) := by
      let _ : Fintype T.Coin := T.fintypeCoin
      simp_rw [onlineAcceptProb_eq]
      rw [Finset.sum_comm (s := (Finset.univ : Finset RM)) (t := (Finset.univ : Finset T.Coin)),
        Finset.sum_comm (s := (Finset.univ : Finset All)) (t := (Finset.univ : Finset T.Coin)),
        Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have h1 : ∑ f : RM, (if detRun (T.tester ω) (closureAdv F d t f.1) = true then
            (T.dist ω).toReal else 0) =
          ((Finset.univ.filter fun f : RM ↦
            detRun (T.tester ω) (closureAdv F d t f.1) = true).card : ℝ) * (T.dist ω).toReal := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ f : All, (if detRun (T.tester ω) (closureAdv F d t f) = true then
            (T.dist ω).toReal else 0) =
          ((Finset.univ.filter fun f : All ↦
            detRun (T.tester ω) (closureAdv F d t f) = true).card : ℝ) * (T.dist ω).toReal := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2, mul_div_right_comm, mul_div_right_comm,
        detRun_avg_rmCode_eq_all (T.tester ω) hQ]
    -- Step 2: Completeness gives `LHS ≥ 2 / 3`
    have hlhs_ge : (2 : ℝ) / 3 ≤
        (∑ f : RM, onlineAcceptProb T (closureAdv F d t f.1)) / (Fintype.card RM : ℝ) := by
      rw [le_div_iff₀ hRM_pos]
      calc (2 : ℝ) / 3 * (Fintype.card RM : ℝ)
          = ∑ _f : RM, ((2 : ℝ) / 3) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ f : RM, onlineAcceptProb T (closureAdv F d t f.1) :=
            Finset.sum_le_sum fun f _ ↦
              hT.1 f.1 f.2 (closureAdv F d t f.1) (closureAdv_isFixedRate f.1)
                (closureAdv_isErasure f.1)
    -- Step 3: Soundness + random-function farness gives `RHS < 1 / 2`
    let Close := Finset.univ.filter fun f : All ↦ ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)
    let Far := Finset.univ.filter fun f : All ↦ IsFar f (rmCode F d n) ((1 : ℝ) / 3)
    have hrhs_lt : (∑ f : All, onlineAcceptProb T (closureAdv F d t f)) / (Fintype.card All : ℝ) <
        (1 : ℝ) / 2 := by
      have hsplit : ∑ f : All, onlineAcceptProb T (closureAdv F d t f) =
          (∑ f ∈ Close, onlineAcceptProb T (closureAdv F d t f)) +
            ∑ f ∈ Far, onlineAcceptProb T (closureAdv F d t f) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun f : All ↦ IsFar f (rmCode F d n) ((1 : ℝ) / 3))
          (fun f : All ↦ onlineAcceptProb T (closureAdv F d t f))).symm
      have hClose_le : ∑ f ∈ Close, onlineAcceptProb T (closureAdv F d t f) ≤ (Close.card : ℝ) := by
        calc ∑ f ∈ Close, onlineAcceptProb T (closureAdv F d t f)
            ≤ ∑ _f ∈ Close, (1 : ℝ) := Finset.sum_le_sum fun f _ ↦ by
              have hadd := onlineAcceptProb_add_onlineRejectProb T (closureAdv F d t f)
              have hnn := onlineRejectProb_nonneg T (closureAdv F d t f)
              linarith
          _ = (Close.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hFar_le : ∑ f ∈ Far, onlineAcceptProb T (closureAdv F d t f) ≤
          (Far.card : ℝ) * ((1 : ℝ) / 3) := by
        calc ∑ f ∈ Far, onlineAcceptProb T (closureAdv F d t f)
            ≤ ∑ _f ∈ Far, ((1 : ℝ) / 3) := Finset.sum_le_sum fun f hf ↦ by
              have hfar3 : IsFar f (rmCode F d n) ((1 : ℝ) / 3) := (Finset.mem_filter.mp hf).2
              have hfarε : IsFar f (rmCode F d n) ε :=
                (isFar_iff _ _ _).mpr (le_trans hε_le ((isFar_iff _ _ _).mp hfar3))
              have hrej := hT.2 f hfarε (closureAdv F d t f) (closureAdv_isFixedRate f)
                (closureAdv_isErasure f)
              have hadd := onlineAcceptProb_add_onlineRejectProb T (closureAdv F d t f)
              linarith
          _ = (Far.card : ℝ) * ((1 : ℝ) / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hFar_card : (Far.card : ℝ) ≤ (Fintype.card All : ℝ) := by
        exact_mod_cast (Finset.card_le_univ Far)
      have hClose_lt : (Close.card : ℝ) < (Fintype.card All : ℝ) / 6 := by
        have hClose_eq : Close.card =
            {f : All | ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)}.ncard := by
          have hset : (Close : Set All) = {f : All | ¬ IsFar f (rmCode F d n) ((1 : ℝ) / 3)} := by
            ext f; simp [Close]
          rw [← hset, Set.ncard_coe_finset]
        rw [hClose_eq]
        exact hn₀ n hn
      rw [div_lt_iff₀ hAll_pos, hsplit]
      linarith
    linarith
  refine ⟨hmain, fun hd ht1 htn ↦ ?_⟩
  exact (pow_div_le_card_lexInitialSegmentDeg (card_field_ge_two F) hd ht1 htn).trans
    (Nat.cast_le.mpr hmain)

/-- **Theorem 6.7** (`thm:lower bound for all fields`, `main.tex:1491-1496`), budget-managing
`t`-online erasure tester corollary. -/
theorem online_erasure_lower_bound_budgetManaging (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ε : ℝ) (t Q : ℕ)
      (T : RandOnlineTester (Fin n → F) (Option F) Q),
      0 < ε → ε ≤ 1 / 3 →
      IsOnlineErasureTester T (rmCode F d n) ε (t : ℝ) →
      (lexInitialSegmentDeg (Fintype.card F) n t d).card ≤ Q ∧
        (1 ≤ d → 1 ≤ t → t ≤ Fintype.card F ^ n →
          ((Nat.log (Fintype.card F) t : ℝ) / (d : ℝ)) ^ d ≤ (Q : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := online_erasure_lower_bound F d
  exact ⟨n₀, fun n hn ε t Q T hε0 hε3 hT ↦
    hn₀ n hn ε t Q T hε0 hε3 (hT.toFixedRate (Nat.cast_nonneg t))⟩

end Theorem67

end Papers.arxiv_2605_22813
