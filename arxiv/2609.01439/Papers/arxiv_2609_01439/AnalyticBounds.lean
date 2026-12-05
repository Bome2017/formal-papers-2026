module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Box-Delaunay graphs of
   large chromatic number", arXiv:2609.01439 (v1), https://arxiv.org/abs/2609.01439v1. Original
   paper copyright (c) 2026 István Tomon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Analytic and Combinatorial Bounds for Box-Delaunay Graphs

This module establishes the real-analytic, binomial, AM-GM, and dyadic-exponent inequalities
underlying the probabilistic Hasse-diagram construction in István Tomon, *Box-Delaunay graphs of
large chromatic number* (`arXiv:2609.01439v1`), formalized under standard Lean axioms.

## Main declarations

- **Partition AM-GM inequalities**:
  - `Finset.prod_add_one_le_pow_div_card`: uniform AM-GM bound
    $\prod_{x \in s} (f(x) + 1) \le \bigl(\frac{1}{|s|} \sum_{x \in s} f(x) + 1\bigr)^{|s|}$ for
    nonnegative $f$ on a nonempty finite set $s$.
  - `Finset.prod_card_inter_add_one_le`: slice-intersection product bound
    $\prod_{a \in S} (|I \cap L_a| + 1) \le (|I| / |S| + 1)^{|S|}$ when $(L_a)_{a \in S}$ is
    pairwise disjoint and covers $I$.
- **Binary-exponential slice decay**:
  - `Real.add_one_le_two_rpow_half`: $x + 1 \le 2^{x / 2}$ for $6 \le x$.
  - `Real.logb_two_add_one_div_le_half`: $\log_2(x + 1) / x \le 1 / 2$ for $6 \le x$.
  - `Real.two_rpow_neg_mul_add_one_rpow_le`: slice-product decay
    $2^{-t k} (t m / n + 1)^{k n / m} \le 2^{-k t / 2}$ when $6 n \le t m$.
- **Binomial union-bound inequalities**:
  - `Nat.cast_choose_lt_exp_mul_div_pow`: strict Stirling-type upper bound
    $\binom{n}{t} < (e n / t)^t$ for $0 < n$ and $1 \le t$.
  - `Real.choose_mul_two_rpow_neg_half_lt`: dyadic union-bound estimate
    $\binom{(2^{k / 2})^k}{t} 2^{-k t / 2} < 2^{-t}$ for even $k > 0$ and
    $6 (2^{k / 2})^k / 2^{k / 2} \le t$.
- **Asymptotic dyadic assembly and chromatic-independence duality**:
  - `Real.boxDelaunayExpConst`, `Real.boxDelaunayExpConst_def`, `Real.boxDelaunayExpConst_pos`:
    explicit absolute exponent constant $c = 1 / 20 > 0$.
  - `Real.boxDelaunay_bound_one`: trivial $n = 1$ bound for $2^{\pm c \sqrt{\log 1}}$.
  - `Real.boxDelaunay_bound_small`: small-$n$ bound
    $\lfloor (n + 1) / 2 \rfloor \le n \, 2^{-c \sqrt{\log n}}$ for $2 \le n < 2^{50}$.
  - `Real.exists_even_dyadic_boxDelaunay_bound`: dyadic block selection finding an even $k > 0$
    with $n_0 = (2^{k / 2})^k \le n$ and
    $\lceil n / n_0 \rceil \cdot 6 (n_0 / 2^{k / 2}) \le n \, 2^{-c \sqrt{\log n}}$ for
    $2^{50} \le n$.
  - `Real.two_rpow_le_of_mul_le`: deduction of $2^s \le \chi$ from $n \le \alpha \chi$ and
    $\alpha \le n \, 2^{-s}$.
  - `Real.sqrt_log_eq_mul_sqrt_logb_two`: base-change identity
    $\sqrt{\log x} = \sqrt{\log 2} \, \sqrt{\log_2 x}$ for $1 \le x$.

## Source correspondence

- Partition AM-GM step in the slice-independence probability proof (`delaunay.tex`, Section 2,
  line 254): `Finset.prod_add_one_le_pow_div_card`, `Finset.prod_card_inter_add_one_le`.
- Binary-logarithm inequality $\log_2(x + 1) / x \le 1 / 2$ for $x \ge 6$ and multi-level decay
  (`delaunay.tex`, Section 2, lines 261–265): `Real.add_one_le_two_rpow_half`,
  `Real.logb_two_add_one_div_le_half`, `Real.two_rpow_neg_mul_add_one_rpow_le`.
- Binomial union bound for $t$-element independent sets (`delaunay.tex`, Section 2, line 267):
  `Nat.cast_choose_lt_exp_mul_div_pow`, `Real.choose_mul_two_rpow_neg_half_lt`.
- Direct-sum padding from dyadic integers $n_0 = 2^{k^2 / 2}$ to arbitrary $n \in \mathbb{Z}^+$
  and the chromatic consequence $\chi(G) \ge n / \alpha(G)$ (`delaunay.tex`, Section 1, line 72
  and `\label{thm:main1}`; Section 2, lines 96 and 268):
  `Real.boxDelaunayExpConst`, `Real.boxDelaunay_bound_one`, `Real.boxDelaunay_bound_small`,
  `Real.exists_even_dyadic_boxDelaunay_bound`, `Real.two_rpow_le_of_mul_le`,
  `Real.sqrt_log_eq_mul_sqrt_logb_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_01439

open Real

/-- For any nonempty finite set `s` and nonnegative function `f : α → ℝ`, the product of `f x + 1`
over `s` is at most `((∑ x ∈ s, f x) / s.card + 1) ^ s.card`. -/
theorem prod_add_one_le_pow_div_card {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, (f x + 1) ≤ ((∑ x ∈ s, f x) / (s.card : ℝ) + 1) ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hw : ∀ x ∈ s, 0 ≤ (1 : ℝ) / (s.card : ℝ) := fun _ _ ↦ by positivity
  have hw_sum : ∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
  have hz : ∀ x ∈ s, 0 ≤ f x + 1 := fun x hx ↦ by linarith [hf x hx]
  have hamgm :=
    Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (1 : ℝ) / (s.card : ℝ)) (fun x ↦ f x + 1)
      hw hw_sum hz
  have hrhs :
      ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * (f x + 1) = (∑ x ∈ s, f x) / (s.card : ℝ) + 1 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hrhs] at hamgm
  have hlhs_nonneg : 0 ≤ ∏ x ∈ s, (f x + 1) ^ ((1 : ℝ) / (s.card : ℝ)) :=
    Finset.prod_nonneg fun x hx ↦ Real.rpow_nonneg (hz x hx) _
  have hpow := pow_le_pow_left₀ hlhs_nonneg hamgm s.card
  refine le_trans ?_ hpow
  rw [← Finset.prod_pow]
  refine le_of_eq (Finset.prod_congr rfl fun x hx ↦ ?_)
  rw [← Real.rpow_natCast ((f x + 1) ^ ((1 : ℝ) / (s.card : ℝ))) s.card,
    ← Real.rpow_mul (hz x hx), one_div_mul_cancel hcard_ne, Real.rpow_one]

/-- If a nonempty family `(L a)_{a ∈ S}` of finite sets is pairwise disjoint and covers `I`, then
`∏ a ∈ S, (|I ∩ L a| + 1) ≤ (|I| / |S| + 1) ^ |S|`. -/
theorem prod_card_inter_add_one_le {α β : Type*} [DecidableEq β] (S : Finset α) (hS : S.Nonempty)
    (L : α → Finset β) (I : Finset β) (hdisj : (S : Set α).PairwiseDisjoint L)
    (hcov : (I : Set β) ⊆ ⋃ a ∈ S, (L a : Set β)) :
    ∏ a ∈ S, (((I ∩ L a).card : ℝ) + 1) ≤ ((I.card : ℝ) / (S.card : ℝ) + 1) ^ S.card := by
  have hdisj_inter : (S : Set α).PairwiseDisjoint (fun a ↦ I ∩ L a) :=
    hdisj.mono fun _ ↦ Finset.inter_subset_right
  have hbiUnion : S.biUnion (fun a ↦ I ∩ L a) = I := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hxI, _⟩
      exact hxI
    · intro hxI
      have hxU := hcov hxI
      simp only [Set.mem_iUnion, Finset.mem_coe] at hxU
      rcases hxU with ⟨a, haS, hxa⟩
      exact ⟨a, haS, hxI, hxa⟩
  have hsum_nat : ∑ a ∈ S, (I ∩ L a).card = I.card := by
    rw [← Finset.card_biUnion hdisj_inter, hbiUnion]
  have hsum_real : ∑ a ∈ S, ((I ∩ L a).card : ℝ) = (I.card : ℝ) := by
    exact_mod_cast hsum_nat
  simpa only [hsum_real] using
    prod_add_one_le_pow_div_card S hS (fun a ↦ ((I ∩ L a).card : ℝ)) fun _ _ ↦ Nat.cast_nonneg _

/-- For every real number `x ≥ 6`, `x + 1 ≤ 2 ^ (x / 2)`. -/
theorem add_one_le_two_rpow_half {x : ℝ} (hx : 6 ≤ x) : x + 1 ≤ (2 : ℝ) ^ (x / 2) := by
  have hlog : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hlin : x + 1 ≤ 8 * (log 2 * ((x - 6) / 2) + 1) := by nlinarith
  have hexp : log 2 * ((x - 6) / 2) + 1 ≤ exp (log 2 * ((x - 6) / 2)) :=
    add_one_le_exp (log 2 * ((x - 6) / 2))
  have hrpow : 8 * exp (log 2 * ((x - 6) / 2)) = (2 : ℝ) ^ (x / 2) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← rpow_def_of_pos two_pos ((x - 6) / 2), ← rpow_add two_pos]
    congr 1
    ring
  linarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 8)]

/-- For every real number `x ≥ 6`, `logb 2 (x + 1) / x ≤ 1 / 2`. -/
theorem logb_two_add_one_div_le_half {x : ℝ} (hx : 6 ≤ x) : logb 2 (x + 1) / x ≤ 1 / 2 := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  rw [div_le_iff₀ hx_pos, show (1 / 2 : ℝ) * x = x / 2 by ring,
    logb_le_iff_le_rpow one_lt_two hx1_pos]
  exact add_one_le_two_rpow_half hx

/-- If `m > 0`, `n > 0`, and `6 * n ≤ t * m`, then
`2 ^ (-(t * k)) * (t * m / n + 1) ^ (k * n / m) ≤ 2 ^ (-(k * t) / 2)`. -/
theorem two_rpow_neg_mul_add_one_rpow_le {k t m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ht : 6 * (n : ℝ) ≤ (t : ℝ) * (m : ℝ)) :
    (2 : ℝ) ^ (-((t * k : ℕ) : ℝ)) *
        (((t : ℝ) * (m : ℝ)) / (n : ℝ) + 1) ^ ((k : ℝ) * (n : ℝ) / (m : ℝ)) ≤
      (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x : ℝ := ((t : ℝ) * (m : ℝ)) / (n : ℝ)
  have hx6 : 6 ≤ x := (le_div_iff₀ hn_pos).mpr ht
  have hx1_nonneg : 0 ≤ x + 1 := by linarith
  have hexp_nonneg : 0 ≤ (k : ℝ) * (n : ℝ) / (m : ℝ) := by positivity
  have hstep1 :
      (x + 1) ^ ((k : ℝ) * (n : ℝ) / (m : ℝ)) ≤
        ((2 : ℝ) ^ (x / 2)) ^ ((k : ℝ) * (n : ℝ) / (m : ℝ)) :=
    rpow_le_rpow hx1_nonneg (add_one_le_two_rpow_half hx6) hexp_nonneg
  have hstep2 :
      ((2 : ℝ) ^ (x / 2)) ^ ((k : ℝ) * (n : ℝ) / (m : ℝ)) =
        (2 : ℝ) ^ (((k : ℝ) * (t : ℝ)) / 2) := by
    rw [← rpow_mul two_pos.le]
    congr 1
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp only [x]
    field_simp
  have hmul :=
    mul_le_mul_of_nonneg_left (hstep1.trans_eq hstep2)
      (rpow_nonneg two_pos.le (-((t * k : ℕ) : ℝ)))
  refine hmul.trans_eq ?_
  rw [← rpow_add two_pos]
  congr 1
  push_cast
  ring

private lemma pow_lt_factorial_mul_exp_pow {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ t < (t.factorial : ℝ) * Real.exp 1 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
    linarith [Real.exp_one_gt_d9]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1_nonneg : 0 ≤ 1 + 1 / (k : ℝ) := by positivity
    have hstep_exp : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have hle : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc
        (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
          pow_le_pow_left₀ h1_nonneg hle k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul (1 / (k : ℝ)) k).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_ne]
    have hsplit : ((k + 1 : ℕ) : ℝ) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp
    have hk_pow_lt :
        ((k + 1 : ℕ) : ℝ) ^ k < (k.factorial : ℝ) * Real.exp 1 ^ k * Real.exp 1 := by
      calc
        ((k + 1 : ℕ) : ℝ) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := hsplit
        _ ≤ (k : ℝ) ^ k * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hstep_exp (by positivity)
        _ < (k.factorial : ℝ) * Real.exp 1 ^ k * Real.exp 1 :=
          mul_lt_mul_of_pos_right ih (Real.exp_pos 1)
    calc
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by
        ring
      _ < ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * Real.exp 1 ^ k * Real.exp 1) :=
        mul_lt_mul_of_pos_left hk_pow_lt hk1_pos
      _ = ((k + 1).factorial : ℝ) * Real.exp 1 ^ (k + 1) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        ring

/-- For every `n > 0` and `t ≥ 1`, `(n.choose t : ℝ) < (exp 1 * n / t) ^ t`. -/
theorem cast_choose_lt_exp_mul_div_pow {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) :
    (n.choose t : ℝ) < (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr t.factorial_pos
  have hle : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / (t.factorial : ℝ) := by
    simpa only [Nat.cast_pow] using (Nat.choose_le_pow_div t n : (n.choose t : ℝ) ≤ _)
  refine hle.trans_lt ?_
  rw [div_pow, mul_pow, div_lt_div_iff₀ hfac_pos (pow_pos ht_pos t)]
  have hstirling := pow_lt_factorial_mul_exp_pow ht
  have hmul := mul_lt_mul_of_pos_left hstirling (pow_pos hn_pos t)
  linarith

/-- For any positive even integer `k` and integer `t` with
`6 * (2 ^ (k / 2)) ^ k / 2 ^ (k / 2) ≤ t`, we have
`(((2 ^ (k / 2)) ^ k).choose t) * 2 ^ (-(k * t) / 2) < 2 ^ (-t)`. -/
theorem choose_mul_two_rpow_neg_half_lt {k t : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    (ht : 6 * (((2 ^ (k / 2)) ^ k : ℕ) : ℝ) / ((2 ^ (k / 2) : ℕ) : ℝ) ≤ (t : ℝ)) :
    ((((2 ^ (k / 2)) ^ k).choose t) : ℝ) * (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) <
      (2 : ℝ) ^ (-(t : ℝ)) := by
  set m : ℕ := 2 ^ (k / 2)
  set n : ℕ := m ^ k
  have hm_pos : 0 < m := by positivity
  have hn_pos : 0 < n := by positivity
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hmn_nat : m ≤ n := Nat.le_self_pow hk_pos.ne' m
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn_nat
  have ht6 : (6 : ℝ) ≤ (t : ℝ) := by
    have h6 : (6 : ℝ) ≤ 6 * (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_real_pos]
      linarith
    exact h6.trans ht
  have ht1 : 1 ≤ t := by
    have ht6_nat : 6 ≤ t := by exact_mod_cast ht6
    omega
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hchoose := cast_choose_lt_exp_mul_div_pow hn_pos ht1
  have hrpow_pos : 0 < (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) := rpow_pos_of_pos two_pos _
  have hstep1 :
      (n.choose t : ℝ) * (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) <
        (exp 1 * (n : ℝ) / (t : ℝ)) ^ t * (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) :=
    mul_lt_mul_of_pos_right hchoose hrpow_pos
  have hrpow_eq : (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) = ((m : ℝ)⁻¹) ^ t := by
    rcases hk_even with ⟨r, rfl⟩
    have hr_div : (r + r) / 2 = r := by omega
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ r := by
      dsimp only [m]
      rw [hr_div, Nat.cast_pow, Nat.cast_ofNat]
    rw [hm_eq, inv_pow, ← rpow_natCast (2 : ℝ) r, ← rpow_natCast ((2 : ℝ) ^ (r : ℝ)) t,
      ← rpow_mul two_pos.le, ← rpow_neg two_pos.le]
    congr 1
    push_cast
    ring
  have hbase_le : exp 1 * (n : ℝ) / (t : ℝ) * (m : ℝ)⁻¹ ≤ 1 / 2 := by
    have h6le : 6 * (n : ℝ) ≤ (t : ℝ) * (m : ℝ) := (div_le_iff₀ hm_real_pos).mp ht
    have hexp3 : exp 1 < 3 := exp_one_lt_three
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hbase_nonneg : 0 ≤ exp 1 * (n : ℝ) / (t : ℝ) * (m : ℝ)⁻¹ := by positivity
  have hpow_le :
      (exp 1 * (n : ℝ) / (t : ℝ)) ^ t * (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) ≤
        (1 / 2 : ℝ) ^ t := by
    rw [hrpow_eq, ← mul_pow]
    exact pow_le_pow_left₀ hbase_nonneg hbase_le t
  have hhalf_eq : (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ (-(t : ℝ)) := by
    rw [one_div, inv_pow, ← rpow_natCast (2 : ℝ) t, rpow_neg two_pos.le]
  exact hstep1.trans_le (hpow_le.trans_eq hhalf_eq)

/-- Explicit absolute constant `1 / 20` appearing in the exponent `2 ^ (∓ c * √(log n))` of the
box-Delaunay and permutation Hasse-diagram independence and chromatic bounds. -/
noncomputable def boxDelaunayExpConst : ℝ := 1 / 20

/-- Definitional value `boxDelaunayExpConst = 1 / 20`. -/
theorem boxDelaunayExpConst_def : boxDelaunayExpConst = 1 / 20 := by
  rw [boxDelaunayExpConst]

/-- The exponent constant `boxDelaunayExpConst` is strictly positive. -/
theorem boxDelaunayExpConst_pos : 0 < boxDelaunayExpConst := by
  rw [boxDelaunayExpConst_def]
  norm_num

/-- At `n = 1`, `1 ≤ 1 * 2 ^ (-boxDelaunayExpConst * √(log 1))` and
`2 ^ (boxDelaunayExpConst * √(log 1)) ≤ 1`. -/
theorem boxDelaunay_bound_one :
    (1 : ℝ) ≤ (1 : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (1 : ℝ))) ∧
      (2 : ℝ) ^ (boxDelaunayExpConst * sqrt (log (1 : ℝ))) ≤ 1 := by
  simp

/-- For small vertex counts `2 ≤ n < 2 ^ 50`, the ceiling half-bound `((n + 1) / 2 : ℕ)` satisfies
`((n + 1) / 2 : ℝ) ≤ n * 2 ^ (-boxDelaunayExpConst * √(log n))`. -/
theorem boxDelaunay_bound_small {n : ℕ} (hn2 : 2 ≤ n) (hn_lt : n < 2 ^ 50) :
    (((n + 1) / 2 : ℕ) : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hhalf_nat : 3 * ((n + 1) / 2) ≤ 2 * n := by omega
  have hhalf_real : (((n + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
    have hcast : (3 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hhalf_nat
    linarith
  have hlog_lt : log (n : ℝ) < 36 := by
    have hn_real_lt : (n : ℝ) < (2 : ℝ) ^ (50 : ℕ) := by exact_mod_cast hn_lt
    have hlog50 : log (n : ℝ) < log ((2 : ℝ) ^ (50 : ℕ)) := log_lt_log hn_pos hn_real_lt
    rw [log_pow, Nat.cast_ofNat] at hlog50
    linarith [log_two_lt_d9]
  have hsqrt_le : sqrt (log (n : ℝ)) ≤ 6 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hexp_ge : -(3 / 10 : ℝ) ≤ -boxDelaunayExpConst * sqrt (log (n : ℝ)) := by
    rw [boxDelaunayExpConst_def]
    linarith
  have hrpow_mono :
      (2 : ℝ) ^ (-(3 / 10 : ℝ)) ≤ (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) :=
    rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hnum : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 10 : ℝ)) := by
    have h2_3_10 : (2 : ℝ) ^ (3 / 10 : ℝ) ≤ 3 / 2 := by
      rw [← pow_le_pow_iff_left₀ (rpow_nonneg two_pos.le _) (by norm_num) (by decide : 10 ≠ 0),
        ← rpow_natCast ((2 : ℝ) ^ (3 / 10 : ℝ)) 10, ← rpow_mul two_pos.le]
      norm_num
    rw [rpow_neg two_pos.le, le_inv_comm₀ (by norm_num) (rpow_pos_of_pos two_pos _)]
    linarith
  have hfactor : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) :=
    hnum.trans hrpow_mono
  calc
    (((n + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := hhalf_real
    _ = (n : ℝ) * (2 / 3 : ℝ) := mul_comm _ _
    _ ≤ (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hfactor hn_pos.le

/-- For every `n ≥ 2 ^ 50`, there exists a positive even integer `k` such that
`n₀ = (2 ^ (k / 2)) ^ k ≤ n` and the padded direct-sum independence bound
`⌈n / n₀⌉ * (6 * (n₀ / 2 ^ (k / 2)))` is at most `n * 2 ^ (-boxDelaunayExpConst * √(log n))`. -/
theorem exists_even_dyadic_boxDelaunay_bound {n : ℕ} (hn : 2 ^ 50 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ Even k ∧ (2 ^ (k / 2)) ^ k ≤ n ∧
      ((((n + (2 ^ (k / 2)) ^ k - 1) / (2 ^ (k / 2)) ^ k : ℕ) : ℝ) *
        ((6 * ((2 ^ (k / 2)) ^ k / 2 ^ (k / 2)) : ℕ) : ℝ)) ≤
        (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  set L : ℕ := Nat.log 2 n
  have h50L : 50 ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two hn
  set r : ℕ := Nat.sqrt (L / 2)
  have hr5 : 5 ≤ r := Nat.le_sqrt'.mpr (by omega)
  have hr_sq : 2 * r ^ 2 ≤ L := by
    have h : r ^ 2 ≤ L / 2 := Nat.sqrt_le' (L / 2)
    omega
  have hL_lt : L + 1 ≤ 2 * (r + 1) ^ 2 := by
    have h : L / 2 < (r + 1) ^ 2 := Nat.lt_succ_sqrt' (L / 2)
    omega
  refine ⟨2 * r, by omega, ⟨r, by omega⟩, ?_, ?_⟩
  · have hdiv : (2 * r) / 2 = r := by omega
    rw [hdiv, ← pow_mul, show r * (2 * r) = 2 * r ^ 2 by ring]
    exact (Nat.pow_le_pow_right two_pos hr_sq).trans (Nat.pow_log_le_self 2 hn_pos.ne')
  · have hdiv : (2 * r) / 2 = r := by omega
    rw [hdiv]
    set m : ℕ := 2 ^ r
    set n₀ : ℕ := m ^ (2 * r)
    have hn₀_le_n : n₀ ≤ n := by
      have hn₀_eq : n₀ = 2 ^ (2 * r ^ 2) := by
        dsimp only [n₀, m]
        rw [← pow_mul, show r * (2 * r) = 2 * r ^ 2 by ring]
      rw [hn₀_eq]
      exact (Nat.pow_le_pow_right two_pos hr_sq).trans (Nat.pow_log_le_self 2 hn_pos.ne')
    have hn₀_pos : 0 < n₀ := by positivity
    have hm_pos : 0 < m := by positivity
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hprod_nat : ((n + n₀ - 1) / n₀) * (6 * (n₀ / m)) * m ≤ 12 * n := by
      have h1 : m * (n₀ / m) ≤ n₀ := Nat.mul_div_le n₀ m
      have h2 : ((n + n₀ - 1) / n₀) * n₀ ≤ 2 * n := by
        have hdiv_le := Nat.div_mul_le_self (n + n₀ - 1) n₀
        omega
      calc
        ((n + n₀ - 1) / n₀) * (6 * (n₀ / m)) * m
            = 6 * (((n + n₀ - 1) / n₀) * (m * (n₀ / m))) := by ring
        _ ≤ 6 * (((n + n₀ - 1) / n₀) * n₀) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ h1)
        _ ≤ 6 * (2 * n) := Nat.mul_le_mul_left 6 h2
        _ = 12 * n := by ring
    have hlhs_le :
        ((((n + n₀ - 1) / n₀ : ℕ) : ℝ) * ((6 * (n₀ / m) : ℕ) : ℝ)) ≤
          (n : ℝ) * (12 * (2 : ℝ) ^ (-(r : ℝ))) := by
      have hcast :
          ((((n + n₀ - 1) / n₀ : ℕ) : ℝ) * ((6 * (n₀ / m) : ℕ) : ℝ)) * (m : ℝ) ≤
            12 * (n : ℝ) := by exact_mod_cast hprod_nat
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ (r : ℝ) := by
        dsimp only [m]
        rw [Nat.cast_pow, Nat.cast_ofNat, rpow_natCast]
      rw [rpow_neg two_pos.le, ← hm_eq]
      rw [← le_div_iff₀ hm_real_pos] at hcast
      refine hcast.trans_eq ?_
      ring
    have hlog_le : log (n : ℝ) ≤ (4 * (r : ℝ)) ^ 2 := by
      have hn_lt_pow : n < 2 ^ (2 * (r + 1) ^ 2) :=
        (Nat.lt_pow_succ_log_self Nat.one_lt_two n).trans_le
          (Nat.pow_le_pow_right two_pos hL_lt)
      have hn_real_lt : (n : ℝ) < (2 : ℝ) ^ (2 * (r + 1) ^ 2 : ℕ) := by
        exact_mod_cast hn_lt_pow
      have hlog_lt := log_lt_log (Nat.cast_pos.mpr hn_pos) hn_real_lt
      rw [log_pow] at hlog_lt
      have hr_real : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
      have hcast_exp : ((2 * (r + 1) ^ 2 : ℕ) : ℝ) = 2 * ((r : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [hcast_exp] at hlog_lt
      nlinarith [log_two_lt_d9]
    have hsqrt_le : sqrt (log (n : ℝ)) ≤ 4 * (r : ℝ) := by
      rw [sqrt_le_iff]
      exact ⟨by positivity, hlog_le⟩
    have hexp_le : 4 - (r : ℝ) ≤ -boxDelaunayExpConst * sqrt (log (n : ℝ)) := by
      have hr_real : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
      rw [boxDelaunayExpConst_def]
      linarith
    have h12_le :
        12 * (2 : ℝ) ^ (-(r : ℝ)) ≤
          (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) := by
      calc
        12 * (2 : ℝ) ^ (-(r : ℝ)) ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
          have h16 : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
          exact mul_le_mul_of_nonneg_right h16 (rpow_nonneg two_pos.le _)
        _ = (2 : ℝ) ^ (4 - (r : ℝ)) := by
          rw [← rpow_add two_pos, ← sub_eq_add_neg]
        _ ≤ (2 : ℝ) ^ (-boxDelaunayExpConst * sqrt (log (n : ℝ))) :=
          rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    exact hlhs_le.trans (mul_le_mul_of_nonneg_left h12_le (Nat.cast_nonneg n))

/-- If `0 < n`, `n ≤ α * χ`, and `α ≤ n * 2 ^ (-s)`, then `2 ^ s ≤ χ`. -/
theorem two_rpow_le_of_mul_le {n α χ : ℕ} {s : ℝ} (hn : 0 < n) (hprod : n ≤ α * χ)
    (hα : (α : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-s)) : (2 : ℝ) ^ s ≤ (χ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod_real : (n : ℝ) ≤ (α : ℝ) * (χ : ℝ) := by exact_mod_cast hprod
  have hmul : (n : ℝ) * 1 ≤ (n : ℝ) * ((2 : ℝ) ^ (-s) * (χ : ℝ)) := by
    calc
      (n : ℝ) * 1 = (n : ℝ) := mul_one _
      _ ≤ (α : ℝ) * (χ : ℝ) := hprod_real
      _ ≤ ((n : ℝ) * (2 : ℝ) ^ (-s)) * (χ : ℝ) :=
        mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg χ)
      _ = (n : ℝ) * ((2 : ℝ) ^ (-s) * (χ : ℝ)) := mul_assoc _ _ _
  have h1 : 1 ≤ (2 : ℝ) ^ (-s) * (χ : ℝ) := le_of_mul_le_mul_left hmul hn_pos
  calc
    (2 : ℝ) ^ s = (2 : ℝ) ^ s * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s) * (χ : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (rpow_nonneg two_pos.le s)
    _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * (χ : ℝ) := (mul_assoc _ _ _).symm
    _ = (χ : ℝ) := by rw [← rpow_add two_pos, add_neg_cancel, rpow_zero, one_mul]

/-- For every real number `x ≥ 1`, `√(log x) = √(log 2) * √(logb 2 x)`. -/
theorem sqrt_log_eq_mul_sqrt_logb_two {x : ℝ} (hx : 1 ≤ x) :
    sqrt (log x) = sqrt (log 2) * sqrt (logb 2 x) := by
  have hlog2_ne : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have hlog_eq : log x = logb 2 x * log 2 := by
    rw [← log_div_log, div_mul_cancel₀ _ hlog2_ne]
  rw [hlog_eq, sqrt_mul (logb_nonneg one_lt_two hx), mul_comm]

end Papers.arxiv_2609_01439
