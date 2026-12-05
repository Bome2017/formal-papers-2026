module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.NumberTheory.BracketingCover.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Logarithmic Domination Estimate (`lem:domination`)

This module formalizes the explicit logarithmic domination inequality and threshold asymptotics
from Section 5 of Peng Li and Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the
Semple--Steel Bound with $r$-State Characters* (`arXiv:2606.06905`, 2026-06-05 manuscript):

1. **Ceiling helpers**: `Papers.arxiv_2606_06905.natCeil_logb_two_eq_clog` connecting
   $\lceil \log_2 k \rceil_+$ to `Nat.clog 2 k`, and `Papers.arxiv_2606_06905.natCeil_div_eq`
   evaluating $\lceil m / q \rceil_+ = (m + q - 1) / q$ for $q \ge 1$.
2. **Small-base threshold evaluations**: exact evaluation of
   $M_3 = \lceil 192 \log_2 5 \rceil_+ = 446$ (`threshold_three_eq`) and
   $M_4 = \lceil 256 \log_2 6 \rceil_+ = 662$ (`threshold_four_eq`).
3. **Domination lemma**: for every $q \ge 3$ and every integer
   $m \ge M_q = \lceil 64 q \log_2(q + 2) \rceil_+$,
   $\lceil m / q \rceil \ge 16 \lceil \log_2(m + 2) \rceil + 5$, proved for $q = 3, 4$ via dyadic
   intervals and for $q \ge 5$ via monotonicity of
   $H(x) = 64 x - 16 \log_2(64 x (2^x - 2) + 3) - 20$ on $[\log_2 7, \infty)$ and
   $F(t) = t / q - 16 \log_2(t + 2)$ on $[M_q, \infty)$.
4. **Asymptotic threshold bound**: `isBigO_threshold_bound` showing
   $\lceil 64 (r - 1) \log_2(r + 1) \rceil_+ + 3 = O(r \log r)$.

## Main declarations

* `Papers.arxiv_2606_06905.natCeil_logb_two_eq_clog`, `Papers.arxiv_2606_06905.natCeil_div_eq`:
  natural-ceiling bridges.
* `Papers.arxiv_2606_06905.threshold_three_eq`, `Papers.arxiv_2606_06905.threshold_four_eq`:
  exact evaluations $M_3 = 446$ and $M_4 = 662$.
* `Papers.arxiv_2606_06905.domination_ceil_div_ge`,
  `Papers.arxiv_2606_06905.domination_clog_div_ge`,
  `Papers.arxiv_2606_06905.domination_int_ceil_div_ge`: the domination inequality.
* `Papers.arxiv_2606_06905.isBigO_threshold_bound`: the asymptotic bound
  $M_{r - 1} + 3 = O(r \log r)$.

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Section 5 (`\label{lem:domination}`, lines 269–340):
    `threshold_three_eq`, `threshold_four_eq`, `domination_ceil_div_ge`,
    `domination_clog_div_ge`, `domination_int_ceil_div_ge`.
  * Section 1 & Section 5 (`\label{thm:main}`, lines 82–88; `\label{thm:upper}`, lines 342–369):
    `isBigO_threshold_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06905

open Filter Real NumberTheory.BracketingCover

/-! ### Ceiling Helpers -/

/-- For every natural number `k`, `Nat.ceil (Real.logb 2 (k : ℝ))` equals `Nat.clog 2 k`. -/
theorem natCeil_logb_two_eq_clog (k : ℕ) :
    Nat.ceil (Real.logb 2 (k : ℝ)) = Nat.clog 2 k :=
  Real.natCeil_logb_natCast 2 k

/-- For natural numbers `m` and `q ≥ 1`, `Nat.ceil ((m : ℝ) / q)` equals `(m + q - 1) / q`. -/
theorem natCeil_div_eq {m q : ℕ} (hq : 1 ≤ q) :
    Nat.ceil ((m : ℝ) / q) = (m + q - 1) / q := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Nat.ceil_le, div_le_iff₀ hq0, ← Nat.cast_mul, Nat.cast_le,
    Nat.div_le_iff_le_mul_add_pred hq, Nat.mul_comm q k]
  omega

/-! ### Explicit Threshold Evaluations for $q = 3$ and $q = 4$ -/

private lemma nat_lt_mul_logb_two {a b c : ℕ}
    (hpow : (2 : ℝ) ^ a < (c : ℝ) ^ b) : (a : ℝ) < b * Real.logb 2 c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, mul_div_assoc', lt_div_iff₀ hlog2, ← Real.log_pow, ← Real.log_pow]
  exact Real.log_lt_log (by positivity) hpow

private lemma mul_logb_two_le_nat {a b c : ℕ} (hc : 0 < c)
    (hpow : (c : ℝ) ^ b ≤ (2 : ℝ) ^ a) : (b : ℝ) * Real.logb 2 c ≤ a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, mul_div_assoc', div_le_iff₀ hlog2, ← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (by positivity) hpow

private lemma mul_logb_two_lt_nat {a b c : ℕ} (hc : 0 < c)
    (hpow : (c : ℝ) ^ b < (2 : ℝ) ^ a) : (b : ℝ) * Real.logb 2 c < a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, mul_div_assoc', div_lt_iff₀ hlog2, ← Real.log_pow, ← Real.log_pow]
  exact Real.log_lt_log (by positivity) hpow

/-- Exact evaluation $M_3 = \lceil 64 \cdot 3 \cdot \log_2(3 + 2) \rceil_+ = 446$. -/
theorem threshold_three_eq :
    Nat.ceil (64 * (3 : ℝ) * Real.logb 2 (3 + 2)) = 446 := by
  rw [show (3 : ℝ) + 2 = ((5 : ℕ) : ℝ) by norm_num,
    show 64 * (3 : ℝ) = ((192 : ℕ) : ℝ) by norm_num]
  refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨?_, ?_⟩
  · have hlt : (2 : ℝ) ^ 445 < ((5 : ℕ) : ℝ) ^ 192 := by
      rw [show (445 : ℕ) = 222 * 2 + 1 by norm_num, pow_add, pow_mul, pow_one]
      norm_num
    simpa using nat_lt_mul_logb_two hlt
  · have hle : ((5 : ℕ) : ℝ) ^ 192 ≤ (2 : ℝ) ^ 446 := by
      rw [show (446 : ℕ) = 223 * 2 by norm_num, pow_mul]
      norm_num
    simpa using mul_logb_two_le_nat (by decide) hle

/-- Exact evaluation $M_4 = \lceil 64 \cdot 4 \cdot \log_2(4 + 2) \rceil_+ = 662$. -/
theorem threshold_four_eq :
    Nat.ceil (64 * (4 : ℝ) * Real.logb 2 (4 + 2)) = 662 := by
  rw [show (4 : ℝ) + 2 = ((6 : ℕ) : ℝ) by norm_num,
    show 64 * (4 : ℝ) = ((256 : ℕ) : ℝ) by norm_num]
  refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨?_, ?_⟩
  · have hlt : (2 : ℝ) ^ 661 < ((6 : ℕ) : ℝ) ^ 256 := by
      rw [show (661 : ℕ) = 220 * 3 + 1 by norm_num, pow_add, pow_mul, pow_one]
      norm_num
    simpa using nat_lt_mul_logb_two hlt
  · have hle : ((6 : ℕ) : ℝ) ^ 256 ≤ (2 : ℝ) ^ 662 := by
      rw [show (662 : ℕ) = 220 * 3 + 2 by norm_num, pow_add, pow_mul]
      norm_num
    simpa using mul_logb_two_le_nat (by decide) hle

/-! ### Small-Base Domination ($q = 3$ and $q = 4$) -/

private lemma three_mul_domination_pow_le {s : ℕ} (hs : 10 ≤ s) :
    3 * (16 * s + 5) ≤ 2 ^ (s - 1) + 1 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 48 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 9 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hk1 : 1 ≤ k := by omega
    calc
      3 * (16 * (k + 1) + 5) = 3 * (16 * k + 5) + 48 := by ring
      _ ≤ (2 ^ (k - 1) + 1) + 48 := by omega
      _ ≤ 2 * 2 ^ (k - 1) + 1 := by omega
      _ = 2 ^ (k - 1 + 1) + 1 := by rw [pow_succ']
      _ = 2 ^ ((k + 1) - 1) + 1 := by congr 2; omega

private lemma domination_three {m : ℕ} (hm : 446 ≤ m) :
    16 * Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) + 5 ≤ Nat.ceil ((m : ℝ) / 3) := by
  have hcast : (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  have hdiv : (m : ℝ) / 3 = (m : ℝ) / ((3 : ℕ) : ℝ) := by norm_num
  rw [hcast, natCeil_logb_two_eq_clog, hdiv, natCeil_div_eq (by decide)]
  by_cases hm510 : m ≤ 510
  · have hclog : Nat.clog 2 (m + 2) ≤ 9 := Nat.clog_le_of_le_pow (by omega)
    omega
  · have hm511 : 511 ≤ m := by omega
    set s := Nat.clog 2 (m + 2)
    have hs10 : 10 ≤ s := by
      have : 9 < s := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega)
      omega
    have hlt : 2 ^ (s - 1) < m + 2 := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).1 (by omega)
    have h3 : 3 * (16 * s + 5) ≤ m + 2 :=
      (three_mul_domination_pow_le hs10).trans (by omega)
    exact (Nat.le_div_iff_mul_le (by decide)).2 (by omega)

private lemma four_mul_domination_pow_le {s : ℕ} (hs : 11 ≤ s) :
    4 * (16 * s + 5) ≤ 2 ^ (s - 1) + 2 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 64 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 10 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hk1 : 1 ≤ k := by omega
    calc
      4 * (16 * (k + 1) + 5) = 4 * (16 * k + 5) + 64 := by ring
      _ ≤ (2 ^ (k - 1) + 2) + 64 := by omega
      _ ≤ 2 * 2 ^ (k - 1) + 2 := by omega
      _ = 2 ^ (k - 1 + 1) + 2 := by rw [pow_succ']
      _ = 2 ^ ((k + 1) - 1) + 2 := by congr 2; omega

private lemma domination_four {m : ℕ} (hm : 662 ≤ m) :
    16 * Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) + 5 ≤ Nat.ceil ((m : ℝ) / 4) := by
  have hcast : (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  have hdiv : (m : ℝ) / 4 = (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [hcast, natCeil_logb_two_eq_clog, hdiv, natCeil_div_eq (by decide)]
  by_cases hm1022 : m ≤ 1022
  · have hclog : Nat.clog 2 (m + 2) ≤ 10 := Nat.clog_le_of_le_pow (by omega)
    omega
  · have hm1023 : 1023 ≤ m := by omega
    set s := Nat.clog 2 (m + 2)
    have hs11 : 11 ≤ s := by
      have : 10 < s := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega)
      omega
    have hlt : 2 ^ (s - 1) < m + 2 := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).1 (by omega)
    have h4 : 4 * (16 * s + 5) ≤ m + 3 :=
      (four_mul_domination_pow_le hs11).trans (by omega)
    exact (Nat.le_div_iff_mul_le (by decide)).2 (by omega)

/-! ### Calculus Estimate for $q \ge 5$ -/

private noncomputable def H (x : ℝ) : ℝ :=
  64 * x - 16 * Real.logb 2 (64 * x * ((2 : ℝ) ^ x - 2) + 3) - 20

private lemma logb_two_seven_gt : (14 / 5 : ℝ) < Real.logb 2 7 := by
  have hlt : (2 : ℝ) ^ 14 < ((7 : ℕ) : ℝ) ^ 5 := by norm_num
  have hmul := nat_lt_mul_logb_two hlt
  norm_num at hmul
  linarith

private lemma logb_two_seven_lt : Real.logb 2 7 < (31 / 11 : ℝ) := by
  have hlt : ((7 : ℕ) : ℝ) ^ 11 < (2 : ℝ) ^ 31 := by norm_num
  have hmul := mul_logb_two_lt_nat (by decide) hlt
  norm_num at hmul
  linarith

private lemma H_logb_two_seven_pos : 0 < H (Real.logb 2 7) := by
  have h2pow : (2 : ℝ) ^ Real.logb 2 7 = 7 := Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)
  have hgt : (14 / 5 : ℝ) < Real.logb 2 7 := logb_two_seven_gt
  have hlt : Real.logb 2 7 < (31 / 11 : ℝ) := logb_two_seven_lt
  have harg_pos : 0 < 64 * Real.logb 2 7 * ((2 : ℝ) ^ Real.logb 2 7 - 2) + 3 := by
    rw [h2pow]
    linarith
  have harg_lt : 64 * Real.logb 2 7 * ((2 : ℝ) ^ Real.logb 2 7 - 2) + 3 < (905 : ℕ) := by
    rw [h2pow]
    norm_num
    linarith
  have h905 : ((905 : ℕ) : ℝ) ^ 10 ≤ (2 : ℝ) ^ 99 := by norm_num
  have hlog905 : Real.logb 2 ((905 : ℕ) : ℝ) ≤ 99 / 10 := by
    have hmul := mul_logb_two_le_nat (by decide) h905
    norm_num at hmul
    linarith
  have hlog_arg : Real.logb 2 (64 * Real.logb 2 7 * ((2 : ℝ) ^ Real.logb 2 7 - 2) + 3) <
      99 / 10 :=
    (Real.logb_lt_logb one_lt_two harg_pos harg_lt).trans_le hlog905
  unfold H
  linarith

private lemma H_hasDerivAt {x : ℝ} (hx : Real.logb 2 7 ≤ x) :
    HasDerivAt H
      (64 - 16 * ((64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) /
        (64 * x * ((2 : ℝ) ^ x - 2) + 3)) / Real.log 2) x := by
  have hx2 : 2 < x := by
    have h2lt : (2 : ℝ) < Real.logb 2 7 := by linarith [logb_two_seven_gt]
    exact h2lt.trans_le hx
  have h2x7 : 7 ≤ (2 : ℝ) ^ x := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
    rwa [Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)] at hpow
  have harg_pos : 0 < 64 * x * ((2 : ℝ) ^ x - 2) + 3 := by nlinarith
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ t) (Real.log 2 * (2 : ℝ) ^ x) x := by
    simpa using (hasDerivAt_id x).const_rpow zero_lt_two
  have hsub : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ t - 2) (Real.log 2 * (2 : ℝ) ^ x) x :=
    hpow.sub_const 2
  have h64 : HasDerivAt (fun t : ℝ ↦ 64 * t) 64 x := by
    simpa using (hasDerivAt_id x).const_mul (64 : ℝ)
  have hmul : HasDerivAt (fun t : ℝ ↦ 64 * t * ((2 : ℝ) ^ t - 2))
      (64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) x :=
    h64.fun_mul hsub
  have hg : HasDerivAt (fun t : ℝ ↦ 64 * t * ((2 : ℝ) ^ t - 2) + 3)
      (64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) x :=
    hmul.add_const 3
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (64 * t * ((2 : ℝ) ^ t - 2) + 3))
      ((64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) /
        (64 * x * ((2 : ℝ) ^ x - 2) + 3)) x :=
    hg.log harg_pos.ne'
  have hlogb : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (64 * t * ((2 : ℝ) ^ t - 2) + 3))
      (((64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) /
        (64 * x * ((2 : ℝ) ^ x - 2) + 3)) / Real.log 2) x := by
    simpa only [Real.logb] using hlog.div_const (Real.log 2)
  refine (h64.fun_sub (hlogb.const_mul 16) |>.sub_const 20).congr_deriv ?_
  ring

private lemma H_deriv_pos {x : ℝ} (hx : Real.logb 2 7 ≤ x) :
    0 < 64 - 16 * ((64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) /
      (64 * x * ((2 : ℝ) ^ x - 2) + 3)) / Real.log 2 := by
  have hx2 : 2 ≤ x := by linarith [logb_two_seven_gt]
  have h2x7 : 7 ≤ (2 : ℝ) ^ x := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
    rwa [Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)] at hpow
  have hlog2_gt : (0.69314718 : ℝ) < Real.log 2 := log_two_gt_069314718
  have hlog2_lt : Real.log 2 < (0.69314719 : ℝ) := log_two_lt_069314719
  have harg_pos : 0 < 64 * x * ((2 : ℝ) ^ x - 2) + 3 := by nlinarith
  have hnum_lt : 64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x) <
      2 * (64 * x * ((2 : ℝ) ^ x - 2) + 3) := by
    have h1 : 4 * x ≤ (4 / 7 : ℝ) * (x * (2 : ℝ) ^ x) := by nlinarith
    have h2 : (2 : ℝ) ^ x ≤ (1 / 2 : ℝ) * (x * (2 : ℝ) ^ x) := by nlinarith
    have h3 : (15 / 14 : ℝ) * (x * (2 : ℝ) ^ x) ≤ (2 - Real.log 2) * (x * (2 : ℝ) ^ x) := by
      nlinarith
    nlinarith
  have hratio_lt : (64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) /
      (64 * x * ((2 : ℝ) ^ x - 2) + 3) < 2 :=
    (div_lt_iff₀ harg_pos).2 hnum_lt
  have hsub_lt : 16 * ((64 * ((2 : ℝ) ^ x - 2) + 64 * x * (Real.log 2 * (2 : ℝ) ^ x)) /
      (64 * x * ((2 : ℝ) ^ x - 2) + 3)) / Real.log 2 < 32 / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := by linarith
    gcongr
    linarith
  have h32_lt : 32 / Real.log 2 < 64 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

private lemma H_pos {x : ℝ} (hx : Real.logb 2 7 ≤ x) : 0 < H x := by
  have hmono : MonotoneOn H (Set.Ici (Real.logb 2 7)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun t ht ↦ (H_hasDerivAt ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (H_hasDerivAt (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hdt := H_hasDerivAt (interior_subset ht)
      rw [hdt.deriv]
      exact (H_deriv_pos (interior_subset ht)).le
  exact H_logb_two_seven_pos.trans_le (hmono Set.self_mem_Ici hx hx)

private lemma domination_ge_five {q m : ℕ} (hq : 5 ≤ q)
    (hm : Nat.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2)) ≤ m) :
    16 * Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) + 5 ≤ Nat.ceil ((m : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  set x : ℝ := Real.logb 2 ((q : ℝ) + 2)
  set Mq : ℕ := Nat.ceil (64 * (q : ℝ) * x)
  have hq7 : (7 : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : 7 ≤ q + 2)
  have hx_ge : Real.logb 2 7 ≤ x := Real.logb_le_logb_of_le one_lt_two (by norm_num) hq7
  have hx_gt2 : 2 < x := by linarith [logb_two_seven_gt]
  have hHx : 0 < H x := H_pos hx_ge
  have h2x : (2 : ℝ) ^ x - 2 = q := by
    have : (2 : ℝ) ^ x = (q : ℝ) + 2 := Real.rpow_logb zero_lt_two (by norm_num) (by positivity)
    linarith
  have hMq_nonneg : 0 ≤ 64 * (q : ℝ) * x := by positivity
  have hMq_ge : 64 * (q : ℝ) * x ≤ Mq := Nat.le_ceil _
  have hMq_lt : (Mq : ℝ) < 64 * (q : ℝ) * x + 1 := Nat.ceil_lt_add_one hMq_nonneg
  have hMq_big : 128 * (q : ℝ) < Mq := by nlinarith
  have hMq_add2_pos : 0 < (Mq : ℝ) + 2 := by linarith
  have hMq_add2_lt : (Mq : ℝ) + 2 < 64 * x * ((2 : ℝ) ^ x - 2) + 3 := by
    rw [h2x]
    linarith
  have hlog_Mq : Real.logb 2 ((Mq : ℝ) + 2) <
      Real.logb 2 (64 * x * ((2 : ℝ) ^ x - 2) + 3) :=
    Real.logb_lt_logb one_lt_two hMq_add2_pos hMq_add2_lt
  let F : ℝ → ℝ := fun t ↦ t / q - 16 * Real.logb 2 (t + 2)
  have hFMq : 20 < F Mq := by
    have hdiv : 64 * x ≤ (Mq : ℝ) / q := (le_div_iff₀ hq0).2 (by nlinarith)
    dsimp [F]
    unfold H at hHx
    linarith
  have hF_deriv : ∀ t ∈ Set.Ici (Mq : ℝ),
      HasDerivAt F (1 / (q : ℝ) - 16 / ((t + 2) * Real.log 2)) t := by
    intro t ht
    have ht_ge : (Mq : ℝ) ≤ t := ht
    have ht2 : 0 < t + 2 := by linarith
    have hid : HasDerivAt (fun u : ℝ ↦ u / q) (1 / (q : ℝ)) t := by
      simpa using (hasDerivAt_id t).div_const (q : ℝ)
    have hadd : HasDerivAt (fun u : ℝ ↦ u + 2) 1 t := (hasDerivAt_id t).add_const 2
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (u + 2)) (1 / (t + 2)) t :=
      hadd.log ht2.ne'
    have hlogb : HasDerivAt (fun u : ℝ ↦ Real.logb 2 (u + 2)) (1 / ((t + 2) * Real.log 2)) t := by
      simpa only [Real.logb, div_div] using hlog.div_const (Real.log 2)
    refine (hid.fun_sub (hlogb.const_mul 16)).congr_deriv ?_
    ring
  have hF_deriv_nonneg : ∀ t ∈ Set.Ici (Mq : ℝ),
      0 ≤ 1 / (q : ℝ) - 16 / ((t + 2) * Real.log 2) := by
    intro t ht
    have ht_ge : (Mq : ℝ) ≤ t := ht
    have hlog2 : (0.69314718 : ℝ) < Real.log 2 := log_two_gt_069314718
    have ht2_pos : 0 < t + 2 := by linarith
    have hprod_pos : 0 < (t + 2) * Real.log 2 := mul_pos ht2_pos (by linarith)
    have h16q : 16 * (q : ℝ) ≤ (t + 2) * Real.log 2 := by nlinarith
    rw [sub_nonneg, div_le_div_iff₀ hprod_pos hq0]
    linarith
  have hF_mono : MonotoneOn F (Set.Ici (Mq : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF_deriv t (interior_subset ht)).deriv]
      exact hF_deriv_nonneg t (interior_subset ht)
  have hm_ge : (Mq : ℝ) ≤ m := by exact_mod_cast hm
  have hFm : 20 < F m := hFMq.trans_le (hF_mono Set.self_mem_Ici hm_ge hm_ge)
  have hlogm_nonneg : 0 ≤ Real.logb 2 ((m : ℝ) + 2) :=
    Real.logb_nonneg one_lt_two (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
  have hceil_lt : (Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) : ℝ) < Real.logb 2 ((m : ℝ) + 2) + 1 :=
    Nat.ceil_lt_add_one hlogm_nonneg
  have hstrict : ((16 * Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) + 4 : ℕ) : ℝ) < (m : ℝ) / q := by
    push_cast
    dsimp [F] at hFm
    linarith
  exact Nat.add_one_le_ceil_iff.mpr hstrict

/-! ### Main Domination Lemma and Threshold Asymptotics -/

/-- Logarithmic domination estimate: for every `q ≥ 3` and every
`m ≥ Nat.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2))`,
`16 * Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) + 5 ≤ Nat.ceil ((m : ℝ) / q)`. -/
theorem domination_ceil_div_ge {q m : ℕ} (hq : 3 ≤ q)
    (hm : Nat.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2)) ≤ m) :
    16 * Nat.ceil (Real.logb 2 ((m : ℝ) + 2)) + 5 ≤ Nat.ceil ((m : ℝ) / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq4
  · have hm3 : 446 ≤ m := by
      rw [← threshold_three_eq]
      simpa using hm
    exact domination_three hm3
  rcases eq_or_lt_of_le (show 4 ≤ q from hq4) with rfl | hq5
  · have hm4 : 662 ≤ m := by
      rw [← threshold_four_eq]
      simpa using hm
    exact domination_four hm4
  exact domination_ge_five hq5 hm

/-- Natural-number (`Nat.clog` and ceiling-division) form of `domination_ceil_div_ge`. -/
theorem domination_clog_div_ge {q m : ℕ} (hq : 3 ≤ q)
    (hm : Nat.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2)) ≤ m) :
    16 * Nat.clog 2 (m + 2) + 5 ≤ (m + q - 1) / q := by
  have h := domination_ceil_div_ge hq hm
  have hcast : (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  rwa [hcast, natCeil_logb_two_eq_clog, natCeil_div_eq (by omega)] at h

/-- Integer (`ℤ` and `Int.ceil`) form of `domination_ceil_div_ge`. -/
theorem domination_int_ceil_div_ge {q : ℕ} {m : ℤ} (hq : 3 ≤ q)
    (hm : Int.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2)) ≤ m) :
    16 * Int.ceil (Real.logb 2 ((m : ℝ) + 2)) + 5 ≤ Int.ceil ((m : ℝ) / q) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hM_nonneg : 0 ≤ 64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2) :=
    mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two (by linarith))
  have hm_nonneg : 0 ≤ m := by
    have : (0 : ℤ) ≤ Int.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2)) :=
      Int.ceil_nonneg hM_nonneg
    exact this.trans hm
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
  have hM_nat : Nat.ceil (64 * (q : ℝ) * Real.logb 2 ((q : ℝ) + 2)) ≤ k := by
    rw [← Int.natCast_ceil_eq_ceil hM_nonneg] at hm
    exact_mod_cast hm
  have hnat := domination_ceil_div_ge hq hM_nat
  have hlog_nonneg : 0 ≤ Real.logb 2 (((k : ℕ) : ℝ) + 2) :=
    Real.logb_nonneg one_lt_two (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hdiv_nonneg : 0 ≤ ((k : ℕ) : ℝ) / q := by positivity
  rw [Int.cast_natCast, ← Int.natCast_ceil_eq_ceil hlog_nonneg,
    ← Int.natCast_ceil_eq_ceil hdiv_nonneg]
  exact_mod_cast hnat

/-- Asymptotic threshold bound:
`Nat.ceil (64 * (r - 1) * Real.logb 2 (r + 1)) + 3 = O(r * Real.log r)` as `r → ∞`. -/
theorem isBigO_threshold_bound :
    (fun r : ℕ ↦ ((Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 : ℕ) : ℝ))
      =O[Filter.atTop] (fun r : ℕ ↦ (r : ℝ) * Real.log (r : ℝ)) := by
  refine Asymptotics.isBigO_iff.2 ⟨130 / Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogr_ge : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr_real
  have hlogr_pos : 0 < Real.log r := hlog2_pos.trans_le hlogr_ge
  have hr1_le_sq : (r : ℝ) + 1 ≤ (r : ℝ) ^ 2 := by nlinarith
  have hlog_add1 : Real.log ((r : ℝ) + 1) ≤ 2 * Real.log r := by
    have h := Real.log_le_log (by linarith) hr1_le_sq
    simpa [Real.log_pow] using h
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((r : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hlogb_le : Real.logb 2 ((r : ℝ) + 1) ≤ 2 * Real.log r / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog_add1 hlog2_pos.le
  have harg_nonneg : 0 ≤ 64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1) :=
    mul_nonneg (by linarith) hlogb_nonneg
  have hceil_lt : (Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) : ℝ) <
      64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one harg_nonneg
  have hmain_le : ((Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 : ℕ) : ℝ) ≤
      (130 / Real.log 2) * ((r : ℝ) * Real.log r) := by
    have h1 : ((Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 : ℕ) : ℝ) ≤
        64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1) + 4 := by
      push_cast
      linarith
    have h2 : 64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1) ≤
        64 * (r : ℝ) * (2 * Real.log r / Real.log 2) := by
      have hmul1 : 64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1) ≤
          64 * (r : ℝ) * Real.logb 2 ((r : ℝ) + 1) := by
        nlinarith
      exact hmul1.trans (mul_le_mul_of_nonneg_left hlogb_le (by positivity))
    have h3 : (4 : ℝ) ≤ (2 / Real.log 2) * ((r : ℝ) * Real.log r) := by
      have hprod : 2 * Real.log 2 ≤ (r : ℝ) * Real.log r := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith
    have h4 : 64 * (r : ℝ) * (2 * Real.log r / Real.log 2) +
        (2 / Real.log 2) * ((r : ℝ) * Real.log r) =
        (130 / Real.log 2) * ((r : ℝ) * Real.log r) := by ring
    linarith
  have hnorm_lhs :
      ‖((Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 : ℕ) : ℝ)‖ =
      ((Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 : ℕ) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hnorm_rhs : ‖(r : ℝ) * Real.log r‖ = (r : ℝ) * Real.log r := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_pos.le hlogr_pos.le)]
  rw [hnorm_lhs, hnorm_rhs]
  exact hmain_le

end Papers.arxiv_2606_06905
