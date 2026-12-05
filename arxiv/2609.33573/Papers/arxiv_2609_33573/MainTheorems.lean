module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa,
   "$k$-Fibonacci and $k$-Lucas numbers with the Hölder inequality", arXiv:2609.33573,
   https://arxiv.org/abs/2609.33573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33573.Identities
public import Papers.arxiv_2609_33573.PowerSumInequalities

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Power-Sum and Cross-Family Inequalities for $k$-Fibonacci and $k$-Lucas Numbers

This module formalizes the main $k$-dependent Hölder, reverse-Hölder, converse-Hölder, and
Cauchy-conversion power-sum inequality chains for $k$-Lucas numbers, the cross-family
Cauchy–Schwarz inequality and equality characterization linking $k$-Fibonacci and $k$-Lucas
numbers, the closed-form odd-index $k$-Fibonacci corollary, and the classical specializations at
$k = 1$ (ordinary Fibonacci and Lucas sequences) and $k = 2$ (Pell and Pell–Lucas sequences) from
Herbert Batte and Prosper Kaggwa, *"$k$-Fibonacci and $k$-Lucas numbers with the Hölder
inequality"* (`arXiv:2609.33573`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_33573.kLucas_holder_sandwich_one_lt_ge_two`,
  `Papers.arxiv_2609_33573.kLucas_holder_sandwich_one_lt_lt_two`,
  `Papers.arxiv_2609_33573.kLucas_holder_sandwich_lt_one_ge_two`,
  `Papers.arxiv_2609_33573.kLucas_holder_sandwich_lt_one_lt_two`,
  `Papers.arxiv_2609_33573.kLucas_holder_sandwich_lt_one_zero`: four-part Hölder and
  reverse-Hölder power-sum sandwich inequalities for $L_{k,i}$ in terms of $D_k(n)$, together with
  the $\alpha = 0$ endpoint chain.
* `Papers.arxiv_2609_33573.kLucas_converse_holder_one_lt`,
  `Papers.arxiv_2609_33573.kLucas_converse_holder_lt_one`: converse-Hölder linear and
  $\lambda$-factor refinements for $L_{k,i}$ at $\alpha = 2$ with endpoint constants $m, M$ for
  both $p > 1$ and $0 < p < 1$.
* `Papers.arxiv_2609_33573.kLucas_cauchy_conversion`: five-part Cauchy-conversion refinement for
  adjacent $k$-Lucas products $x_i = L_{k,i} L_{k,i+1}$ in terms of $P_k(n)$ and endpoint extrema
  $m_1, M_1, m_2, M_2$.
* `Papers.arxiv_2609_33573.kFib_kLucas_cross_cauchy_schwarz`,
  `Papers.arxiv_2609_33573.kFib_kLucas_cross_cauchy_schwarz_lt_of_two_le`,
  `Papers.arxiv_2609_33573.kFib_kLucas_cross_cauchy_schwarz_eq_iff`: cross-family Cauchy–Schwarz
  inequality $\left(\sum_{i=1}^n F_{k,2i}\right)^2 \le (F_{k,n} F_{k,n+1} / k) D_k(n)$, strictness
  for $n \ge 2$, and equality characterization $n = 1$.
* `Papers.arxiv_2609_33573.kFib_odd_sub_one_div_sq_le`,
  `Papers.arxiv_2609_33573.kFib_odd_sub_one_div_sq_lt_of_two_le`,
  `Papers.arxiv_2609_33573.kFib_odd_sub_one_div_sq_eq_iff`: explicit closed-form cross-family
  bound $((F_{k,2n+1} - 1) / k)^2 \le (F_{k,n} F_{k,n+1} / k) D_k(n)$ and equality condition.
* `Papers.arxiv_2609_33573.fib_lucas_cross_ineq_int`,
  `Papers.arxiv_2609_33573.fib_lucas_cross_eq_iff_int`,
  `Papers.arxiv_2609_33573.fib_lucas_cross_ineq_real`,
  `Papers.arxiv_2609_33573.lucas_holder_sandwich_one_lt_ge_two`,
  `Papers.arxiv_2609_33573.lucas_converse_holder_one_lt`,
  `Papers.arxiv_2609_33573.lucas_cauchy_conversion`,
  `Papers.arxiv_2609_33573.pell_pellLucas_cross_ineq`,
  `Papers.arxiv_2609_33573.pell_pellLucas_cross_eq_iff`: classical specializations at $k = 1$
  (ordinary Fibonacci and Lucas numbers) and $k = 2$ (Pell and Pell–Lucas numbers), numerical ratio
  evaluation at $n = 2$, and non-degenerate intended-domain instantiations.

## Source correspondence

* Section 1.2 & Section 3.2:
  * Theorem 1.2 (`\label{thm:main1}`(i)–(iv) and $\alpha = 0$ remark at lines 158–159):
    `kLucas_holder_sandwich_one_lt_ge_two`, `kLucas_holder_sandwich_one_lt_lt_two`,
    `kLucas_holder_sandwich_lt_one_ge_two`, `kLucas_holder_sandwich_lt_one_lt_two`,
    `kLucas_holder_sandwich_lt_one_zero`.
* Section 1.2 & Section 3.3:
  * Theorem 1.3: `kLucas_converse_holder_one_lt`,
    `kLucas_converse_holder_lt_one`.
* Section 1.2 & Section 3.4:
  * Theorem 1.4: `kLucas_cauchy_conversion`.
* Section 1.2 & Section 4.1:
  * Theorem 1.5: `kFib_kLucas_cross_cauchy_schwarz`,
    `kFib_kLucas_cross_cauchy_schwarz_lt_of_two_le`, `kFib_kLucas_cross_cauchy_schwarz_eq_iff`.
* Section 4.2:
  * Corollary 4.2: `kFib_odd_sub_one_div_sq_le`,
    `kFib_odd_sub_one_div_sq_lt_of_two_le`, `kFib_odd_sub_one_div_sq_eq_iff`.
* Section 5.1:
  * Ordinary Lucas ($k = 1$) inequality chains: `lucas_holder_sandwich_one_lt_ge_two`,
    `lucas_holder_sandwich_one_lt_lt_two`, `lucas_holder_sandwich_lt_one_ge_two`,
    `lucas_holder_sandwich_lt_one_lt_two`, `lucas_converse_holder_one_lt`,
    `lucas_converse_holder_lt_one`, `lucas_cauchy_conversion`.
  * Corollary 5.1 and ratio example at $n = 2$ (line 579):
    `fib_lucas_cross_ineq_int`, `fib_lucas_cross_lt_of_two_le_int`, `fib_lucas_cross_eq_iff_int`,
    `fib_lucas_cross_ineq_real`, `fib_lucas_cross_lt_of_two_le_real`,
    `fib_lucas_cross_eq_iff_real`, `fib_lucas_cross_ratio_two`.
* Section 5.2:
  * Pell and Pell–Lucas ($k = 2$) specializations and concrete non-vacuity instantiations:
    `kLucasSqSum_two`, `pell_pellLucas_cross_cauchy_schwarz`, `pell_pellLucas_cross_ineq`,
    `pell_pellLucas_cross_eq_iff`, `pellLucas_holder_sandwich_example`,
    `pellLucas_reverse_holder_sandwich_example`, `pellLucas_converse_holder_one_lt_example`,
    `pellLucas_converse_holder_lt_one_example`, `pellLucas_cauchy_conversion_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33573

/-! ### 1. $k$-Lucas Hölder and reverse-Hölder sandwich inequalities -/

private lemma kLucas_real_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 0 < (kLucas k i : ℝ) :=
  Nat.cast_pos.mpr (kLucas_pos hk i)

private lemma one_le_kLucas_real {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 1 ≤ (kLucas k i : ℝ) :=
  Nat.one_le_cast.mpr (one_le_kLucas hk)

private lemma powerSum_two_kLucas {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    powerSum n 2 (fun i ↦ (kLucas k i : ℝ)) = kLucasSqSum k n := by
  rw [powerSum_two_exp, sum_kLucas_sq_eq hk hn]

/-- For $k \ge 1$, $n \ge 1$, conjugate exponents $p > 1$ and $q = p / (p - 1)$, and real
exponents $u, v$ with $\alpha = u / p + v / q \ge 2$, the $k$-Lucas power sums satisfy
$$\Bigl(\sum_{i=1}^n L_{k,i}^\alpha\Bigr)^{2/\alpha} \le D_k(n) \le
\frac{1}{n^{\alpha/2 - 1}} D_k(n)^{\alpha/2} \le \sum_{i=1}^n L_{k,i}^\alpha \le
\Bigl(\sum_{i=1}^n L_{k,i}^u\Bigr)^{1/p} \Bigl(\sum_{i=1}^n L_{k,i}^v\Bigr)^{1/q}.$$ -/
theorem kLucas_holder_sandwich_one_lt_ge_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (hα : α = u / p + v / q) (hα2 : 2 ≤ α) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ≤
        (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) ∧
      (1 / (n : ℝ) ^ (α / 2 - 1)) * (kLucasSqSum k n) ^ (α / 2) ≤
        ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ∧
      kLucasSqSum k n ≤ (1 / (n : ℝ) ^ (α / 2 - 1)) * (kLucasSqSum k n) ^ (α / 2) ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α) ^ (2 / α) ≤ kLucasSqSum k n := by
  have h := djp_holder_sandwich_of_le hn (fun i _ ↦ one_le_kLucas_real hk i) hp hq
    (by norm_num : (0 : ℝ) < 2) hα hα2
  rw [powerSum_two_kLucas hk hn] at h
  simpa only [powerSum_def] using h

/-- For $k \ge 1$, $n \ge 1$, conjugate exponents $p > 1$ and $q = p / (p - 1)$, and real
exponents $u, v$ with $0 \le \alpha = u / p + v / q < 2$, the $k$-Lucas power sums satisfy
$$D_k(n)^{\alpha/2} \le \sum_{i=1}^n L_{k,i}^\alpha \le
\Bigl(\sum_{i=1}^n L_{k,i}^u\Bigr)^{1/p} \Bigl(\sum_{i=1}^n L_{k,i}^v\Bigr)^{1/q}.$$ -/
theorem kLucas_holder_sandwich_one_lt_lt_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (hα : α = u / p + v / q)
    (hα0 : 0 ≤ α) (hα2 : α < 2) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ≤
        (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) ∧
      (kLucasSqSum k n) ^ (α / 2) ≤ ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α := by
  have h := djp_holder_sandwich_of_lt hn (fun i _ ↦ kLucas_real_pos hk i) hp hq hα hα0 hα2
  rw [powerSum_two_kLucas hk hn] at h
  simpa only [powerSum_def] using h

/-- For $k \ge 1$, $n \ge 1$, reverse-Hölder exponents $0 < p < 1$ and $q = p / (p - 1)$, and real
exponents $u, v$ with $\alpha = u / p + v / q \ge 2$, the $k$-Lucas power sums satisfy
$$\Bigl(\sum_{i=1}^n L_{k,i}^u\Bigr)^{1/p} \Bigl(\sum_{i=1}^n L_{k,i}^v\Bigr)^{1/q} \le
\sum_{i=1}^n L_{k,i}^\alpha \le D_k(n)^{\alpha/2}.$$ -/
theorem kLucas_holder_sandwich_lt_one_ge_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (hα : α = u / p + v / q) (hα2 : 2 ≤ α) :
    (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) ≤
        ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ∧
      ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ≤ (kLucasSqSum k n) ^ (α / 2) := by
  have h := djp_reverse_holder_sandwich_of_le hn (fun i _ ↦ kLucas_real_pos hk i) hp0 hp1 hq
    (by norm_num : (0 : ℝ) < 2) hα hα2
  rw [powerSum_two_kLucas hk hn] at h
  simpa only [powerSum_def] using h

/-- For $k \ge 1$, $n \ge 1$, reverse-Hölder exponents $0 < p < 1$ and $q = p / (p - 1)$, and real
exponents $u, v$ with $0 < \alpha = u / p + v / q < 2$, the $k$-Lucas power sums satisfy
$$\Bigl(\sum_{i=1}^n L_{k,i}^u\Bigr)^{1/p} \Bigl(\sum_{i=1}^n L_{k,i}^v\Bigr)^{1/q} \le
\sum_{i=1}^n L_{k,i}^\alpha \le \frac{1}{n^{\alpha/2 - 1}} D_k(n)^{\alpha/2} \le D_k(n) \le
\Bigl(\sum_{i=1}^n L_{k,i}^\alpha\Bigr)^{2/\alpha}.$$ -/
theorem kLucas_holder_sandwich_lt_one_lt_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (hα : α = u / p + v / q) (hα0 : 0 < α) (hα2 : α < 2) :
    (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) ≤
        ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ∧
      ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α ≤
        (1 / (n : ℝ) ^ (α / 2 - 1)) * (kLucasSqSum k n) ^ (α / 2) ∧
      (1 / (n : ℝ) ^ (α / 2 - 1)) * (kLucasSqSum k n) ^ (α / 2) ≤ kLucasSqSum k n ∧
      kLucasSqSum k n ≤ (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ α) ^ (2 / α) := by
  have h := djp_reverse_holder_sandwich_of_lt hn (fun i _ ↦ one_le_kLucas_real hk i) hp0 hp1 hq
    hα hα0 hα2
  rw [powerSum_two_kLucas hk hn] at h
  simpa only [powerSum_def] using h

/-- At the endpoint $\alpha = u / p + v / q = 0$ with $0 < p < 1$, $q = p / (p - 1)$, $k \ge 1$,
and $n \ge 1$, the zero-exponent $k$-Lucas power sum equals $n$ and the first three inequalities of
the reverse-Hölder sandwich remain valid while omitting the undefined terminal exponent
$2 / \alpha$. -/
theorem kLucas_holder_sandwich_lt_one_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {u v p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (hα : u / p + v / q = 0) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ (0 : ℝ) = (n : ℝ) ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) ≤
        ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ (0 : ℝ) ∧
      ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ (0 : ℝ) ≤
        (1 / (n : ℝ) ^ ((0 : ℝ) / 2 - 1)) * (kLucasSqSum k n) ^ (0 : ℝ) ∧
      (1 / (n : ℝ) ^ ((0 : ℝ) / 2 - 1)) * (kLucasSqSum k n) ^ (0 : ℝ) ≤ kLucasSqSum k n := by
  have h0 : ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ (0 : ℝ) = (n : ℝ) := by
    rw [← powerSum_def, powerSum_zero_exp]
  have h := djp_reverse_holder_zero_exp hn (fun i _ ↦ one_le_kLucas_real hk i) hp0 hp1 hq
    (by norm_num : (0 : ℝ) < 2) hα.symm
  have hexp : (kLucasSqSum k n) ^ ((0 : ℝ) / 2) = (kLucasSqSum k n) ^ (0 : ℝ) := by
    rw [zero_div]
  rw [powerSum_two_kLucas hk hn, hexp] at h
  simpa only [powerSum_def] using And.intro h0 h

/-! ### 2. Converse-Hölder refinements for $k$-Lucas numbers -/

/-- Converse-Hölder linear and $\lambda$-factor upper bounds for $k$-Lucas power sums when
$k \ge 1$, $n \ge 2$, $p > 1$, $q = p / (p - 1)$, $u / p + v / q = 2$, and $u \ne v$, with
endpoint constants $0 < m = \min(L_{k,1}^{(u-v)/p}, L_{k,n}^{(u-v)/p}) <
M = \max(L_{k,1}^{(u-v)/p}, L_{k,n}^{(u-v)/p})$. -/
theorem kLucas_converse_holder_one_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {p q u v : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (huv_sum : u / p + v / q = 2)
    (huv_ne : u ≠ v) :
    let m := min ((kLucas k 1 : ℝ) ^ ((u - v) / p)) ((kLucas k n : ℝ) ^ ((u - v) / p))
    let M := max ((kLucas k 1 : ℝ) ^ ((u - v) / p)) ((kLucas k n : ℝ) ^ ((u - v) / p))
    let lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
      |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
    0 < m ∧ m < M ∧
      (M - m) * ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u +
          (m * M ^ p - M * m ^ p) * ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v ≤
        (M ^ p - m ^ p) * kLucasSqSum k n ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) ≤
        lam * kLucasSqSum k n := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  let x : ℕ → ℝ := fun i ↦ (kLucas k i : ℝ)
  have hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i := fun i _ ↦ kLucas_real_pos hk i
  have hx_mono : StrictMonoOn x (Set.Ici 1) := strictMonoOn_kLucas_real hk
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr_ne : (u - v) / p ≠ 0 := div_ne_zero (sub_ne_zero.mpr huv_ne) hp_ne
  obtain ⟨hm_pos, hmM_min⟩ := min_rpow_lt_max_rpow_of_strictMonoOn hn hx_pos hx_mono hr_ne
  have hinf := inf'_Icc_rpow_eq_min hn1 hx_pos hx_mono ((u - v) / p)
  have hsup := sup'_Icc_rpow_eq_max hn1 hx_pos hx_mono ((u - v) / p)
  have hmM_inf :
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn1) (fun i ↦ x i ^ ((u - v) / p)) <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn1) (fun i ↦ x i ^ ((u - v) / p)) := by
    rwa [hinf, hsup]
  have hdjp := djp_converse_holder_of_one_lt hn1 hx_pos hp hq huv_sum.symm hmM_inf
  dsimp only at hdjp
  rw [hinf, hsup, powerSum_two_kLucas hk hn1, powerSum_def, powerSum_def] at hdjp
  exact ⟨hm_pos, hmM_min, hdjp.1, hdjp.2⟩

/-- Reversed converse-Hölder linear and $\lambda$-factor bounds for $k$-Lucas power sums when
$k \ge 1$, $n \ge 2$, $0 < p < 1$, $q = p / (p - 1)$, $u / p + v / q = 2$, and $u \ne v$, with
endpoint constants $0 < m = \min(L_{k,1}^{(u-v)/p}, L_{k,n}^{(u-v)/p}) <
M = \max(L_{k,1}^{(u-v)/p}, L_{k,n}^{(u-v)/p})$. -/
theorem kLucas_converse_holder_lt_one {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {p q u v : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (huv_sum : u / p + v / q = 2) (huv_ne : u ≠ v) :
    let m := min ((kLucas k 1 : ℝ) ^ ((u - v) / p)) ((kLucas k n : ℝ) ^ ((u - v) / p))
    let M := max ((kLucas k 1 : ℝ) ^ ((u - v) / p)) ((kLucas k n : ℝ) ^ ((u - v) / p))
    let lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
      |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
    0 < m ∧ m < M ∧
      (M ^ p - m ^ p) * kLucasSqSum k n ≤
        (M - m) * ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u +
          (m * M ^ p - M * m ^ p) * ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v ∧
      lam * kLucasSqSum k n ≤
        (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ v) ^ (1 / q) := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  let x : ℕ → ℝ := fun i ↦ (kLucas k i : ℝ)
  have hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i := fun i _ ↦ kLucas_real_pos hk i
  have hx_mono : StrictMonoOn x (Set.Ici 1) := strictMonoOn_kLucas_real hk
  have hr_ne : (u - v) / p ≠ 0 := div_ne_zero (sub_ne_zero.mpr huv_ne) hp0.ne'
  obtain ⟨hm_pos, hmM_min⟩ := min_rpow_lt_max_rpow_of_strictMonoOn hn hx_pos hx_mono hr_ne
  have hinf := inf'_Icc_rpow_eq_min hn1 hx_pos hx_mono ((u - v) / p)
  have hsup := sup'_Icc_rpow_eq_max hn1 hx_pos hx_mono ((u - v) / p)
  have hmM_inf :
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn1) (fun i ↦ x i ^ ((u - v) / p)) <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn1) (fun i ↦ x i ^ ((u - v) / p)) := by
    rwa [hinf, hsup]
  have hdjp := djp_converse_holder_of_lt_one hn1 hx_pos hp0 hp1 hq huv_sum.symm hmM_inf
  dsimp only at hdjp
  rw [hinf, hsup, powerSum_two_kLucas hk hn1, powerSum_def, powerSum_def] at hdjp
  exact ⟨hm_pos, hmM_min, hdjp.1, hdjp.2⟩

/-! ### 3. Cauchy-conversion refinement for adjacent $k$-Lucas products -/

/-- Cauchy-conversion inequalities (Cauchy–Schwarz, Pólya–Szegő, Shisha–Mond, Ozeki, and
Díaz–Metcalf) for the adjacent $k$-Lucas product sequence $x_i = L_{k,i} L_{k,i+1}$ when $k \ge 1$,
$n \ge 1$, and $u + v = 2$, expressed in terms of $P_k(n)$ and endpoint extrema $m_1, M_1, m_2, M_2$
at $i = 1$ and $i = n$. -/
theorem kLucas_cauchy_conversion {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {u v : ℝ} (huv : u + v = 2) :
    let x : ℕ → ℝ := fun i ↦ (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ)
    let m₁ := min (x 1 ^ (u / 2)) (x n ^ (u / 2))
    let M₁ := max (x 1 ^ (u / 2)) (x n ^ (u / 2))
    let m₂ := min (x 1 ^ (v / 2)) (x n ^ (v / 2))
    let M₂ := max (x 1 ^ (v / 2)) (x n ^ (v / 2))
    (1 ≤ ((∑ i ∈ Finset.Icc 1 n, x i ^ u) * (∑ i ∈ Finset.Icc 1 n, x i ^ v)) /
          (kLucasAdjSum k n) ^ 2 ∧
        ((∑ i ∈ Finset.Icc 1 n, x i ^ u) * (∑ i ∈ Finset.Icc 1 n, x i ^ v)) /
            (kLucasAdjSum k n) ^ 2 ≤
          (1 / 4 : ℝ) * (√(M₁ * M₂ / (m₁ * m₂)) + √(m₁ * m₂ / (M₁ * M₂))) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 n, x i ^ u) / kLucasAdjSum k n -
          kLucasAdjSum k n / (∑ i ∈ Finset.Icc 1 n, x i ^ v) ≤
        (√(M₁ / m₂) - √(m₁ / M₂)) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 n, x i ^ u) * (∑ i ∈ Finset.Icc 1 n, x i ^ v) -
          (kLucasAdjSum k n) ^ 2 ≤
        ((n : ℝ) ^ 2 / 4) * (M₁ * M₂ - m₁ * m₂) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 n, x i ^ v) +
          (m₂ * M₂ / (M₁ * m₁)) * (∑ i ∈ Finset.Icc 1 n, x i ^ u) ≤
        (M₂ / m₁ + m₂ / M₁) * kLucasAdjSum k n) := by
  dsimp only
  let x : ℕ → ℝ := fun i ↦ (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ)
  have hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i := fun i _ ↦
    mul_pos (kLucas_real_pos hk i) (kLucas_real_pos hk (i + 1))
  have hx_mono : StrictMonoOn x (Set.Ici 1) := strictMonoOn_kLucas_mul_succ_real hk
  have hinf_u := inf'_Icc_rpow_eq_min hn hx_pos hx_mono (u / 2)
  have hsup_u := sup'_Icc_rpow_eq_max hn hx_pos hx_mono (u / 2)
  have hinf_v := inf'_Icc_rpow_eq_min hn hx_pos hx_mono (v / 2)
  have hsup_v := sup'_Icc_rpow_eq_max hn hx_pos hx_mono (v / 2)
  have hα1 : (u + v) / 2 = 1 := by linarith
  have hS1 : powerSum n 1 x = kLucasAdjSum k n := by
    rw [powerSum_one_exp]
    exact sum_kLucas_mul_succ_eq hk hn
  have hdjp := djp_cauchy_conversion hn hx_pos u v
  dsimp only at hdjp
  rw [hinf_u, hsup_u, hinf_v, hsup_v, hα1, hS1, powerSum_def, powerSum_def] at hdjp
  exact hdjp

/-! ### 4. Cross-family Cauchy–Schwarz inequality and explicit odd-index bound -/

private lemma two_mul_lagrange_sq (s : Finset ℕ) (f g : ℕ → ℝ) :
    2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 := by
  have h1 : (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2 := by
    rw [Finset.sum_mul_sum]
  have h2 : (∑ i ∈ s, g i ^ 2) * (∑ j ∈ s, f j ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, g i ^ 2 * f j ^ 2 := by
    rw [Finset.sum_mul_sum]
  have h3 : (∑ i ∈ s, f i * g i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) := by
    rw [sq, Finset.sum_mul_sum]
  calc
    2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2)
        = (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) +
            (∑ i ∈ s, g i ^ 2) * (∑ j ∈ s, f j ^ 2) -
            2 * (∑ i ∈ s, f i * g i) ^ 2 := by ring
    _ = (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) +
          (∑ i ∈ s, ∑ j ∈ s, g i ^ 2 * f j ^ 2) -
          2 * ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) := by rw [h1, h2, h3]
    _ = ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

private lemma kFib_kLucas_cross_gap_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    2 * (((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n -
          (∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ)) ^ 2) =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        ((kFib k i : ℝ) * (kLucas k j : ℝ) - (kFib k j : ℝ) * (kLucas k i : ℝ)) ^ 2 := by
  have hprod : ∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) * (kLucas k i : ℝ) =
      ∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ kFib_mul_kLucas_eq_real k i
  rw [← sum_kFib_sq_eq hk hn, ← sum_kLucas_sq_eq hk hn, ← hprod]
  exact two_mul_lagrange_sq (Finset.Icc 1 n) (fun i ↦ (kFib k i : ℝ)) (fun i ↦ (kLucas k i : ℝ))

/-- Cross-family Cauchy–Schwarz inequality for $k \ge 1$ and $n \ge 1$:
$$\Bigl(\sum_{i=1}^n F_{k,2i}\Bigr)^2 \le \frac{F_{k,n} F_{k,n+1}}{k} \cdot D_k(n).$$ -/
theorem kFib_kLucas_cross_cauchy_schwarz {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ)) ^ 2 ≤
      ((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n := by
  have hgap := kFib_kLucas_cross_gap_eq hk hn
  have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      ((kFib k i : ℝ) * (kLucas k j : ℝ) - (kFib k j : ℝ) * (kLucas k i : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- For $k \ge 1$ and $n \ge 2$, the cross-family Cauchy–Schwarz inequality is strict:
$$\Bigl(\sum_{i=1}^n F_{k,2i}\Bigr)^2 < \frac{F_{k,n} F_{k,n+1}}{k} \cdot D_k(n).$$ -/
theorem kFib_kLucas_cross_cauchy_schwarz_lt_of_two_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ)) ^ 2 <
      ((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n := by
  have hn1 : 1 ≤ n := by omega
  have hgap := kFib_kLucas_cross_gap_eq hk hn1
  let term : ℕ → ℕ → ℝ := fun i j ↦
    ((kFib k i : ℝ) * (kLucas k j : ℝ) - (kFib k j : ℝ) * (kLucas k i : ℝ)) ^ 2
  have hterm_nn : ∀ i j, 0 ≤ term i j := fun i j ↦ sq_nonneg _
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
  have h2_mem : 2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hn⟩
  have hle_inner : term 1 2 ≤ ∑ j ∈ Finset.Icc 1 n, term 1 j :=
    Finset.single_le_sum (fun j _ ↦ hterm_nn 1 j) h2_mem
  have hle_outer : (∑ j ∈ Finset.Icc 1 n, term 1 j) ≤
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, term i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j) h1_mem
  have h12 : term 1 2 = 4 := by
    dsimp [term]
    rw [kFib_one, kFib_two, kLucas_one, kLucas_two]
    push_cast
    ring
  linarith

/-- Equality holds in the cross-family Cauchy–Schwarz inequality for $k \ge 1$ and $n \ge 1$ if and
only if $n = 1$. -/
theorem kFib_kLucas_cross_cauchy_schwarz_eq_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ)) ^ 2 =
      ((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n ↔ n = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    exact (kFib_kLucas_cross_cauchy_schwarz_lt_of_two_le hk hn2).ne heq
  · rintro rfl
    have hgap := kFib_kLucas_cross_gap_eq hk le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hgap ⊢
    linarith

/-- Explicit closed-form cross-family bound for $k \ge 1$ and $n \ge 1$:
$$\left(\frac{F_{k,2n+1} - 1}{k}\right)^2 \le \frac{F_{k,n} F_{k,n+1}}{k} \cdot D_k(n).$$ -/
theorem kFib_odd_sub_one_div_sq_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (((kFib k (2 * n + 1) : ℝ) - 1) / (k : ℝ)) ^ 2 ≤
      ((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n := by
  rw [← sum_kFib_even_eq hk hn]
  exact kFib_kLucas_cross_cauchy_schwarz hk hn

/-- Strictness of the explicit closed-form cross-family bound for $k \ge 1$ and $n \ge 2$:
$$\left(\frac{F_{k,2n+1} - 1}{k}\right)^2 < \frac{F_{k,n} F_{k,n+1}}{k} \cdot D_k(n).$$ -/
theorem kFib_odd_sub_one_div_sq_lt_of_two_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (((kFib k (2 * n + 1) : ℝ) - 1) / (k : ℝ)) ^ 2 <
      ((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n := by
  rw [← sum_kFib_even_eq hk (by omega)]
  exact kFib_kLucas_cross_cauchy_schwarz_lt_of_two_le hk hn

/-- Equality holds in `kFib_odd_sub_one_div_sq_le` ($k \ge 1$, $n \ge 1$) if and only if $n = 1$. -/
theorem kFib_odd_sub_one_div_sq_eq_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (((kFib k (2 * n + 1) : ℝ) - 1) / (k : ℝ)) ^ 2 =
      ((kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) * kLucasSqSum k n ↔ n = 1 := by
  rw [← sum_kFib_even_eq hk hn]
  exact kFib_kLucas_cross_cauchy_schwarz_eq_iff hk hn

/-! ### 5. Specializations at $k = 1$ (Fibonacci and Lucas) and $k = 2$ (Pell and Pell–Lucas) -/

/-- Ordinary Fibonacci–Lucas cross-family inequality over `ℝ` for $n \ge 1$:
$$(F_{2n+1} - 1)^2 \le F_n F_{n+1} (L_n L_{n+1} - 2).$$ -/
theorem fib_lucas_cross_ineq_real {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.fib (2 * n + 1) : ℝ) - 1) ^ 2 ≤
      (Nat.fib n : ℝ) * (Nat.fib (n + 1) : ℝ) *
        ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) := by
  simpa only [kFib_one_left, kLucasSqSum_one, Nat.cast_one, div_one] using
    kFib_odd_sub_one_div_sq_le (le_refl 1) hn

/-- Strict ordinary Fibonacci–Lucas cross-family inequality over `ℝ` for $n \ge 2$. -/
theorem fib_lucas_cross_lt_of_two_le_real {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.fib (2 * n + 1) : ℝ) - 1) ^ 2 <
      (Nat.fib n : ℝ) * (Nat.fib (n + 1) : ℝ) *
        ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) := by
  simpa only [kFib_one_left, kLucasSqSum_one, Nat.cast_one, div_one] using
    kFib_odd_sub_one_div_sq_lt_of_two_le (le_refl 1) hn

/-- Equality characterization over `ℝ` for the ordinary Fibonacci–Lucas cross-family bound
($n \ge 1$): equality holds if and only if $n = 1$. -/
theorem fib_lucas_cross_eq_iff_real {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.fib (2 * n + 1) : ℝ) - 1) ^ 2 =
      (Nat.fib n : ℝ) * (Nat.fib (n + 1) : ℝ) *
        ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ↔ n = 1 := by
  simpa only [kFib_one_left, kLucasSqSum_one, Nat.cast_one, div_one] using
    kFib_odd_sub_one_div_sq_eq_iff (le_refl 1) hn

/-- Ordinary Fibonacci–Lucas cross-family inequality over `ℤ` for $n \ge 1$:
$$(F_{2n+1} - 1)^2 \le F_n F_{n+1} (L_n L_{n+1} - 2).$$ -/
theorem fib_lucas_cross_ineq_int {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 ≤
      (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) *
        ((Nat.lucas n : ℤ) * (Nat.lucas (n + 1) : ℤ) - 2) := by
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  exact fib_lucas_cross_ineq_real hn

/-- Strict ordinary Fibonacci–Lucas cross-family inequality over `ℤ` for $n \ge 2$. -/
theorem fib_lucas_cross_lt_of_two_le_int {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 <
      (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) *
        ((Nat.lucas n : ℤ) * (Nat.lucas (n + 1) : ℤ) - 2) := by
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  exact fib_lucas_cross_lt_of_two_le_real hn

/-- Equality characterization over `ℤ` for the ordinary Fibonacci–Lucas cross-family bound
($n \ge 1$): equality holds if and only if $n = 1$. -/
theorem fib_lucas_cross_eq_iff_int {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 =
      (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) *
        ((Nat.lucas n : ℤ) * (Nat.lucas (n + 1) : ℤ) - 2) ↔ n = 1 := by
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  exact fib_lucas_cross_eq_iff_real hn

/-- At $n = 2$, the ratio of the right-hand side to the left-hand side of the ordinary
Fibonacci–Lucas cross-family inequality equals $5 / 4 = 1.25$. -/
theorem fib_lucas_cross_ratio_two :
    ((Nat.fib 2 * Nat.fib 3 * (Nat.lucas 2 * Nat.lucas 3 - 2) : ℝ)) /
        ((Nat.fib 5 : ℝ) - 1) ^ 2 = 5 / 4 := by
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  have hl2 : Nat.lucas 2 = 3 := by rw [← kLucas_one_left, kLucas_two]; norm_num
  have hl3 : Nat.lucas 3 = 4 := by rw [← kLucas_one_left, kLucas_three]; norm_num
  rw [hf2, hf3, hf5, hl2, hl3]
  norm_num

/-- Ordinary Lucas ($k = 1$) Hölder sandwich chain for $n \ge 1$, $p > 1$, $q = p / (p - 1)$, and
$\alpha = u / p + v / q \ge 2$, with closed-form quadratic sum $L_n L_{n+1} - 2$. -/
theorem lucas_holder_sandwich_one_lt_ge_two {n : ℕ} (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (hα : α = u / p + v / q) (hα2 : 2 ≤ α) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ≤
        (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v) ^ (1 / q) ∧
      (1 / (n : ℝ) ^ (α / 2 - 1)) *
          ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ^ (α / 2) ≤
        ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ∧
      (Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2 ≤
        (1 / (n : ℝ) ^ (α / 2 - 1)) *
          ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ^ (α / 2) ∧
      (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α) ^ (2 / α) ≤
        (Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2 := by
  simpa only [kLucas_one_left, kLucasSqSum_one] using
    kLucas_holder_sandwich_one_lt_ge_two (le_refl 1) hn hp hq hα hα2

/-- Ordinary Lucas ($k = 1$) Hölder sandwich chain for $n \ge 1$, $p > 1$, $q = p / (p - 1)$, and
$0 \le \alpha = u / p + v / q < 2$. -/
theorem lucas_holder_sandwich_one_lt_lt_two {n : ℕ} (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (hα : α = u / p + v / q)
    (hα0 : 0 ≤ α) (hα2 : α < 2) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ≤
        (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v) ^ (1 / q) ∧
      ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ^ (α / 2) ≤
        ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α := by
  simpa only [kLucas_one_left, kLucasSqSum_one] using
    kLucas_holder_sandwich_one_lt_lt_two (le_refl 1) hn hp hq hα hα0 hα2

/-- Ordinary Lucas ($k = 1$) reverse-Hölder sandwich chain for $n \ge 1$, $0 < p < 1$,
$q = p / (p - 1)$, and $\alpha = u / p + v / q \ge 2$. -/
theorem lucas_holder_sandwich_lt_one_ge_two {n : ℕ} (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (hα : α = u / p + v / q) (hα2 : 2 ≤ α) :
    (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v) ^ (1 / q) ≤
        ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ∧
      ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ≤
        ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ^ (α / 2) := by
  simpa only [kLucas_one_left, kLucasSqSum_one] using
    kLucas_holder_sandwich_lt_one_ge_two (le_refl 1) hn hp0 hp1 hq hα hα2

/-- Ordinary Lucas ($k = 1$) reverse-Hölder sandwich chain for $n \ge 1$, $0 < p < 1$,
$q = p / (p - 1)$, and $0 < \alpha = u / p + v / q < 2$. -/
theorem lucas_holder_sandwich_lt_one_lt_two {n : ℕ} (hn : 1 ≤ n)
    {u v p q α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (hα : α = u / p + v / q) (hα0 : 0 < α) (hα2 : α < 2) :
    (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v) ^ (1 / q) ≤
        ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ∧
      ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α ≤
        (1 / (n : ℝ) ^ (α / 2 - 1)) *
          ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ^ (α / 2) ∧
      (1 / (n : ℝ) ^ (α / 2 - 1)) *
          ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ^ (α / 2) ≤
        (Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2 ∧
      (Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2 ≤
        (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ α) ^ (2 / α) := by
  simpa only [kLucas_one_left, kLucasSqSum_one] using
    kLucas_holder_sandwich_lt_one_lt_two (le_refl 1) hn hp0 hp1 hq hα hα0 hα2

/-- Ordinary Lucas ($k = 1$) converse-Hölder refinement for $n \ge 2$, $p > 1$, $q = p / (p - 1)$,
$u / p + v / q = 2$, and $u \ne v$. -/
theorem lucas_converse_holder_one_lt {n : ℕ} (hn : 2 ≤ n)
    {p q u v : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (huv_sum : u / p + v / q = 2)
    (huv_ne : u ≠ v) :
    let m := min ((Nat.lucas 1 : ℝ) ^ ((u - v) / p)) ((Nat.lucas n : ℝ) ^ ((u - v) / p))
    let M := max ((Nat.lucas 1 : ℝ) ^ ((u - v) / p)) ((Nat.lucas n : ℝ) ^ ((u - v) / p))
    let lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
      |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
    0 < m ∧ m < M ∧
      (M - m) * ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u +
          (m * M ^ p - M * m ^ p) * ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v ≤
        (M ^ p - m ^ p) * ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ∧
      (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v) ^ (1 / q) ≤
        lam * ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) := by
  dsimp only
  have h := kLucas_converse_holder_one_lt (le_refl 1) hn hp hq huv_sum huv_ne
  dsimp only at h
  simpa only [kLucas_one_left, kLucasSqSum_one] using h

/-- Ordinary Lucas ($k = 1$) reversed converse-Hölder refinement for $n \ge 2$, $0 < p < 1$,
$q = p / (p - 1)$, $u / p + v / q = 2$, and $u \ne v$. -/
theorem lucas_converse_holder_lt_one {n : ℕ} (hn : 2 ≤ n)
    {p q u v : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q = p / (p - 1))
    (huv_sum : u / p + v / q = 2) (huv_ne : u ≠ v) :
    let m := min ((Nat.lucas 1 : ℝ) ^ ((u - v) / p)) ((Nat.lucas n : ℝ) ^ ((u - v) / p))
    let M := max ((Nat.lucas 1 : ℝ) ^ ((u - v) / p)) ((Nat.lucas n : ℝ) ^ ((u - v) / p))
    let lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
      |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
    0 < m ∧ m < M ∧
      (M ^ p - m ^ p) * ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ≤
        (M - m) * ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u +
          (m * M ^ p - M * m ^ p) * ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v ∧
      lam * ((Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2) ≤
        (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ u) ^ (1 / p) *
          (∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ v) ^ (1 / q) := by
  dsimp only
  have h := kLucas_converse_holder_lt_one (le_refl 1) hn hp0 hp1 hq huv_sum huv_ne
  dsimp only at h
  simpa only [kLucas_one_left, kLucasSqSum_one] using h

/-- Ordinary Lucas ($k = 1$) Cauchy-conversion inequalities for $x_i = L_i L_{i+1}$ ($n \ge 1$,
$u + v = 2$), with closed-form adjacent-product sum $L_{n+1}^2 + (5(-1)^n - 7) / 2$. -/
theorem lucas_cauchy_conversion {n : ℕ} (hn : 1 ≤ n) {u v : ℝ} (huv : u + v = 2) :
    let x : ℕ → ℝ := fun i ↦ (Nat.lucas i : ℝ) * (Nat.lucas (i + 1) : ℝ)
    let P : ℝ := (Nat.lucas (n + 1) : ℝ) ^ 2 + (5 * (-1 : ℝ) ^ n - 7) / 2
    let m₁ := min (x 1 ^ (u / 2)) (x n ^ (u / 2))
    let M₁ := max (x 1 ^ (u / 2)) (x n ^ (u / 2))
    let m₂ := min (x 1 ^ (v / 2)) (x n ^ (v / 2))
    let M₂ := max (x 1 ^ (v / 2)) (x n ^ (v / 2))
    (1 ≤ ((∑ i ∈ Finset.Icc 1 n, x i ^ u) * (∑ i ∈ Finset.Icc 1 n, x i ^ v)) / P ^ 2 ∧
        ((∑ i ∈ Finset.Icc 1 n, x i ^ u) * (∑ i ∈ Finset.Icc 1 n, x i ^ v)) / P ^ 2 ≤
          (1 / 4 : ℝ) * (√(M₁ * M₂ / (m₁ * m₂)) + √(m₁ * m₂ / (M₁ * M₂))) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 n, x i ^ u) / P - P / (∑ i ∈ Finset.Icc 1 n, x i ^ v) ≤
        (√(M₁ / m₂) - √(m₁ / M₂)) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 n, x i ^ u) * (∑ i ∈ Finset.Icc 1 n, x i ^ v) - P ^ 2 ≤
        ((n : ℝ) ^ 2 / 4) * (M₁ * M₂ - m₁ * m₂) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 n, x i ^ v) +
          (m₂ * M₂ / (M₁ * m₁)) * (∑ i ∈ Finset.Icc 1 n, x i ^ u) ≤
        (M₂ / m₁ + m₂ / M₁) * P) := by
  dsimp only
  have h := kLucas_cauchy_conversion (le_refl 1) hn huv
  dsimp only at h
  simpa only [kLucas_one_left, kLucasAdjSum_one] using h

/-- Specialization $D_2(n) = (Q_n Q_{n+1} - 4) / 2$ of `kLucasSqSum` at $k = 2$ in terms of the
Pell–Lucas sequence $Q_n$ (`Nat.pellLucas`). -/
theorem kLucasSqSum_two (n : ℕ) :
    kLucasSqSum 2 n = ((Nat.pellLucas n : ℝ) * (Nat.pellLucas (n + 1) : ℝ) - 4) / 2 := by
  rw [kLucasSqSum_def, kLucas_two_left, kLucas_two_left]
  push_cast
  ring

/-- Pell and Pell–Lucas ($k = 2$) cross-family Cauchy–Schwarz inequality for $n \ge 1$. -/
theorem pell_pellLucas_cross_cauchy_schwarz {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (Nat.pell (2 * i) : ℝ)) ^ 2 ≤
      ((Nat.pell n : ℝ) * (Nat.pell (n + 1) : ℝ) / 2) *
        (((Nat.pellLucas n : ℝ) * (Nat.pellLucas (n + 1) : ℝ) - 4) / 2) := by
  have hk : 1 ≤ 2 := by decide
  simpa only [kFib_two_left, kLucasSqSum_two, Nat.cast_ofNat] using
    kFib_kLucas_cross_cauchy_schwarz hk hn

/-- Explicit closed-form cross-family inequality for Pell (`Nat.pell`) and Pell–Lucas
(`Nat.pellLucas`) numbers ($k = 2$, $n \ge 1$):
$$\left(\frac{P_{2n+1} - 1}{2}\right)^2 \le
\frac{P_n P_{n+1}}{2} \cdot \frac{Q_n Q_{n+1} - 4}{2}.$$ -/
theorem pell_pellLucas_cross_ineq {n : ℕ} (hn : 1 ≤ n) :
    (((Nat.pell (2 * n + 1) : ℝ) - 1) / 2) ^ 2 ≤
      ((Nat.pell n : ℝ) * (Nat.pell (n + 1) : ℝ) / 2) *
        (((Nat.pellLucas n : ℝ) * (Nat.pellLucas (n + 1) : ℝ) - 4) / 2) := by
  have hk : 1 ≤ 2 := by decide
  simpa only [kFib_two_left, kLucasSqSum_two, Nat.cast_ofNat] using
    kFib_odd_sub_one_div_sq_le hk hn

/-- Equality characterization for the Pell and Pell–Lucas explicit cross-family inequality
($n \ge 1$): equality holds if and only if $n = 1$. -/
theorem pell_pellLucas_cross_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    (((Nat.pell (2 * n + 1) : ℝ) - 1) / 2) ^ 2 =
      ((Nat.pell n : ℝ) * (Nat.pell (n + 1) : ℝ) / 2) *
        (((Nat.pellLucas n : ℝ) * (Nat.pellLucas (n + 1) : ℝ) - 4) / 2) ↔ n = 1 := by
  have hk : 1 ≤ 2 := by decide
  simpa only [kFib_two_left, kLucasSqSum_two, Nat.cast_ofNat] using
    kFib_odd_sub_one_div_sq_eq_iff hk hn

/-! ### 6. Non-degenerate intended-domain instantiations ($k = 2, n = 3$) -/

/-- Concrete intended-domain instantiation of `kLucas_holder_sandwich_one_lt_ge_two` on the
Pell–Lucas sequence ($k = 2, n = 3$) with $p = 3$, $q = 3 / 2$, $u = 6$, $v = 3 / 2$, and
$\alpha = 3$. -/
theorem pellLucas_holder_sandwich_example :
    ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 : ℝ) ≤
        (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (6 : ℝ)) ^ (1 / (3 : ℝ)) *
          (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) ∧
      (1 / (3 : ℝ) ^ ((3 : ℝ) / 2 - 1)) * (kLucasSqSum 2 3) ^ ((3 : ℝ) / 2) ≤
        ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 : ℝ) ∧
      kLucasSqSum 2 3 ≤ (1 / (3 : ℝ) ^ ((3 : ℝ) / 2 - 1)) * (kLucasSqSum 2 3) ^ ((3 : ℝ) / 2) ∧
      (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 : ℝ)) ^ (2 / (3 : ℝ)) ≤ kLucasSqSum 2 3 :=
  kLucas_holder_sandwich_one_lt_ge_two (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete intended-domain instantiation of `kLucas_holder_sandwich_lt_one_lt_two` on the
Pell–Lucas sequence ($k = 2, n = 3$) with $p = 1 / 2$, $q = -1$, $u = 1$, $v = 1 / 2$, and
$\alpha = 3 / 2$. -/
theorem pellLucas_reverse_holder_sandwich_example :
    (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (1 : ℝ)) ^ (1 / (1 / 2 : ℝ)) *
          (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (-1 : ℝ)) ≤
        ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ) ∧
      ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ) ≤
        (1 / (3 : ℝ) ^ ((3 / 2 : ℝ) / 2 - 1)) * (kLucasSqSum 2 3) ^ ((3 / 2 : ℝ) / 2) ∧
      (1 / (3 : ℝ) ^ ((3 / 2 : ℝ) / 2 - 1)) * (kLucasSqSum 2 3) ^ ((3 / 2 : ℝ) / 2) ≤
        kLucasSqSum 2 3 ∧
      kLucasSqSum 2 3 ≤
        (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / (3 / 2 : ℝ)) :=
  kLucas_holder_sandwich_lt_one_lt_two (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete intended-domain instantiation of `kLucas_converse_holder_one_lt` on the Pell–Lucas
sequence ($k = 2, n = 3$) with $p = 3$, $q = 3 / 2$, $u = 3$, and $v = 3 / 2$ ($u \ne v$). -/
theorem pellLucas_converse_holder_one_lt_example :
    let m := min ((kLucas 2 1 : ℝ) ^ (((3 : ℝ) - 3 / 2) / 3))
      ((kLucas 2 3 : ℝ) ^ (((3 : ℝ) - 3 / 2) / 3))
    let M := max ((kLucas 2 1 : ℝ) ^ (((3 : ℝ) - 3 / 2) / 3))
      ((kLucas 2 3 : ℝ) ^ (((3 : ℝ) - 3 / 2) / 3))
    let lam := |M ^ (3 : ℝ) - m ^ (3 : ℝ)| * |(3 : ℝ) * (M - m)| ^ (-(1 / (3 : ℝ))) *
      |(3 / 2 : ℝ) * (m * M ^ (3 : ℝ) - M * m ^ (3 : ℝ))| ^ (-(1 / (3 / 2 : ℝ)))
    0 < m ∧ m < M ∧
      (M - m) * ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 : ℝ) +
          (m * M ^ (3 : ℝ) - M * m ^ (3 : ℝ)) *
            ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ) ≤
        (M ^ (3 : ℝ) - m ^ (3 : ℝ)) * kLucasSqSum 2 3 ∧
      (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
          (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) ≤
        lam * kLucasSqSum 2 3 :=
  kLucas_converse_holder_one_lt (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete intended-domain instantiation of `kLucas_converse_holder_lt_one` on the Pell–Lucas
sequence ($k = 2, n = 3$) with $p = 1 / 2$, $q = -1$, $u = 3 / 2$, and $v = 1$ ($u \ne v$). -/
theorem pellLucas_converse_holder_lt_one_example :
    let m := min ((kLucas 2 1 : ℝ) ^ (((3 / 2 : ℝ) - 1) / (1 / 2)))
      ((kLucas 2 3 : ℝ) ^ (((3 / 2 : ℝ) - 1) / (1 / 2)))
    let M := max ((kLucas 2 1 : ℝ) ^ (((3 / 2 : ℝ) - 1) / (1 / 2)))
      ((kLucas 2 3 : ℝ) ^ (((3 / 2 : ℝ) - 1) / (1 / 2)))
    let lam := |M ^ (1 / 2 : ℝ) - m ^ (1 / 2 : ℝ)| *
      |(1 / 2 : ℝ) * (M - m)| ^ (-(1 / (1 / 2 : ℝ))) *
      |(-1 : ℝ) * (m * M ^ (1 / 2 : ℝ) - M * m ^ (1 / 2 : ℝ))| ^ (-(1 / (-1 : ℝ)))
    0 < m ∧ m < M ∧
      (M ^ (1 / 2 : ℝ) - m ^ (1 / 2 : ℝ)) * kLucasSqSum 2 3 ≤
        (M - m) * ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ) +
          (m * M ^ (1 / 2 : ℝ) - M * m ^ (1 / 2 : ℝ)) *
            ∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (1 : ℝ) ∧
      lam * kLucasSqSum 2 3 ≤
        (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) *
          (∑ i ∈ Finset.Icc 1 3, (kLucas 2 i : ℝ) ^ (1 : ℝ)) ^ (1 / (-1 : ℝ)) :=
  kLucas_converse_holder_lt_one (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete intended-domain instantiation of `kLucas_cauchy_conversion` on the adjacent Pell–Lucas
product sequence ($k = 2, n = 3$) with opposite-sign exponents $u = 3$ and $v = -1$. -/
theorem pellLucas_cauchy_conversion_example :
    let x : ℕ → ℝ := fun i ↦ (kLucas 2 i : ℝ) * (kLucas 2 (i + 1) : ℝ)
    let m₁ := min (x 1 ^ ((3 : ℝ) / 2)) (x 3 ^ ((3 : ℝ) / 2))
    let M₁ := max (x 1 ^ ((3 : ℝ) / 2)) (x 3 ^ ((3 : ℝ) / 2))
    let m₂ := min (x 1 ^ ((-1 : ℝ) / 2)) (x 3 ^ ((-1 : ℝ) / 2))
    let M₂ := max (x 1 ^ ((-1 : ℝ) / 2)) (x 3 ^ ((-1 : ℝ) / 2))
    (1 ≤ ((∑ i ∈ Finset.Icc 1 3, x i ^ (3 : ℝ)) * (∑ i ∈ Finset.Icc 1 3, x i ^ (-1 : ℝ))) /
          (kLucasAdjSum 2 3) ^ 2 ∧
        ((∑ i ∈ Finset.Icc 1 3, x i ^ (3 : ℝ)) * (∑ i ∈ Finset.Icc 1 3, x i ^ (-1 : ℝ))) /
            (kLucasAdjSum 2 3) ^ 2 ≤
          (1 / 4 : ℝ) * (√(M₁ * M₂ / (m₁ * m₂)) + √(m₁ * m₂ / (M₁ * M₂))) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 3, x i ^ (3 : ℝ)) / kLucasAdjSum 2 3 -
          kLucasAdjSum 2 3 / (∑ i ∈ Finset.Icc 1 3, x i ^ (-1 : ℝ)) ≤
        (√(M₁ / m₂) - √(m₁ / M₂)) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 3, x i ^ (3 : ℝ)) * (∑ i ∈ Finset.Icc 1 3, x i ^ (-1 : ℝ)) -
          (kLucasAdjSum 2 3) ^ 2 ≤
        ((3 : ℝ) ^ 2 / 4) * (M₁ * M₂ - m₁ * m₂) ^ 2) ∧
      ((∑ i ∈ Finset.Icc 1 3, x i ^ (-1 : ℝ)) +
          (m₂ * M₂ / (M₁ * m₁)) * (∑ i ∈ Finset.Icc 1 3, x i ^ (3 : ℝ)) ≤
        (M₂ / m₁ + m₂ / M₁) * kLucasAdjSum 2 3) :=
  kLucas_cauchy_conversion (by decide) (by decide) (by norm_num)

end Papers.arxiv_2609_33573
