module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Large-$s$ Binomial Bounds, Gould's Identity, and Ramanujan's $Q$-Function

This module establishes the combinatorial and analytic identities governing the large-$s$ area
bounds and asymptotics of $(sn, n)$-Dyck paths in Evan Conway and James Harbour,
*The Area Asymptotics of $(sn, n)$-Dyck Paths* (`arXiv:2610.07671v1`):

1. Elementary polynomial bounds $s^n \frac{n^n}{n!} \le \binom{(s + 1) n}{n} \le
   (s + 1)^n \frac{n^n}{n!}$ and fixed-$n$ asymptotic equivalence as $s \to \infty$.
2. Gould's Identity 1.124:
   $$\sum_{k=0}^{n} \frac{k^k (n - k)^{n - k}}{k!\,(n - k)!} = \sum_{k=0}^{n} \frac{n^k}{k!}.$$
3. Two-sided polynomial bounds in $s$ for the Fuss--Catalan convolution sum
   $\sum_{k=0}^{n} \binom{(s + 1) k}{k} \binom{(s + 1)(n - k)}{n - k}$.
4. Ramanujan's $Q$-function $Q(n) = \sum_{k=1}^{n} \frac{n!}{(n - k)!\, n^k}$ and its algebraic
   connection $Q(n) + 1 = \frac{n!}{n^n} \sum_{j=0}^{n} \frac{n^j}{j!}$ to the truncated
   exponential sum at $n$.

## Main declarations

- `Papers.arxiv_2610_07671.pow_mul_pow_div_factorial_le_choose`,
  `Papers.arxiv_2610_07671.choose_le_succ_pow_mul_pow_div_factorial`,
  `Papers.arxiv_2610_07671.choose_succ_mul_elementary_bounds`,
  `Papers.arxiv_2610_07671.isEquivalent_choose_succ_mul`: elementary large-$s$ bounds and
  fixed-$n$ asymptotic equivalence for $\binom{(s + 1) n}{n}$.
- `Papers.arxiv_2610_07671.sum_pow_mul_pow_div_factorial_mul_factorial`: Gould's Identity 1.124.
- `Papers.arxiv_2610_07671.pow_mul_sum_le_sum_choose_mul_choose`,
  `Papers.arxiv_2610_07671.sum_choose_mul_choose_le_succ_pow_mul_sum`,
  `Papers.arxiv_2610_07671.sum_choose_mul_choose_bounds_s`: lower, upper, and combined large-$s$
  bounds on $\sum_{k=0}^{n} \binom{(s + 1) k}{k} \binom{(s + 1)(n - k)}{n - k}$.
- `Papers.arxiv_2610_07671.ramanujanQ`, `Papers.arxiv_2610_07671.ramanujanQ_def`,
  `Papers.arxiv_2610_07671.ramanujanQ_zero`, `Papers.arxiv_2610_07671.ramanujanQ_one`,
  `Papers.arxiv_2610_07671.ramanujanQ_two`, `Papers.arxiv_2610_07671.ramanujanQ_nonneg`,
  `Papers.arxiv_2610_07671.one_le_ramanujanQ`, `Papers.arxiv_2610_07671.ramanujanQ_pos`:
  Ramanujan's $Q$-function, base evaluations, and positivity.
- `Papers.arxiv_2610_07671.ramanujanQ_add_one_eq_sum_range`,
  `Papers.arxiv_2610_07671.ramanujanQ_add_one_eq_sum_reflect`,
  `Papers.arxiv_2610_07671.ramanujanQ_add_one`,
  `Papers.arxiv_2610_07671.sum_pow_div_factorial_eq_mul_ramanujanQ_add_one`: algebraic
  identities relating $Q(n) + 1$ to $\sum_{j=0}^{n} \frac{n^j}{j!}$.

## Source correspondence

- `\label{eq:binomial_bounds_s}` (and fixed-$n$ large-$s$ asymptotic equivalence):
  `Papers.arxiv_2610_07671.pow_mul_pow_div_factorial_le_choose`,
  `Papers.arxiv_2610_07671.choose_le_succ_pow_mul_pow_div_factorial`,
  `Papers.arxiv_2610_07671.choose_succ_mul_elementary_bounds`,
  `Papers.arxiv_2610_07671.isEquivalent_choose_succ_mul`.
- `\label{eq:gould_simplification}`:
  `Papers.arxiv_2610_07671.sum_pow_mul_pow_div_factorial_mul_factorial`.
- `\label{lem:sum_bounds_s}`: `Papers.arxiv_2610_07671.pow_mul_sum_le_sum_choose_mul_choose`,
  `Papers.arxiv_2610_07671.sum_choose_mul_choose_le_succ_pow_mul_sum`,
  `Papers.arxiv_2610_07671.sum_choose_mul_choose_bounds_s`.
- `\label{eq:q_function}`: `Papers.arxiv_2610_07671.ramanujanQ`,
  `Papers.arxiv_2610_07671.ramanujanQ_def`, `Papers.arxiv_2610_07671.ramanujanQ_zero`,
  `Papers.arxiv_2610_07671.ramanujanQ_one`, `Papers.arxiv_2610_07671.ramanujanQ_two`,
  `Papers.arxiv_2610_07671.ramanujanQ_nonneg`, `Papers.arxiv_2610_07671.one_le_ramanujanQ`,
  `Papers.arxiv_2610_07671.ramanujanQ_pos`.
- `\label{eq:q_identity}`: `Papers.arxiv_2610_07671.ramanujanQ_add_one_eq_sum_range`,
  `Papers.arxiv_2610_07671.ramanujanQ_add_one_eq_sum_reflect`,
  `Papers.arxiv_2610_07671.ramanujanQ_add_one`,
  `Papers.arxiv_2610_07671.sum_pow_div_factorial_eq_mul_ramanujanQ_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

open Filter
open scoped Asymptotics Topology

/-! ### Elementary binomial bounds and fixed-$n$ asymptotics in $s$ -/

private lemma mul_pow_le_descFactorial_succ_mul (s n : ℕ) :
    (s * n) ^ n ≤ Nat.descFactorial ((s + 1) * n) n := by
  rw [Nat.descFactorial_eq_prod_range]
  calc
    (s * n) ^ n = ∏ _i ∈ Finset.range n, (s * n) := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range n, ((s + 1) * n - i) := by
      refine Finset.prod_le_prod fun i hi ↦ ?_
      have hin : i < n := Finset.mem_range.1 hi
      have hsn : (s + 1) * n = s * n + n := add_one_mul s n
      omega

private lemma descFactorial_succ_mul_le_pow (s n : ℕ) :
    Nat.descFactorial ((s + 1) * n) n ≤ ((s + 1) * n) ^ n :=
  Nat.descFactorial_le_pow ((s + 1) * n) n

/-- Elementary lower bound $s^n \frac{n^n}{n!} \le \binom{(s + 1) n}{n}$ for all $s, n \in
\mathbb{N}$. -/
theorem pow_mul_pow_div_factorial_le_choose (s n : ℕ) :
    (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ (((s + 1) * n).choose n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  rw [← mul_div_assoc, div_le_iff₀ hfac_pos, ← mul_pow]
  have hnat : (s * n) ^ n ≤ ((s + 1) * n).choose n * n.factorial := by
    rw [mul_comm (((s + 1) * n).choose n), ← Nat.descFactorial_eq_factorial_mul_choose]
    exact mul_pow_le_descFactorial_succ_mul s n
  exact_mod_cast hnat

/-- Elementary upper bound $\binom{(s + 1) n}{n} \le (s + 1)^n \frac{n^n}{n!}$ for all $s, n \in
\mathbb{N}$. -/
theorem choose_le_succ_pow_mul_pow_div_factorial (s n : ℕ) :
    (((s + 1) * n).choose n : ℝ) ≤ ((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  rw [← mul_div_assoc, le_div_iff₀ hfac_pos, ← mul_pow]
  have hnat : ((s + 1) * n).choose n * n.factorial ≤ ((s + 1) * n) ^ n := by
    rw [mul_comm (((s + 1) * n).choose n), ← Nat.descFactorial_eq_factorial_mul_choose]
    exact descFactorial_succ_mul_le_pow s n
  exact_mod_cast hnat

/-- Combined elementary lower and upper bounds
$s^n \frac{n^n}{n!} \le \binom{(s + 1) n}{n} \le (s + 1)^n \frac{n^n}{n!}$ for all
$s, n \in \mathbb{N}$. -/
theorem choose_succ_mul_elementary_bounds (s n : ℕ) :
    (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ (((s + 1) * n).choose n : ℝ) ∧
      (((s + 1) * n).choose n : ℝ) ≤
        ((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) :=
  ⟨pow_mul_pow_div_factorial_le_choose s n, choose_le_succ_pow_mul_pow_div_factorial s n⟩

/-- For any fixed $n \in \mathbb{N}$, the binomial coefficient $\binom{(s + 1) n}{n}$ is
asymptotically equivalent to $s^n \frac{n^n}{n!}$ as $s \to \infty$. -/
theorem isEquivalent_choose_succ_mul (n : ℕ) :
    (fun s : ℕ ↦ (((s + 1) * n).choose n : ℝ)) ~[Filter.atTop]
      fun s : ℕ ↦ (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.factorial_zero,
      div_one, mul_one]
    exact Asymptotics.IsEquivalent.refl
  · refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have hupper :
        Tendsto (fun s : ℕ ↦ (1 + 1 / (s : ℝ)) ^ n) atTop (𝓝 (1 : ℝ)) := by
      simpa using (h1.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
      have hden_pos : 0 < (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by positivity
      exact (one_le_div hden_pos).2 (pow_mul_pow_div_factorial_le_choose s n)
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
      have hden_pos : 0 < (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by positivity
      calc
        (((s + 1) * n).choose n : ℝ) / ((s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)))
            ≤ (((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) /
                ((s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) :=
          div_le_div_of_nonneg_right (choose_le_succ_pow_mul_pow_div_factorial s n) hden_pos.le
        _ = (1 + 1 / (s : ℝ)) ^ n := by
          have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
          have hterm_ne : (n : ℝ) ^ n / (n.factorial : ℝ) ≠ 0 := by positivity
          rw [mul_div_mul_right _ _ hterm_ne, ← div_pow]
          congr 1
          field_simp

/-! ### Gould's Identity 1.124 -/

private def gouldP (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * (x + k) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)

private noncomputable def gouldQ (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    ((n.factorial : ℝ) / (j.factorial : ℝ)) * (x + n) ^ j

private lemma hasDerivAt_gouldP_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (gouldP (n + 1)) (((n + 1 : ℕ) : ℝ) * gouldP n (x + 1)) x := by
  have hfun : gouldP (n + 1) = fun y ↦
      ((n + 1 : ℕ) : ℝ) ^ (n + 1) +
        ∑ j ∈ Finset.range (n + 1),
          (((n + 1).choose (j + 1) : ℝ) * ((n - j : ℕ) : ℝ) ^ (n - j)) *
            (y + (j + 1 : ℕ)) ^ (j + 1) := by
    ext y
    simp only [gouldP]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, pow_zero, one_mul,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (((n + 1).choose (j + 1) : ℝ) * ((n - j : ℕ) : ℝ) ^ (n - j)) *
          (y + (j + 1 : ℕ)) ^ (j + 1))
      (∑ j ∈ Finset.range (n + 1),
        (((n + 1 : ℕ) : ℝ) *
          ((n.choose j : ℝ) * (x + 1 + j) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j)))) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ (y + (j + 1 : ℕ)) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (x + (j + 1 : ℕ)) ^ j * 1) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + (j + 1 : ℕ)) 1 x :=
        (hasDerivAt_id x).add_const ((j + 1 : ℕ) : ℝ)
      simpa using hlin.fun_pow (j + 1)
    have hmul := hd.const_mul (((n + 1).choose (j + 1) : ℝ) * ((n - j : ℕ) : ℝ) ^ (n - j))
    refine hmul.congr_deriv ?_
    have habs : ((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
      rw [mul_comm]
      exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
    have hx : x + ((j + 1 : ℕ) : ℝ) = x + 1 + (j : ℝ) := by push_cast; ring
    rw [hx]
    calc
      (((n + 1).choose (j + 1) : ℝ) * ((n - j : ℕ) : ℝ) ^ (n - j)) *
          (((j + 1 : ℕ) : ℝ) * (x + 1 + (j : ℝ)) ^ j * 1)
          = (((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ)) *
              (x + 1 + (j : ℝ)) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j) := by ring
      _ = ((n + 1 : ℕ) : ℝ) *
            ((n.choose j : ℝ) * (x + 1 + (j : ℝ)) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j)) := by
          rw [habs]; ring
  simpa only [gouldP, Finset.mul_sum] using hsum.const_add (((n + 1 : ℕ) : ℝ) ^ (n + 1))

private lemma hasDerivAt_gouldQ_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (gouldQ (n + 1)) (((n + 1 : ℕ) : ℝ) * gouldQ n (x + 1)) x := by
  have hfun : gouldQ (n + 1) = fun y ↦
      ((n + 1).factorial : ℝ) +
        ∑ j ∈ Finset.range (n + 1),
          (((n + 1).factorial : ℝ) / ((j + 1).factorial : ℝ)) *
            (y + (n + 1 : ℕ)) ^ (j + 1) := by
    ext y
    simp only [gouldQ]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hfun]
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (((n + 1).factorial : ℝ) / ((j + 1).factorial : ℝ)) *
          (y + (n + 1 : ℕ)) ^ (j + 1))
      (∑ j ∈ Finset.range (n + 1),
        (((n + 1 : ℕ) : ℝ) *
          (((n.factorial : ℝ) / (j.factorial : ℝ)) * (x + 1 + n) ^ j))) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ (y + (n + 1 : ℕ)) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (x + (n + 1 : ℕ)) ^ j * 1) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + (n + 1 : ℕ)) 1 x :=
        (hasDerivAt_id x).add_const ((n + 1 : ℕ) : ℝ)
      simpa using hlin.fun_pow (j + 1)
    have hmul := hd.const_mul (((n + 1).factorial : ℝ) / ((j + 1).factorial : ℝ))
    refine hmul.congr_deriv ?_
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    have hjfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hfac : (((n + 1).factorial : ℝ) / ((j + 1).factorial : ℝ)) * ((j + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) / (j.factorial : ℝ)) := by
      rw [Nat.factorial_succ n, Nat.factorial_succ j]
      push_cast
      field_simp
    have hx : x + ((n + 1 : ℕ) : ℝ) = x + 1 + (n : ℝ) := by push_cast; ring
    rw [hx]
    calc
      (((n + 1).factorial : ℝ) / ((j + 1).factorial : ℝ)) *
          (((j + 1 : ℕ) : ℝ) * (x + 1 + (n : ℝ)) ^ j * 1)
          = ((((n + 1).factorial : ℝ) / ((j + 1).factorial : ℝ)) * ((j + 1 : ℕ) : ℝ)) *
              (x + 1 + (n : ℝ)) ^ j := by ring
      _ = ((n + 1 : ℕ) : ℝ) *
            (((n.factorial : ℝ) / (j.factorial : ℝ)) * (x + 1 + (n : ℝ)) ^ j) := by
          rw [hfac]; ring
  simpa only [gouldQ, Finset.mul_sum] using hsum.const_add ((n + 1).factorial : ℝ)

private lemma gouldP_succ_eval_neg (n : ℕ) :
    gouldP (n + 1) (-((n + 1 : ℕ) : ℝ)) = ((n + 1).factorial : ℝ) := by
  unfold gouldP
  rw [← Finset.sum_range_reflect]
  have hsum :
      (∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose (n + 2 - 1 - j) : ℝ) *
            (-((n + 1 : ℕ) : ℝ) + (n + 2 - 1 - j : ℕ)) ^ (n + 2 - 1 - j) *
            ((n + 1 - (n + 2 - 1 - j) : ℕ) : ℝ) ^ (n + 1 - (n + 2 - 1 - j))) =
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) * (j : ℝ) ^ (n + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hsub1 : n + 2 - 1 - j = n + 1 - j := rfl
    have hsub2 : n + 1 - (n + 1 - j) = j := Nat.sub_sub_self hjn
    have hchoose : (n + 1).choose (n + 1 - j) = (n + 1).choose j := Nat.choose_symm hjn
    have hneg : -((n + 1 : ℕ) : ℝ) + ((n + 1 - j : ℕ) : ℝ) = (-1 : ℝ) * (j : ℝ) := by
      rw [Nat.cast_sub hjn]
      ring
    rw [hsub1, hsub2, hchoose, hneg, mul_pow]
    have hpow : (j : ℝ) ^ (n + 1 - j) * (j : ℝ) ^ j = (j : ℝ) ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    calc
      ((n + 1).choose j : ℝ) * ((-1 : ℝ) ^ (n + 1 - j) * (j : ℝ) ^ (n + 1 - j)) * (j : ℝ) ^ j
          = (-1 : ℝ) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) *
              ((j : ℝ) ^ (n + 1 - j) * (j : ℝ) ^ j) := by ring
      _ = (-1 : ℝ) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) * (j : ℝ) ^ (n + 1) := by rw [hpow]
  rw [hsum]
  have hstirling := Nat.factorial_mul_stirlingSecond_eq_alternating_sum (n + 1) (n + 1)
  rw [Nat.stirlingSecond_self, mul_one] at hstirling
  have hreal := congrArg (Int.cast (R := ℝ)) hstirling
  push_cast at hreal
  exact hreal.symm

private lemma gouldQ_succ_eval_neg (n : ℕ) :
    gouldQ (n + 1) (-((n + 1 : ℕ) : ℝ)) = ((n + 1).factorial : ℝ) := by
  unfold gouldQ
  rw [Finset.sum_range_succ']
  simp

private lemma gouldP_eq_gouldQ : ∀ (n : ℕ) (x : ℝ), gouldP n x = gouldQ n x
  | 0, x => by simp [gouldP, gouldQ]
  | n + 1, x => by
    have hderiv_zero : ∀ y : ℝ, deriv (fun z ↦ gouldP (n + 1) z - gouldQ (n + 1) z) y = 0 := by
      intro y
      have hd := (hasDerivAt_gouldP_succ n y).sub (hasDerivAt_gouldQ_succ n y)
      rw [gouldP_eq_gouldQ n (y + 1), sub_self] at hd
      exact hd.deriv
    have hdiff : Differentiable ℝ (fun z ↦ gouldP (n + 1) z - gouldQ (n + 1) z) := fun y ↦
      ((hasDerivAt_gouldP_succ n y).sub (hasDerivAt_gouldQ_succ n y)).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdiff hderiv_zero x (-((n + 1 : ℕ) : ℝ))
    rw [gouldP_succ_eval_neg, gouldQ_succ_eval_neg, sub_self] at hconst
    exact sub_eq_zero.1 hconst

/-- **Gould's binomial-exponential convolution identity**: for all $n \in \mathbb{N}$,
$$\sum_{k=0}^{n} \frac{k^k (n - k)^{n - k}}{k!\,(n - k)!} = \sum_{k=0}^{n} \frac{n^k}{k!}.$$ -/
theorem sum_pow_mul_pow_div_factorial_mul_factorial (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) /
        ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) =
      ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hnfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  refine mul_left_cancel₀ hnfac_ne ?_
  have hP : (n.factorial : ℝ) *
      (∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) = gouldP n 0 := by
    unfold gouldP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hchoose : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkfac_ne : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
    rw [zero_add, ← hchoose]
    field_simp
  have hQ : (n.factorial : ℝ) * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) =
      gouldQ n 0 := by
    unfold gouldQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add]
    ring
  rw [hP, hQ, gouldP_eq_gouldQ]

/-! ### Bounds on the Fuss--Catalan convolution sum for large $s$ -/

/-- Lower bound $s^n \sum_{k=0}^{n} \frac{n^k}{k!} \le
\sum_{k=0}^{n} \binom{(s + 1) k}{k} \binom{(s + 1)(n - k)}{n - k}$ for all $s, n \in
\mathbb{N}$. -/
theorem pow_mul_sum_le_sum_choose_mul_choose (s n : ℕ) :
    (s : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) ≤
      ∑ k ∈ Finset.range (n + 1),
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) := by
  rw [← sum_pow_mul_pow_div_factorial_mul_factorial n, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 := pow_mul_pow_div_factorial_le_choose s k
  have h2 := pow_mul_pow_div_factorial_le_choose s (n - k)
  have hmul :
      ((s : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))) *
          ((s : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) ≤
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow : (s : ℝ) ^ k * (s : ℝ) ^ (n - k) = (s : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  calc
    (s : ℝ) ^ n *
        (((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ)))
        = ((s : ℝ) ^ k * (s : ℝ) ^ (n - k)) *
            (((k : ℝ) ^ k / (k.factorial : ℝ)) *
              (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) := by
          rw [hpow, div_mul_div_comm]
    _ = ((s : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))) *
          ((s : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) := by ring
    _ ≤ (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) := hmul

/-- Upper bound $\sum_{k=0}^{n} \binom{(s + 1) k}{k} \binom{(s + 1)(n - k)}{n - k} \le
(s + 1)^n \sum_{k=0}^{n} \frac{n^k}{k!}$ for all $s, n \in \mathbb{N}$. -/
theorem sum_choose_mul_choose_le_succ_pow_mul_sum (s n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) ≤
      ((s : ℝ) + 1) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) := by
  rw [← sum_pow_mul_pow_div_factorial_mul_factorial n, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 := choose_le_succ_pow_mul_pow_div_factorial s k
  have h2 := choose_le_succ_pow_mul_pow_div_factorial s (n - k)
  have hmul :
      (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) ≤
        (((s : ℝ) + 1) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))) *
          (((s : ℝ) + 1) ^ (n - k) *
            (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow : ((s : ℝ) + 1) ^ k * ((s : ℝ) + 1) ^ (n - k) = ((s : ℝ) + 1) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  calc
    (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)
        ≤ (((s : ℝ) + 1) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))) *
            (((s : ℝ) + 1) ^ (n - k) *
              (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) := hmul
    _ = (((s : ℝ) + 1) ^ k * ((s : ℝ) + 1) ^ (n - k)) *
          (((k : ℝ) ^ k / (k.factorial : ℝ)) *
            (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) := by ring
    _ = ((s : ℝ) + 1) ^ n *
          (((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) /
            ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) := by
        rw [hpow, div_mul_div_comm]

/-- Combined lower and upper bounds in $s$ on the binomial convolution sum:
$$s^n \sum_{k=0}^{n} \frac{n^k}{k!} \le
  \sum_{k=0}^{n} \binom{(s + 1) k}{k} \binom{(s + 1)(n - k)}{n - k} \le
  (s + 1)^n \sum_{k=0}^{n} \frac{n^k}{k!}$$
for all $s, n \in \mathbb{N}$. -/
theorem sum_choose_mul_choose_bounds_s (s n : ℕ) :
    (s : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) ≤
      ∑ k ∈ Finset.range (n + 1),
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) ∧
    (∑ k ∈ Finset.range (n + 1),
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) ≤
      ((s : ℝ) + 1) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) :=
  ⟨pow_mul_sum_le_sum_choose_mul_choose s n, sum_choose_mul_choose_le_succ_pow_mul_sum s n⟩

/-! ### Ramanujan's $Q$-function and exponential-sum identities -/

/-- Ramanujan's $Q$-function $Q(n) := \sum_{k=1}^{n} \frac{n!}{(n - k)!\, n^k}$. -/
noncomputable def ramanujanQ (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) / (((n - k).factorial : ℝ) * (n : ℝ) ^ k)

/-- Unfolding identity for `Papers.arxiv_2610_07671.ramanujanQ`. -/
theorem ramanujanQ_def (n : ℕ) :
    ramanujanQ n =
      ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) / (((n - k).factorial : ℝ) * (n : ℝ) ^ k) :=
  rfl

/-- Base value $Q(0) = 0$. -/
@[simp, grind =]
theorem ramanujanQ_zero : ramanujanQ 0 = 0 := by
  simp [ramanujanQ_def]

/-- Base value $Q(1) = 1$. -/
@[simp, grind =]
theorem ramanujanQ_one : ramanujanQ 1 = 1 := by
  simp [ramanujanQ_def]

/-- Explicit value $Q(2) = \frac{3}{2}$. -/
theorem ramanujanQ_two : ramanujanQ 2 = 3 / 2 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [ramanujanQ_def, hIcc, Finset.sum_pair (by decide)]
  norm_num [Nat.factorial]

/-- Nonnegativity $0 \le Q(n)$ for all $n \in \mathbb{N}$. -/
theorem ramanujanQ_nonneg (n : ℕ) : 0 ≤ ramanujanQ n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Lower bound $1 \le Q(n)$ for all $n \ge 1$. -/
theorem one_le_ramanujanQ {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ramanujanQ n := by
  rw [ramanujanQ_def]
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
  have hterm : (n.factorial : ℝ) / (((n - 1).factorial : ℝ) * (n : ℝ) ^ 1) = 1 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hpred_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - 1))
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    rw [hfac, pow_one, mul_comm ((n - 1).factorial : ℝ) (n : ℝ)]
    exact div_self (mul_ne_zero hn_ne hpred_ne)
  rw [← hterm]
  exact Finset.single_le_sum
    (f := fun k : ℕ ↦ (n.factorial : ℝ) / (((n - k).factorial : ℝ) * (n : ℝ) ^ k))
    (fun _ _ ↦ by positivity) hmem

/-- Strict positivity $0 < Q(n)$ for all $n \ge 1$. -/
theorem ramanujanQ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ramanujanQ n :=
  lt_of_lt_of_le zero_lt_one (one_le_ramanujanQ hn)

/-- Including the $k = 0$ term expresses $Q(n) + 1$ as the full range sum
$\sum_{k=0}^{n} \frac{n!}{(n - k)!\, n^k}$ for all $n \in \mathbb{N}$. -/
theorem ramanujanQ_add_one_eq_sum_range (n : ℕ) :
    ramanujanQ n + 1 =
      ∑ k ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / (((n - k).factorial : ℝ) * (n : ℝ) ^ k) := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotMem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hrange, Finset.sum_insert hnotMem, ramanujanQ_def]
  have hnfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [Nat.sub_zero, pow_zero, mul_one, div_self hnfac_ne, add_comm]

/-- Reindexing via $j = n - k$ gives $Q(n) + 1 = \sum_{j=0}^{n} \frac{n!}{j!\, n^{n - j}}$ for all
$n \in \mathbb{N}$. -/
theorem ramanujanQ_add_one_eq_sum_reflect (n : ℕ) :
    ramanujanQ n + 1 =
      ∑ j ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((j.factorial : ℝ) * (n : ℝ) ^ (n - j)) := by
  rw [ramanujanQ_add_one_eq_sum_range n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hsub1 : n + 1 - 1 - j = n - j := rfl
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [hsub1, hsub2]

/-- Exponential-sum identity $Q(n) + 1 = \frac{n!}{n^n} \sum_{j=0}^{n} \frac{n^j}{j!}$ for all
$n \in \mathbb{N}$. -/
theorem ramanujanQ_add_one (n : ℕ) :
    ramanujanQ n + 1 =
      ((n.factorial : ℝ) / (n : ℝ) ^ n) *
        ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ramanujanQ_add_one_eq_sum_reflect n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hjfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - j) * (n : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [hpow]
    field_simp

/-- Truncated exponential sum expressed in terms of Ramanujan's $Q$-function:
$\sum_{j=0}^{n} \frac{n^j}{j!} = \frac{n^n}{n!}\,(Q(n) + 1)$ for all $n \in \mathbb{N}$. -/
theorem sum_pow_div_factorial_eq_mul_ramanujanQ_add_one (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ)) =
      ((n : ℝ) ^ n / (n.factorial : ℝ)) * (ramanujanQ n + 1) := by
  have hnfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hnpow_ne : (n : ℝ) ^ n ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact pow_ne_zero n (Nat.cast_ne_zero.2 hn)
  rw [ramanujanQ_add_one n, ← mul_assoc]
  have hcancel : ((n : ℝ) ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) / (n : ℝ) ^ n) = 1 := by
    field_simp
  rw [hcancel, one_mul]

end Papers.arxiv_2610_07671
