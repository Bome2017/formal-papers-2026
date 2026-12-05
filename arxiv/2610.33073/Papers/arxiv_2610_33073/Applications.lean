module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshen Chua, "Some Expressions involving
   Bernoulli, Harmonic, and Stirling Numbers", arXiv:2610.33073 (v1),
   https://arxiv.org/abs/2610.33073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33073.GeneratingIdentities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications to Harmonic, Bernoulli, and Stirling Number Identities

This module formalizes Section 3 of Hongshen Chua, *Some Expressions involving Bernoulli,
Harmonic, and Stirling Numbers* (`arXiv:2610.33073v1`), deriving closed-form and recursive
identities by applying `main_recurrence` (`Theorem 1`) to $f(k) = H_k$ and $f(k) = k H_k$:

- **Example 1** (Section 3.1): the recurrence
  $\mathcal{S}_{n + 1, j}(H_k) - \mathcal{S}_{n, j - 1}(H_k) =
  \binom{n}{j} \frac{B_{n + 1 - j}}{n + 1 - j}$
  and the Kargin--Mutluer identity (`\label{Eq: 2}`, line 161)
  $$\sum_{k = j}^{n} (-1)^{k - j} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j} H_k =
    \left[\binom{n}{j} - 1\right] \frac{B_{n - j}}{n - j} \quad (1 \le j < n),$$
  together with its $j = 1$ specialization $\sum_{k=1}^{n} (-1)^{k-1} \genfrac{\{}{\}}{0pt}{}{n}{k}
  (k - 1)!\, H_k = B_{n - 1}$.
- **Example 2** (Section 3.2): the intermediate identity `\label{Eq: 3}`, the recurrence
  `\label{Eq: 4}`, `Theorem 3`, `Theorem 4`,
  and the repaired final `Corollary` (lines 270--274, correcting the printed `- 1` sign to `+ 1`,
  accompanied by a compiling counterexample at $n = 3$).

## Main declarations

- `Papers.arxiv_2610_33073.stirlingOp_harmonic_recurrence`: recurrence for
  $\mathcal{S}_{n, j}(H_k)$ (line 152).
- `Papers.arxiv_2610_33073.stirlingOp_harmonic`: Kargin--Mutluer identity (`\label{Eq: 2}`,
  line 161).
- `Papers.arxiv_2610_33073.sum_stirlingSecond_mul_factorial_mul_harmonic`: $j = 1$
  specialization $\sum_{k=1}^{n} (-1)^{k-1} \genfrac{\{}{\}}{0pt}{}{n}{k} (k - 1)!\, H_k =
  B_{n - 1}$ (line 269).
- `Papers.arxiv_2610_33073.stirlingOp_self_mul_harmonic_sub`: intermediate relation
  (`\label{Eq: 3}`, lines 173--176).
- `Papers.arxiv_2610_33073.stirlingOp_self_mul_harmonic_recurrence`: recurrence for
  $\mathcal{S}_{n, j}(k H_k)$ (`\label{Eq: 4}`, line 211).
- `Papers.arxiv_2610_33073.stirlingOp_self_mul_harmonic_one`: `Theorem 3`
  (`\label{Th: Theorem 3}`, lines 219--223).
- `Papers.arxiv_2610_33073.stirlingOp_self_mul_harmonic_two`: `Theorem 4`
  (`\label{Th: Theorem 4}`, lines 242--246).
- `Papers.arxiv_2610_33073.sum_stirlingSecond_mul_factorial_mul_harmonic_sq`: repaired `Corollary`
  (lines 270--274).
- `Papers.arxiv_2610_33073.errata_corollary_sign_at_three`: compiling counterexample at $n = 3$
  to the printed `- 1` constant in the Corollary.

## Source correspondence

- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.1
  (`\label{Eq: 2}`, lines 136--163): `stirlingOp_harmonic_recurrence`, `stirlingOp_harmonic`,
  `sum_stirlingSecond_mul_factorial_mul_harmonic`.
- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 3.2
  (`\label{Eq: 3}`, Corollary,
  lines 165--274): `stirlingOp_self_mul_harmonic_sub`, `stirlingOp_self_mul_harmonic_recurrence`,
  `stirlingOp_self_mul_harmonic_one`, `stirlingOp_self_mul_harmonic_two`,
  `sum_neg_one_pow_mul_bernoulli`, `sum_stirlingSecond_mul_factorial_mul_harmonic_sq`,
  `errata_corollary_sign_at_three`.

## Formalization Notes

- In the Corollary at lines 270--274 of
  `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`
  (`arXiv:2610.33073v1`), the right-hand side is printed as
  $n(n - 1) - 1 + \sum_{k=0}^{n-1} B_k$; adding $B_{n-1}$ to line 267 yields
  $n(n - 1) + 1 + \sum_{k=0}^{n-1} B_k$ instead (`errata_corollary_sign_at_three` at $n = 3$).
-/

namespace Papers.arxiv_2610_33073

@[expose] public section

open Finset

/-! ### Helper identities for Bernoulli numbers and binomial sums -/

private lemma neg_one_pow_mul_bernoulli_eq_self {m : ℕ} (hm : 2 ≤ m) :
    (-1 : ℚ) ^ m * bernoulli m = bernoulli m := by
  rcases m.even_or_odd with heven | hodd
  · rw [heven.neg_one_pow, one_mul]
  · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]

private lemma factorial_rat_eq_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
  cases k with
  | zero => omega
  | succ k => simp [Nat.factorial_succ]

private lemma sum_choose_sub_self (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∑ i ∈ Finset.range j, ((n - i).choose (j - i) : ℚ)) = ((n + 1).choose j : ℚ) - 1 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj with h1 | hgt
    · cases h1
      simp
    · have hj1 : 1 ≤ j := by omega
      have hjn' : j ≤ n - 1 := by omega
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift :
          (∑ x ∈ Finset.range j, ((n - (x + 1)).choose (j + 1 - (x + 1)) : ℚ)) =
            ∑ x ∈ Finset.range j, (((n - 1) - x).choose (j - x) : ℚ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 2 <;> omega
      rw [hshift, ih (n - 1) hj1 hjn']
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]
      conv_rhs => rw [Nat.choose_succ_succ n j, Nat.cast_add]
      ring

/-! ### Section 3.1: Example 1 (Kargin--Mutluer Identity) -/

/-- Recurrence for $\mathcal{S}_{n, j}(H_k)$ (Section 3.1, line 152): for all $1 \le j \le n$,
$$\mathcal{S}_{n + 1, j}(H_k) - \mathcal{S}_{n, j - 1}(H_k) =
  \binom{n}{j} \frac{B_{n + 1 - j}}{n + 1 - j}.$$ -/
theorem stirlingOp_harmonic_recurrence {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    stirlingOp (n + 1) j (fun k ↦ harmonic k) - stirlingOp n (j - 1) (fun k ↦ harmonic k) =
      (n.choose j : ℚ) * (bernoulli (n + 1 - j) / ((n : ℚ) + 1 - (j : ℚ))) := by
  have hmain := main_recurrence (fun k ↦ harmonic k) (n := n) hj
  have h1 :
      stirlingOp (n + 1) j (backwardDiff fun k ↦ harmonic k) =
        stirlingOp (n + 1) j (fun k ↦ (k : ℚ)⁻¹) := by
    refine stirlingOp_congr (n + 1) j fun k hk ↦ ?_
    exact backwardDiff_harmonic (le_trans hj (Finset.mem_Icc.mp hk).1)
  have h2 :
      stirlingOp n j (fun k ↦ (k : ℚ) * backwardDiff (fun m ↦ harmonic m) k) =
        stirlingOp n j (fun _ ↦ (1 : ℚ)) := by
    refine stirlingOp_congr n j fun k hk ↦ ?_
    have hk1 : 1 ≤ k := le_trans hj (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [backwardDiff_harmonic hk1, mul_inv_cancel₀ hk0]
  rw [hmain, h1, h2, sum_stirlingSecond_mul_signedStirlingFirst_div hj (by omega : j < n + 1),
    stirlingOp_const_one]
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
  rcases lt_or_eq_of_le hjn with hlt | hjn_eq
  · rw [ite_eq_right (Ne.symm hlt.ne), sub_zero,
      neg_one_pow_mul_bernoulli_eq_self (by omega : 2 ≤ n + 1 - j)]
  · subst hjn_eq
    rw [ite_eq_left rfl, Nat.choose_self, Nat.add_sub_cancel_left]
    simp only [Nat.cast_one, one_mul, pow_one, bernoulli_one]
    have hj0 : (j : ℚ) + 1 - (j : ℚ) = 1 := by ring
    rw [hj0]
    norm_num

/-- **Kargin--Mutluer Identity** (`\label{Eq: 2}`, line 161): for all integers $1 \le j < n$,
$$\mathcal{S}_{n, j}(H_k) =
  \sum_{k = j}^{n} (-1)^{k - j} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j} H_k =
  \left[\binom{n}{j} - 1\right] \frac{B_{n - j}}{n - j}.$$ -/
theorem stirlingOp_harmonic {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    stirlingOp n j (fun k ↦ harmonic k) =
      ((n.choose j : ℚ) - 1) * (bernoulli (n - j) / ((n : ℚ) - (j : ℚ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hjm : j ≤ m := by omega
  have hsum :
      stirlingOp (m + 1) j (fun k ↦ harmonic k) =
        (∑ i ∈ Finset.range j, ((m - i).choose (j - i) : ℚ)) *
          (bernoulli (m + 1 - j) / ((m : ℚ) + 1 - (j : ℚ))) := by
    clear hjn
    induction j generalizing m with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le hj with h1 | hgt
      · cases h1
        have hrec := stirlingOp_harmonic_recurrence (n := m) le_rfl hjm
        rw [Nat.sub_self, stirlingOp_zero_right (by omega : 1 ≤ m), sub_zero] at hrec
        simpa using hrec
      · have hj1 : 1 ≤ j := by omega
        have hrec := stirlingOp_harmonic_recurrence (n := m) hj hjm
        have hprev := ih (m := m - 1) hj1 (by omega : j ≤ m - 1)
        have hm1 : (m - 1) + 1 = m := by omega
        have hm1q : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast hm1
        rw [hm1, hm1q] at hprev
        rw [Nat.add_sub_cancel] at hrec
        have hstep :
            stirlingOp (m + 1) (j + 1) (fun k ↦ harmonic k) =
              stirlingOp m j (fun k ↦ harmonic k) +
                (m.choose (j + 1) : ℚ) *
                  (bernoulli (m + 1 - (j + 1)) / ((m : ℚ) + 1 - ((j + 1 : ℕ) : ℚ))) := by
          linear_combination hrec
        rw [hstep, hprev, Finset.sum_range_succ', add_mul]
        have hidx : m - j = m + 1 - (j + 1) := by omega
        have hden : (m : ℚ) - (j : ℚ) = (m : ℚ) + 1 - ((j + 1 : ℕ) : ℚ) := by
          push_cast
          ring
        have hshift :
            (∑ x ∈ Finset.range j, ((m - (x + 1)).choose (j + 1 - (x + 1)) : ℚ)) =
              ∑ x ∈ Finset.range j, (((m - 1) - x).choose (j - x) : ℚ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 2 <;> omega
        rw [hidx, hden, hshift]
        simp only [Nat.sub_zero]
  rw [hsum, sum_choose_sub_self m j hj hjm, Nat.cast_add, Nat.cast_one]

/-- Specialization of `stirlingOp_harmonic` at $j = 1$ for $n \ge 2$ (line 269):
$$\sum_{k = 1}^{n} (-1)^{k - 1} \genfrac{\{}{\}}{0pt}{}{n}{k} (k - 1)!\, H_k = B_{n - 1}.$$ -/
theorem sum_stirlingSecond_mul_factorial_mul_harmonic {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
          harmonic k =
      bernoulli (n - 1) := by
  have h := stirlingOp_harmonic (n := n) le_rfl (by omega : 1 < n)
  rw [stirlingOp_one_right] at h
  rw [h, Nat.choose_one_right, Nat.cast_one]
  have hn1 : ((n : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  field_simp [hn1]

/-! ### Section 3.2: Example 2 -/

/-- Intermediate relation (`\label{Eq: 3}`, lines 173--176): for all integers $1 \le j < n$,
$$\mathcal{S}_{n + 1, j}(k H_k) + \mathcal{S}_{n, j}(k H_k) - \mathcal{S}_{n, j - 1}(k H_k) =
  \mathcal{S}_{n + 1, j}(H_k - 1 / k) - \mathcal{S}_{n, j}(k).$$ -/
theorem stirlingOp_self_mul_harmonic_sub {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    stirlingOp (n + 1) j (fun k ↦ (k : ℚ) * harmonic k) +
        stirlingOp n j (fun k ↦ (k : ℚ) * harmonic k) -
        stirlingOp n (j - 1) (fun k ↦ (k : ℚ) * harmonic k) =
      stirlingOp (n + 1) j (fun k ↦ harmonic k - (k : ℚ)⁻¹) -
        stirlingOp n j (fun k ↦ (k : ℚ)) := by
  have hmain := main_recurrence (fun k ↦ (k : ℚ) * harmonic k) (n := n) hj
  have h1 :
      stirlingOp (n + 1) j (backwardDiff fun k ↦ (k : ℚ) * harmonic k) =
        stirlingOp (n + 1) j (fun k ↦ harmonic k - (k : ℚ)⁻¹) := by
    have hcongr :
        stirlingOp (n + 1) j (backwardDiff fun k ↦ (k : ℚ) * harmonic k) =
          stirlingOp (n + 1) j (fun k ↦ (harmonic k - (k : ℚ)⁻¹) + 1) := by
      refine stirlingOp_congr (n + 1) j fun k hk ↦ ?_
      exact backwardDiff_self_mul_harmonic (le_trans hj (Finset.mem_Icc.mp hk).1)
    rw [hcongr, stirlingOp_add, stirlingOp_const_one, ite_eq_right (by omega : n + 1 ≠ j),
      add_zero]
  have h2 :
      stirlingOp n j (fun k ↦ (k : ℚ) * backwardDiff (fun m ↦ (m : ℚ) * harmonic m) k) =
        stirlingOp n j (fun k ↦ (k : ℚ) * harmonic k) + stirlingOp n j (fun k ↦ (k : ℚ)) := by
    have hcongr :
        stirlingOp n j (fun k ↦ (k : ℚ) * backwardDiff (fun m ↦ (m : ℚ) * harmonic m) k) =
          stirlingOp n j (fun k ↦ ((k : ℚ) * harmonic k + (k : ℚ)) - 1) := by
      refine stirlingOp_congr n j fun k hk ↦ ?_
      have hk1 : 1 ≤ k := le_trans hj (Finset.mem_Icc.mp hk).1
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [backwardDiff_self_mul_harmonic hk1]
      calc
        (k : ℚ) * (harmonic k - (k : ℚ)⁻¹ + 1)
            = (k : ℚ) * harmonic k + (k : ℚ) - (k : ℚ) * (k : ℚ)⁻¹ := by ring
        _ = (k : ℚ) * harmonic k + (k : ℚ) - 1 := by rw [mul_inv_cancel₀ hk0]
    rw [hcongr, stirlingOp_sub, stirlingOp_add, stirlingOp_const_one,
      ite_eq_right (Ne.symm hjn.ne), sub_zero]
  rw [h1, h2] at hmain
  linear_combination hmain

/-- Recurrence for $\mathcal{S}_{n, j}(k H_k)$ (`\label{Eq: 4}`, line 211): for all $1 \le j \le n$,
$$\mathcal{S}_{n + 1, j}(k H_k) + \mathcal{S}_{n, j}(k H_k) - \mathcal{S}_{n, j - 1}(k H_k) =
  \left[\binom{n}{j - 1} - 1\right] \frac{B_{n + 1 - j}}{n + 1 - j} -
  (-1)^{n - j} \binom{n}{j - 1}.$$ -/
theorem stirlingOp_self_mul_harmonic_recurrence {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    stirlingOp (n + 1) j (fun k ↦ (k : ℚ) * harmonic k) +
        stirlingOp n j (fun k ↦ (k : ℚ) * harmonic k) -
        stirlingOp n (j - 1) (fun k ↦ (k : ℚ) * harmonic k) =
      ((n.choose (j - 1) : ℚ) - 1) * (bernoulli (n + 1 - j) / ((n : ℚ) + 1 - (j : ℚ))) -
        (-1 : ℚ) ^ (n - j) * (n.choose (j - 1) : ℚ) := by
  rcases lt_or_eq_of_le hjn with hlt | hjn_eq
  · rw [stirlingOp_self_mul_harmonic_sub hj hlt, stirlingOp_sub,
      stirlingOp_harmonic hj (by omega : j < n + 1),
      sum_stirlingSecond_mul_signedStirlingFirst_div hj (by omega : j < n + 1),
      sum_stirlingSecond_mul_signedStirlingFirst_mul_self hj hlt.le]
    simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
    rw [neg_one_pow_mul_bernoulli_eq_self (by omega : 2 ≤ n + 1 - j)]
    have hpascal : ((n + 1).choose j : ℚ) = (n.choose (j - 1) : ℚ) + (n.choose j : ℚ) := by
      cases j with
      | zero => omega
      | succ j => simp [Nat.choose_succ_succ n j]
    rw [hpascal]
    ring
  · subst hjn_eq
    have hmain := main_recurrence (fun k ↦ (k : ℚ) * harmonic k) (n := j) hj
    have h1 :
        stirlingOp (j + 1) j (backwardDiff fun k ↦ (k : ℚ) * harmonic k) =
          stirlingOp (j + 1) j (fun k ↦ harmonic k - (k : ℚ)⁻¹) := by
      have hcongr :
          stirlingOp (j + 1) j (backwardDiff fun k ↦ (k : ℚ) * harmonic k) =
            stirlingOp (j + 1) j (fun k ↦ (harmonic k - (k : ℚ)⁻¹) + 1) := by
        refine stirlingOp_congr (j + 1) j fun k hk ↦ ?_
        exact backwardDiff_self_mul_harmonic (le_trans hj (Finset.mem_Icc.mp hk).1)
      rw [hcongr, stirlingOp_add, stirlingOp_const_one, ite_eq_right (by omega : j + 1 ≠ j),
        add_zero]
    have h2 :
        stirlingOp j j (fun k ↦ (k : ℚ) * backwardDiff (fun m ↦ (m : ℚ) * harmonic m) k) =
          stirlingOp j j (fun k ↦ (k : ℚ) * harmonic k) + (j : ℚ) - 1 := by
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [stirlingOp_self, backwardDiff_self_mul_harmonic hj]
      calc
        (j : ℚ) * (harmonic j - (j : ℚ)⁻¹ + 1)
            = (j : ℚ) * harmonic j + (j : ℚ) - (j : ℚ) * (j : ℚ)⁻¹ := by ring
        _ = (j : ℚ) * harmonic j + (j : ℚ) - 1 := by rw [mul_inv_cancel₀ hj0]
    rw [h1, h2, stirlingOp_sub, stirlingOp_harmonic hj (by omega : j < j + 1),
      sum_stirlingSecond_mul_signedStirlingFirst_div hj (by omega : j < j + 1)] at hmain
    have hchoose_succ : ((j + 1).choose j : ℚ) = (j : ℚ) + 1 := by
      rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
    have hchoose_pred : (j.choose (j - 1) : ℚ) = (j : ℚ) := by
      cases j with
      | zero => omega
      | succ j => simp [Nat.choose_succ_self_right]
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_self, Nat.choose_self,
      Nat.cast_add, Nat.cast_one, pow_one, pow_zero, bernoulli_one, hchoose_succ,
      hchoose_pred] at hmain ⊢
    have hj1q : ((j : ℚ) + 1 - (j : ℚ)) = 1 := by ring
    rw [hj1q] at hmain ⊢
    linear_combination hmain

/-- **Theorem 3** (`\label{Th: Theorem 3}`, lines 219--223): for all $n \ge 1$,
$$\mathcal{S}_{n, 1}(k H_k) =
  \sum_{k = 1}^{n} (-1)^{k - 1} \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k = (-1)^{n - 1} n.$$ -/
theorem stirlingOp_self_mul_harmonic_one {n : ℕ} (hn : 1 ≤ n) :
    stirlingOp n 1 (fun k ↦ (k : ℚ) * harmonic k) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * harmonic k ∧
      stirlingOp n 1 (fun k ↦ (k : ℚ) * harmonic k) = (-1 : ℚ) ^ (n - 1) * (n : ℚ) := by
  have hsum :
      stirlingOp n 1 (fun k ↦ (k : ℚ) * harmonic k) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * harmonic k := by
    rw [stirlingOp_one_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [factorial_rat_eq_mul_pred (Finset.mem_Icc.mp hk).1]
    ring
  refine ⟨hsum, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn hsum
  induction m with
  | zero => simp [harmonic_succ]
  | succ m ih =>
    have hrec := stirlingOp_self_mul_harmonic_recurrence (n := m + 1) le_rfl (by omega : 1 ≤ m + 1)
    rw [Nat.sub_self, stirlingOp_zero_right (by omega : 1 ≤ m + 1), sub_zero, Nat.choose_zero_right,
      Nat.cast_one, sub_self, zero_mul, zero_sub, add_tsub_cancel_right] at hrec
    rw [add_tsub_cancel_right] at ih
    rw [add_tsub_cancel_right]
    have hpow : (-1 : ℚ) ^ (m + 1) = -((-1 : ℚ) ^ m) := by
      rw [pow_succ]
      ring
    push_cast at ih ⊢
    linear_combination hrec - ih - ((m : ℚ) + 2) * hpow

/-- **Theorem 4** (`\label{Th: Theorem 4}`, lines 242--246): for all $n \ge 2$,
$$\mathcal{S}_{n, 2}(k H_k) =
  \sum_{k = 2}^{n} (-1)^{k} \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k H_{k - 1} =
  (-1)^{n} n(n - 1) + \sum_{k = 0}^{n - 2} (-1)^{n - k} B_k.$$ -/
theorem stirlingOp_self_mul_harmonic_two {n : ℕ} (hn : 2 ≤ n) :
    stirlingOp n 2 (fun k ↦ (k : ℚ) * harmonic k) =
        ∑ k ∈ Finset.Icc 2 n,
          (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k * harmonic (k - 1) ∧
      stirlingOp n 2 (fun k ↦ (k : ℚ) * harmonic k) =
        (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) - 1)) +
          ∑ k ∈ Finset.range (n - 1), (-1 : ℚ) ^ (n - k) * bernoulli k := by
  have hsum :
      stirlingOp n 2 (fun k ↦ (k : ℚ) * harmonic k) =
        ∑ k ∈ Finset.Icc 2 n,
          (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k * harmonic (k - 1) := by
    rw [stirlingOp_two_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [factorial_rat_eq_mul_pred hk1]
    ring
  refine ⟨hsum, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn hsum
  induction m with
  | zero =>
    simp [harmonic_succ]
    norm_num
  | succ m ih =>
    have hrec := stirlingOp_self_mul_harmonic_recurrence (n := m + 2) (by decide : 1 ≤ 2)
      (by omega : 2 ≤ m + 2)
    have hthm3 := (stirlingOp_self_mul_harmonic_one (n := m + 2) (by omega)).2
    rw [hthm3] at hrec
    have hden : ((m + 2 : ℕ) : ℚ) + 1 - ((2 : ℕ) : ℚ) = (m : ℚ) + 1 := by
      push_cast
      ring
    have hnum : (((m + 2).choose 1 : ℚ) - 1) = (m : ℚ) + 1 := by
      rw [Nat.choose_one_right]
      push_cast
      ring
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [hden, hnum, mul_div_cancel₀ _ hm1] at hrec
    have hchoose1 : (((m + 2).choose (2 - 1) : ℚ)) = (m : ℚ) + 2 := by simp
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    have hsub3 : m + 2 + 1 - 2 = m + 1 := by omega
    rw [hsub1, hsub2, hsub3, hchoose1] at hrec
    have hpow_m1 : (-1 : ℚ) ^ (m + 1) = -((-1 : ℚ) ^ m) := by
      rw [pow_succ]
      ring
    have hpow_m2 : (-1 : ℚ) ^ (m + 2) = (-1 : ℚ) ^ m := by
      rw [pow_add]
      norm_num
    have hpow_m3 : (-1 : ℚ) ^ (m + 3) = -((-1 : ℚ) ^ m) := by
      rw [pow_add]
      norm_num
    have hsum_step :
        (∑ k ∈ Finset.range (m + 2), (-1 : ℚ) ^ (m + 3 - k) * bernoulli k) =
          -(∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ (m + 2 - k) * bernoulli k) +
            bernoulli (m + 1) := by
      have hsub_top : m + 3 - (m + 1) = 2 := by omega
      rw [Finset.sum_range_succ, hsub_top]
      norm_num
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : m + 3 - k = (m + 2 - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hidx_ih : m + 2 - 1 = m + 1 := by omega
    have hidx_goal : m + 2 + 1 - 1 = m + 2 := by omega
    rw [hidx_ih] at ih
    rw [hidx_goal, show m + 2 + 1 = m + 3 from rfl, hsum_step]
    push_cast at hrec ih ⊢
    linear_combination
      hrec - ih - (2 * ((m : ℚ) + 2)) * hpow_m1 -
        (((m : ℚ) + 2) * ((m : ℚ) + 1)) * hpow_m2 +
        (((m : ℚ) + 3) * ((m : ℚ) + 2)) * hpow_m3

/-- Alternating Bernoulli sum simplification (line 259): for all $n \ge 3$,
$$\sum_{k = 0}^{n - 2} (-1)^k B_k = 1 + \sum_{k = 0}^{n - 2} B_k.$$ -/
theorem sum_neg_one_pow_mul_bernoulli {n : ℕ} (hn : 3 ≤ n) :
    (∑ k ∈ Finset.range (n - 1), (-1 : ℚ) ^ k * bernoulli k) =
      1 + ∑ k ∈ Finset.range (n - 1), bernoulli k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hsub : m + 3 - 1 = (m + 1) + 1 := by omega
  rw [hsub,
    Finset.sum_range_succ' (fun k ↦ (-1 : ℚ) ^ k * bernoulli k) (m + 1),
    Finset.sum_range_succ' (fun k ↦ (-1 : ℚ) ^ (k + 1) * bernoulli (k + 1)) m,
    Finset.sum_range_succ' bernoulli (m + 1),
    Finset.sum_range_succ' (fun k ↦ bernoulli (k + 1)) m]
  have htail :
      (∑ x ∈ Finset.range m, (-1 : ℚ) ^ (x + 1 + 1) * bernoulli (x + 1 + 1)) =
        ∑ x ∈ Finset.range m, bernoulli (x + 1 + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact neg_one_pow_mul_bernoulli_eq_self (by omega : 2 ≤ x + 1 + 1)
  rw [htail, pow_zero, bernoulli_zero]
  have hb1 : (-1 : ℚ) ^ (0 + 1) * bernoulli (0 + 1) = 1 / 2 := by
    norm_num [bernoulli_one]
  rw [hb1, bernoulli_one]
  ring

/-- **Repaired Corollary** (lines 270--274, correcting the printed `- 1` sign to `+ 1`):
for all integers $n \ge 3$,
$$\sum_{k = 1}^{n} (-1)^{n - k} \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k^2 =
  n(n - 1) + 1 + \sum_{k = 0}^{n - 1} B_k.$$ -/
theorem sum_stirlingSecond_mul_factorial_mul_harmonic_sq {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
          (harmonic k) ^ 2 =
      (n : ℚ) * ((n : ℚ) - 1) + 1 + ∑ k ∈ Finset.range n, bernoulli k := by
  have hthm4 := (stirlingOp_self_mul_harmonic_two (by omega : 2 ≤ n)).1.symm.trans
    (stirlingOp_self_mul_harmonic_two (by omega : 2 ≤ n)).2
  have hmul := congrArg (fun x : ℚ ↦ (-1 : ℚ) ^ n * x) hthm4
  simp only [Finset.mul_sum, mul_add] at hmul
  have hsign1 :
      (∑ k ∈ Finset.Icc 2 n,
          (-1 : ℚ) ^ n *
            ((-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
              harmonic k * harmonic (k - 1))) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k * harmonic (k - 1) := by
    have hsplit :
        (∑ k ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
              harmonic k * harmonic (k - 1)) =
          ∑ k ∈ Finset.Icc 2 n,
            (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
              harmonic k * harmonic (k - 1) := by
      have hsub : Finset.Icc 2 n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left (by omega)
      symm
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      have hk1 : k = 1 := by omega
      simp [hk1]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ k = (-1 : ℚ) ^ (n - k) := by
      have hnk : n = (n - k) + k := by omega
      calc
        (-1 : ℚ) ^ n * (-1 : ℚ) ^ k
            = (-1 : ℚ) ^ ((n - k) + k) * (-1 : ℚ) ^ k := by rw [← hnk]
        _ = (-1 : ℚ) ^ (n - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [pow_add]; ring
        _ = (-1 : ℚ) ^ (n - k) := by
              rw [← pow_add, ← two_mul, (even_two_mul k).neg_one_pow, mul_one]
    calc
      (-1 : ℚ) ^ n *
          ((-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k * harmonic (k - 1))
          = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
              harmonic k * harmonic (k - 1) := by ring
      _ = (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k * harmonic (k - 1) := by rw [hpow]
  have hsign2 :
      (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) - 1))) = (n : ℚ) * ((n : ℚ) - 1) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul n).neg_one_pow, one_mul]
  have hsign3 :
      (∑ k ∈ Finset.range (n - 1), (-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n - k) * bernoulli k)) =
        ∑ k ∈ Finset.range (n - 1), (-1 : ℚ) ^ k * bernoulli k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ k := by
      have hnk : n = (n - k) + k := by omega
      calc
        (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k)
            = (-1 : ℚ) ^ ((n - k) + k) * (-1 : ℚ) ^ (n - k) := by rw [← hnk]
        _ = ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ (n - k)) * (-1 : ℚ) ^ k := by rw [pow_add]; ring
        _ = (-1 : ℚ) ^ k := by
              rw [← pow_add, ← two_mul, (even_two_mul (n - k)).neg_one_pow, one_mul]
    rw [← mul_assoc, hpow]
  rw [hsign1, hsign2, hsign3, sum_neg_one_pow_mul_bernoulli hn] at hmul
  have hdecomp :
      (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k * harmonic (k - 1)) =
        (∑ k ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
              (harmonic k) ^ 2) -
          (-1 : ℚ) ^ (n - 1) *
            ∑ k ∈ Finset.Icc 1 n,
              (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
                harmonic k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hharm : harmonic (k - 1) = harmonic k - (k : ℚ)⁻¹ := by
      have hksub : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hksub, harmonic_succ]
      ring
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (n - k) := by
      have h1 : n - 1 = (n - k) + (k - 1) := by omega
      calc
        (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (k - 1)
            = (-1 : ℚ) ^ ((n - k) + (k - 1)) * (-1 : ℚ) ^ (k - 1) := by rw [h1]
        _ = (-1 : ℚ) ^ (n - k) * ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1)) := by
              rw [pow_add]; ring
        _ = (-1 : ℚ) ^ (n - k) := by
              rw [← pow_add, ← two_mul, (even_two_mul (k - 1)).neg_one_pow, mul_one]
    rw [hharm, factorial_rat_eq_mul_pred hk1]
    calc
      (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) *
          ((k : ℚ) * ((k - 1).factorial : ℚ)) * harmonic k * (harmonic k - (k : ℚ)⁻¹)
          = (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) *
              ((k : ℚ) * ((k - 1).factorial : ℚ)) * (harmonic k) ^ 2 -
            (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
              harmonic k * ((k : ℚ) * (k : ℚ)⁻¹) := by ring
      _ = (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) *
              ((k : ℚ) * ((k - 1).factorial : ℚ)) * (harmonic k) ^ 2 -
            (-1 : ℚ) ^ (n - 1) *
              ((-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
                harmonic k) := by
            rw [mul_inv_cancel₀ hk0, mul_one, ← hpow]
            ring
  rw [hdecomp, sum_stirlingSecond_mul_factorial_mul_harmonic (by omega : 2 ≤ n),
    neg_one_pow_mul_bernoulli_eq_self (by omega : 2 ≤ n - 1)] at hmul
  have hn_succ : n = (n - 1) + 1 := by omega
  have hber_sum :
      (∑ k ∈ Finset.range n, bernoulli k) =
        (∑ k ∈ Finset.range (n - 1), bernoulli k) + bernoulli (n - 1) := by
    conv_lhs => rw [hn_succ, Finset.sum_range_succ]
  rw [hber_sum]
  linear_combination hmul

/-- Compiling counterexample to the printed `- 1` sign in the Corollary at lines 270--274 of
`arXiv:2610.33073v1`: for $n = 3 \ge 3$,
$$\sum_{k = 1}^{3} (-1)^{3 - k} \genfrac{\{}{\}}{0pt}{}{3}{k} k!\, H_k^2 = \frac{23}{3} \ne
  \frac{17}{3} = 3(3 - 1) - 1 + \sum_{k = 0}^{3 - 1} B_k.$$ -/
theorem errata_corollary_sign_at_three :
    (∑ k ∈ Finset.Icc 1 3,
        (-1 : ℚ) ^ (3 - k) * (Nat.stirlingSecond 3 k : ℚ) * (k.factorial : ℚ) *
          (harmonic k) ^ 2) = 23 / 3 ∧
      ((3 : ℚ) * ((3 : ℚ) - 1) - 1 + ∑ k ∈ Finset.range 3, bernoulli k) = 17 / 3 ∧
      (∑ k ∈ Finset.Icc 1 3,
        (-1 : ℚ) ^ (3 - k) * (Nat.stirlingSecond 3 k : ℚ) * (k.factorial : ℚ) *
          (harmonic k) ^ 2) ≠
        ((3 : ℚ) * ((3 : ℚ) - 1) - 1 + ∑ k ∈ Finset.range 3, bernoulli k) := by
  have hlhs :
      (∑ k ∈ Finset.Icc 1 3,
          (-1 : ℚ) ^ (3 - k) * (Nat.stirlingSecond 3 k : ℚ) * (k.factorial : ℚ) *
            (harmonic k) ^ 2) = 23 / 3 := by
    rw [sum_stirlingSecond_mul_factorial_mul_harmonic_sq le_rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [bernoulli_zero, bernoulli_one, bernoulli_two]
    norm_num
  have hrhs : ((3 : ℚ) * ((3 : ℚ) - 1) - 1 + ∑ k ∈ Finset.range 3, bernoulli k) = 17 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [bernoulli_zero, bernoulli_one, bernoulli_two]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end

end Papers.arxiv_2610_33073
