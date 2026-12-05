module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "Variants of Wythoff's Games with Different Terminal Sets", arXiv:2605.01435 (v1),
   https://arxiv.org/abs/2605.01435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01435.FibonacciWord

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Endpoints, Non-Recursive Formulas, and Partition Properties of `a_n^(k)` and `b_n^(k)`

This module formalizes all sequence lemmas and closed-form index theorems in Sections 4 and 5 of
`arXiv:2605.01435v1` (*Variants of Wythoff's Games with Different Terminal Sets* by Kahori Komaki,
Ryohei Miyadera, and Aoi Murakami), both for general `k ≥ 1` and for `k = 5`.

## Main declarations

- `Papers.arxiv_2605_01435.length_blockC_five`, `length_blockD_five`, `sum_blockC_five`,
  `sum_blockD_five`: `k = 5` specializations of Lemma 1.
- `Papers.arxiv_2605_01435.seqA_block_endpoint`, `seqB_block_endpoint`,
  `seqB_eq_seqA_add_five`, `seqA_five_block_endpoint`, `seqB_five_block_endpoint`:
  Lemma `\ref{lemmaforpoints}` for general `k ≥ 1` and `k = 5`.
- `Papers.arxiv_2605_01435.seqA_formula`, `seqB_formula`, `seqA_five_formula`,
  `seqB_five_formula`: Theorems `\ref{bneqannkk}` and `\ref{bneqann5}` expressing `a` and `b`
  non-recursively via Fibonacci numbers and golden-ratio floor differences, together with
  `seqA_formula_counterexample_k1` and `seqA_formula_counterexample_k2` refuting the
  literal `0 ≤ h ≤ 4` copy-paste bound in Theorem `\ref{bneqannkk}` (i).
- `Papers.arxiv_2605_01435.seqA_succ_sub_eq_one_or_two`,
  `seqB_succ_sub_of_seqA_succ_sub_eq_one`, `seqB_succ_sub_of_seqA_succ_sub_eq_two`,
  `seqA_five_sub_counterexample`: sharp step-difference characterization (Lemma `\ref{twopattern}`)
  and counterexample to its reversed subtraction sign.
- `Papers.arxiv_2605_01435.seq_step_three_of_eq`, `seq_step_two_of_eq`,
  `seqA_union_seqB_block`, `seqA_disjoint_seqB_block`, `seqA_disjoint_seqB`,
  `seqA_union_seqB_eq_Ici` (plus `k = 5` versions): all five parts of Lemma
  `\ref{lemmaforanbmsequence}` generalized to every `k ≥ 1`.

## Source correspondence

- `variant_of_Wythoff.tex` (`arXiv:2605.01435v1`):
  - Lemma 1 (`variant_of_Wythoff.tex:337-342`): `length_blockC_five`, `length_blockD_five`,
    `sum_blockC_five`, `sum_blockD_five`.
  - Lemma `\label{lemmaforpoints}` (`variant_of_Wythoff.tex:355-361`): `seqB_eq_seqA_add_five`,
    `seqA_block_endpoint`, `seqB_block_endpoint`, `seqA_five_block_endpoint`,
    `seqB_five_block_endpoint`.
  - Lemma `\label{lemmaforanbmsequence}` (`variant_of_Wythoff.tex:372-384`): `seq_step_three_of_eq`,
    `seq_step_two_of_eq`, `seqA_union_seqB_block`, `seqA_disjoint_seqB_block`,
    `seqA_disjoint_seqB`, `seqA_union_seqB_eq_Ici`, and `k = 5` specializations.
  - Theorem `\label{bneqann5}` (`variant_of_Wythoff.tex:434-449`): `seqA_five_formula`,
    `seqB_five_formula`.
  - Lemma `\label{twopattern}` (`variant_of_Wythoff.tex:491-496`):
    `seqA_succ_sub_eq_one_or_two`, `seqB_succ_sub_of_seqA_succ_sub_eq_one`,
    `seqB_succ_sub_of_seqA_succ_sub_eq_two`, `seqA_sub_prev_eq_one_or_two`,
    `seqA_five_sub_counterexample`.
  - Theorem `\label{bneqannkk}` (`variant_of_Wythoff.tex:816-831`): `seqA_formula`,
    `seqB_formula`, `seqA_formula_counterexample_k1`, `seqA_formula_counterexample_k2`.

## Formalization Notes

- In Lemma `\label{twopattern}` (`variant_of_Wythoff.tex:491-496`), the differences are written as
  `a_{n-1} - a_n = 1` or `2` (and `b_{n-1} - b_n = 2` or `3`), reversing the subtraction order.
  `seqA_five_sub_counterexample` exhibits `(seqA 5 1 : ℤ) - seqA 5 2 = -1`, while
  `seqA_succ_sub_eq_one_or_two` and `seqA_sub_prev_eq_one_or_two` prove the sharp forward
  differences `a_{n+1} - a_n` (or `a_n - a_{n-1}` for `n ≥ 2`).
- In Theorem `\label{bneqannkk}` (i) (`variant_of_Wythoff.tex:823`), the bound on `h` is written
  `0 ≤ h ≤ 4` (copied from `k = 5`) instead of `0 ≤ h ≤ k - 1` as in part (ii). This literal
  bound fails for `k < 5` (`seqA_formula_counterexample_k1`, `seqA_formula_counterexample_k2`) and
  is incomplete for `k ≥ 6`; `seqA_formula` proves the sharp bound `0 ≤ h ≤ k - 1`.
-/

public section

namespace Papers.arxiv_2605_01435

/-! ### 1. Lemma 1 (`k = 5`) and Lemma `lemmaforpoints` -/

/-- Lemma 1 (i) for `k = 5`: `|C_i| = 5 F_i`. -/
theorem length_blockC_five (i : ℕ) : (blockC 5 i).length = 5 * Nat.fib i :=
  length_blockC 5 i

/-- Lemma 1 (i) for `k = 5`: `|D_i| = 5 F_i`. -/
theorem length_blockD_five (i : ℕ) : (blockD 5 i).length = 5 * Nat.fib i :=
  length_blockD 5 i

/-- Lemma 1 (ii) for `k = 5`: `∑ C_i = 5 F_{i+1}` for `i ≥ 1`. -/
theorem sum_blockC_five {i : ℕ} (hi : 1 ≤ i) : (blockC 5 i).sum = 5 * Nat.fib (i + 1) :=
  sum_blockC hi

/-- Lemma 1 (iii) for `k = 5`: `∑ D_i = 5 F_{i+2}` for `i ≥ 1`. -/
theorem sum_blockD_five {i : ℕ} (hi : 1 ≤ i) : (blockD 5 i).sum = 5 * Nat.fib (i + 2) :=
  sum_blockD hi

/-- Lemma `lemmaforpoints` (i) for `k = 5`: `b_n = a_n + n + 5` for `n ≥ 1`. -/
theorem seqB_eq_seqA_add_five {n : ℕ} (hn : 1 ≤ n) : seqB 5 n = seqA 5 n + n + 5 :=
  seqB_eq_seqA_add hn

/-- Generalized Lemma `lemmaforpoints` (ii):
`a_{k (F_{n+2} - 1) + 1} = k F_{n+3} - k + 1` for all `k ≥ 1` and `n : ℕ`. -/
theorem seqA_block_endpoint {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    seqA k (k * (Nat.fib (n + 2) - 1) + 1) = k * Nat.fib (n + 3) - k + 1 := by
  have hlen : k * (Nat.fib (n + 2) - 1) + 1 - 1 ≤ (prefixC k n).length := by
    rw [length_prefixC]
    omega
  rw [seqA_def, sum_Ico_seqC_eq_sum_take_prefixC hk (by omega) hlen,
    show k * (Nat.fib (n + 2) - 1) + 1 - 1 = (prefixC k n).length by
      rw [length_prefixC]; omega,
    List.take_length, sum_prefixC]
  have h2 : 2 ≤ Nat.fib (n + 3) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (n + 3) := Nat.fib_mono (by omega)
  have hmul : k * (Nat.fib (n + 3) - 2) = k * Nat.fib (n + 3) - 2 * k := by
    rw [Nat.mul_sub_left_distrib]
    congr 1
    ring
  have hle : 2 * k ≤ k * Nat.fib (n + 3) := by
    have := Nat.mul_le_mul_left k h2
    linarith
  omega

/-- Lemma `lemmaforpoints` (ii) verbatim for `k = 5`:
`a_{5 F_{n+2} - 4} = 5 F_{n+3} - 4` for all `n : ℕ`. -/
theorem seqA_five_block_endpoint (n : ℕ) :
    seqA 5 (5 * Nat.fib (n + 2) - 4) = 5 * Nat.fib (n + 3) - 4 := by
  have h1 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have h2 : 2 ≤ Nat.fib (n + 3) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (n + 3) := Nat.fib_mono (by omega)
  have hidx : 5 * (Nat.fib (n + 2) - 1) + 1 = 5 * Nat.fib (n + 2) - 4 := by omega
  have hval : 5 * Nat.fib (n + 3) - 5 + 1 = 5 * Nat.fib (n + 3) - 4 := by omega
  rw [← hidx, seqA_block_endpoint (by omega) n, hval]

/-- Generalized Lemma `lemmaforpoints` (iii):
`b_{k (F_{n+1} - 1) + 1} = k F_{n+3} - k + 2` for all `k ≥ 1` and `n ≥ 1`. -/
theorem seqB_block_endpoint {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    seqB k (k * (Nat.fib (n + 1) - 1) + 1) = k * Nat.fib (n + 3) - k + 2 := by
  rw [seqB_eq_seqA_add (by omega)]
  have ha := seqA_block_endpoint hk (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 3 = n + 2 by omega] at ha
  rw [ha]
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have hrec : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 1)
  have hsub1 : k * (Nat.fib (n + 1) - 1) + k = k * Nat.fib (n + 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have := Nat.mul_le_mul_left k h1
    omega
  have hle2 : k ≤ k * Nat.fib (n + 2) := by simpa using Nat.mul_le_mul_left k h2
  have hle3 : k ≤ k * Nat.fib (n + 3) := by
    have : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    simpa using Nat.mul_le_mul_left k this
  rw [hrec, mul_add]
  omega

/-- Lemma `lemmaforpoints` (iii) verbatim for `k = 5`:
`b_{5 F_{n+1} - 4} = 5 F_{n+3} - 3` for all `n ≥ 1`. -/
theorem seqB_five_block_endpoint {n : ℕ} (hn : 1 ≤ n) :
    seqB 5 (5 * Nat.fib (n + 1) - 4) = 5 * Nat.fib (n + 3) - 3 := by
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h3 : 2 ≤ Nat.fib (n + 3) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (n + 3) := Nat.fib_mono (by omega)
  have hidx : 5 * (Nat.fib (n + 1) - 1) + 1 = 5 * Nat.fib (n + 1) - 4 := by omega
  have hval : 5 * Nat.fib (n + 3) - 5 + 2 = 5 * Nat.fib (n + 3) - 3 := by omega
  rw [← hidx, seqB_block_endpoint (by omega) hn, hval]

/-! ### 2. Partial Sums of `blockC` and Explicit Formulas (`bneqannkk`, `bneqann5`) -/

private lemma sum_take_blockC {k i h t : ℕ} (hi : 1 ≤ i) (hh : h < k) (ht : t ≤ Nat.fib i) :
    ((blockC k i).take (h * Nat.fib i + t)).sum =
      h * Nat.fib (i + 1) + ((blockOne i).take t).sum := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    have hsplit : blockC (k + 1) i = blockOne i ++ blockC k i := by
      simp only [blockC_def, List.replicate_succ, List.flatten_cons]
    rw [hsplit]
    cases h with
    | zero =>
      rw [zero_mul, zero_add, zero_mul, zero_add, List.take_append_of_le_length (by
        rw [length_blockOne]; exact ht)]
    | succ h =>
      have hlen : (blockOne i).length = Nat.fib i := length_blockOne i
      have hge : (blockOne i).length ≤ (h + 1) * Nat.fib i + t := by
        rw [hlen]
        have := Nat.le_mul_of_pos_left (Nat.fib i) (by omega : 0 < h + 1)
        omega
      rw [List.take_append, List.take_of_length_le hge, List.sum_append, sum_blockOne hi, hlen,
        show (h + 1) * Nat.fib i + t - Nat.fib i = h * Nat.fib i + t by
          rw [add_mul, one_mul]; omega,
        ih (by omega)]
      ring

/-- Repaired Theorem `bneqannkk` (i) for all `k ≥ 1`, `n ≥ 1`, `0 ≤ h ≤ k - 1`, `1 ≤ t ≤ F_n`:
`a_{k(F_{n+1} - 1) + h F_n + t + 1}^(k) = k F_{n+2} - k + 1 + h F_{n+1} +
⌊(F_{n+1} + 1 + t) φ⌋ - ⌊(F_{n+1} + 1) φ⌋`. -/
theorem seqA_formula {k n h t : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hh : h ≤ k - 1)
    (ht1 : 1 ≤ t) (ht2 : t ≤ Nat.fib n) :
    seqA k (k * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1) =
      k * Nat.fib (n + 2) - k + 1 + h * Nat.fib (n + 1) +
        ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
          ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 2 ≤ Nat.fib (n + 2) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
  have hrec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hbound : h * Nat.fib n + t ≤ k * Nat.fib n := by
    calc h * Nat.fib n + t ≤ (k - 1) * Nat.fib n + Nat.fib n := by
          gcongr
      _ = k * Nat.fib n := by
          rw [← add_one_mul, Nat.sub_add_cancel hk]
  have hprefix_split : prefixC k n = prefixC k (n - 1) ++ blockC k n := by
    have := prefixC_succ k (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  have hlen_prev : (prefixC k (n - 1)).length = k * (Nat.fib (n + 1) - 1) := by
    rw [length_prefixC, show n - 1 + 2 = n + 1 by omega]
  have hlen_n : k * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t ≤ (prefixC k n).length := by
    rw [hprefix_split, List.length_append, hlen_prev, length_blockC]
    omega
  rw [seqA_def, sum_Ico_seqC_eq_sum_take_prefixC hk (m := n) (by omega) hlen_n,
    show k * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1 - 1 =
      (prefixC k (n - 1)).length + (h * Nat.fib n + t) by rw [hlen_prev]; omega,
    hprefix_split, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.sum_append, sum_prefixC, show n - 1 + 3 = n + 2 by omega,
    sum_take_blockC hn (by omega) ht2, sum_take_blockOne_eq_floor_sub hn ht2]
  have hfl_mono : ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
      ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ Real.goldenRatio_pos.le)
    exact_mod_cast (by omega : Nat.fib (n + 1) + 1 ≤ Nat.fib (n + 1) + 1 + t)
  have hmul : k * (Nat.fib (n + 2) - 2) = k * Nat.fib (n + 2) - 2 * k := by
    rw [Nat.mul_sub_left_distrib]
    congr 1
    ring
  have hle2k : 2 * k ≤ k * Nat.fib (n + 2) := by
    have := Nat.mul_le_mul_left k h2
    linarith
  omega

/-- Theorem `bneqannkk` (ii) for all `k ≥ 1`, `n ≥ 1`, `0 ≤ h ≤ k - 1`, `1 ≤ t ≤ F_n`:
`b_{k(F_{n+1} - 1) + h F_n + t + 1}^(k) = k F_{n+3} + h F_{n+2} - k + t + 2 +
⌊(F_{n+1} + 1 + t) φ⌋ - ⌊(F_{n+1} + 1) φ⌋`. -/
theorem seqB_formula {k n h t : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hh : h ≤ k - 1)
    (ht1 : 1 ≤ t) (ht2 : t ≤ Nat.fib n) :
    seqB k (k * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1) =
      k * Nat.fib (n + 3) + h * Nat.fib (n + 2) - k + t + 2 +
        ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
          ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  rw [seqB_eq_seqA_add (by omega), seqA_formula hk hn hh ht1 ht2]
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have hrec1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hrec2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 1)
  have hfl_mono : ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
      ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ Real.goldenRatio_pos.le)
    exact_mod_cast (by omega : Nat.fib (n + 1) + 1 ≤ Nat.fib (n + 1) + 1 + t)
  have hsub1 : k * (Nat.fib (n + 1) - 1) + k = k * Nat.fib (n + 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have := Nat.mul_le_mul_left k h1
    omega
  have hlek : k ≤ k * Nat.fib (n + 2) := by simpa using Nat.mul_le_mul_left k h2
  have hlek3 : k ≤ k * Nat.fib (n + 3) + h * Nat.fib (n + 2) := by
    have : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    have := Nat.mul_le_mul_left k this
    omega
  have hmul : k * Nat.fib (n + 3) = k * Nat.fib (n + 1) + k * Nat.fib (n + 2) := by
    rw [hrec2, mul_add]
  have hmul_h : h * Nat.fib (n + 2) = h * Nat.fib n + h * Nat.fib (n + 1) := by
    rw [hrec1, mul_add]
  omega

/-- Theorem `bneqann5` (i) for `k = 5`:
`a_{5(F_{n+1} - 1) + h F_n + t + 1} = 5 F_{n+2} - 4 + h F_{n+1} +
⌊(F_{n+1} + 1 + t) φ⌋ - ⌊(F_{n+1} + 1) φ⌋`. -/
theorem seqA_five_formula {n h t : ℕ} (hn : 1 ≤ n) (hh : h ≤ 4) (ht1 : 1 ≤ t)
    (ht2 : t ≤ Nat.fib n) :
    seqA 5 (5 * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1) =
      5 * Nat.fib (n + 2) - 4 + h * Nat.fib (n + 1) +
        ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
          ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  have hfor := seqA_formula (k := 5) (by omega) hn hh ht1 ht2
  have h2 : 2 ≤ Nat.fib (n + 2) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
  have hfl_mono : ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
      ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ Real.goldenRatio_pos.le)
    exact_mod_cast (by omega : Nat.fib (n + 1) + 1 ≤ Nat.fib (n + 1) + 1 + t)
  omega

/-- Theorem `bneqann5` (ii) for `k = 5`:
`b_{5(F_{n+1} - 1) + h F_n + t + 1} = 5 F_{n+3} + h F_{n+2} - 3 + t +
⌊(F_{n+1} + 1 + t) φ⌋ - ⌊(F_{n+1} + 1) φ⌋`. -/
theorem seqB_five_formula {n h t : ℕ} (hn : 1 ≤ n) (hh : h ≤ 4) (ht1 : 1 ≤ t)
    (ht2 : t ≤ Nat.fib n) :
    seqB 5 (5 * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1) =
      5 * Nat.fib (n + 3) + h * Nat.fib (n + 2) - 3 + t +
        ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
          ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  have hfor := seqB_formula (k := 5) (by omega) hn hh ht1 ht2
  have h3 : 2 ≤ Nat.fib (n + 3) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (n + 3) := Nat.fib_mono (by omega)
  have hfl_mono : ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
      ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ Real.goldenRatio_pos.le)
    exact_mod_cast (by omega : Nat.fib (n + 1) + 1 ≤ Nat.fib (n + 1) + 1 + t)
  omega

private lemma seqC_one_one : seqC 1 1 = 1 := by
  have h := seqC_blockC_getElem (k := 1) (i := 1) (u := 0) (by omega) (by omega) (by
    rw [length_blockC]; decide)
  have hidx : 1 * (Nat.fib (1 + 1) - 1) + 0 + 1 = 1 := by decide
  rw [hidx] at h
  simp only [blockC_def, blockOne_one, List.replicate_one, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.getElem_cons_zero] at h
  exact h

private lemma seqC_one_two : seqC 1 2 = 2 := by
  have h := seqC_blockC_getElem (k := 1) (i := 2) (u := 0) (by omega) (by omega) (by
    rw [length_blockC]; decide)
  have hidx : 1 * (Nat.fib (2 + 1) - 1) + 0 + 1 = 2 := by decide
  rw [hidx] at h
  simp only [blockC_def, blockOne_two, List.replicate_one, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.getElem_cons_zero] at h
  exact h

/-- Counterexample at `k = 1, n = 1, h = 1, t = 1` to the literal copy-paste bound `0 ≤ h ≤ 4`
in Theorem `bneqannkk` (i) (`variant_of_Wythoff.tex:823`). -/
theorem seqA_formula_counterexample_k1 :
    let k := 1
    let n := 1
    let h := 1
    let t := 1
    h ≤ 4 ∧ 1 ≤ t ∧ t ≤ Nat.fib n ∧
      seqA k (k * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1) ≠
        k * Nat.fib (n + 2) - k + 1 + h * Nat.fib (n + 1) +
          ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
            ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  dsimp only
  refine ⟨by omega, by omega, by decide, ?_⟩
  have hlhs : seqA 1 (1 * (Nat.fib (1 + 1) - 1) + 1 * Nat.fib 1 + 1 + 1) = 5 := by
    have hidx : 1 * (Nat.fib (1 + 1) - 1) + 1 * Nat.fib 1 + 1 + 1 = 3 := by decide
    rw [hidx, seqA_succ (by omega), seqA_succ (by omega), seqA_one, seqC_one_one, seqC_one_two]
  have hfl := floor_mul_goldenRatio_diff_eq_fibonacciWord 1
  simp only [List.fibonacciWord_one, ↓reduceIte] at hfl
  have h12 : (1 + 2 : ℕ) = 3 := rfl
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  rw [h12, h11] at hfl
  have hfl_mono : ⌊((2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
      ⌊((3 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ Real.goldenRatio_pos.le)
    norm_num
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib2 : Nat.fib 2 = 1 := by decide
  rw [hlhs, hfib3, hfib2]
  change 5 ≠ 1 * 2 - 1 + 1 + 1 * 1 + ⌊((1 + 1 + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
    ⌊((1 + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊
  have h3 : (1 + 1 + 1 : ℕ) = 3 := rfl
  rw [h3, h11]
  omega

private lemma seqC_two_one : seqC 2 1 = 1 := by
  have h := seqC_blockC_getElem (k := 2) (i := 1) (u := 0) (by omega) (by omega) (by
    rw [length_blockC]; decide)
  have hidx : 2 * (Nat.fib (1 + 1) - 1) + 0 + 1 = 1 := by decide
  rw [hidx] at h
  simp only [blockC_def, blockOne_one, List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
    List.getElem_cons_zero] at h
  exact h

private lemma seqC_two_two : seqC 2 2 = 1 := by
  have h := seqC_blockC_getElem (k := 2) (i := 1) (u := 1) (by omega) (by omega) (by
    rw [length_blockC]; decide)
  have hidx : 2 * (Nat.fib (1 + 1) - 1) + 1 + 1 = 2 := by decide
  rw [hidx] at h
  simp only [blockC_def, blockOne_one, List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
    List.getElem_cons_succ, List.getElem_cons_zero] at h
  exact h

private lemma seqC_two_three : seqC 2 3 = 2 := by
  have h := seqC_blockC_getElem (k := 2) (i := 2) (u := 0) (by omega) (by omega) (by
    rw [length_blockC]; decide)
  have hidx : 2 * (Nat.fib (2 + 1) - 1) + 0 + 1 = 3 := by decide
  rw [hidx] at h
  simp only [blockC_def, blockOne_two, List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
    List.getElem_cons_zero] at h
  exact h

/-- Counterexample at `k = 2, n = 1, h = 2, t = 1` to the literal copy-paste bound `0 ≤ h ≤ 4`
in Theorem `bneqannkk` (i). -/
theorem seqA_formula_counterexample_k2 :
    let k := 2
    let n := 1
    let h := 2
    let t := 1
    h ≤ 4 ∧ 1 ≤ t ∧ t ≤ Nat.fib n ∧
      seqA k (k * (Nat.fib (n + 1) - 1) + h * Nat.fib n + t + 1) ≠
        k * Nat.fib (n + 2) - k + 1 + h * Nat.fib (n + 1) +
          ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
            ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  dsimp only
  refine ⟨by omega, by omega, by decide, ?_⟩
  have hlhs : seqA 2 (2 * (Nat.fib (1 + 1) - 1) + 2 * Nat.fib 1 + 1 + 1) = 7 := by
    have hidx : 2 * (Nat.fib (1 + 1) - 1) + 2 * Nat.fib 1 + 1 + 1 = 4 := by decide
    rw [hidx, seqA_succ (by omega), seqA_succ (by omega), seqA_succ (by omega), seqA_one,
      seqC_two_one, seqC_two_two, seqC_two_three]
  have hfl := floor_mul_goldenRatio_diff_eq_fibonacciWord 1
  simp only [List.fibonacciWord_one, ↓reduceIte] at hfl
  have h12 : (1 + 2 : ℕ) = 3 := rfl
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  rw [h12, h11] at hfl
  have hfl_mono : ⌊((2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
      ⌊((3 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ Real.goldenRatio_pos.le)
    norm_num
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib2 : Nat.fib 2 = 1 := by decide
  rw [hlhs, hfib3, hfib2]
  change 7 ≠ 2 * 2 - 2 + 1 + 2 * 1 + ⌊((1 + 1 + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
    ⌊((1 + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊
  have h3 : (1 + 1 + 1 : ℕ) = 3 := rfl
  rw [h3, h11]
  omega

/-! ### 3. Step Differences (`Lemma twopattern`) -/

/-- Repaired Lemma `twopattern` (i) for all `k ≥ 1`, `n ≥ 1`:
`a_{n+1}^(k) - a_n^(k)` equals `1` or `2`. -/
theorem seqA_succ_sub_eq_one_or_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    seqA k (n + 1) - seqA k n = 1 ∨ seqA k (n + 1) - seqA k n = 2 := by
  rw [seqA_succ hn, Nat.add_sub_cancel_left]
  exact seqC_eq_one_or_two hk hn

/-- Repaired Lemma `twopattern` (i) in `n - 1` form for `n ≥ 2`:
`a_n^(k) - a_{n-1}^(k)` equals `1` or `2`. -/
theorem seqA_sub_prev_eq_one_or_two {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    seqA k n - seqA k (n - 1) = 1 ∨ seqA k n - seqA k (n - 1) = 2 := by
  have h := seqA_succ_sub_eq_one_or_two hk (n := n - 1) (by omega)
  rwa [show n - 1 + 1 = n by omega] at h

/-- Repaired Lemma `twopattern` (ii): if `a_{n+1}^(k) - a_n^(k) = 1`, then
`b_{n+1}^(k) - b_n^(k) = 2`. -/
theorem seqB_succ_sub_of_seqA_succ_sub_eq_one {k n : ℕ} (hn : 1 ≤ n)
    (h : seqA k (n + 1) - seqA k n = 1) :
    seqB k (n + 1) - seqB k n = 2 := by
  rw [seqA_succ hn, Nat.add_sub_cancel_left] at h
  rw [seqB_succ hn, Nat.add_sub_cancel_left, seqD_def, h]

/-- Repaired Lemma `twopattern` (iii): if `a_{n+1}^(k) - a_n^(k) = 2`, then
`b_{n+1}^(k) - b_n^(k) = 3`. -/
theorem seqB_succ_sub_of_seqA_succ_sub_eq_two {k n : ℕ} (hn : 1 ≤ n)
    (h : seqA k (n + 1) - seqA k n = 2) :
    seqB k (n + 1) - seqB k n = 3 := by
  rw [seqA_succ hn, Nat.add_sub_cancel_left] at h
  rw [seqB_succ hn, Nat.add_sub_cancel_left, seqD_def, h]

/-- Counterexample to the literal reversed subtraction `a_{n-1} - a_n ∈ {1, 2}` in Lemma
`twopattern` (`variant_of_Wythoff.tex:493`): at `k = 5, n = 2`, `a_1 - a_2 = -1` in `ℤ`
(and `0` under truncated `ℕ` subtraction). -/
theorem seqA_five_sub_counterexample :
    (seqA 5 1 : ℤ) - (seqA 5 2 : ℤ) = -1 ∧ seqA 5 1 - seqA 5 2 = 0 := by
  have hc1 : seqC 5 1 = 1 := by
    have h := seqC_blockC_getElem (k := 5) (i := 1) (u := 0) (by omega) (by omega) (by
      rw [length_blockC]; decide)
    have hidx : 5 * (Nat.fib (1 + 1) - 1) + 0 + 1 = 1 := by decide
    rw [hidx] at h
    simp only [blockC_def, blockOne_one, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
      List.getElem_cons_zero] at h
    exact h
  have ha1 : seqA 5 1 = 6 := by simp [seqA_one]
  have ha2 : seqA 5 2 = 7 := by rw [seqA_succ (by omega), ha1, hc1]
  rw [ha1, ha2]
  exact ⟨by omega, by omega⟩

/-! ### 4. Inductive Block Partition (`Lemma lemmaforanbmsequence`) -/

private lemma substRho_isPrefix_of_isPrefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) :
    substRho l₁ <+: substRho l₂ := by
  obtain ⟨r, rfl⟩ := h
  rw [substRho_append]
  exact List.prefix_append _ _

private lemma getElem_append_two_zero (l : List ℕ) :
    (l ++ [2])[l.length]'(by simp) = 2 := by simp

private lemma getElem_append_two_one_zero (l : List ℕ) :
    (l ++ [2, 1])[l.length]'(by simp) = 2 := by simp

private lemma getElem_append_two_one_one (l : List ℕ) :
    (l ++ [2, 1])[l.length + 1]'(by simp) = 1 := by simp

private lemma block_partition_invariant {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ r ≤ (blockD k n).length,
      let p₀ := k * (Nat.fib (n + 2) - 1) + 1
      let q₀ := k * (Nat.fib (n + 1) - 1) + 1
      let h := (substRho ((blockD k n).take r)).length
      h ≤ (blockC k (n + 1)).length ∧
      seqB k (q₀ + r) = seqA k (p₀ + h) + 1 ∧
      (∀ v ≤ h, seqA k p₀ ≤ seqA k (p₀ + v) ∧ seqA k (p₀ + v) ≤ seqB k (q₀ + r)) ∧
      (∀ u ≤ r, seqA k p₀ ≤ seqB k (q₀ + u) ∧ seqB k (q₀ + u) ≤ seqB k (q₀ + r)) ∧
      (∀ v ≤ h, ∀ u ≤ r, seqA k (p₀ + v) ≠ seqB k (q₀ + u)) ∧
      (∀ x : ℕ, seqA k p₀ ≤ x → x ≤ seqB k (q₀ + r) →
        (∃ v ≤ h, seqA k (p₀ + v) = x) ∨ (∃ u ≤ r, seqB k (q₀ + u) = x)) := by
  intro r hr
  induction r with
  | zero =>
    dsimp only
    refine ⟨by rw [List.take_zero, substRho_nil, List.length_nil]; exact Nat.zero_le _,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.add_zero, List.take_zero, substRho_nil, List.length_nil, Nat.add_zero,
        seqB_block_endpoint hk hn, seqA_block_endpoint hk n]
    · intro v hv
      rw [List.take_zero, substRho_nil, List.length_nil] at hv
      have hv0 : v = 0 := by omega
      subst hv0
      rw [Nat.add_zero, Nat.add_zero, seqB_block_endpoint hk hn, seqA_block_endpoint hk n]
      have h3 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
      have := Nat.mul_le_mul_left k h3
      omega
    · intro u hu
      have hu0 : u = 0 := by omega
      subst hu0
      rw [Nat.add_zero, seqB_block_endpoint hk hn, seqA_block_endpoint hk n]
      have h3 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
      have := Nat.mul_le_mul_left k h3
      omega
    · intro v hv u hu
      rw [List.take_zero, substRho_nil, List.length_nil] at hv
      have hv0 : v = 0 := by omega
      have hu0 : u = 0 := by omega
      subst hv0; subst hu0
      rw [Nat.add_zero, Nat.add_zero, seqB_block_endpoint hk hn, seqA_block_endpoint hk n]
      have h3 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
      have := Nat.mul_le_mul_left k h3
      omega
    · intro x hx1 hx2
      rw [seqA_block_endpoint hk n] at hx1
      rw [Nat.add_zero, seqB_block_endpoint hk hn] at hx2
      have h3 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
      have hlek : k ≤ k * Nat.fib (n + 3) := by simpa using Nat.mul_le_mul_left k h3
      have hor : x = k * Nat.fib (n + 3) - k + 1 ∨ x = k * Nat.fib (n + 3) - k + 2 := by omega
      rcases hor with rfl | rfl
      · exact .inl ⟨0, by simp, by rw [Nat.add_zero, seqA_block_endpoint hk n]⟩
      · exact .inr ⟨0, Nat.zero_le _, by rw [Nat.add_zero, seqB_block_endpoint hk hn]⟩
  | succ r ih =>
    obtain ⟨ih_hle, ih_eq, ih_A, ih_B, ih_disj, ih_cov⟩ := ih (by omega)
    dsimp only at ih_hle ih_eq ih_A ih_B ih_disj ih_cov ⊢
    set p₀ := k * (Nat.fib (n + 2) - 1) + 1
    set q₀ := k * (Nat.fib (n + 1) - 1) + 1
    set h := (substRho ((blockD k n).take r)).length
    have htake : (blockD k n).take (r + 1) = (blockD k n).take r ++ [(blockD k n)[r]] :=
      List.take_succ_eq_append_getElem (by omega)
    have hDmem : (blockD k n)[r]'(by omega) ∈ blockD k n := List.getElem_mem (by omega)
    have hstepD : seqB k (q₀ + (r + 1)) = seqB k (q₀ + r) + (blockD k n)[r]'(by omega) := by
      rw [show q₀ + (r + 1) = (q₀ + r) + 1 by omega, seqB_succ (by omega)]
      have hd := seqD_blockD_getElem hk hn (u := r) (by omega)
      have hq0 : q₀ = k * (Nat.fib (n + 1) - 1) + 1 := rfl
      rw [show q₀ + r = k * (Nat.fib (n + 1) - 1) + r + 1 by omega]
      rw [hd]
    have hpref_r1 : substRho ((blockD k n).take (r + 1)) <+: blockC k (n + 1) := by
      rw [← substRho_blockD hn]
      exact substRho_isPrefix_of_isPrefix (List.take_prefix (r + 1) (blockD k n))
    have hlen_r1 : (substRho ((blockD k n).take (r + 1))).length ≤ (blockC k (n + 1)).length :=
      hpref_r1.length_le
    rcases mem_blockD_eq_two_or_three hDmem with hd | hd
    · have hrho1 : substRho [(blockD k n)[r]'(by omega)] = [2] := by
        rw [hd, substRho_cons, substRho_nil]
        simp
      have hh1 : (substRho ((blockD k n).take (r + 1))).length = h + 1 := by
        rw [htake, substRho_append, hrho1, List.length_append, List.length_singleton]
      have hC_idx : h < (blockC k (n + 1)).length := by omega
      have hC_val : (blockC k (n + 1))[h]'hC_idx = 2 := by
        have hget := List.IsPrefix.getElem hpref_r1 (i := h) (by rw [hh1]; omega)
        have hsub : substRho ((blockD k n).take (r + 1)) =
            substRho ((blockD k n).take r) ++ [2] := by
          rw [htake, substRho_append, hrho1]
        simp only [hsub] at hget
        rw [← hget]
        exact getElem_append_two_zero _
      have hstepA1 : seqA k (p₀ + (h + 1)) = seqA k (p₀ + h) + 2 := by
        rw [show p₀ + (h + 1) = (p₀ + h) + 1 by omega, seqA_succ (by omega)]
        have hc := seqC_blockC_getElem hk (i := n + 1) (u := h) (by omega) hC_idx
        rw [show n + 1 + 1 = n + 2 by omega] at hc
        rw [show p₀ + h = k * (Nat.fib (n + 2) - 1) + h + 1 by omega, hc, hC_val]
      have hB_next : seqB k (q₀ + (r + 1)) = seqB k (q₀ + r) + 2 := by rw [hstepD, hd]
      have heq_next : seqB k (q₀ + (r + 1)) = seqA k (p₀ + (h + 1)) + 1 := by omega
      refine ⟨hlen_r1, by rw [hh1]; exact heq_next, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [hh1] at hv
        rcases Nat.eq_or_lt_of_le hv with rfl | hv_lt
        · have := ih_A h (le_refl h)
          omega
        · have := ih_A v (by omega)
          omega
      · intro u hu
        rcases Nat.eq_or_lt_of_le hu with rfl | hu_lt
        · have := ih_B r (le_refl r)
          omega
        · have := ih_B u (by omega)
          omega
      · intro v hv u hu
        rw [hh1] at hv
        rcases Nat.eq_or_lt_of_le hv with rfl | hv_lt <;>
          rcases Nat.eq_or_lt_of_le hu with rfl | hu_lt
        · omega
        · have := ih_B u (by omega)
          omega
        · have := ih_A v (by omega)
          omega
        · exact ih_disj v (by omega) u (by omega)
      · intro x hx1 hx2
        rcases le_or_gt x (seqB k (q₀ + r)) with hx_le | hx_gt
        · rcases ih_cov x hx1 hx_le with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
          · exact .inl ⟨v, by omega, rfl⟩
          · exact .inr ⟨u, by omega, rfl⟩
        · have hor : x = seqA k (p₀ + (h + 1)) ∨ x = seqB k (q₀ + (r + 1)) := by omega
          rcases hor with rfl | rfl
          · exact .inl ⟨h + 1, by omega, rfl⟩
          · exact .inr ⟨r + 1, le_refl _, rfl⟩
    · have hrho1 : substRho [(blockD k n)[r]'(by omega)] = [2, 1] := by
        rw [hd, substRho_cons, substRho_nil]
        simp
      have hh1 : (substRho ((blockD k n).take (r + 1))).length = h + 2 := by
        rw [htake, substRho_append, hrho1, List.length_append]
        rfl
      have hC_idx0 : h < (blockC k (n + 1)).length := by omega
      have hC_idx1 : h + 1 < (blockC k (n + 1)).length := by omega
      have hsub : substRho ((blockD k n).take (r + 1)) =
          substRho ((blockD k n).take r) ++ [2, 1] := by
        rw [htake, substRho_append, hrho1]
      have hC_val0 : (blockC k (n + 1))[h]'hC_idx0 = 2 := by
        have hget := List.IsPrefix.getElem hpref_r1 (i := h) (by rw [hh1]; omega)
        simp only [hsub] at hget
        rw [← hget]
        exact getElem_append_two_one_zero _
      have hC_val1 : (blockC k (n + 1))[h + 1]'hC_idx1 = 1 := by
        have hget := List.IsPrefix.getElem hpref_r1 (i := h + 1) (by rw [hh1]; omega)
        simp only [hsub] at hget
        rw [← hget]
        exact getElem_append_two_one_one _
      have hstepA1 : seqA k (p₀ + (h + 1)) = seqA k (p₀ + h) + 2 := by
        rw [show p₀ + (h + 1) = (p₀ + h) + 1 by omega, seqA_succ (by omega)]
        have hc := seqC_blockC_getElem hk (i := n + 1) (u := h) (by omega) hC_idx0
        rw [show n + 1 + 1 = n + 2 by omega] at hc
        rw [show p₀ + h = k * (Nat.fib (n + 2) - 1) + h + 1 by omega, hc, hC_val0]
      have hstepA2 : seqA k (p₀ + (h + 2)) = seqA k (p₀ + h) + 3 := by
        rw [show p₀ + (h + 2) = (p₀ + (h + 1)) + 1 by omega, seqA_succ (by omega), hstepA1]
        have hc := seqC_blockC_getElem hk (i := n + 1) (u := h + 1) (by omega) hC_idx1
        rw [show n + 1 + 1 = n + 2 by omega] at hc
        rw [show p₀ + (h + 1) = k * (Nat.fib (n + 2) - 1) + (h + 1) + 1 by omega, hc, hC_val1]
      have hB_next : seqB k (q₀ + (r + 1)) = seqB k (q₀ + r) + 3 := by rw [hstepD, hd]
      have heq_next : seqB k (q₀ + (r + 1)) = seqA k (p₀ + (h + 2)) + 1 := by omega
      refine ⟨hlen_r1, by rw [hh1]; exact heq_next, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [hh1] at hv
        rcases Nat.eq_or_lt_of_le hv with rfl | hv_lt
        · have := ih_A h (le_refl h)
          omega
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hv_lt) with rfl | hv_lt2
          · have := ih_A h (le_refl h)
            omega
          · have := ih_A v (by omega)
            omega
      · intro u hu
        rcases Nat.eq_or_lt_of_le hu with rfl | hu_lt
        · have := ih_B r (le_refl r)
          omega
        · have := ih_B u (by omega)
          omega
      · intro v hv u hu
        rw [hh1] at hv
        rcases Nat.eq_or_lt_of_le hv with rfl | hv_lt
        · rcases Nat.eq_or_lt_of_le hu with rfl | hu_lt
          · omega
          · have := ih_B u (by omega)
            omega
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hv_lt) with rfl | hv_lt2
          · rcases Nat.eq_or_lt_of_le hu with rfl | hu_lt
            · omega
            · have := ih_B u (by omega)
              omega
          · rcases Nat.eq_or_lt_of_le hu with rfl | hu_lt
            · have := ih_A v (by omega)
              omega
            · exact ih_disj v (by omega) u (by omega)
      · intro x hx1 hx2
        rcases le_or_gt x (seqB k (q₀ + r)) with hx_le | hx_gt
        · rcases ih_cov x hx1 hx_le with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
          · exact .inl ⟨v, by omega, rfl⟩
          · exact .inr ⟨u, by omega, rfl⟩
        · have hor : x = seqA k (p₀ + (h + 1)) ∨ x = seqA k (p₀ + (h + 2)) ∨
              x = seqB k (q₀ + (r + 1)) := by omega
          rcases hor with rfl | rfl | rfl
          · exact .inl ⟨h + 1, by omega, rfl⟩
          · exact .inl ⟨h + 2, by omega, rfl⟩
          · exact .inr ⟨r + 1, le_refl _, rfl⟩

/-- Generalized Lemma `lemmaforanbmsequence` (i.1): if `seqB k q = seqA k p + 1` with
`k(F_{n+2} - 1) + 1 ≤ p`, `q` in block `n`, and `seqB k (q + 1) - seqB k q = 3`, then
`seqA k (p + 1) = seqA k p + 2`, `seqA k (p + 2) = seqA k p + 3`, and
`seqB k (q + 1) = seqA k (p + 2) + 1`. -/
theorem seq_step_three_of_eq {k n p q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp1 : k * (Nat.fib (n + 2) - 1) + 1 ≤ p)
    (hq1 : k * (Nat.fib (n + 1) - 1) + 1 ≤ q) (hq2 : q < k * (Nat.fib (n + 2) - 1) + 1)
    (heq : seqB k q = seqA k p + 1) (hdiff : seqB k (q + 1) - seqB k q = 3) :
    seqA k (p + 1) = seqA k p + 2 ∧ seqA k (p + 2) = seqA k p + 3 ∧
      seqB k (q + 1) = seqA k (p + 2) + 1 := by
  set p₀ := k * (Nat.fib (n + 2) - 1) + 1
  set q₀ := k * (Nat.fib (n + 1) - 1) + 1
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le hq1
  have hr_lt : r < (blockD k n).length := by
    rw [length_blockD]
    have hrec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hsub : k * (Nat.fib (n + 2) - 1) - k * (Nat.fib (n + 1) - 1) = k * Nat.fib n := by
      rw [← Nat.mul_sub_left_distrib]
      congr 1
      omega
    omega
  obtain ⟨h_le, h_eq, _, _, _, _⟩ := block_partition_invariant hk hn r (by omega)
  set h := (substRho ((blockD k n).take r)).length
  have hp_eq : p = p₀ + h := by
    have hA_eq : seqA k p = seqA k (p₀ + h) := by
      dsimp only [p₀, q₀] at h_eq ⊢
      rw [← hr_eq] at h_eq
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hA_eq (ne_of_lt (seqA_strictMonoOn hk
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hlt))
    · exact absurd hA_eq (ne_of_gt (seqA_strictMonoOn hk
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hgt))
  have hq_eq : q = q₀ + r := hr_eq
  have hd_eq : (blockD k n)[r]'hr_lt = 3 := by
    have hstepD : seqB k (q + 1) - seqB k q = (blockD k n)[r]'hr_lt := by
      rw [seqB_succ (by omega), Nat.add_sub_cancel_left]
      have hd := seqD_blockD_getElem hk hn (u := r) hr_lt
      rw [show q = k * (Nat.fib (n + 1) - 1) + r + 1 by omega]
      exact hd
    omega
  have hrho1 : substRho [(blockD k n)[r]'hr_lt] = [2, 1] := by
    rw [hd_eq, substRho_cons, substRho_nil]
    simp
  have hpref : substRho ((blockD k n).take (r + 1)) <+: blockC k (n + 1) := by
    rw [← substRho_blockD hn]
    exact substRho_isPrefix_of_isPrefix (List.take_prefix (r + 1) (blockD k n))
  have htake : (blockD k n).take (r + 1) = (blockD k n).take r ++ [(blockD k n)[r]'hr_lt] :=
    List.take_succ_eq_append_getElem hr_lt
  have hsub : substRho ((blockD k n).take (r + 1)) =
      substRho ((blockD k n).take r) ++ [2, 1] := by
    rw [htake, substRho_append, hrho1]
  have hh1 : (substRho ((blockD k n).take (r + 1))).length = h + 2 := by
    rw [hsub, List.length_append]
    rfl
  have hlen1 : h + 1 < (substRho ((blockD k n).take (r + 1))).length := by rw [hh1]; omega
  have hC_idx0 : h < (blockC k (n + 1)).length :=
    lt_of_lt_of_le (by rw [hh1]; omega) hpref.length_le
  have hC_idx1 : h + 1 < (blockC k (n + 1)).length := lt_of_lt_of_le hlen1 hpref.length_le
  have hC_val0 : (blockC k (n + 1))[h]'hC_idx0 = 2 := by
    have hget := List.IsPrefix.getElem hpref (i := h) (by rw [hh1]; omega)
    simp only [hsub] at hget
    rw [← hget]
    exact getElem_append_two_one_zero _
  have hC_val1 : (blockC k (n + 1))[h + 1]'hC_idx1 = 1 := by
    have hget := List.IsPrefix.getElem hpref hlen1
    simp only [hsub] at hget
    rw [← hget]
    exact getElem_append_two_one_one _
  have ha1 : seqA k (p + 1) = seqA k p + 2 := by
    rw [seqA_succ (by omega)]
    have hc := seqC_blockC_getElem hk (i := n + 1) (u := h) (by omega) hC_idx0
    rw [show n + 1 + 1 = n + 2 by omega] at hc
    rw [show p = k * (Nat.fib (n + 2) - 1) + h + 1 by omega, hc, hC_val0]
  have ha2 : seqA k (p + 2) = seqA k p + 3 := by
    rw [show p + 2 = (p + 1) + 1 by omega, seqA_succ (by omega), ha1]
    have hc := seqC_blockC_getElem hk (i := n + 1) (u := h + 1) (by omega) hC_idx1
    rw [show n + 1 + 1 = n + 2 by omega] at hc
    rw [show p + 1 = k * (Nat.fib (n + 2) - 1) + (h + 1) + 1 by omega, hc, hC_val1]
  refine ⟨ha1, ha2, by omega⟩

/-- Generalized Lemma `lemmaforanbmsequence` (i.2): if `seqB k q = seqA k p + 1` with
`k(F_{n+2} - 1) + 1 ≤ p`, `q` in block `n`, and `seqB k (q + 1) - seqB k q = 2`, then
`seqA k (p + 1) = seqA k p + 2` and `seqB k (q + 1) = seqA k (p + 1) + 1`. -/
theorem seq_step_two_of_eq {k n p q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp1 : k * (Nat.fib (n + 2) - 1) + 1 ≤ p)
    (hq1 : k * (Nat.fib (n + 1) - 1) + 1 ≤ q) (hq2 : q < k * (Nat.fib (n + 2) - 1) + 1)
    (heq : seqB k q = seqA k p + 1) (hdiff : seqB k (q + 1) - seqB k q = 2) :
    seqA k (p + 1) = seqA k p + 2 ∧ seqB k (q + 1) = seqA k (p + 1) + 1 := by
  set p₀ := k * (Nat.fib (n + 2) - 1) + 1
  set q₀ := k * (Nat.fib (n + 1) - 1) + 1
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le hq1
  have hr_lt : r < (blockD k n).length := by
    rw [length_blockD]
    have hrec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hsub : k * (Nat.fib (n + 2) - 1) - k * (Nat.fib (n + 1) - 1) = k * Nat.fib n := by
      rw [← Nat.mul_sub_left_distrib]
      congr 1
      omega
    omega
  obtain ⟨h_le, h_eq, _, _, _, _⟩ := block_partition_invariant hk hn r (by omega)
  set h := (substRho ((blockD k n).take r)).length
  have hp_eq : p = p₀ + h := by
    have hA_eq : seqA k p = seqA k (p₀ + h) := by
      dsimp only [p₀, q₀] at h_eq ⊢
      rw [← hr_eq] at h_eq
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hA_eq (ne_of_lt (seqA_strictMonoOn hk
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hlt))
    · exact absurd hA_eq (ne_of_gt (seqA_strictMonoOn hk
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hgt))
  have hd_eq : (blockD k n)[r]'hr_lt = 2 := by
    have hstepD : seqB k (q + 1) - seqB k q = (blockD k n)[r]'hr_lt := by
      rw [seqB_succ (by omega), Nat.add_sub_cancel_left]
      have hd := seqD_blockD_getElem hk hn (u := r) hr_lt
      rw [show q = k * (Nat.fib (n + 1) - 1) + r + 1 by omega]
      exact hd
    omega
  have hrho1 : substRho [(blockD k n)[r]'hr_lt] = [2] := by
    rw [hd_eq, substRho_cons, substRho_nil]
    simp
  have hpref : substRho ((blockD k n).take (r + 1)) <+: blockC k (n + 1) := by
    rw [← substRho_blockD hn]
    exact substRho_isPrefix_of_isPrefix (List.take_prefix (r + 1) (blockD k n))
  have htake : (blockD k n).take (r + 1) = (blockD k n).take r ++ [(blockD k n)[r]'hr_lt] :=
    List.take_succ_eq_append_getElem hr_lt
  have hsub : substRho ((blockD k n).take (r + 1)) =
      substRho ((blockD k n).take r) ++ [2] := by
    rw [htake, substRho_append, hrho1]
  have hh1 : (substRho ((blockD k n).take (r + 1))).length = h + 1 := by
    rw [hsub, List.length_append, List.length_singleton]
  have hlen0 : h < (substRho ((blockD k n).take (r + 1))).length := by rw [hh1]; omega
  have hC_idx0 : h < (blockC k (n + 1)).length := lt_of_lt_of_le hlen0 hpref.length_le
  have hC_val0 : (blockC k (n + 1))[h]'hC_idx0 = 2 := by
    have hget := List.IsPrefix.getElem hpref hlen0
    simp only [hsub] at hget
    rw [← hget]
    exact getElem_append_two_zero _
  have ha1 : seqA k (p + 1) = seqA k p + 2 := by
    rw [seqA_succ (by omega)]
    have hc := seqC_blockC_getElem hk (i := n + 1) (u := h) (by omega) hC_idx0
    rw [show n + 1 + 1 = n + 2 by omega] at hc
    rw [show p = k * (Nat.fib (n + 2) - 1) + h + 1 by omega, hc, hC_val0]
  exact ⟨ha1, by omega⟩

/-- Generalized Lemma `lemmaforanbmsequence` (ii): the `n`-th block images of `seqA` and `seqB`
cover `[k F_{n+3} - k + 1, k F_{n+4} - k + 2]`. -/
theorem seqA_union_seqB_block {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (fun u ↦ seqA k (k * (Nat.fib (n + 2) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib (n + 1)) ∪
      (fun u ↦ seqB k (k * (Nat.fib (n + 1) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib n) =
        Set.Icc (k * Nat.fib (n + 3) - k + 1) (k * Nat.fib (n + 4) - k + 2) := by
  obtain ⟨_, h_eq, h_A, h_B, _, h_cov⟩ :=
    block_partition_invariant hk hn (blockD k n).length (le_refl _)
  have hh : (substRho ((blockD k n).take (blockD k n).length)).length = k * Nat.fib (n + 1) := by
    rw [List.take_length, substRho_blockD hn, length_blockC]
  have hDlen : (blockD k n).length = k * Nat.fib n := length_blockD k n
  have ha0 : seqA k (k * (Nat.fib (n + 2) - 1) + 1) = k * Nat.fib (n + 3) - k + 1 :=
    seqA_block_endpoint hk n
  have hb_end : seqB k (k * (Nat.fib (n + 1) - 1) + 1 + k * Nat.fib n) =
      k * Nat.fib (n + 4) - k + 2 := by
    have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hidx : k * (Nat.fib (n + 1) - 1) + 1 + k * Nat.fib n =
        k * (Nat.fib (n + 2) - 1) + 1 := by
      have : k * (Nat.fib (n + 1) - 1) + k * Nat.fib n =
          k * (Nat.fib (n + 1) - 1 + Nat.fib n) := (mul_add _ _ _).symm
      rw [add_right_comm, this]
      congr 2
      omega
    rw [hidx, seqB_block_endpoint hk (by omega : 1 ≤ n + 1)]
  rw [hh] at h_A h_cov
  rw [hDlen, ha0, hb_end] at h_A h_B h_cov
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact h_A v hv.2
    · exact h_B u hu.2
  · intro hx
    rcases h_cov x hx.1 hx.2 with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
    · exact .inl ⟨v, ⟨Nat.zero_le _, hv⟩, rfl⟩
    · exact .inr ⟨u, ⟨Nat.zero_le _, hu⟩, rfl⟩

/-- Generalized Lemma `lemmaforanbmsequence` (iii): the `n`-th block images of `seqA` and `seqB`
are disjoint. -/
theorem seqA_disjoint_seqB_block {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Disjoint
      ((fun u ↦ seqA k (k * (Nat.fib (n + 2) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib (n + 1)))
      ((fun u ↦ seqB k (k * (Nat.fib (n + 1) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib n)) := by
  obtain ⟨_, _, _, _, h_disj, _⟩ :=
    block_partition_invariant hk hn (blockD k n).length (le_refl _)
  have hh : (substRho ((blockD k n).take (blockD k n).length)).length = k * Nat.fib (n + 1) := by
    rw [List.take_length, substRho_blockD hn, length_blockC]
  have hDlen : (blockD k n).length = k * Nat.fib n := length_blockD k n
  rw [hh, hDlen] at h_disj
  rw [Set.disjoint_left]
  simp only [Set.mem_image, Set.mem_Icc]
  rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, heq⟩
  exact h_disj v hv.2 u hu.2 heq.symm

private lemma seqC_block_first_eq_two {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    seqC k (k * (Nat.fib (m + 1) - 1) + 1) = 2 := by
  have hlen : 0 < (blockC k m).length := by
    rw [length_blockC]
    have := Nat.fib_pos.mpr (by omega : 0 < m)
    exact Nat.mul_pos hk this
  have h := seqC_blockC_getElem hk (i := m) (u := 0) (by omega) hlen
  rw [Nat.add_zero] at h
  rw [h]
  have hsplit : blockC k m = blockOne m ++ blockC (k - 1) m := by
    have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [this]
    simp only [blockC_def, List.replicate_succ, List.flatten_cons]
  have h1 : 0 < (blockOne m).length := by
    rw [length_blockOne]
    exact Nat.fib_pos.mpr (by omega)
  have hget : (blockC k m)[0]'hlen = (blockOne m)[0]'h1 := by
    have heq : (blockC k m)[0]'hlen = (blockOne m ++ blockC (k - 1) m)[0]'(by
        rw [← hsplit]; exact hlen) := by
      simp only [hsplit]
    rw [heq, List.getElem_append_left h1]
  rw [hget]
  have hfirst := blockOne_add_two_eq_map_fibonacciWordIter (m - 2)
  have hm2 : m - 2 + 2 = m := by omega
  rw [hm2] at hfirst
  have hlen1 :
      0 < ((List.fibonacciWordIter (m - 2)).map fun b ↦ if b then 1 else 2).length := by
    rw [List.length_map, List.length_fibonacciWordIter]
    exact Nat.fib_pos.mpr (by omega)
  have hcongr : (blockOne m)[0]'h1 =
      ((List.fibonacciWordIter (m - 2)).map fun b ↦ if b then 1 else 2)[0]'hlen1 := by
    simp only [hfirst]
  rw [hcongr, List.getElem_map,
    ← List.fibonacciWord_eq_getElem (n := m - 2) (k := 0)
      (by rw [List.length_fibonacciWordIter]; exact Nat.fib_pos.mpr (by omega)),
    List.fibonacciWord_zero]
  simp

private lemma exists_block_bounds {k x : ℕ} (hk : 1 ≤ k) (hx : 2 * k + 1 ≤ x) :
    ∃ n : ℕ, 1 ≤ n ∧ k * Nat.fib (n + 3) - k + 1 ≤ x ∧ x ≤ k * Nat.fib (n + 4) - k + 2 := by
  have hfib_unbounded : ∃ m : ℕ, 1 ≤ m ∧ x ≤ k * Nat.fib (m + 4) - k + 2 := by
    refine ⟨x + 1, by omega, ?_⟩
    have hfib : x + 5 ≤ Nat.fib (x + 5) := by
      have hge : ∀ m : ℕ, 5 ≤ m → m ≤ Nat.fib m := by
        intro m hm
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases Nat.lt_trichotomy m 5 with hlt | rfl | hgt
          · omega
          · decide
          · rcases Nat.eq_or_lt_of_le (by omega : 6 ≤ m) with rfl | hgt6
            · decide
            · have hrec : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
                have := Nat.fib_add_two (n := m - 2)
                rwa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at this
              have ih1 := ih (m - 2) (by omega) (by omega)
              have ih2 := ih (m - 1) (by omega) (by omega)
              omega
      exact hge (x + 5) (by omega)
    have hsub : k * Nat.fib (x + 5) - k = k * (Nat.fib (x + 5) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hmul : x + 4 ≤ k * (Nat.fib (x + 5) - 1) := by
      calc x + 4 ≤ 1 * (Nat.fib (x + 5) - 1) := by omega
        _ ≤ k * (Nat.fib (x + 5) - 1) := Nat.mul_le_mul_right _ hk
    rw [show x + 1 + 4 = x + 5 by omega, hsub]
    omega
  let n := Nat.find hfib_unbounded
  have hn_spec : 1 ≤ n ∧ x ≤ k * Nat.fib (n + 4) - k + 2 := Nat.find_spec hfib_unbounded
  refine ⟨n, hn_spec.1, ?_, hn_spec.2⟩
  rcases Nat.eq_or_lt_of_le hn_spec.1 with hn1 | hn_gt
  · rw [← hn1]
    have hfib4 : Nat.fib (1 + 3) = 3 := by decide
    rw [hfib4]
    omega
  · have hmin := Nat.find_min hfib_unbounded (m := n - 1) (by omega)
    push Not at hmin
    have hlt := hmin (by omega)
    rw [show n - 1 + 4 = n + 3 by omega] at hlt
    omega

/-- Generalized Lemma `lemmaforanbmsequence` (iv): `{a_n^(k) : n ≥ 1}` and `{b_n^(k) : n ≥ 1}`
are disjoint for every `k ≥ 1`. -/
theorem seqA_disjoint_seqB {k : ℕ} (hk : 1 ≤ k) :
    Disjoint (seqA k '' Set.Ici 1) (seqB k '' Set.Ici 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
  rw [Set.mem_Ici] at hp hq
  have hge : 2 * k + 1 ≤ seqB k q := by
    have hle : seqB k 1 ≤ seqB k q := (seqB_strictMonoOn hk).monotoneOn (by simp) hq hq
    rw [seqB_one] at hle
    omega
  obtain ⟨n, hn, hlo, hhi⟩ := exists_block_bounds hk hge
  have hp₀ : seqA k (k * (Nat.fib (n + 2) - 1) + 1) ≤ seqA k p := by
    rw [seqA_block_endpoint hk n]
    omega
  have hp_ge : k * (Nat.fib (n + 2) - 1) + 1 ≤ p := by
    by_contra hlt
    push Not at hlt
    have := seqA_strictMonoOn hk (Set.mem_Ici.mpr hp) (Set.mem_Ici.mpr (by omega)) hlt
    omega
  have hp₁ : seqA k (k * (Nat.fib (n + 3) - 1) + 1 + 1) = k * Nat.fib (n + 4) - k + 3 := by
    rw [seqA_succ (by omega), seqA_block_endpoint hk (n + 1), show n + 1 + 3 = n + 4 by omega,
      show n + 3 = (n + 2) + 1 by omega, seqC_block_first_eq_two hk (by omega)]
  have hp_lt : p < k * (Nat.fib (n + 3) - 1) + 1 + 1 := by
    by_contra hge_p
    push Not at hge_p
    have hle : seqA k (k * (Nat.fib (n + 3) - 1) + 1 + 1) ≤ seqA k p :=
      (seqA_strictMonoOn hk).monotoneOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hp) hge_p
    omega
  have hp_le : p ≤ k * (Nat.fib (n + 2) - 1) + 1 + k * Nat.fib (n + 1) := by
    have hrec : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 1)
    have h1 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have : k * (Nat.fib (n + 3) - 1) = k * (Nat.fib (n + 2) - 1) + k * Nat.fib (n + 1) := by
      rw [← mul_add]
      congr 1
      omega
    omega
  have hq_lo : k * (Nat.fib (n + 1) - 1) + 1 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hsucc : q + 1 ≤ k * (Nat.fib (n + 1) - 1) + 1 := by omega
    have hle_b : seqB k (q + 1) ≤ seqB k (k * (Nat.fib (n + 1) - 1) + 1) :=
      (seqB_strictMonoOn hk).monotoneOn (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) hsucc
    rw [seqB_succ (by omega), seqB_block_endpoint hk hn] at hle_b
    rcases seqD_eq_two_or_three hk (by omega : 1 ≤ q) with hd | hd <;> omega
  have hq_hi : q ≤ k * (Nat.fib (n + 1) - 1) + 1 + k * Nat.fib n := by
    have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hidx : k * (Nat.fib (n + 1) - 1) + 1 + k * Nat.fib n =
        k * (Nat.fib (n + 2) - 1) + 1 := by
      rw [add_right_comm, ← mul_add]
      congr 2
      omega
    rw [hidx]
    by_contra hgt
    push Not at hgt
    have hgtB := seqB_strictMonoOn hk (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hq) hgt
    rw [show Nat.fib (n + 2) = Nat.fib ((n + 1) + 1) from rfl,
      seqB_block_endpoint hk (by omega : 1 ≤ n + 1),
      show n + 1 + 3 = n + 4 by omega] at hgtB
    omega
  have hmemA : seqA k p ∈
      (fun u ↦ seqA k (k * (Nat.fib (n + 2) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib (n + 1)) :=
    ⟨p - (k * (Nat.fib (n + 2) - 1) + 1), ⟨Nat.zero_le _, by omega⟩, by
      dsimp only; congr 1; omega⟩
  have hmemB : seqB k q ∈
      (fun u ↦ seqB k (k * (Nat.fib (n + 1) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib n) :=
    ⟨q - (k * (Nat.fib (n + 1) - 1) + 1), ⟨Nat.zero_le _, by omega⟩, by
      dsimp only; congr 1; omega⟩
  rw [heq] at hmemB
  exact Set.disjoint_left.mp (seqA_disjoint_seqB_block hk hn) hmemA hmemB

/-- Generalized Lemma `lemmaforanbmsequence` (v): `{a_n^(k) : n ≥ 1} ∪ {b_n^(k) : n ≥ 1}` equals
`{k + 1, k + 2, ...}` for every `k ≥ 1`. -/
theorem seqA_union_seqB_eq_Ici {k : ℕ} (hk : 1 ≤ k) :
    seqA k '' Set.Ici 1 ∪ seqB k '' Set.Ici 1 = Set.Ici (k + 1) := by
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact le_seqA k p
    · have := le_seqA k q
      have := seqA_lt_seqB (k := k) hq
      omega
  · intro hx
    rcases le_or_gt x (2 * k) with hsmall | hbig
    · have hci : ∀ j : ℕ, 1 ≤ j → j ≤ k → seqC k j = 1 := by
        intro j hj1 hjk
        have hlen : (blockC k 1).length = k := by rw [length_blockC, Nat.fib_one, mul_one]
        have h := seqC_blockC_getElem hk (i := 1) (u := j - 1) (by omega) (by omega)
        rw [show Nat.fib (1 + 1) - 1 = 0 by decide, mul_zero, zero_add,
          show j - 1 + 1 = j by omega] at h
        rw [h]
        have hmem : (blockC k 1)[j - 1]'(by omega) ∈
            (List.replicate k (blockOne 1)).flatten := by
          rw [← blockC_def]
          exact List.getElem_mem _
        rw [List.mem_flatten] at hmem
        rcases hmem with ⟨l, hl, hxl⟩
        rw [List.mem_replicate] at hl
        rw [hl.2, blockOne_one, List.mem_singleton] at hxl
        exact hxl
      have hAi : ∀ i : ℕ, 1 ≤ i → i ≤ k → seqA k i = k + i := by
        intro i hi1 hik
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_or_lt_of_le hi1 with h1 | hgt
          · rw [← h1, seqA_one]
          · rw [seqA_succ (by omega), ih (by omega) (by omega), hci i (by omega) (by omega)]
            ring
      exact .inl ⟨x - k, by omega, by rw [hAi (x - k) (by omega) (by omega)]; omega⟩
    · obtain ⟨n, hn, hlo, hhi⟩ := exists_block_bounds hk hbig
      have hmem : x ∈
          (fun u ↦ seqA k (k * (Nat.fib (n + 2) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib (n + 1)) ∪
            (fun u ↦ seqB k (k * (Nat.fib (n + 1) - 1) + 1 + u)) '' Set.Icc 0 (k * Nat.fib n) := by
        rw [seqA_union_seqB_block hk hn]
        exact ⟨hlo, hhi⟩
      rcases hmem with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact .inl ⟨_, by omega, rfl⟩
      · exact .inr ⟨_, by omega, rfl⟩

/-- Lemma `lemmaforanbmsequence` (i.1) verbatim for `k = 5`. -/
theorem seq_five_step_three_of_eq {n p q : ℕ} (hn : 1 ≤ n)
    (hp1 : 5 * Nat.fib (n + 2) - 4 ≤ p) (_hp2 : p < 5 * Nat.fib (n + 3) - 4)
    (hq1 : 5 * Nat.fib (n + 1) - 4 ≤ q) (hq2 : q < 5 * Nat.fib (n + 2) - 4)
    (heq : seqB 5 q = seqA 5 p + 1) (hdiff : seqB 5 (q + 1) - seqB 5 q = 3) :
    seqA 5 (p + 1) = seqA 5 p + 2 ∧ seqA 5 (p + 2) = seqA 5 p + 3 ∧
      seqB 5 (q + 1) = seqA 5 (p + 2) + 1 := by
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  exact seq_step_three_of_eq (by omega) hn (by omega) (by omega) (by omega) heq hdiff

/-- Lemma `lemmaforanbmsequence` (i.2) verbatim for `k = 5`. -/
theorem seq_five_step_two_of_eq {n p q : ℕ} (hn : 1 ≤ n)
    (hp1 : 5 * Nat.fib (n + 2) - 4 ≤ p) (_hp2 : p < 5 * Nat.fib (n + 3) - 4)
    (hq1 : 5 * Nat.fib (n + 1) - 4 ≤ q) (hq2 : q < 5 * Nat.fib (n + 2) - 4)
    (heq : seqB 5 q = seqA 5 p + 1) (hdiff : seqB 5 (q + 1) - seqB 5 q = 2) :
    seqA 5 (p + 1) = seqA 5 p + 2 ∧ seqB 5 (q + 1) = seqA 5 (p + 1) + 1 := by
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  exact seq_step_two_of_eq (by omega) hn (by omega) (by omega) (by omega) heq hdiff

/-- Lemma `lemmaforanbmsequence` (ii) verbatim for `k = 5`:
`{a_{5 F_{n+2} - 4 + u} : 0 ≤ u ≤ 5 F_{n+1}} ∪ {b_{5 F_{n+1} - 4 + u} : 0 ≤ u ≤ 5 F_n} =
[5 F_{n+3} - 4, 5 F_{n+4} - 3]`. -/
theorem seqA_five_union_seqB_five_block {n : ℕ} (hn : 1 ≤ n) :
    (fun u ↦ seqA 5 (5 * Nat.fib (n + 2) - 4 + u)) '' Set.Icc 0 (5 * Nat.fib (n + 1)) ∪
      (fun u ↦ seqB 5 (5 * Nat.fib (n + 1) - 4 + u)) '' Set.Icc 0 (5 * Nat.fib n) =
        Set.Icc (5 * Nat.fib (n + 3) - 4) (5 * Nat.fib (n + 4) - 3) := by
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have h3 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
  have h4 : 1 ≤ Nat.fib (n + 4) := Nat.fib_pos.mpr (by omega)
  have ha : 5 * (Nat.fib (n + 2) - 1) + 1 = 5 * Nat.fib (n + 2) - 4 := by omega
  have hb : 5 * (Nat.fib (n + 1) - 1) + 1 = 5 * Nat.fib (n + 1) - 4 := by omega
  have hc : 5 * Nat.fib (n + 3) - 5 + 1 = 5 * Nat.fib (n + 3) - 4 := by omega
  have hd : 5 * Nat.fib (n + 4) - 5 + 2 = 5 * Nat.fib (n + 4) - 3 := by omega
  have h := seqA_union_seqB_block (k := 5) (by omega) hn
  rwa [ha, hb, hc, hd] at h

/-- Lemma `lemmaforanbmsequence` (iii) verbatim for `k = 5`. -/
theorem seqA_five_disjoint_seqB_five_block {n : ℕ} (hn : 1 ≤ n) :
    Disjoint
      ((fun u ↦ seqA 5 (5 * Nat.fib (n + 2) - 4 + u)) '' Set.Icc 0 (5 * Nat.fib (n + 1)))
      ((fun u ↦ seqB 5 (5 * Nat.fib (n + 1) - 4 + u)) '' Set.Icc 0 (5 * Nat.fib n)) := by
  have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have ha : 5 * (Nat.fib (n + 2) - 1) + 1 = 5 * Nat.fib (n + 2) - 4 := by omega
  have hb : 5 * (Nat.fib (n + 1) - 1) + 1 = 5 * Nat.fib (n + 1) - 4 := by omega
  have h := seqA_disjoint_seqB_block (k := 5) (by omega) hn
  rwa [ha, hb] at h

/-- Lemma `lemmaforanbmsequence` (iv) for `k = 5`: `{a_n} ∩ {b_n} = ∅`. -/
theorem seqA_five_disjoint_seqB_five :
    Disjoint (seqA 5 '' Set.Ici 1) (seqB 5 '' Set.Ici 1) :=
  seqA_disjoint_seqB (by omega)

/-- Lemma `lemmaforanbmsequence` (v) for `k = 5`: `{a_n} ∪ {b_n} = {6, 7, 8, ...}`. -/
theorem seqA_five_union_seqB_five :
    seqA 5 '' Set.Ici 1 ∪ seqB 5 '' Set.Ici 1 = Set.Ici 6 :=
  seqA_union_seqB_eq_Ici (by omega)

end Papers.arxiv_2605_01435
