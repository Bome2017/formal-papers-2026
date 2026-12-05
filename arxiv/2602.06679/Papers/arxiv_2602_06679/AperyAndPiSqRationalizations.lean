module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2602_06679.Defs

import PaperLib.NumberTheory.ZetaValue.AperyNumbers.ModularSeries
import Papers.arxiv_2602_06679.SequencesAndRecurrences

/-!
# Almkvist--Guillera $1/\pi^2$ and Chan--Zudilin Apéry $1/\pi$ Rationalizations

This module formalizes the rationalization of Almkvist and Guillera's conjectural $1/\pi^2$
hypergeometric series into the individually divergent rational Fibonacci--Lucas sums $S_3(N)$ and
$S_4(N)$, as well as Chan and Zudilin's Ramanujan--Sato Apéry $1/\pi$ series and its
rationalization into the individually divergent integer Apéry--Pell sums $S_5(N)$ and $S_6(N)$,
from Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
`arXiv:2602.06679v1`.

## Main declarations

* Rationalization of Almkvist--Guillera's conjectural $1/\pi^2$ series into $S_3(N), S_4(N)$:
  `almkvistGuilleraTerm_summable`, `almkvistGuilleraConjTerm_not_summable`,
  `almkvistGuilleraTerm_eq_s3_s4`, `almkvistGuilleraConjTerm_eq_s3_s4`,
  `zudilinS3Term_cast_eq_conj_sub`, `zudilinS4Term_cast_eq_add_conj`,
  `not_summable_zudilinS3Term`, `not_summable_zudilinS4Term`,
  `sum_almkvistGuilleraTerm_eq_s3_s4`, `almkvistGuilleraPiSqConjecture_iff_tendsto_s3_s4`,
  `tendsto_s3_s4_of_almkvistGuilleraPiSqConjecture`.
* Chan--Zudilin Ramanujan--Sato $1/\pi$ series and rationalization into $S_5(N), S_6(N)$:
  `chanZudilinAperyTerm_zero`, `chanZudilinAperyConjTerm_zero`, `hasSum_chanZudilinAperyTerm`,
  `summable_chanZudilinAperyTerm`, `tsum_chanZudilinAperyTerm`, `tsum_apery_zudilinRho_pi`,
  `not_summable_chanZudilinAperyConjTerm`, `chanZudilinAperyTerm_eq_s5_s6`,
  `chanZudilinAperyConjTerm_eq_s5_s6`, `zudilinS5Term_cast_eq_conj_sub`,
  `zudilinS6Term_cast_eq_add_conj`, `not_summable_zudilinS5Term`, `not_summable_zudilinS6Term`,
  `sum_chanZudilinAperyTerm_eq_s5_s6`, `tendsto_s6_sub_sqrt_six_mul_s5`.

## Source correspondence

* `2026-02-05_fibolucas.tex` (`arXiv:2602.06679v1`):
  * Lines 113--126 (`\label{eq8}`, convergence of Almkvist--Guillera's series, divergence of its
    formal conjugate companion, and rationalization into $S_3(N), S_4(N)$):
    `almkvistGuilleraTerm_summable`, `almkvistGuilleraConjTerm_not_summable`,
    `almkvistGuilleraTerm_eq_s3_s4`, `almkvistGuilleraConjTerm_eq_s3_s4`,
    `zudilinS3Term_cast_eq_conj_sub`, `zudilinS4Term_cast_eq_add_conj`,
    `not_summable_zudilinS3Term`, `not_summable_zudilinS4Term`,
    `sum_almkvistGuilleraTerm_eq_s3_s4`, `almkvistGuilleraPiSqConjecture_iff_tendsto_s3_s4`,
    `tendsto_s3_s4_of_almkvistGuilleraPiSqConjecture`.
  * Lines 167--192 (Chan--Zudilin Ramanujan--Sato $1/\pi$ series and rationalization into
    $S_5(N), S_6(N)$): `chanZudilinAperyTerm_zero`, `chanZudilinAperyConjTerm_zero`,
    `hasSum_chanZudilinAperyTerm`, `summable_chanZudilinAperyTerm`, `tsum_chanZudilinAperyTerm`,
    `tsum_apery_zudilinRho_pi`, `not_summable_chanZudilinAperyConjTerm`,
    `chanZudilinAperyTerm_eq_s5_s6`, `chanZudilinAperyConjTerm_eq_s5_s6`,
    `zudilinS5Term_cast_eq_conj_sub`, `zudilinS6Term_cast_eq_add_conj`,
    `not_summable_zudilinS5Term`, `not_summable_zudilinS6Term`,
    `sum_chanZudilinAperyTerm_eq_s5_s6`, `tendsto_s6_sub_sqrt_six_mul_s5`.
-/

public section

namespace Papers.arxiv_2602_06679

open PaperLib
open PaperLib.NumberTheory

/-! ### 1. Rationalization of Almkvist--Guillera's $1/\pi^2$ series into $S_3(N), S_4(N)$ -/

/-- Unconditional summability of Almkvist and Guillera's $1/\pi^2$ hypergeometric series
`almkvistGuilleraTerm` in `ℝ`. -/
theorem almkvistGuilleraTerm_summable : Summable almkvistGuilleraTerm :=
  NumberTheory.summable_almkvistGuilleraTerm

/-- Divergence of the formal $\mathbb{Q}(\sqrt{5})$-conjugate companion series
`almkvistGuilleraConjTerm` in `ℝ`. -/
theorem almkvistGuilleraConjTerm_not_summable : ¬ Summable almkvistGuilleraConjTerm :=
  NumberTheory.not_summable_almkvistGuilleraConjTerm

private lemma neg_pow_fifteen_mul (x : ℝ) (n : ℕ) :
    (-x) ^ (15 * n) = (-1 : ℝ) ^ n * x ^ (15 * n) := by
  rw [pow_mul, pow_mul, neg_pow, show (-1 : ℝ) ^ 15 = -1 by norm_num, mul_pow]

/-- Termwise decomposition of Almkvist and Guillera's $1/\pi^2$ summand `almkvistGuilleraTerm n`
into the rational Fibonacci--Lucas summands `zudilinS3Term n` and `zudilinS4Term n`:
`almkvistGuilleraTerm n = (zudilinS4Term n - √5 * zudilinS3Term n) / 4`. -/
theorem almkvistGuilleraTerm_eq_s3_s4 (n : ℕ) :
    almkvistGuilleraTerm n =
      ((zudilinS4Term n : ℝ) - Real.sqrt 5 * (zudilinS3Term n : ℝ)) / 4 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [almkvistGuilleraTerm_def, one_div_goldenRatio_eq_neg_goldenConj, neg_pow_fifteen_mul,
    goldenConj_pow_eq_fib_lucas, zudilinS3Term_def, zudilinS4Term_def]
  push_cast
  linear_combination
    (((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) * (-1 : ℝ) ^ n *
      (270 * (n : ℝ) ^ 2 + 405 / 2 * (n : ℝ) + 75 / 2) * (Nat.fib (15 * n) : ℝ) /
      (2 : ℝ) ^ (6 * n)) * hs5

/-- Termwise decomposition of the formal $\mathbb{Q}(\sqrt{5})$-conjugate summand
`almkvistGuilleraConjTerm n` into `zudilinS3Term n` and `zudilinS4Term n`:
`almkvistGuilleraConjTerm n = (zudilinS4Term n + √5 * zudilinS3Term n) / 4`. -/
theorem almkvistGuilleraConjTerm_eq_s3_s4 (n : ℕ) :
    almkvistGuilleraConjTerm n =
      ((zudilinS4Term n : ℝ) + Real.sqrt 5 * (zudilinS3Term n : ℝ)) / 4 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [almkvistGuilleraConjTerm_def, neg_pow_fifteen_mul, goldenRatio_pow_eq_fib_lucas,
    zudilinS3Term_def, zudilinS4Term_def]
  push_cast
  linear_combination
    (((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) * (-1 : ℝ) ^ n *
      (270 * (n : ℝ) ^ 2 + 405 / 2 * (n : ℝ) + 75 / 2) * (Nat.fib (15 * n) : ℝ) /
      (2 : ℝ) ^ (6 * n)) * hs5

/-- Rationalization identity expressing `zudilinS3Term n` in terms of `almkvistGuilleraConjTerm n`
and `almkvistGuilleraTerm n`. -/
theorem zudilinS3Term_cast_eq_conj_sub (n : ℕ) :
    (zudilinS3Term n : ℝ) =
      2 * (almkvistGuilleraConjTerm n - almkvistGuilleraTerm n) / Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [almkvistGuilleraConjTerm_eq_s3_s4, almkvistGuilleraTerm_eq_s3_s4]
  field_simp [hs5]
  ring

/-- Rationalization identity expressing `zudilinS4Term n` as twice the sum of
`almkvistGuilleraTerm n` and `almkvistGuilleraConjTerm n`. -/
theorem zudilinS4Term_cast_eq_add_conj (n : ℕ) :
    (zudilinS4Term n : ℝ) = 2 * (almkvistGuilleraTerm n + almkvistGuilleraConjTerm n) := by
  rw [almkvistGuilleraTerm_eq_s3_s4, almkvistGuilleraConjTerm_eq_s3_s4]
  ring

/-- Because `almkvistGuilleraTerm` converges while `almkvistGuilleraConjTerm` diverges, the
individual rational series $\sum_{n=0}^\infty \mathrm{zudilinS3Term}(n)$ is not summable in `ℝ`. -/
theorem not_summable_zudilinS3Term : ¬ Summable (fun n : ℕ ↦ (zudilinS3Term n : ℝ)) := by
  intro hs3
  apply not_summable_almkvistGuilleraConjTerm
  refine (summable_almkvistGuilleraTerm.add (hs3.mul_left (Real.sqrt 5 / 2))).congr fun n ↦ ?_
  rw [almkvistGuilleraTerm_eq_s3_s4, almkvistGuilleraConjTerm_eq_s3_s4]
  ring

/-- Because `almkvistGuilleraTerm` converges while `almkvistGuilleraConjTerm` diverges, the
individual rational series $\sum_{n=0}^\infty \mathrm{zudilinS4Term}(n)$ is not summable in `ℝ`. -/
theorem not_summable_zudilinS4Term : ¬ Summable (fun n : ℕ ↦ (zudilinS4Term n : ℝ)) := by
  intro hs4
  apply not_summable_almkvistGuilleraConjTerm
  refine ((hs4.mul_left (1 / 2 : ℝ)).sub summable_almkvistGuilleraTerm).congr fun n ↦ ?_
  rw [almkvistGuilleraTerm_eq_s3_s4, almkvistGuilleraConjTerm_eq_s3_s4]
  ring

/-- Partial-sum rationalization identity for the Almkvist--Guillera series: for every $N \in
\mathbb{N}$,
$$\sum_{n=0}^{N-1} \mathrm{almkvistGuilleraTerm}(n) = \frac{S_4(N) - \sqrt{5}\, S_3(N)}{4}.$$ -/
theorem sum_almkvistGuilleraTerm_eq_s3_s4 (N : ℕ) :
    ∑ n ∈ Finset.range N, almkvistGuilleraTerm n =
      ((zudilinS4 N : ℝ) - Real.sqrt 5 * (zudilinS3 N : ℝ)) / 4 := by
  simp_rw [almkvistGuilleraTerm_eq_s3_s4, zudilinS3_def, zudilinS4_def, Rat.cast_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum]

/-- `AlmkvistGuilleraPiSqConjecture` is equivalent to convergence of the linear combination
$(S_4(N) - \sqrt{5}\, S_3(N)) / 4$ of the individually divergent rational sums $S_3(N)$ and
$S_4(N)$ to $3 / \pi^2$ as $N \to \infty$. -/
theorem almkvistGuilleraPiSqConjecture_iff_tendsto_s3_s4 :
    AlmkvistGuilleraPiSqConjecture ↔
      Filter.Tendsto (fun N : ℕ ↦ ((zudilinS4 N : ℝ) - Real.sqrt 5 * (zudilinS3 N : ℝ)) / 4)
        Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  rw [almkvistGuilleraPiSqConjecture_iff_hasSum,
    hasSum_iff_tendsto_nat_of_summable_norm summable_norm_almkvistGuilleraTerm,
    funext sum_almkvistGuilleraTerm_eq_s3_s4]

/-- Assuming `AlmkvistGuilleraPiSqConjecture`, the linear combination
$(S_4(N) - \sqrt{5}\, S_3(N)) / 4$ converges to $3 / \pi^2$ as $N \to \infty$. -/
theorem tendsto_s3_s4_of_almkvistGuilleraPiSqConjecture (h : AlmkvistGuilleraPiSqConjecture) :
    Filter.Tendsto (fun N : ℕ ↦ ((zudilinS4 N : ℝ) - Real.sqrt 5 * (zudilinS3 N : ℝ)) / 4)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) :=
  almkvistGuilleraPiSqConjecture_iff_tendsto_s3_s4.mp h

/-! ### 2. Chan--Zudilin Ramanujan--Sato $1/\pi$ series and rationalization into $S_5(N), S_6(N)$ -/

/-- Zero-index evaluation `chanZudilinAperyTerm 0 = 32 - 13 √6`. -/
@[simp, grind =]
theorem chanZudilinAperyTerm_zero : chanZudilinAperyTerm 0 = 32 - 13 * Real.sqrt 6 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [chanZudilinAperyTerm_def, zudilinRho_eq, Nat.aperyNumber_zero]
  norm_num
  linear_combination 2 * hs6

/-- Zero-index evaluation `chanZudilinAperyConjTerm 0 = 32 + 13 √6`. -/
@[simp, grind =]
theorem chanZudilinAperyConjTerm_zero : chanZudilinAperyConjTerm 0 = 32 + 13 * Real.sqrt 6 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [chanZudilinAperyConjTerm_def, Nat.aperyNumber_zero]
  norm_num
  linear_combination 2 * hs6

/-- **Chan--Zudilin Ramanujan--Sato $1/\pi$ series** (`HasSum` form): `chanZudilinAperyTerm` sums
unconditionally to $1 / (\pi \sqrt{2})$. -/
theorem hasSum_chanZudilinAperyTerm :
    HasSum chanZudilinAperyTerm (1 / (Real.pi * Real.sqrt 2)) :=
  hasSum_chanZudilin_apery_pi.congr_fun fun n ↦ by rw [chanZudilinAperyTerm_def, zudilinRho_eq]

/-- Unconditional summability of `chanZudilinAperyTerm`. -/
theorem summable_chanZudilinAperyTerm : Summable chanZudilinAperyTerm :=
  hasSum_chanZudilinAperyTerm.summable

/-- `tsum` evaluation $\sum_{n=0}^\infty \mathrm{chanZudilinAperyTerm}(n) = 1 / (\pi \sqrt{2})$. -/
theorem tsum_chanZudilinAperyTerm :
    (∑' n : ℕ, chanZudilinAperyTerm n) = 1 / (Real.pi * Real.sqrt 2) :=
  hasSum_chanZudilinAperyTerm.tsum_eq

/-- Explicit inline `tsum` form of Chan and Zudilin's Ramanujan--Sato $1/\pi$ series:
$$\sum_{n=0}^\infty A_n (8n + 4 - \sqrt{6})\, \rho^{2n+1} = \frac{1}{\pi \sqrt{2}}.$$ -/
theorem tsum_apery_zudilinRho_pi :
    (∑' n : ℕ, (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 - Real.sqrt 6) *
      zudilinRho ^ (2 * n + 1)) = 1 / (Real.pi * Real.sqrt 2) := by
  simpa only [chanZudilinAperyTerm_def] using tsum_chanZudilinAperyTerm

/-- The formal $\mathbb{Q}(\sqrt{6})$-conjugate series
$\sum_{n=0}^\infty \mathrm{chanZudilinAperyConjTerm}(n)$ diverges. -/
theorem not_summable_chanZudilinAperyConjTerm : ¬ Summable chanZudilinAperyConjTerm := by
  intro hs
  have hge1 : ∀ n : ℕ, 1 ≤ chanZudilinAperyConjTerm n := fun n ↦ by
    rw [chanZudilinAperyConjTerm_def]
    have hA : (1 : ℝ) ≤ (Nat.aperyNumber n : ℝ) := by exact_mod_cast Nat.aperyNumber_pos n
    have hlin : (1 : ℝ) ≤ 8 * (n : ℝ) + 4 + Real.sqrt 6 := by
      linarith [Nat.cast_nonneg (α := ℝ) n, Real.sqrt_nonneg 6]
    have hexp : (1 : ℝ) ≤ (5 + 2 * Real.sqrt 6) ^ (2 * n + 1) :=
      one_le_pow₀ (by linarith [Real.sqrt_nonneg 6])
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hlin) hexp
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hs.tendsto_atTop_zero (Filter.Eventually.of_forall hge1)
  linarith

private lemma conj_zudilinRho_even_pow_eq (n : ℕ) :
    (5 + 2 * Real.sqrt 6) ^ (2 * n) =
      (zudilinV n : ℝ) + 20 * Real.sqrt 6 * (zudilinU n : ℝ) := by
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [coe_zudilinV_eq, coe_zudilinU_eq]
  field_simp [hs6]
  ring

/-- Termwise decomposition of `chanZudilinAperyTerm n` into the integer-valued Apéry--Pell
summands `zudilinS5Term n` and `zudilinS6Term n`:
`chanZudilinAperyTerm n = zudilinS6Term n - √6 * zudilinS5Term n`. -/
theorem chanZudilinAperyTerm_eq_s5_s6 (n : ℕ) :
    chanZudilinAperyTerm n = (zudilinS6Term n : ℝ) - Real.sqrt 6 * (zudilinS5Term n : ℝ) := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [chanZudilinAperyTerm_def, pow_succ, zudilinRho_even_pow_eq, zudilinRho_eq,
    zudilinS5Term_def, zudilinS6Term_def]
  push_cast
  linear_combination
    (Nat.aperyNumber n : ℝ) *
      (2 * (zudilinV n : ℝ) + (320 * (n : ℝ) + 260) * (zudilinU n : ℝ) -
        40 * Real.sqrt 6 * (zudilinU n : ℝ)) * hs6

/-- Termwise decomposition of the formal conjugate summand `chanZudilinAperyConjTerm n` into
`zudilinS5Term n` and `zudilinS6Term n`:
`chanZudilinAperyConjTerm n = zudilinS6Term n + √6 * zudilinS5Term n`. -/
theorem chanZudilinAperyConjTerm_eq_s5_s6 (n : ℕ) :
    chanZudilinAperyConjTerm n = (zudilinS6Term n : ℝ) + Real.sqrt 6 * (zudilinS5Term n : ℝ) := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [chanZudilinAperyConjTerm_def, pow_succ, conj_zudilinRho_even_pow_eq,
    zudilinS5Term_def, zudilinS6Term_def]
  push_cast
  linear_combination
    (Nat.aperyNumber n : ℝ) *
      (2 * (zudilinV n : ℝ) + (320 * (n : ℝ) + 260) * (zudilinU n : ℝ) +
        40 * Real.sqrt 6 * (zudilinU n : ℝ)) * hs6

/-- Rationalization identity expressing `zudilinS5Term n` as the difference of
`chanZudilinAperyConjTerm n` and `chanZudilinAperyTerm n` divided by $2\sqrt{6}$. -/
theorem zudilinS5Term_cast_eq_conj_sub (n : ℕ) :
    (zudilinS5Term n : ℝ) =
      (chanZudilinAperyConjTerm n - chanZudilinAperyTerm n) / (2 * Real.sqrt 6) := by
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [chanZudilinAperyConjTerm_eq_s5_s6, chanZudilinAperyTerm_eq_s5_s6]
  field_simp [hs6]
  ring

/-- Rationalization identity expressing `zudilinS6Term n` as the average of `chanZudilinAperyTerm n`
and `chanZudilinAperyConjTerm n`. -/
theorem zudilinS6Term_cast_eq_add_conj (n : ℕ) :
    (zudilinS6Term n : ℝ) = (chanZudilinAperyTerm n + chanZudilinAperyConjTerm n) / 2 := by
  rw [chanZudilinAperyTerm_eq_s5_s6, chanZudilinAperyConjTerm_eq_s5_s6]
  ring

/-- Because `chanZudilinAperyTerm` converges while `chanZudilinAperyConjTerm` diverges, the
individual Apéry--Pell series $\sum_{n=0}^\infty \mathrm{zudilinS5Term}(n)$ is not summable in
`ℝ`. -/
theorem not_summable_zudilinS5Term : ¬ Summable (fun n : ℕ ↦ (zudilinS5Term n : ℝ)) := by
  intro hs5
  apply not_summable_chanZudilinAperyConjTerm
  refine (summable_chanZudilinAperyTerm.add (hs5.mul_left (2 * Real.sqrt 6))).congr fun n ↦ ?_
  rw [chanZudilinAperyTerm_eq_s5_s6, chanZudilinAperyConjTerm_eq_s5_s6]
  ring

/-- Because `chanZudilinAperyTerm` converges while `chanZudilinAperyConjTerm` diverges, the
individual Apéry--Pell series $\sum_{n=0}^\infty \mathrm{zudilinS6Term}(n)$ is not summable in
`ℝ`. -/
theorem not_summable_zudilinS6Term : ¬ Summable (fun n : ℕ ↦ (zudilinS6Term n : ℝ)) := by
  intro hs6
  apply not_summable_chanZudilinAperyConjTerm
  refine ((hs6.mul_left 2).sub summable_chanZudilinAperyTerm).congr fun n ↦ ?_
  rw [chanZudilinAperyTerm_eq_s5_s6, chanZudilinAperyConjTerm_eq_s5_s6]
  ring

/-- Partial-sum rationalization identity for the Chan--Zudilin Apéry series: for every $N \in
\mathbb{N}$,
$$\sum_{n=0}^{N-1} \mathrm{chanZudilinAperyTerm}(n) = S_6(N) - \sqrt{6}\, S_5(N).$$ -/
theorem sum_chanZudilinAperyTerm_eq_s5_s6 (N : ℕ) :
    ∑ n ∈ Finset.range N, chanZudilinAperyTerm n =
      (zudilinS6 N : ℝ) - Real.sqrt 6 * (zudilinS5 N : ℝ) := by
  simp_rw [chanZudilinAperyTerm_eq_s5_s6, zudilinS5_def, zudilinS6_def, Rat.cast_sum,
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- Unconditional convergence of the linear combination $S_6(N) - \sqrt{6}\, S_5(N)$ of the
individually divergent Apéry--Pell truncated sums $S_5(N)$ and $S_6(N)$ to $1 / (\pi \sqrt{2})$
as $N \to \infty$. -/
theorem tendsto_s6_sub_sqrt_six_mul_s5 :
    Filter.Tendsto (fun N : ℕ ↦ (zudilinS6 N : ℝ) - Real.sqrt 6 * (zudilinS5 N : ℝ))
      Filter.atTop (nhds (1 / (Real.pi * Real.sqrt 2))) := by
  rw [← funext sum_chanZudilinAperyTerm_eq_s5_s6]
  exact hasSum_chanZudilinAperyTerm.tendsto_sum_nat

end Papers.arxiv_2602_06679
