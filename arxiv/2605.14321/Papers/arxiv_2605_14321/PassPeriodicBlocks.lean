module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Hikaru Manabe, Ryohei
   Miyadera, "A Subtraction Nim with a Pass", arXiv:2605.14321,
   https://arxiv.org/abs/2605.14321. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14321.PassInitial

/-!
# Subtraction Nim with a Pass: Periodic-Period Blocks and Tables 6–10

This module formalizes the pointwise and block evaluations on `12 * n + 9 ≤ x ≤ 20 * n + 8`
from Section 3 of *A Subtraction Nim with a Pass* (`arXiv:2605.14321`) inside
`namespace Papers.arxiv_2605_14321`, establishing Tables 6–10 and the `P^{n-2}`, `Q^{n-2}`
building blocks needed for Theorems `\label{periodicth}` and `\label{12n912n10}`.

## Main declarations

- Cases 1–2 (`12 * n + 9 .. 16 * n`): `grundyWithPass_one_twelve_n_add_nine`–
  `grundyWithPass_one_twelve_n_add_twelve`, `grundyWithPass_one_wordPow_P_elem`,
  `grundyWithPass_one_wordPow_P`, `grundyWithPass_one_case2_block`, `grundyWithPass_one_table6`
- Cases 3–4 (`16 * n - 3 .. 16 * n + 12`):
  `grundyWithPass_one_sixteen_n_sub_three`–`grundyWithPass_one_sixteen_n_add_twelve`,
  `grundyWithPass_one_table7`, `grundyWithPass_one_table8`
- Cases 5–6 (`16 * n + 13 .. 20 * n + 8`): `grundyWithPass_one_wordPow_Q_elem`,
  `grundyWithPass_one_wordPow_Q`, `grundyWithPass_one_case5_block`,
  `grundyWithPass_one_twenty_n_sub_three`–`grundyWithPass_one_twenty_n_add_eight`,
  `grundyWithPass_one_table9`, `grundyWithPass_three_table9_mismatch`,
  `grundyWithPass_one_table10`

## Source correspondence

- `subtraction.tex` (Section 3, L814–1069):
  - Tables `\label{table12n9}`–`\label{table20n1}` (Tables 6–10, L814–892):
    `grundyWithPass_one_table6`–`grundyWithPass_one_table10`.
  - Theorem `\label{periodicth}` proof Cases 1–6 (L908–1068):
    `grundyWithPass_one_wordPow_P`, `grundyWithPass_one_case2_block`,
    `grundyWithPass_one_wordPow_Q`, `grundyWithPass_one_case5_block`, and endpoint values.

## Formalization Notes

- At the boundary `n = 3`, Table `\label{table12n9}` (`12n+9 .. 16n-4`) is empty (`45 .. 44`),
  and Table `\label{table20n7}` (`20n-7 .. 20n`) holds for `4 ≤ n` (`grundyWithPass_one_table9`):
  at `n = 3`, `x = 20 * 3 - 6 = 54 = 16 * 3 + 6` has `grundyWithPass 3 54 1 = 2 ≠ 0`
  (`grundyWithPass_three_table9_mismatch`).
- In `subtraction.tex:917–918, 940–941, 996–997, 1030–1031`, at `n = 3` one has
  `G(12n+12, 0) = G(16n, 0) = 0` (not `2`), `G(16n-4, 1) = G(12n+8, 1) = 4` (not `3`), and
  `G(16n+12, 0) = G(20n, 0) = 2` (not `0`); the resulting `mex` values (`3`, `2`, `1`, `0`) are
  unchanged, so all endpoint and `P`/`Q`-block values hold universally for all `3 ≤ n`.
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. Private evaluation helpers -/

private lemma grundyWithPass_one_eight_n_add_twelve {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 12) 1 = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · simpa using grundyWithPass_one_twelve_n (le_refl 3)
  · rw [show 8 * n + 12 = 8 * n + 4 * 3 + 0 by omega,
      grundyWithPass_one_eight_n_add_four_mul_add hn 3 0 (by omega) (by omega) (by omega)]
    decide

private lemma grundyWithPass_eval_12n_ge {n b c d : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {x₁ x₂ x₃ : ℕ} (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d)
    (hr : r < 4 * n := by omega)
    (h1 : 12 * n + r - 2 = x₁ := by omega) (h2 : 12 * n + r - 4 * n = x₂ := by omega)
    (h3 : 12 * n + r - (4 * n + 2) = x₃ := by omega) :
    grundyWithPass n (12 * n + r) 1 =
      ({if r % 4 < 2 then 2 else 3, b, c, d} : Finset ℕ).mex := by
  rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega), h1, h2, h3,
    grundyNoPass_twelve_n_add (by omega) hr, hb, hc, hd]

private lemma grundyWithPass_eval_16n {n b c d : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {x₁ x₂ x₃ : ℕ} (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d)
    (hr : r < 4 * n := by omega)
    (h1 : 16 * n + r - 2 = x₁ := by omega) (h2 : 16 * n + r - 4 * n = x₂ := by omega)
    (h3 : 16 * n + r - (4 * n + 2) = x₃ := by omega) :
    grundyWithPass n (16 * n + r) 1 =
      ({if r % 4 < 2 then 0 else 1, b, c, d} : Finset ℕ).mex := by
  rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega), h1, h2, h3,
    grundyNoPass_sixteen_n_add (by omega) hr, hb, hc, hd]

private lemma grundyWithPass_eval_20n {n b c d : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {x₁ x₂ x₃ : ℕ} (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d)
    (hr : r < 4 * n := by omega)
    (h1 : 20 * n + r - 2 = x₁ := by omega) (h2 : 20 * n + r - 4 * n = x₂ := by omega)
    (h3 : 20 * n + r - (4 * n + 2) = x₃ := by omega) :
    grundyWithPass n (20 * n + r) 1 =
      ({if r % 4 < 2 then 2 else 3, b, c, d} : Finset ℕ).mex := by
  rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega), h1, h2, h3,
    grundyNoPass_twenty_n_add (by omega) hr, hb, hc, hd]

/-! ### 2. Cases 1–2 and Table 6 (`12 * n + 9 .. 16 * n`) -/

/-- Concrete value `grundyWithPass n (12 * n + 9) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_nine {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 9) 1 = 3 :=
  (grundyWithPass_eval_12n_ge hn 9 (grundyWithPass_one_twelve_n_add_seven hn)
    (grundyWithPass_one_eight_n_add_nine hn)
    (grundyWithPass_one_eight_n_add_seven hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 10) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_ten {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 10) 1 = 2 :=
  (grundyWithPass_eval_12n_ge hn 10 (grundyWithPass_one_twelve_n_add_eight hn)
    (grundyWithPass_one_eight_n_add_ten hn)
    (grundyWithPass_one_eight_n_add_eight hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 11) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_eleven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 11) 1 = 2 :=
  (grundyWithPass_eval_12n_ge hn 11 (grundyWithPass_one_twelve_n_add_nine hn)
    (grundyWithPass_one_eight_n_add_eleven hn)
    (grundyWithPass_one_eight_n_add_nine hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 12) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_twelve {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 12) 1 = 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [show 12 * 3 + 12 = 16 * 3 + 0 by omega]
    exact (grundyWithPass_eval_16n (le_refl 3) 0 (grundyWithPass_one_twelve_n_add_ten (le_refl 3))
      (grundyWithPass_one_eight_n_add_twelve (le_refl 3))
      (grundyWithPass_one_eight_n_add_ten (le_refl 3))).trans (by decide)
  · exact (grundyWithPass_eval_12n_ge hn 12 (grundyWithPass_one_twelve_n_add_ten hn)
      (grundyWithPass_one_eight_n_add_twelve hn)
      (grundyWithPass_one_eight_n_add_ten hn)).trans (by decide)

private lemma grundyWithPass_one_wordPow_P_ind (n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    m < n - 2 →
      (∀ t (ht : t < 4), grundyWithPass n (12 * n + 9 + 4 * m + t) 1 =
        wordP[t]'(by rw [wordP_def]; simp; omega)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm t ht
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · interval_cases t
      · simpa [wordP_def] using grundyWithPass_one_twelve_n_add_nine hn
      · simpa [wordP_def] using grundyWithPass_one_twelve_n_add_ten hn
      · simpa [wordP_def] using grundyWithPass_one_twelve_n_add_eleven hn
      · simpa [wordP_def] using grundyWithPass_one_twelve_n_add_twelve hn
    · have ihprev := ih (m - 1) (by omega) (by omega)
      have ht0 : grundyWithPass n (12 * n + 9 + 4 * m + 0) 1 = 3 := by
        have hsub2 : grundyWithPass n (12 * n + 9 + 4 * m - 2) 1 = 2 := by
          rw [show 12 * n + 9 + 4 * m - 2 = 12 * n + 9 + 4 * (m - 1) + 2 by omega]
          simpa [wordP_def] using ihprev 2 (by omega)
        have hsub4n : grundyWithPass n (12 * n + 9 + 4 * m - 4 * n) 1 = 1 := by
          rw [show 12 * n + 9 + 4 * m - 4 * n = 8 * n + 4 * (m + 2) + 1 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 1 (by omega) (by omega)
              (by omega)]
          decide
        have hsub4n2 : grundyWithPass n (12 * n + 9 + 4 * m - (4 * n + 2)) 1 = 0 := by
          rw [show 12 * n + 9 + 4 * m - (4 * n + 2) = 8 * n + 4 * (m + 1) + 3 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 1) 3 (by omega) (by omega)
              (by omega)]
          decide
        have hmod : (9 + 4 * m) % 4 < 2 := by omega
        rw [show 12 * n + 9 + 4 * m + 0 = 12 * n + (9 + 4 * m) by omega,
          grundyWithPass_eval_12n_ge hn (9 + 4 * m) hsub2 hsub4n hsub4n2]
        simp only [hmod, ↓reduceIte]
        decide
      have ht1 : grundyWithPass n (12 * n + 9 + 4 * m + 1) 1 = 2 := by
        have hsub2 : grundyWithPass n (12 * n + 9 + 4 * m + 1 - 2) 1 = 3 := by
          rw [show 12 * n + 9 + 4 * m + 1 - 2 = 12 * n + 9 + 4 * (m - 1) + 3 by omega]
          simpa [wordP_def] using ihprev 3 (by omega)
        have hsub4n : grundyWithPass n (12 * n + 9 + 4 * m + 1 - 4 * n) 1 = 0 := by
          rw [show 12 * n + 9 + 4 * m + 1 - 4 * n = 8 * n + 4 * (m + 2) + 2 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 2 (by omega) (by omega)
              (by omega)]
          decide
        have hsub4n2 : grundyWithPass n (12 * n + 9 + 4 * m + 1 - (4 * n + 2)) 1 = 1 := by
          rw [show 12 * n + 9 + 4 * m + 1 - (4 * n + 2) = 8 * n + 4 * (m + 2) + 0 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 0 (by omega) (by omega)
              (by omega)]
          decide
        have hmod : ¬ (10 + 4 * m) % 4 < 2 := by omega
        rw [show 12 * n + 9 + 4 * m + 1 = 12 * n + (10 + 4 * m) by omega,
          grundyWithPass_eval_12n_ge hn (10 + 4 * m) hsub2 hsub4n hsub4n2]
        simp only [hmod, ↓reduceIte]
        decide
      have ht2 : grundyWithPass n (12 * n + 9 + 4 * m + 2) 1 = 2 := by
        have hsub2 : grundyWithPass n (12 * n + 9 + 4 * m + 2 - 2) 1 = 3 := by
          simpa using ht0
        have hsub4n : grundyWithPass n (12 * n + 9 + 4 * m + 2 - 4 * n) 1 = 0 := by
          rw [show 12 * n + 9 + 4 * m + 2 - 4 * n = 8 * n + 4 * (m + 2) + 3 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 3 (by omega) (by omega)
              (by omega)]
          decide
        have hsub4n2 : grundyWithPass n (12 * n + 9 + 4 * m + 2 - (4 * n + 2)) 1 = 1 := by
          rw [show 12 * n + 9 + 4 * m + 2 - (4 * n + 2) = 8 * n + 4 * (m + 2) + 1 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 1 (by omega) (by omega)
              (by omega)]
          decide
        have hmod : ¬ (11 + 4 * m) % 4 < 2 := by omega
        rw [show 12 * n + 9 + 4 * m + 2 = 12 * n + (11 + 4 * m) by omega,
          grundyWithPass_eval_12n_ge hn (11 + 4 * m) hsub2 hsub4n hsub4n2]
        simp only [hmod, ↓reduceIte]
        decide
      have ht3 : grundyWithPass n (12 * n + 9 + 4 * m + 3) 1 = 3 := by
        have hsub2 : grundyWithPass n (12 * n + 9 + 4 * m + 3 - 2) 1 = 2 := by
          simpa using ht1
        have hsub4n : grundyWithPass n (12 * n + 9 + 4 * m + 3 - 4 * n) 1 = 1 := by
          rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with rfl | hlt
          · rw [show 12 * n + 9 + 4 * (n - 3) + 3 - 4 * n = 12 * n by omega]
            exact grundyWithPass_one_twelve_n hn
          · rw [show 12 * n + 9 + 4 * m + 3 - 4 * n = 8 * n + 4 * (m + 3) + 0 by omega,
              grundyWithPass_one_eight_n_add_four_mul_add hn (m + 3) 0 (by omega) (by omega)
                (by omega)]
            decide
        have hsub4n2 : grundyWithPass n (12 * n + 9 + 4 * m + 3 - (4 * n + 2)) 1 = 0 := by
          rw [show 12 * n + 9 + 4 * m + 3 - (4 * n + 2) = 8 * n + 4 * (m + 2) + 2 by omega,
            grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 2 (by omega) (by omega)
              (by omega)]
          decide
        rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with rfl | hlt
        · rw [show 12 * n + 9 + 4 * (n - 3) + 3 = 16 * n + 0 by omega]
          exact (grundyWithPass_eval_16n hn 0 (by simpa using hsub2) (by simpa using hsub4n)
            (by simpa using hsub4n2)).trans (by decide)
        · have hmod : (12 + 4 * m) % 4 < 2 := by omega
          rw [show 12 * n + 9 + 4 * m + 3 = 12 * n + (12 + 4 * m) by omega,
            grundyWithPass_eval_12n_ge hn (12 + 4 * m) hsub2 hsub4n hsub4n2]
          simp only [hmod, ↓reduceIte]
          decide
      interval_cases t
      · simpa [wordP_def] using ht0
      · simpa [wordP_def] using ht1
      · simpa [wordP_def] using ht2
      · simpa [wordP_def] using ht3

/-- Elementwise lookup in block `wordPow (n - 2) wordP` (`12 * n + 9 .. 16 * n`) for `3 ≤ n`. -/
theorem grundyWithPass_one_wordPow_P_elem {n : ℕ} (hn : 3 ≤ n) {m : ℕ} (hm : m < n - 2)
    {t : ℕ} (ht : t < 4) :
    grundyWithPass n (12 * n + 9 + 4 * m + t) 1 =
      wordP[t]'(by rw [wordP_def]; simp; omega) :=
  grundyWithPass_one_wordPow_P_ind n hn m hm t ht

/-- Block `wordPow (n - 2) wordP` (`12 * n + 9 .. 16 * n`) matches `grundyWithPass n` for
`3 ≤ n`. -/
theorem grundyWithPass_one_wordPow_P {n : ℕ} (hn : 3 ≤ n) :
    (List.range (4 * (n - 2))).map (fun i ↦ grundyWithPass n (12 * n + 9 + i) 1) =
      wordPow (n - 2) wordP := by
  refine map_range_wordPow_four (by rw [wordP_def]; decide) fun m hm t ht ↦ ?_
  rw [← Nat.add_assoc]
  exact grundyWithPass_one_wordPow_P_elem hn hm ht

/-- Pointwise periodic-prefix block formula (`12 * n + 4 * m + t = 3, 2, 2, 3`) for `3 ≤ n`,
`3 ≤ m ≤ n - 2`, and `1 ≤ t ≤ 4`. -/
theorem grundyWithPass_one_case2_block {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 3 ≤ m) (hm2 : m ≤ n - 2) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    grundyWithPass n (12 * n + 4 * m + t) 1 =
      if t = 1 ∨ t = 4 then 3 else 2 := by
  have h := grundyWithPass_one_wordPow_P_elem hn (by omega : m - 2 < n - 2)
    (by omega : t - 1 < 4)
  have heq : 12 * n + 9 + 4 * (m - 2) + (t - 1) = 12 * n + 4 * m + t := by omega
  rw [heq] at h
  rw [h]
  simp only [wordP_def]
  interval_cases t <;> rfl

/-- Initial periodic segment (`12 * n + 9 .. 16 * n - 4`) equals `wordPow (n - 3) wordP` when
`4 ≤ n`. -/
theorem grundyWithPass_one_table6 {n : ℕ} (hn : 4 ≤ n) :
    (List.range (4 * (n - 3))).map (fun i ↦ grundyWithPass n (12 * n + 9 + i) 1) =
      wordPow (n - 3) wordP := by
  refine map_range_wordPow_four (by rw [wordP_def]; decide) fun m hm t ht ↦ ?_
  rw [← Nat.add_assoc]
  exact grundyWithPass_one_wordPow_P_elem (by omega) (by omega) ht

/-! ### 3. Cases 3–4 and Tables 7–8 (`16 * n - 3 .. 16 * n + 12`) -/

/-- Concrete value `grundyWithPass n (16 * n - 3) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_sub_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n - 3) 1 = 3 := by
  have h := grundyWithPass_one_wordPow_P_elem hn (by omega : n - 3 < n - 2) (by omega : 0 < 4)
  have heq : 12 * n + 9 + 4 * (n - 3) + 0 = 16 * n - 3 := by omega
  rw [heq] at h
  simpa [wordP_def] using h

/-- Concrete value `grundyWithPass n (16 * n - 2) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_sub_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n - 2) 1 = 2 := by
  have h := grundyWithPass_one_wordPow_P_elem hn (by omega : n - 3 < n - 2) (by omega : 1 < 4)
  have heq : 12 * n + 9 + 4 * (n - 3) + 1 = 16 * n - 2 := by omega
  rw [heq] at h
  simpa [wordP_def] using h

/-- Concrete value `grundyWithPass n (16 * n - 1) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_sub_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n - 1) 1 = 2 := by
  have h := grundyWithPass_one_wordPow_P_elem hn (by omega : n - 3 < n - 2) (by omega : 2 < 4)
  have heq : 12 * n + 9 + 4 * (n - 3) + 2 = 16 * n - 1 := by omega
  rw [heq] at h
  simpa [wordP_def] using h

/-- Concrete value `grundyWithPass n (16 * n) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n) 1 = 3 := by
  have h := grundyWithPass_one_wordPow_P_elem hn (by omega : n - 3 < n - 2) (by omega : 3 < 4)
  have heq : 12 * n + 9 + 4 * (n - 3) + 3 = 16 * n := by omega
  rw [heq] at h
  simpa [wordP_def] using h

/-- Concrete value `grundyWithPass n (16 * n + 1) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 1) 1 = 1 :=
  (grundyWithPass_eval_16n hn 1 (grundyWithPass_one_sixteen_n_sub_one hn)
    (grundyWithPass_one_twelve_n_add_one hn)
    (grundyWithPass_one_twelve_n_sub_one hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 2) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 2) 1 = 0 :=
  (grundyWithPass_eval_16n hn 2 (grundyWithPass_one_sixteen_n hn)
    (grundyWithPass_one_twelve_n_add_two hn)
    (grundyWithPass_one_twelve_n hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 3) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 3) 1 = 0 :=
  (grundyWithPass_eval_16n hn 3 (grundyWithPass_one_sixteen_n_add_one hn)
    (grundyWithPass_one_twelve_n_add_three hn)
    (grundyWithPass_one_twelve_n_add_one hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 4) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_four {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 4) 1 = 1 :=
  (grundyWithPass_eval_16n hn 4 (grundyWithPass_one_sixteen_n_add_two hn)
    (grundyWithPass_one_twelve_n_add_four hn)
    (grundyWithPass_one_twelve_n_add_two hn)).trans (by decide)

/-- Block segment (`16 * n - 3 .. 16 * n + 4`) equals `wordP ++ wordQ` when `3 ≤ n`. -/
theorem grundyWithPass_one_table7 {n : ℕ} (hn : 3 ≤ n) :
    (List.range 8).map (fun i ↦ grundyWithPass n (16 * n - 3 + i) 1) = wordP ++ wordQ := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [h8, wordP_def, wordQ_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [show 16 * n - 3 + 1 = 16 * n - 2 by omega,
    show 16 * n - 3 + 2 = 16 * n - 1 by omega,
    show 16 * n - 3 + 3 = 16 * n by omega,
    show 16 * n - 3 + 4 = 16 * n + 1 by omega,
    show 16 * n - 3 + 5 = 16 * n + 2 by omega,
    show 16 * n - 3 + 6 = 16 * n + 3 by omega,
    show 16 * n - 3 + 7 = 16 * n + 4 by omega,
    grundyWithPass_one_sixteen_n_sub_three hn, grundyWithPass_one_sixteen_n_sub_two hn,
    grundyWithPass_one_sixteen_n_sub_one hn, grundyWithPass_one_sixteen_n hn,
    grundyWithPass_one_sixteen_n_add_one hn, grundyWithPass_one_sixteen_n_add_two hn,
    grundyWithPass_one_sixteen_n_add_three hn, grundyWithPass_one_sixteen_n_add_four hn]
  rfl

/-- Concrete value `grundyWithPass n (16 * n + 5) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_five {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 5) 1 = 1 :=
  (grundyWithPass_eval_16n hn 5 (grundyWithPass_one_sixteen_n_add_three hn)
    (grundyWithPass_one_twelve_n_add_five hn)
    (grundyWithPass_one_twelve_n_add_three hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 6) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_six {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 6) 1 = 2 :=
  (grundyWithPass_eval_16n hn 6 (grundyWithPass_one_sixteen_n_add_four hn)
    (grundyWithPass_one_twelve_n_add_six hn)
    (grundyWithPass_one_twelve_n_add_four hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 7) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_seven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 7) 1 = 0 :=
  (grundyWithPass_eval_16n hn 7 (grundyWithPass_one_sixteen_n_add_five hn)
    (grundyWithPass_one_twelve_n_add_seven hn)
    (grundyWithPass_one_twelve_n_add_five hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 8) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_eight {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 8) 1 = 1 :=
  (grundyWithPass_eval_16n hn 8 (grundyWithPass_one_sixteen_n_add_six hn)
    (grundyWithPass_one_twelve_n_add_eight hn)
    (grundyWithPass_one_twelve_n_add_six hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 9) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_nine {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 9) 1 = 1 :=
  (grundyWithPass_eval_16n hn 9 (grundyWithPass_one_sixteen_n_add_seven hn)
    (grundyWithPass_one_twelve_n_add_nine hn)
    (grundyWithPass_one_twelve_n_add_seven hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 10) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_ten {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 10) 1 = 0 :=
  (grundyWithPass_eval_16n hn 10 (grundyWithPass_one_sixteen_n_add_eight hn)
    (grundyWithPass_one_twelve_n_add_ten hn)
    (grundyWithPass_one_twelve_n_add_eight hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 11) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_eleven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 11) 1 = 0 :=
  (grundyWithPass_eval_16n hn 11 (grundyWithPass_one_sixteen_n_add_nine hn)
    (grundyWithPass_one_twelve_n_add_eleven hn)
    (grundyWithPass_one_twelve_n_add_nine hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (16 * n + 12) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_sixteen_n_add_twelve {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (16 * n + 12) 1 = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [show 16 * 3 + 12 = 20 * 3 + 0 by omega]
    exact (grundyWithPass_eval_20n (le_refl 3) 0 (grundyWithPass_one_sixteen_n_add_ten (le_refl 3))
      (grundyWithPass_one_twelve_n_add_twelve (le_refl 3))
      (grundyWithPass_one_twelve_n_add_ten (le_refl 3))).trans (by decide)
  · exact (grundyWithPass_eval_16n hn 12 (grundyWithPass_one_sixteen_n_add_ten hn)
      (grundyWithPass_one_twelve_n_add_twelve hn)
      (grundyWithPass_one_twelve_n_add_ten hn)).trans (by decide)

/-- Block segment (`16 * n + 5 .. 16 * n + 12`) equals `wordR ++ wordQ` when `3 ≤ n`. -/
theorem grundyWithPass_one_table8 {n : ℕ} (hn : 3 ≤ n) :
    (List.range 8).map (fun i ↦ grundyWithPass n (16 * n + 5 + i) 1) = wordR ++ wordQ := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [h8, wordR_def, wordQ_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
  rw [grundyWithPass_one_sixteen_n_add_five hn, grundyWithPass_one_sixteen_n_add_six hn,
    grundyWithPass_one_sixteen_n_add_seven hn, grundyWithPass_one_sixteen_n_add_eight hn,
    grundyWithPass_one_sixteen_n_add_nine hn, grundyWithPass_one_sixteen_n_add_ten hn,
    grundyWithPass_one_sixteen_n_add_eleven hn, grundyWithPass_one_sixteen_n_add_twelve hn]
  rfl

/-! ### 4. Cases 5–6 and Tables 9–10 (`16 * n + 13 .. 20 * n + 8`) -/

private lemma grundyWithPass_one_wordPow_Q_ind (n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    m < n - 2 →
      (∀ t (ht : t < 4), grundyWithPass n (16 * n + 9 + 4 * m + t) 1 =
        wordQ[t]'(by rw [wordQ_def]; simp; omega)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm t ht
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · interval_cases t
      · simpa [wordQ_def] using grundyWithPass_one_sixteen_n_add_nine hn
      · simpa [wordQ_def] using grundyWithPass_one_sixteen_n_add_ten hn
      · simpa [wordQ_def] using grundyWithPass_one_sixteen_n_add_eleven hn
      · simpa [wordQ_def] using grundyWithPass_one_sixteen_n_add_twelve hn
    · have ihprev := ih (m - 1) (by omega) (by omega)
      have hP : ∀ j (hj : j < 4), grundyWithPass n (12 * n + 9 + 4 * m + j) 1 =
          wordP[j]'(by rw [wordP_def]; simp; omega) :=
        fun j hj ↦ grundyWithPass_one_wordPow_P_elem hn hm hj
      have hPprev : ∀ j (hj : j < 4), grundyWithPass n (12 * n + 9 + 4 * (m - 1) + j) 1 =
          wordP[j]'(by rw [wordP_def]; simp; omega) :=
        fun j hj ↦ grundyWithPass_one_wordPow_P_elem hn (by omega) hj
      have ht0 : grundyWithPass n (16 * n + 9 + 4 * m + 0) 1 = 1 := by
        have hsub2 : grundyWithPass n (16 * n + 9 + 4 * m - 2) 1 = 0 := by
          rw [show 16 * n + 9 + 4 * m - 2 = 16 * n + 9 + 4 * (m - 1) + 2 by omega]
          simpa [wordQ_def] using ihprev 2 (by omega)
        have hsub4n : grundyWithPass n (16 * n + 9 + 4 * m - 4 * n) 1 = 3 := by
          rw [show 16 * n + 9 + 4 * m - 4 * n = 12 * n + 9 + 4 * m + 0 by omega]
          simpa [wordP_def] using hP 0 (by omega)
        have hsub4n2 : grundyWithPass n (16 * n + 9 + 4 * m - (4 * n + 2)) 1 = 2 := by
          rw [show 16 * n + 9 + 4 * m - (4 * n + 2) = 12 * n + 9 + 4 * (m - 1) + 2 by omega]
          simpa [wordP_def] using hPprev 2 (by omega)
        have hmod : (9 + 4 * m) % 4 < 2 := by omega
        rw [show 16 * n + 9 + 4 * m + 0 = 16 * n + (9 + 4 * m) by omega,
          grundyWithPass_eval_16n hn (9 + 4 * m) hsub2 hsub4n hsub4n2]
        simp only [hmod, ↓reduceIte]
        decide
      have ht1 : grundyWithPass n (16 * n + 9 + 4 * m + 1) 1 = 0 := by
        have hsub2 : grundyWithPass n (16 * n + 9 + 4 * m + 1 - 2) 1 = 1 := by
          rw [show 16 * n + 9 + 4 * m + 1 - 2 = 16 * n + 9 + 4 * (m - 1) + 3 by omega]
          simpa [wordQ_def] using ihprev 3 (by omega)
        have hsub4n : grundyWithPass n (16 * n + 9 + 4 * m + 1 - 4 * n) 1 = 2 := by
          rw [show 16 * n + 9 + 4 * m + 1 - 4 * n = 12 * n + 9 + 4 * m + 1 by omega]
          simpa [wordP_def] using hP 1 (by omega)
        have hsub4n2 : grundyWithPass n (16 * n + 9 + 4 * m + 1 - (4 * n + 2)) 1 = 3 := by
          rw [show 16 * n + 9 + 4 * m + 1 - (4 * n + 2) = 12 * n + 9 + 4 * (m - 1) + 3 by omega]
          simpa [wordP_def] using hPprev 3 (by omega)
        have hmod : ¬ (10 + 4 * m) % 4 < 2 := by omega
        rw [show 16 * n + 9 + 4 * m + 1 = 16 * n + (10 + 4 * m) by omega,
          grundyWithPass_eval_16n hn (10 + 4 * m) hsub2 hsub4n hsub4n2]
        simp only [hmod, ↓reduceIte]
        decide
      have ht2 : grundyWithPass n (16 * n + 9 + 4 * m + 2) 1 = 0 := by
        have hsub2 : grundyWithPass n (16 * n + 9 + 4 * m + 2 - 2) 1 = 1 := by
          simpa using ht0
        have hsub4n : grundyWithPass n (16 * n + 9 + 4 * m + 2 - 4 * n) 1 = 2 := by
          rw [show 16 * n + 9 + 4 * m + 2 - 4 * n = 12 * n + 9 + 4 * m + 2 by omega]
          simpa [wordP_def] using hP 2 (by omega)
        have hsub4n2 : grundyWithPass n (16 * n + 9 + 4 * m + 2 - (4 * n + 2)) 1 = 3 := by
          rw [show 16 * n + 9 + 4 * m + 2 - (4 * n + 2) = 12 * n + 9 + 4 * m + 0 by omega]
          simpa [wordP_def] using hP 0 (by omega)
        have hmod : ¬ (11 + 4 * m) % 4 < 2 := by omega
        rw [show 16 * n + 9 + 4 * m + 2 = 16 * n + (11 + 4 * m) by omega,
          grundyWithPass_eval_16n hn (11 + 4 * m) hsub2 hsub4n hsub4n2]
        simp only [hmod, ↓reduceIte]
        decide
      have ht3 : grundyWithPass n (16 * n + 9 + 4 * m + 3) 1 = 1 := by
        have hsub2 : grundyWithPass n (16 * n + 9 + 4 * m + 3 - 2) 1 = 0 := by
          simpa using ht1
        have hsub4n : grundyWithPass n (16 * n + 9 + 4 * m + 3 - 4 * n) 1 = 3 := by
          rw [show 16 * n + 9 + 4 * m + 3 - 4 * n = 12 * n + 9 + 4 * m + 3 by omega]
          simpa [wordP_def] using hP 3 (by omega)
        have hsub4n2 : grundyWithPass n (16 * n + 9 + 4 * m + 3 - (4 * n + 2)) 1 = 2 := by
          rw [show 16 * n + 9 + 4 * m + 3 - (4 * n + 2) = 12 * n + 9 + 4 * m + 1 by omega]
          simpa [wordP_def] using hP 1 (by omega)
        rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with rfl | hlt
        · rw [show 16 * n + 9 + 4 * (n - 3) + 3 = 20 * n + 0 by omega]
          exact (grundyWithPass_eval_20n hn 0 (by simpa using hsub2) (by simpa using hsub4n)
            (by simpa using hsub4n2)).trans (by decide)
        · have hmod : (12 + 4 * m) % 4 < 2 := by omega
          rw [show 16 * n + 9 + 4 * m + 3 = 16 * n + (12 + 4 * m) by omega,
            grundyWithPass_eval_16n hn (12 + 4 * m) hsub2 hsub4n hsub4n2]
          simp only [hmod, ↓reduceIte]
          decide
      interval_cases t
      · simpa [wordQ_def] using ht0
      · simpa [wordQ_def] using ht1
      · simpa [wordQ_def] using ht2
      · simpa [wordQ_def] using ht3

/-- Elementwise lookup in block `wordPow (n - 2) wordQ` (`16 * n + 9 .. 20 * n`) for `3 ≤ n`. -/
theorem grundyWithPass_one_wordPow_Q_elem {n : ℕ} (hn : 3 ≤ n) {m : ℕ} (hm : m < n - 2)
    {t : ℕ} (ht : t < 4) :
    grundyWithPass n (16 * n + 9 + 4 * m + t) 1 =
      wordQ[t]'(by rw [wordQ_def]; simp; omega) :=
  grundyWithPass_one_wordPow_Q_ind n hn m hm t ht

/-- Block `wordPow (n - 2) wordQ` (`16 * n + 9 .. 20 * n`) matches `grundyWithPass n` for
`3 ≤ n`. -/
theorem grundyWithPass_one_wordPow_Q {n : ℕ} (hn : 3 ≤ n) :
    (List.range (4 * (n - 2))).map (fun i ↦ grundyWithPass n (16 * n + 9 + i) 1) =
      wordPow (n - 2) wordQ := by
  refine map_range_wordPow_four (by rw [wordQ_def]; decide) fun m hm t ht ↦ ?_
  rw [← Nat.add_assoc]
  exact grundyWithPass_one_wordPow_Q_elem hn hm ht

/-- Pointwise periodic middle block formula (`16 * n + 4 * m + t = 1, 0, 0, 1`) for `3 ≤ n`,
`3 ≤ m ≤ n - 2`, and `1 ≤ t ≤ 4`. -/
theorem grundyWithPass_one_case5_block {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 3 ≤ m) (hm2 : m ≤ n - 2) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    grundyWithPass n (16 * n + 4 * m + t) 1 =
      if t = 1 ∨ t = 4 then 1 else 0 := by
  have h := grundyWithPass_one_wordPow_Q_elem hn (by omega : m - 2 < n - 2)
    (by omega : t - 1 < 4)
  have heq : 16 * n + 9 + 4 * (m - 2) + (t - 1) = 16 * n + 4 * m + t := by omega
  rw [heq] at h
  rw [h]
  simp only [wordQ_def]
  interval_cases t <;> rfl

/-- Concrete value `grundyWithPass n (20 * n - 3) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_sub_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n - 3) 1 = 1 := by
  have h := grundyWithPass_one_wordPow_Q_elem hn (by omega : n - 3 < n - 2) (by omega : 0 < 4)
  have heq : 16 * n + 9 + 4 * (n - 3) + 0 = 20 * n - 3 := by omega
  rw [heq] at h
  simpa [wordQ_def] using h

/-- Concrete value `grundyWithPass n (20 * n - 2) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_sub_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n - 2) 1 = 0 := by
  have h := grundyWithPass_one_wordPow_Q_elem hn (by omega : n - 3 < n - 2) (by omega : 1 < 4)
  have heq : 16 * n + 9 + 4 * (n - 3) + 1 = 20 * n - 2 := by omega
  rw [heq] at h
  simpa [wordQ_def] using h

/-- Concrete value `grundyWithPass n (20 * n - 1) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_sub_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n - 1) 1 = 0 := by
  have h := grundyWithPass_one_wordPow_Q_elem hn (by omega : n - 3 < n - 2) (by omega : 2 < 4)
  have heq : 16 * n + 9 + 4 * (n - 3) + 2 = 20 * n - 1 := by omega
  rw [heq] at h
  simpa [wordQ_def] using h

/-- Concrete value `grundyWithPass n (20 * n) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n) 1 = 1 := by
  have h := grundyWithPass_one_wordPow_Q_elem hn (by omega : n - 3 < n - 2) (by omega : 3 < 4)
  have heq : 16 * n + 9 + 4 * (n - 3) + 3 = 20 * n := by omega
  rw [heq] at h
  simpa [wordQ_def] using h

/-- Segment (`20 * n - 7 .. 20 * n`) equals `wordQ ++ wordQ` when `4 ≤ n`. -/
theorem grundyWithPass_one_table9 {n : ℕ} (hn : 4 ≤ n) :
    (List.range 8).map (fun i ↦ grundyWithPass n (20 * n - 7 + i) 1) = wordQ ++ wordQ := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hQ1 : ∀ j (hj : j < 4), grundyWithPass n (20 * n - 7 + j) 1 =
      wordQ[j]'(by rw [wordQ_def]; simp; omega) := by
    intro j hj
    have h := grundyWithPass_one_wordPow_Q_elem (by omega) (by omega : n - 4 < n - 2) hj
    rwa [show 16 * n + 9 + 4 * (n - 4) + j = 20 * n - 7 + j by omega] at h
  rw [h8, wordQ_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [show 20 * n - 7 + 4 = 20 * n - 3 by omega,
    show 20 * n - 7 + 5 = 20 * n - 2 by omega,
    show 20 * n - 7 + 6 = 20 * n - 1 by omega,
    show 20 * n - 7 + 7 = 20 * n by omega,
    show grundyWithPass n (20 * n - 7) 1 = 1 by simpa [wordQ_def] using hQ1 0 (by omega),
    show grundyWithPass n (20 * n - 7 + 1) 1 = 0 by simpa [wordQ_def] using hQ1 1 (by omega),
    show grundyWithPass n (20 * n - 7 + 2) 1 = 0 by simpa [wordQ_def] using hQ1 2 (by omega),
    show grundyWithPass n (20 * n - 7 + 3) 1 = 1 by simpa [wordQ_def] using hQ1 3 (by omega),
    grundyWithPass_one_twenty_n_sub_three (by omega),
    grundyWithPass_one_twenty_n_sub_two (by omega),
    grundyWithPass_one_twenty_n_sub_one (by omega),
    grundyWithPass_one_twenty_n (by omega)]
  rfl

/-- Boundary counterexample at `n = 3` for Table `\label{table20n7}`: at `x = 20 * 3 - 6 = 54`,
`grundyWithPass 3 54 1 = 2`, whereas Table `\label{table20n7}` lists `0` (valid for `4 ≤ n`). -/
theorem grundyWithPass_three_table9_mismatch :
    grundyWithPass 3 (20 * 3 - 6) 1 = 2 ∧ grundyWithPass 3 (20 * 3 - 6) 1 ≠ 0 := by
  have heq : 20 * 3 - 6 = 16 * 3 + 6 := by decide
  rw [heq, grundyWithPass_one_sixteen_n_add_six (le_refl 3)]
  decide

/-- Concrete value `grundyWithPass n (20 * n + 1) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 1) 1 = 3 :=
  (grundyWithPass_eval_20n hn 1 (grundyWithPass_one_twenty_n_sub_one hn)
    (grundyWithPass_one_sixteen_n_add_one hn)
    (grundyWithPass_one_sixteen_n_sub_one hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 2) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 2) 1 = 2 :=
  (grundyWithPass_eval_20n hn 2 (grundyWithPass_one_twenty_n hn)
    (grundyWithPass_one_sixteen_n_add_two hn)
    (grundyWithPass_one_sixteen_n hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 3) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 3) 1 = 2 :=
  (grundyWithPass_eval_20n hn 3 (grundyWithPass_one_twenty_n_add_one hn)
    (grundyWithPass_one_sixteen_n_add_three hn)
    (grundyWithPass_one_sixteen_n_add_one hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 4) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_four {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 4) 1 = 3 :=
  (grundyWithPass_eval_20n hn 4 (grundyWithPass_one_twenty_n_add_two hn)
    (grundyWithPass_one_sixteen_n_add_four hn)
    (grundyWithPass_one_sixteen_n_add_two hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 5) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_five {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 5) 1 = 3 :=
  (grundyWithPass_eval_20n hn 5 (grundyWithPass_one_twenty_n_add_three hn)
    (grundyWithPass_one_sixteen_n_add_five hn)
    (grundyWithPass_one_sixteen_n_add_three hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 6) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_six {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 6) 1 = 0 :=
  (grundyWithPass_eval_20n hn 6 (grundyWithPass_one_twenty_n_add_four hn)
    (grundyWithPass_one_sixteen_n_add_six hn)
    (grundyWithPass_one_sixteen_n_add_four hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 7) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_seven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 7) 1 = 2 :=
  (grundyWithPass_eval_20n hn 7 (grundyWithPass_one_twenty_n_add_five hn)
    (grundyWithPass_one_sixteen_n_add_seven hn)
    (grundyWithPass_one_sixteen_n_add_five hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (20 * n + 8) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twenty_n_add_eight {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (20 * n + 8) 1 = 3 :=
  (grundyWithPass_eval_20n hn 8 (grundyWithPass_one_twenty_n_add_six hn)
    (grundyWithPass_one_sixteen_n_add_eight hn)
    (grundyWithPass_one_sixteen_n_add_six hn)).trans (by decide)

/-- Block segment (`20 * n + 1 .. 20 * n + 8`) equals `wordP ++ wordS` when `3 ≤ n`. -/
theorem grundyWithPass_one_table10 {n : ℕ} (hn : 3 ≤ n) :
    (List.range 8).map (fun i ↦ grundyWithPass n (20 * n + 1 + i) 1) = wordP ++ wordS := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [h8, wordP_def, wordS_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
  rw [grundyWithPass_one_twenty_n_add_one hn, grundyWithPass_one_twenty_n_add_two hn,
    grundyWithPass_one_twenty_n_add_three hn, grundyWithPass_one_twenty_n_add_four hn,
    grundyWithPass_one_twenty_n_add_five hn, grundyWithPass_one_twenty_n_add_six hn,
    grundyWithPass_one_twenty_n_add_seven hn, grundyWithPass_one_twenty_n_add_eight hn]
  rfl

end Papers.arxiv_2605_14321
