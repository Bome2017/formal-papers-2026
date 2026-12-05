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

public import Papers.arxiv_2605_14321.NoPass

/-!
# Subtraction Nim with a Pass: Pre-Periodic Prefix and Errata Witnesses

This module formalizes the initial pre-periodic analysis from Section 3 of *A Subtraction Nim with
a Pass* (`arXiv:2605.14321`) inside `namespace Papers.arxiv_2605_14321`, establishing Tables 1–5,
all pointwise Grundy values `grundyWithPass n x 1` for `0 ≤ x ≤ 12 * n + 8` (`3 ≤ n`), the
repaired Theorem `\label{abcdefbcform}`, and Case-1 errata counterexample witnesses.

## Main declarations

- Errata witnesses: `grundyWithPassSink_one_one`, `grundyWithPassSink_one_one_ne`,
  `grundyWithPass_one_ne_head_initialPattern`, `initialPattern_one_start_ne`,
  `initialPattern_range'_one_start_ne`
- Case 1 (`0 ≤ x ≤ 4 * n + 3`): `grundyWithPass_one_two`–`grundyWithPass_one_seven`,
  `grundyWithPass_one_four_mul_add_lt_two`, `grundyWithPass_one_four_mul_add_two_le`,
  `grundyWithPass_one_four_mul_add`, `grundyWithPass_one_four_n_sub_two`,
  `grundyWithPass_one_four_n_sub_one`, `grundyWithPass_one_four_n`–
  `grundyWithPass_one_four_n_add_three`, `grundyWithPass_one_table1`
- Case 2 (`4 * n + 4 ≤ x ≤ 8 * n - 1`):
  `grundyWithPass_one_four_n_add_four`–`grundyWithPass_one_four_n_add_seven`,
  `grundyWithPass_one_case2_lt_two`, `grundyWithPass_one_case2_two_le`,
  `grundyWithPass_one_four_n_add_four_mul_add`, `grundyWithPass_one_eight_n_sub_two`,
  `grundyWithPass_one_eight_n_sub_one`, `grundyWithPass_one_table2`
- Case 3 (`8 * n ≤ x ≤ 8 * n + 11`):
  `grundyWithPass_one_eight_n`–`grundyWithPass_one_eight_n_add_eleven`,
  `grundyWithPass_one_wordF`, `grundyWithPass_one_table3`
- Case 4 (`8 * n + 12 ≤ x ≤ 12 * n - 1`):
  `grundyWithPass_one_eight_n_add_four_mul_lt_two`,
  `grundyWithPass_one_eight_n_add_four_mul_two_le`,
  `grundyWithPass_one_eight_n_add_four_mul_add`,
  `grundyWithPass_one_twelve_n_sub_five`–`grundyWithPass_one_twelve_n_sub_one`,
  `grundyWithPass_one_wordPow_B_second`
- Case 5 (`12 * n ≤ x ≤ 12 * n + 8`):
  `grundyWithPass_one_twelve_n`–`grundyWithPass_one_twelve_n_add_eight`,
  `grundyWithPass_one_table4`, `grundyWithPass_one_table5`, `grundyWithPass_one_wordG`
- Repaired Theorem `\label{abcdefbcform}`: `initialPattern_eq`,
  `grundyWithPass_eq_getElem_initialPatternWord`

## Source correspondence

- `subtraction.tex` (Section 3, L496–811):
  - Literal sink-forbidden vs positive-heap pass convention (L103, L498 vs L511, L539, L642):
    `grundyWithPassSink_one_one`, `grundyWithPassSink_one_one_ne`.
  - Tables `\label{tables4n3}`–`\label{table12n4}` (Tables 1–5, L530–604):
    `grundyWithPass_one_table1`–`grundyWithPass_one_table5`.
  - Theorem `\label{abcdefbcform}` (L621–811): `initialPattern_eq`,
    `grundyWithPass_eq_getElem_initialPatternWord`, `initialPattern_one_start_ne`,
    `grundyWithPass_one_ne_head_initialPattern`.

## Formalization Notes

- `subtraction.tex:103, 498` (`arXiv:2605.14321`): describes the one-time pass as unavailable from
  terminal positions, under which `grundyWithPassSink n 1 1 = 0`, contradicting Table 1 and L642
  (`grundyWithPass n 1 1 = 1` via `0 < x` pass eligibility).
- `subtraction.tex:624` (`arXiv:2605.14321`): states the index range as
  `k = 1, 2, ..., 12n+8` (`12 * n + 8` entries starting at `1`) while the proof (L641) and
  word `initialPatternWord n` (`A B^{n-1} C D E^{n-2} F B^{n-2} G`) have length `12 * n + 9`
  and start at `k = 0`. Both the length mismatch (`initialPattern_one_start_ne`) and the leading
  entry mismatch `1 ≠ 0` (`grundyWithPass_one_ne_head_initialPattern`) are witnessed, and
  `initialPattern_eq` proves the repaired `0 ≤ k ≤ 12 * n + 8` statement.
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. Case-1 errata witnesses -/

/-- Under the literal sink-forbidden pass rule (`subtractionNimPassSink n`), no move or pass is
available from `x = 1` when `1 ≤ n`, so `grundyWithPassSink n 1 1 = 0`. -/
theorem grundyWithPassSink_one_one {n : ℕ} (hn : 1 ≤ n) :
    grundyWithPassSink n 1 1 = 0 := by
  have hs : (subtractionNim n).IsSink 1 := by
    rw [subtractionNim_def, Digraph.subtraction_isSink_iff]
    intro s hs _
    rcases mem_subtractionSet.mp hs with rfl | rfl | rfl <;> omega
  have hsink : (subtractionNimPassSink n).IsSink (1, true) := by
    rw [subtractionNimPassSink_def, Digraph.withPass_isSink_iff]
    exact ⟨hs, fun _ hnot ↦ hnot hs⟩
  rw [grundyWithPassSink_def]
  exact Digraph.grundy_eq_zero_of_isSink hsink

/-- Under `1 ≤ n`, the sink-forbidden pass value at `(1, 1)` differs from
`grundyWithPass n 1 1`. -/
theorem grundyWithPassSink_one_one_ne {n : ℕ} (hn : 1 ≤ n) :
    grundyWithPassSink n 1 1 ≠ grundyWithPass n 1 1 := by
  rw [grundyWithPassSink_one_one hn, grundyWithPass_one_one hn]
  omega

/-- At `x = 1`, `grundyWithPass n 1 1 = 1` disagrees with the leading entry `0` of
`initialPatternWord n` when `3 ≤ n`. -/
theorem grundyWithPass_one_ne_head_initialPattern {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n 1 1 ≠
      (initialPatternWord n)[0]'(by rw [length_initialPatternWord hn]; omega) := by
  have hhead :
      (initialPatternWord n)[0]'(by rw [length_initialPatternWord hn]; omega) = 0 := by
    simp only [initialPatternWord_def, List.append_assoc]
    rw [List.getElem_append_left (by rw [wordA_def]; decide)]
    simp only [wordA_def]
    rfl
  rw [grundyWithPass_one_one (by omega), hhead]
  omega

/-- Starting at `k = 1` with `12 * n + 8` entries cannot equal `initialPatternWord n` (which has
length `12 * n + 9`) when `3 ≤ n`. -/
theorem initialPattern_one_start_ne {n : ℕ} (hn : 3 ≤ n) :
    (List.range (12 * n + 8)).map (fun k ↦ grundyWithPass n (k + 1) 1) ≠
      initialPatternWord n := by
  intro heq
  have hlen := congrArg List.length heq
  rw [List.length_map, List.length_range, length_initialPatternWord hn] at hlen
  omega

/-- `List.range' 1 (12 * n + 8)` formulation of `initialPattern_one_start_ne`. -/
theorem initialPattern_range'_one_start_ne {n : ℕ} (hn : 3 ≤ n) :
    (List.range' 1 (12 * n + 8)).map (fun k ↦ grundyWithPass n k 1) ≠
      initialPatternWord n := by
  intro heq
  have hlen := congrArg List.length heq
  rw [List.length_map, List.length_range', length_initialPatternWord hn] at hlen
  omega

/-! ### 2. Private recurrence step helpers -/

private lemma grundyWithPass_eval_lt4n {n x x₁ a b : ℕ}
    (hx2 : 2 ≤ x) (hx4n : x < 4 * n) (h1 : x - 2 = x₁)
    (ha : grundyNoPass n x = a) (hb : grundyWithPass n x₁ 1 = b) :
    grundyWithPass n x 1 = ({a, b} : Finset ℕ).mex := by
  rw [grundyWithPass_one_two_le_lt hx2 hx4n, h1, ha, hb]

private lemma grundyWithPass_eval_4n2 {n x x₁ x₂ x₃ a b c d : ℕ}
    (hn : 1 ≤ n) (hx : 4 * n + 2 ≤ x)
    (h1 : x - 2 = x₁) (h2 : x - 4 * n = x₂) (h3 : x - (4 * n + 2) = x₃)
    (ha : grundyNoPass n x = a) (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d) :
    grundyWithPass n x 1 = ({a, b, c, d} : Finset ℕ).mex := by
  rw [grundyWithPass_one_four_n_add_two_le hn hx, h1, h2, h3, ha, hb, hc, hd]

private lemma grundyWithPass_eval_8n {n b c d : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {x₁ x₂ x₃ : ℕ} (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d)
    (hr : r < 12 := by omega)
    (h1 : 8 * n + r - 2 = x₁ := by omega) (h2 : 8 * n + r - 4 * n = x₂ := by omega)
    (h3 : 8 * n + r - (4 * n + 2) = x₃ := by omega) :
    grundyWithPass n (8 * n + r) 1 =
      ({if r % 4 < 2 then 0 else 1, b, c, d} : Finset ℕ).mex :=
  grundyWithPass_eval_4n2 (by omega) (by omega) h1 h2 h3
    (grundyNoPass_eight_n_add (by omega) (by omega)) hb hc hd

private lemma grundyWithPass_eval_12n {n b c d : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {x₁ x₂ x₃ : ℕ} (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d)
    (hr : r < 9 := by omega)
    (h1 : 12 * n + r - 2 = x₁ := by omega) (h2 : 12 * n + r - 4 * n = x₂ := by omega)
    (h3 : 12 * n + r - (4 * n + 2) = x₃ := by omega) :
    grundyWithPass n (12 * n + r) 1 =
      ({if r % 4 < 2 then 2 else 3, b, c, d} : Finset ℕ).mex :=
  grundyWithPass_eval_4n2 (by omega) (by omega) h1 h2 h3
    (grundyNoPass_twelve_n_add (by omega) (by omega)) hb hc hd

/-! ### 3. Case 1 (`0 ≤ x ≤ 4 * n + 3`, Table 1) -/

/-- At `x = 2` with `1 ≤ n`, `grundyWithPass n 2 1 = 2`. -/
theorem grundyWithPass_one_two {n : ℕ} (hn : 1 ≤ n) : grundyWithPass n 2 1 = 2 := by
  rw [grundyWithPass_eval_lt4n (by omega) (by omega) (show 2 - 2 = 0 by omega)
    (grundyNoPass_two hn) (grundyWithPass_one_zero n)]
  decide

/-- At `x = 3` with `1 ≤ n`, `grundyWithPass n 3 1 = 0`. -/
theorem grundyWithPass_one_three {n : ℕ} (hn : 1 ≤ n) : grundyWithPass n 3 1 = 0 := by
  rw [grundyWithPass_eval_lt4n (by omega) (by omega) (show 3 - 2 = 1 by omega)
    (grundyNoPass_three hn) (grundyWithPass_one_one hn)]
  decide

/-- At `x = 4` with `2 ≤ n`, `grundyWithPass n 4 1 = 1`. -/
theorem grundyWithPass_one_four {n : ℕ} (hn : 2 ≤ n) : grundyWithPass n 4 1 = 1 := by
  have hnp : grundyNoPass n 4 = 0 := by
    simpa using grundyNoPass_four_mul_add_lt_two (by omega) 1 0 (by omega) (by omega)
  rw [grundyWithPass_eval_lt4n (by omega) (by omega) (show 4 - 2 = 2 by omega)
    hnp (grundyWithPass_one_two (by omega))]
  decide

/-- At `x = 5` with `2 ≤ n`, `grundyWithPass n 5 1 = 1`. -/
theorem grundyWithPass_one_five {n : ℕ} (hn : 2 ≤ n) : grundyWithPass n 5 1 = 1 := by
  have hnp : grundyNoPass n 5 = 0 := by
    simpa using grundyNoPass_four_mul_add_lt_two (by omega) 1 1 (by omega) (by omega)
  rw [grundyWithPass_eval_lt4n (by omega) (by omega) (show 5 - 2 = 3 by omega)
    hnp (grundyWithPass_one_three (by omega))]
  decide

/-- At `x = 6` with `2 ≤ n`, `grundyWithPass n 6 1 = 0`. -/
theorem grundyWithPass_one_six {n : ℕ} (hn : 2 ≤ n) : grundyWithPass n 6 1 = 0 := by
  have hnp : grundyNoPass n 6 = 1 := by
    simpa using grundyNoPass_four_mul_add_two_le (by omega) 1 2 (by omega) (by omega) (by omega)
  rw [grundyWithPass_eval_lt4n (by omega) (by omega) (show 6 - 2 = 4 by omega)
    hnp (grundyWithPass_one_four hn)]
  decide

/-- At `x = 7` with `2 ≤ n`, `grundyWithPass n 7 1 = 0`. -/
theorem grundyWithPass_one_seven {n : ℕ} (hn : 2 ≤ n) : grundyWithPass n 7 1 = 0 := by
  have hnp : grundyNoPass n 7 = 1 := by
    simpa using grundyNoPass_four_mul_add_two_le (by omega) 1 3 (by omega) (by omega) (by omega)
  rw [grundyWithPass_eval_lt4n (by omega) (by omega) (show 7 - 2 = 5 by omega)
    hnp (grundyWithPass_one_five hn)]
  decide

private lemma grundyWithPass_one_case1_ind {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    1 ≤ m → m ≤ n - 1 →
      (∀ t < 2, grundyWithPass n (4 * m + t) 1 = 1) ∧
        (∀ t, 2 ≤ t → t < 4 → grundyWithPass n (4 * m + t) 1 = 0) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmn
    have hlt2 : ∀ t < 2, grundyWithPass n (4 * m + t) 1 = 1 := by
      intro t ht
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · interval_cases t
        · simpa using grundyWithPass_one_four hn
        · simpa using grundyWithPass_one_five hn
      · have ihprev := (ih (m - 1) (by omega) (by omega) (by omega)).2 (t + 2) (by omega)
          (by omega)
        have hnp : grundyNoPass n (4 * m + t) = 0 :=
          grundyNoPass_four_mul_add_lt_two (by omega) m t hmn ht
        rw [grundyWithPass_eval_lt4n (by omega) (by omega)
          (show 4 * m + t - 2 = 4 * (m - 1) + (t + 2) by omega) hnp ihprev]
        decide
    refine ⟨hlt2, fun t ht2 ht4 ↦ ?_⟩
    have hprev := hlt2 (t - 2) (by omega)
    have hnp : grundyNoPass n (4 * m + t) = 1 :=
      grundyNoPass_four_mul_add_two_le (by omega) m t hmn ht2 ht4
    rw [grundyWithPass_eval_lt4n (by omega) (by omega)
      (show 4 * m + t - 2 = 4 * m + (t - 2) by omega) hnp hprev]
    decide

/-- First half-period block formula (`t = 0, 1`): for `3 ≤ n` and `2 ≤ m ≤ n - 1`,
`grundyWithPass n (4 * m + t) 1 = 1`. -/
theorem grundyWithPass_one_four_mul_add_lt_two {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 1) (ht : t < 2) :
    grundyWithPass n (4 * m + t) 1 = 1 :=
  (grundyWithPass_one_case1_ind (by omega) m (by omega) hmn).1 t ht

/-- First half-period block formula (`t = 2, 3`): for `3 ≤ n` and `1 ≤ m ≤ n - 1`,
`grundyWithPass n (4 * m + t) 1 = 0`. -/
theorem grundyWithPass_one_four_mul_add_two_le {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) :
    grundyWithPass n (4 * m + t) 1 = 0 :=
  (grundyWithPass_one_case1_ind (by omega) m hm1 hmn).2 t ht2 ht4

/-- Unified first half-period block formula for `2 ≤ n`, `1 ≤ m ≤ n - 1`, and `t < 4`. -/
theorem grundyWithPass_one_four_mul_add {n : ℕ} (hn : 2 ≤ n) (m t : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (ht : t < 4) :
    grundyWithPass n (4 * m + t) 1 = if t < 2 then 1 else 0 := by
  split_ifs with h
  · exact (grundyWithPass_one_case1_ind hn m hm1 hmn).1 t h
  · exact (grundyWithPass_one_case1_ind hn m hm1 hmn).2 t (by omega) ht

/-- Concrete value `grundyWithPass n (4 * n - 2) 1 = 0` for `2 ≤ n`. -/
theorem grundyWithPass_one_four_n_sub_two {n : ℕ} (hn : 2 ≤ n) :
    grundyWithPass n (4 * n - 2) 1 = 0 := by
  have heq : 4 * n - 2 = 4 * (n - 1) + 2 := by omega
  rw [heq, grundyWithPass_one_four_mul_add hn (n - 1) 2 (by omega) (by omega) (by omega)]
  decide

/-- Concrete value `grundyWithPass n (4 * n - 1) 1 = 0` for `2 ≤ n`. -/
theorem grundyWithPass_one_four_n_sub_one {n : ℕ} (hn : 2 ≤ n) :
    grundyWithPass n (4 * n - 1) 1 = 0 := by
  have heq : 4 * n - 1 = 4 * (n - 1) + 3 := by omega
  rw [heq, grundyWithPass_one_four_mul_add hn (n - 1) 3 (by omega) (by omega) (by omega)]
  decide

/-- Concrete value `grundyWithPass n (4 * n) 1 = 1` for `2 ≤ n`. -/
theorem grundyWithPass_one_four_n {n : ℕ} (hn : 2 ≤ n) :
    grundyWithPass n (4 * n) 1 = 1 := by
  rw [grundyWithPass_one_four_n_le_lt (by omega) (le_refl _) (by omega),
    Nat.sub_self, grundyWithPass_one_zero, grundyWithPass_one_four_n_sub_two hn,
    grundyNoPass_four_n (by omega)]
  decide

/-- Concrete value `grundyWithPass n (4 * n + 1) 1 = 3` for `2 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_one {n : ℕ} (hn : 2 ≤ n) :
    grundyWithPass n (4 * n + 1) 1 = 3 := by
  rw [grundyWithPass_one_four_n_le_lt (by omega) (by omega) (by omega),
    show 4 * n + 1 - 2 = 4 * n - 1 by omega,
    show 4 * n + 1 - 4 * n = 1 by omega,
    grundyWithPass_one_four_n_sub_one hn, grundyWithPass_one_one (by omega),
    grundyNoPass_four_n_add_one (by omega)]
  decide

/-- Concrete value `grundyWithPass n (4 * n + 2) 1 = 4` for `2 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_two {n : ℕ} (hn : 2 ≤ n) :
    grundyWithPass n (4 * n + 2) 1 = 4 := by
  rw [grundyWithPass_eval_4n2 (by omega) (le_refl _)
    (show 4 * n + 2 - 2 = 4 * n by omega)
    (show 4 * n + 2 - 4 * n = 2 by omega)
    (show 4 * n + 2 - (4 * n + 2) = 0 by omega)
    (grundyNoPass_four_n_add_two (by omega))
    (grundyWithPass_one_four_n hn)
    (grundyWithPass_one_two (by omega))
    (grundyWithPass_one_zero n)]
  decide

/-- Concrete value `grundyWithPass n (4 * n + 3) 1 = 2` for `2 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_three {n : ℕ} (hn : 2 ≤ n) :
    grundyWithPass n (4 * n + 3) 1 = 2 := by
  rw [grundyWithPass_eval_4n2 (by omega) (by omega)
    (show 4 * n + 3 - 2 = 4 * n + 1 by omega)
    (show 4 * n + 3 - 4 * n = 3 by omega)
    (show 4 * n + 3 - (4 * n + 2) = 1 by omega)
    (grundyNoPass_four_n_add_three (by omega))
    (grundyWithPass_one_four_n_add_one hn)
    (grundyWithPass_one_three (by omega))
    (grundyWithPass_one_one (by omega))]
  decide

/-- Initial prefix (`0 .. 4 * n + 3`) equals `wordA ++ wordPow (n - 1) wordB ++ wordC` when
`3 ≤ n`. -/
theorem grundyWithPass_one_table1 {n : ℕ} (hn : 3 ≤ n) :
    (List.range (4 * n + 4)).map (fun x ↦ grundyWithPass n x 1) =
      wordA ++ wordPow (n - 1) wordB ++ wordC := by
  have hlen : 4 * n + 4 = 4 + 4 * (n - 1) + 4 := by omega
  rw [hlen, map_range_add, map_range_add]
  have hA : (List.range 4).map (fun x ↦ grundyWithPass n x 1) = wordA := by
    have h4 : List.range 4 = [0, 1, 2, 3] := by decide
    rw [h4, wordA_def]
    simp only [List.map_cons, List.map_nil, grundyWithPass_one_zero,
      grundyWithPass_one_one (by omega : 1 ≤ n), grundyWithPass_one_two (by omega : 1 ≤ n),
      grundyWithPass_one_three (by omega : 1 ≤ n)]
  have hB : (List.range (4 * (n - 1))).map (fun i ↦ grundyWithPass n (4 + i) 1) =
      wordPow (n - 1) wordB := by
    refine map_range_wordPow_four (by rw [wordB_def]; decide) fun m hm t ht ↦ ?_
    have heq : 4 + (4 * m + t) = 4 * (m + 1) + t := by omega
    rw [heq, grundyWithPass_one_four_mul_add (by omega) (m + 1) t (by omega) (by omega) ht]
    simp only [wordB_def]
    interval_cases t <;> rfl
  have hC : (List.range 4).map (fun i ↦ grundyWithPass n (4 + 4 * (n - 1) + i) 1) = wordC := by
    have h4 : List.range 4 = [0, 1, 2, 3] := by decide
    have h4n : 4 + 4 * (n - 1) = 4 * n := by omega
    rw [h4, h4n, wordC_def]
    simp only [List.map_cons, List.map_nil, Nat.add_zero,
      grundyWithPass_one_four_n (by omega : 2 ≤ n),
      grundyWithPass_one_four_n_add_one (by omega : 2 ≤ n),
      grundyWithPass_one_four_n_add_two (by omega : 2 ≤ n),
      grundyWithPass_one_four_n_add_three (by omega : 2 ≤ n)]
  rw [hA, hB, hC]

/-! ### 4. Case 2 (`4 * n + 4 ≤ x ≤ 8 * n - 1`, Table 2) -/

/-- Concrete value `grundyWithPass n (4 * n + 4) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_four {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (4 * n + 4) 1 = 0 := by
  have hnp : grundyNoPass n (4 * n + 4) = 2 := by
    rw [grundyNoPass_four_n_add (by omega) (by omega)]; decide
  rw [grundyWithPass_eval_4n2 (by omega) (by omega)
    (show 4 * n + 4 - 2 = 4 * n + 2 by omega)
    (show 4 * n + 4 - 4 * n = 4 by omega)
    (show 4 * n + 4 - (4 * n + 2) = 2 by omega)
    hnp (grundyWithPass_one_four_n_add_two (by omega))
    (grundyWithPass_one_four (by omega)) (grundyWithPass_one_two (by omega))]
  decide

/-- Concrete value `grundyWithPass n (4 * n + 5) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_five {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (4 * n + 5) 1 = 3 := by
  have hnp : grundyNoPass n (4 * n + 5) = 2 := by
    rw [grundyNoPass_four_n_add (by omega) (by omega)]; decide
  rw [grundyWithPass_eval_4n2 (by omega) (by omega)
    (show 4 * n + 5 - 2 = 4 * n + 3 by omega)
    (show 4 * n + 5 - 4 * n = 5 by omega)
    (show 4 * n + 5 - (4 * n + 2) = 3 by omega)
    hnp (grundyWithPass_one_four_n_add_three (by omega))
    (grundyWithPass_one_five (by omega)) (grundyWithPass_one_three (by omega))]
  decide

/-- Concrete value `grundyWithPass n (4 * n + 6) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_six {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (4 * n + 6) 1 = 2 := by
  have hnp : grundyNoPass n (4 * n + 6) = 3 := by
    rw [grundyNoPass_four_n_add (by omega) (by omega)]; decide
  rw [grundyWithPass_eval_4n2 (by omega) (by omega)
    (show 4 * n + 6 - 2 = 4 * n + 4 by omega)
    (show 4 * n + 6 - 4 * n = 6 by omega)
    (show 4 * n + 6 - (4 * n + 2) = 4 by omega)
    hnp (grundyWithPass_one_four_n_add_four hn)
    (grundyWithPass_one_six (by omega)) (grundyWithPass_one_four (by omega))]
  decide

/-- Concrete value `grundyWithPass n (4 * n + 7) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_four_n_add_seven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (4 * n + 7) 1 = 2 := by
  have hnp : grundyNoPass n (4 * n + 7) = 3 := by
    rw [grundyNoPass_four_n_add (by omega) (by omega)]; decide
  rw [grundyWithPass_eval_4n2 (by omega) (by omega)
    (show 4 * n + 7 - 2 = 4 * n + 5 by omega)
    (show 4 * n + 7 - 4 * n = 7 by omega)
    (show 4 * n + 7 - (4 * n + 2) = 5 by omega)
    hnp (grundyWithPass_one_four_n_add_five hn)
    (grundyWithPass_one_seven (by omega)) (grundyWithPass_one_five (by omega))]
  decide

private lemma grundyWithPass_one_case2_ind {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    n + 2 ≤ m → m ≤ 2 * n - 1 →
      (∀ t < 2, grundyWithPass n (4 * m + t) 1 = 3) ∧
        (∀ t, 2 ≤ t → t < 4 → grundyWithPass n (4 * m + t) 1 = 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm2
    have hlt2 : ∀ t < 2, grundyWithPass n (4 * m + t) 1 = 3 := by
      intro t ht
      have hnp : grundyNoPass n (4 * m + t) = 2 := by
        have heq : 4 * m + t = 4 * n + 4 * (m - n) + t := by omega
        rw [heq]
        exact grundyNoPass_four_n_add_four_mul_lt_two (by omega) (m - n) t (by omega) ht
      have hsub2 : grundyWithPass n (4 * m + t - 2) 1 = 2 := by
        rcases eq_or_lt_of_le hm1 with rfl | hgt
        · interval_cases t
          · rw [show 4 * (n + 2) + 0 - 2 = 4 * n + 6 by omega]
            exact grundyWithPass_one_four_n_add_six hn
          · rw [show 4 * (n + 2) + 1 - 2 = 4 * n + 7 by omega]
            exact grundyWithPass_one_four_n_add_seven hn
        · rw [show 4 * m + t - 2 = 4 * (m - 1) + (t + 2) by omega]
          exact (ih (m - 1) (by omega) (by omega) (by omega)).2 (t + 2) (by omega) (by omega)
      have hsub4n : grundyWithPass n (4 * m + t - 4 * n) 1 = 1 := by
        rw [show 4 * m + t - 4 * n = 4 * (m - n) + t by omega]
        exact grundyWithPass_one_four_mul_add_lt_two hn (m - n) t (by omega) (by omega) ht
      have hsub4n2 : grundyWithPass n (4 * m + t - (4 * n + 2)) 1 = 0 := by
        rw [show 4 * m + t - (4 * n + 2) = 4 * (m - n - 1) + (t + 2) by omega]
        exact grundyWithPass_one_four_mul_add_two_le hn (m - n - 1) (t + 2)
          (by omega) (by omega) (by omega) (by omega)
      rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega), hnp, hsub2, hsub4n, hsub4n2]
      decide
    refine ⟨hlt2, fun t ht2 ht4 ↦ ?_⟩
    have hnp : grundyNoPass n (4 * m + t) = 3 := by
      have heq : 4 * m + t = 4 * n + 4 * (m - n) + t := by omega
      rw [heq]
      exact grundyNoPass_four_n_add_four_mul_two_le (by omega) (m - n) t (by omega) ht2 ht4
    have hsub2 : grundyWithPass n (4 * m + t - 2) 1 = 3 := by
      rw [show 4 * m + t - 2 = 4 * m + (t - 2) by omega]
      exact hlt2 (t - 2) (by omega)
    have hsub4n : grundyWithPass n (4 * m + t - 4 * n) 1 = 0 := by
      rw [show 4 * m + t - 4 * n = 4 * (m - n) + t by omega]
      exact grundyWithPass_one_four_mul_add_two_le hn (m - n) t
        (by omega) (by omega) ht2 ht4
    have hsub4n2 : grundyWithPass n (4 * m + t - (4 * n + 2)) 1 = 1 := by
      rw [show 4 * m + t - (4 * n + 2) = 4 * (m - n) + (t - 2) by omega]
      exact grundyWithPass_one_four_mul_add_lt_two hn (m - n) (t - 2)
        (by omega) (by omega) (by omega)
    rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega), hnp, hsub2, hsub4n, hsub4n2]
    decide

/-- Second half-period block formula (`t = 0, 1`): for `3 ≤ n` and `n + 2 ≤ m ≤ 2 * n - 1`,
`grundyWithPass n (4 * m + t) 1 = 3`. -/
theorem grundyWithPass_one_case2_lt_two {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : n + 2 ≤ m) (hm2 : m ≤ 2 * n - 1) (ht : t < 2) :
    grundyWithPass n (4 * m + t) 1 = 3 :=
  (grundyWithPass_one_case2_ind hn m hm1 hm2).1 t ht

/-- Second half-period block formula (`t = 2, 3`): for `3 ≤ n` and `n + 2 ≤ m ≤ 2 * n - 1`,
`grundyWithPass n (4 * m + t) 1 = 2`. -/
theorem grundyWithPass_one_case2_two_le {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : n + 2 ≤ m) (hm2 : m ≤ 2 * n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) :
    grundyWithPass n (4 * m + t) 1 = 2 :=
  (grundyWithPass_one_case2_ind hn m hm1 hm2).2 t ht2 ht4

/-- Shifted second half-period block formula: for `3 ≤ n`, `2 ≤ m ≤ n - 1`, and `t < 4`,
`grundyWithPass n (4 * n + 4 * m + t) 1 = if t < 2 then 3 else 2`. -/
theorem grundyWithPass_one_four_n_add_four_mul_add {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 2 ≤ m) (hm2 : m ≤ n - 1) (ht : t < 4) :
    grundyWithPass n (4 * n + 4 * m + t) 1 = if t < 2 then 3 else 2 := by
  have heq : 4 * n + 4 * m + t = 4 * (n + m) + t := by omega
  rw [heq]
  split_ifs with h
  · exact grundyWithPass_one_case2_lt_two hn (n + m) t (by omega) (by omega) h
  · exact grundyWithPass_one_case2_two_le hn (n + m) t (by omega) (by omega) (by omega) ht

/-- Concrete value `grundyWithPass n (8 * n - 2) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_sub_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n - 2) 1 = 2 := by
  rw [show 8 * n - 2 = 4 * (2 * n - 1) + 2 by omega]
  exact grundyWithPass_one_case2_two_le hn (2 * n - 1) 2 (by omega) (le_refl _)
    (by omega) (by omega)

/-- Concrete value `grundyWithPass n (8 * n - 1) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_sub_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n - 1) 1 = 2 := by
  rw [show 8 * n - 1 = 4 * (2 * n - 1) + 3 by omega]
  exact grundyWithPass_one_case2_two_le hn (2 * n - 1) 3 (by omega) (le_refl _)
    (by omega) (by omega)

/-- Segment (`4 * n + 4 .. 8 * n - 1`) equals `wordD ++ wordPow (n - 2) wordE` when `3 ≤ n`. -/
theorem grundyWithPass_one_table2 {n : ℕ} (hn : 3 ≤ n) :
    (List.range (4 * n - 4)).map (fun i ↦ grundyWithPass n (4 * n + 4 + i) 1) =
      wordD ++ wordPow (n - 2) wordE := by
  have hlen : 4 * n - 4 = 4 + 4 * (n - 2) := by omega
  rw [hlen, map_range_add]
  have hD : (List.range 4).map (fun i ↦ grundyWithPass n (4 * n + 4 + i) 1) = wordD := by
    have h4 : List.range 4 = [0, 1, 2, 3] := by decide
    rw [h4, wordD_def]
    simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
    rw [grundyWithPass_one_four_n_add_four hn, grundyWithPass_one_four_n_add_five hn,
      grundyWithPass_one_four_n_add_six hn, grundyWithPass_one_four_n_add_seven hn]
  have hE : (List.range (4 * (n - 2))).map (fun i ↦ grundyWithPass n (4 * n + 4 + (4 + i)) 1) =
      wordPow (n - 2) wordE := by
    refine map_range_wordPow_four (by rw [wordE_def]; decide) fun m hm t ht ↦ ?_
    have heq : 4 * n + 4 + (4 + (4 * m + t)) = 4 * n + 4 * (m + 2) + t := by omega
    rw [heq, grundyWithPass_one_four_n_add_four_mul_add hn (m + 2) t (by omega) (by omega) ht]
    simp only [wordE_def]
    interval_cases t <;> rfl
  rw [hD, hE]

/-! ### 5. Case 3 (`8 * n ≤ x ≤ 8 * n + 11`, Table 3) -/

/-- Concrete value `grundyWithPass n (8 * n) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n) 1 = 3 :=
  (grundyWithPass_eval_8n hn 0 (grundyWithPass_one_eight_n_sub_two hn)
    (grundyWithPass_one_four_n (by omega))
    (grundyWithPass_one_four_n_sub_two (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 1) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 1) 1 = 1 :=
  (grundyWithPass_eval_8n hn 1 (grundyWithPass_one_eight_n_sub_one hn)
    (grundyWithPass_one_four_n_add_one (by omega))
    (grundyWithPass_one_four_n_sub_one (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 2) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 2) 1 = 0 :=
  (grundyWithPass_eval_8n hn 2 (grundyWithPass_one_eight_n hn)
    (grundyWithPass_one_four_n_add_two (by omega))
    (grundyWithPass_one_four_n (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 3) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 3) 1 = 0 :=
  (grundyWithPass_eval_8n hn 3 (grundyWithPass_one_eight_n_add_one hn)
    (grundyWithPass_one_four_n_add_three (by omega))
    (grundyWithPass_one_four_n_add_one (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 4) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_four {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 4) 1 = 1 :=
  (grundyWithPass_eval_8n hn 4 (grundyWithPass_one_eight_n_add_two hn)
    (grundyWithPass_one_four_n_add_four hn)
    (grundyWithPass_one_four_n_add_two (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 5) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_five {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 5) 1 = 1 :=
  (grundyWithPass_eval_8n hn 5 (grundyWithPass_one_eight_n_add_three hn)
    (grundyWithPass_one_four_n_add_five hn)
    (grundyWithPass_one_four_n_add_three (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 6) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_six {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 6) 1 = 3 :=
  (grundyWithPass_eval_8n hn 6 (grundyWithPass_one_eight_n_add_four hn)
    (grundyWithPass_one_four_n_add_six hn)
    (grundyWithPass_one_four_n_add_four hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 7) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_seven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 7) 1 = 0 :=
  (grundyWithPass_eval_8n hn 7 (grundyWithPass_one_eight_n_add_five hn)
    (grundyWithPass_one_four_n_add_seven hn)
    (grundyWithPass_one_four_n_add_five hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 8) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_eight {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 8) 1 = 1 :=
  (grundyWithPass_eval_8n hn 8 (grundyWithPass_one_eight_n_add_six hn)
    (grundyWithPass_one_four_n_add_four_mul_add hn 2 0 (by omega) (by omega) (by omega))
    (grundyWithPass_one_four_n_add_six hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 9) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_nine {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 9) 1 = 1 :=
  (grundyWithPass_eval_8n hn 9 (grundyWithPass_one_eight_n_add_seven hn)
    (grundyWithPass_one_four_n_add_four_mul_add hn 2 1 (by omega) (by omega) (by omega))
    (grundyWithPass_one_four_n_add_seven hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 10) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_ten {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 10) 1 = 0 :=
  (grundyWithPass_eval_8n hn 10 (grundyWithPass_one_eight_n_add_eight hn)
    (grundyWithPass_one_four_n_add_four_mul_add hn 2 2 (by omega) (by omega) (by omega))
    (grundyWithPass_one_four_n_add_four_mul_add hn 2 0 (by omega) (by omega)
      (by omega))).trans (by decide)

/-- Concrete value `grundyWithPass n (8 * n + 11) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_eight_n_add_eleven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (8 * n + 11) 1 = 0 :=
  (grundyWithPass_eval_8n hn 11 (grundyWithPass_one_eight_n_add_nine hn)
    (grundyWithPass_one_four_n_add_four_mul_add hn 2 3 (by omega) (by omega) (by omega))
    (grundyWithPass_one_four_n_add_four_mul_add hn 2 1 (by omega) (by omega)
      (by omega))).trans (by decide)

/-- Block `wordF` (`8 * n .. 8 * n + 7`) matches `grundyWithPass n` when `3 ≤ n`. -/
theorem grundyWithPass_one_wordF {n : ℕ} (hn : 3 ≤ n) :
    (List.range 8).map (fun i ↦ grundyWithPass n (8 * n + i) 1) = wordF := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [h8, wordF_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [grundyWithPass_one_eight_n hn, grundyWithPass_one_eight_n_add_one hn,
    grundyWithPass_one_eight_n_add_two hn, grundyWithPass_one_eight_n_add_three hn,
    grundyWithPass_one_eight_n_add_four hn, grundyWithPass_one_eight_n_add_five hn,
    grundyWithPass_one_eight_n_add_six hn, grundyWithPass_one_eight_n_add_seven hn]

/-- Segment (`8 * n .. 8 * n + 11`) equals `wordF ++ wordB` when `3 ≤ n`. -/
theorem grundyWithPass_one_table3 {n : ℕ} (hn : 3 ≤ n) :
    (List.range 12).map (fun i ↦ grundyWithPass n (8 * n + i) 1) = wordF ++ wordB := by
  have h12 : (12 : ℕ) = 8 + 4 := by rfl
  rw [h12, map_range_add, grundyWithPass_one_wordF hn]
  have h4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [h4, wordB_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [grundyWithPass_one_eight_n_add_eight hn, grundyWithPass_one_eight_n_add_nine hn,
    grundyWithPass_one_eight_n_add_ten hn, grundyWithPass_one_eight_n_add_eleven hn]

/-! ### 6. Case 4 (`8 * n + 12 ≤ x ≤ 12 * n - 1`, Table 3/4) -/

private lemma grundyWithPass_one_case4_ind {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    2 ≤ m → m ≤ n - 1 →
      (∀ t < 2, grundyWithPass n (8 * n + 4 * m + t) 1 = 1) ∧
        (∀ t, 2 ≤ t → t < 4 → grundyWithPass n (8 * n + 4 * m + t) 1 = 0) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmn
    have hlt2 : ∀ t < 2, grundyWithPass n (8 * n + 4 * m + t) 1 = 1 := by
      intro t ht
      rcases eq_or_lt_of_le hm1 with rfl | hm3
      · interval_cases t
        · simpa using grundyWithPass_one_eight_n_add_eight hn
        · simpa using grundyWithPass_one_eight_n_add_nine hn
      · have hnp : grundyNoPass n (8 * n + 4 * m + t) = 0 := by
          have heq : 8 * n + 4 * m + t = 8 * n * 1 + 4 * m + t := by omega
          rw [heq]
          exact grundyNoPass_period_block0 (by omega) 1 m t hmn ht
        have hsub2 : grundyWithPass n (8 * n + 4 * m + t - 2) 1 = 0 := by
          rw [show 8 * n + 4 * m + t - 2 = 8 * n + 4 * (m - 1) + (t + 2) by omega]
          exact (ih (m - 1) (by omega) (by omega) (by omega)).2 (t + 2) (by omega) (by omega)
        have hsub4n : grundyWithPass n (8 * n + 4 * m + t - 4 * n) 1 = 3 := by
          rw [show 8 * n + 4 * m + t - 4 * n = 4 * n + 4 * m + t by omega,
            grundyWithPass_one_four_n_add_four_mul_add hn m t (by omega) hmn (by omega)]
          simp [ht]
        have hsub4n2 : grundyWithPass n (8 * n + 4 * m + t - (4 * n + 2)) 1 = 2 := by
          rw [show 8 * n + 4 * m + t - (4 * n + 2) = 4 * n + 4 * (m - 1) + (t + 2) by omega,
            grundyWithPass_one_four_n_add_four_mul_add hn (m - 1) (t + 2) (by omega)
              (by omega) (by omega)]
          simp [show ¬ t + 2 < 2 by omega]
        rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega),
          hnp, hsub2, hsub4n, hsub4n2]
        decide
    refine ⟨hlt2, fun t ht2 ht4 ↦ ?_⟩
    have hnp : grundyNoPass n (8 * n + 4 * m + t) = 1 := by
      have heq : 8 * n + 4 * m + t = 8 * n * 1 + 4 * m + t := by omega
      rw [heq]
      exact grundyNoPass_period_block1 (by omega) 1 m t hmn ht2 ht4
    have hsub2 : grundyWithPass n (8 * n + 4 * m + t - 2) 1 = 1 := by
      rw [show 8 * n + 4 * m + t - 2 = 8 * n + 4 * m + (t - 2) by omega]
      exact hlt2 (t - 2) (by omega)
    have hsub4n : grundyWithPass n (8 * n + 4 * m + t - 4 * n) 1 = 2 := by
      rw [show 8 * n + 4 * m + t - 4 * n = 4 * n + 4 * m + t by omega,
        grundyWithPass_one_four_n_add_four_mul_add hn m t hm1 hmn ht4]
      simp [show ¬ t < 2 by omega]
    have hsub4n2 : grundyWithPass n (8 * n + 4 * m + t - (4 * n + 2)) 1 = 3 := by
      rw [show 8 * n + 4 * m + t - (4 * n + 2) = 4 * n + 4 * m + (t - 2) by omega,
        grundyWithPass_one_four_n_add_four_mul_add hn m (t - 2) hm1 hmn (by omega)]
      simp [show t - 2 < 2 by omega]
    rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega), hnp, hsub2, hsub4n, hsub4n2]
    decide

/-- Third-quarter block formula (`t = 0, 1`): for `3 ≤ n` and `3 ≤ m ≤ n - 1`,
`grundyWithPass n (8 * n + 4 * m + t) 1 = 1`. -/
theorem grundyWithPass_one_eight_n_add_four_mul_lt_two {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 3 ≤ m) (hm2 : m ≤ n - 1) (ht : t < 2) :
    grundyWithPass n (8 * n + 4 * m + t) 1 = 1 :=
  (grundyWithPass_one_case4_ind hn m (by omega) hm2).1 t ht

/-- Third-quarter block formula (`t = 2, 3`): for `3 ≤ n` and `3 ≤ m ≤ n - 1`,
`grundyWithPass n (8 * n + 4 * m + t) 1 = 0`. -/
theorem grundyWithPass_one_eight_n_add_four_mul_two_le {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 3 ≤ m) (hm2 : m ≤ n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) :
    grundyWithPass n (8 * n + 4 * m + t) 1 = 0 :=
  (grundyWithPass_one_case4_ind hn m (by omega) hm2).2 t ht2 ht4

/-- Unified block formula (`8 * n + 8 .. 12 * n - 1`) for `3 ≤ n`, `2 ≤ m ≤ n - 1`, and
`t < 4`. -/
theorem grundyWithPass_one_eight_n_add_four_mul_add {n : ℕ} (hn : 3 ≤ n) (m t : ℕ)
    (hm1 : 2 ≤ m) (hm2 : m ≤ n - 1) (ht : t < 4) :
    grundyWithPass n (8 * n + 4 * m + t) 1 = if t < 2 then 1 else 0 := by
  split_ifs with h
  · exact (grundyWithPass_one_case4_ind hn m hm1 hm2).1 t h
  · exact (grundyWithPass_one_case4_ind hn m hm1 hm2).2 t (by omega) ht

/-- Concrete value `grundyWithPass n (12 * n - 5) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_sub_five {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n - 5) 1 = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · simpa using grundyWithPass_one_eight_n_add_seven (le_refl 3)
  · rw [show 12 * n - 5 = 8 * n + 4 * (n - 2) + 3 by omega,
      grundyWithPass_one_eight_n_add_four_mul_add hn (n - 2) 3 (by omega) (by omega) (by omega)]
    decide

/-- Concrete value `grundyWithPass n (12 * n - 4) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_sub_four {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n - 4) 1 = 1 := by
  rw [show 12 * n - 4 = 8 * n + 4 * (n - 1) + 0 by omega,
    grundyWithPass_one_eight_n_add_four_mul_add hn (n - 1) 0 (by omega) (le_refl _) (by omega)]
  decide

/-- Concrete value `grundyWithPass n (12 * n - 3) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_sub_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n - 3) 1 = 1 := by
  rw [show 12 * n - 3 = 8 * n + 4 * (n - 1) + 1 by omega,
    grundyWithPass_one_eight_n_add_four_mul_add hn (n - 1) 1 (by omega) (le_refl _) (by omega)]
  decide

/-- Concrete value `grundyWithPass n (12 * n - 2) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_sub_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n - 2) 1 = 0 := by
  rw [show 12 * n - 2 = 8 * n + 4 * (n - 1) + 2 by omega,
    grundyWithPass_one_eight_n_add_four_mul_add hn (n - 1) 2 (by omega) (le_refl _) (by omega)]
  decide

/-- Concrete value `grundyWithPass n (12 * n - 1) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_sub_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n - 1) 1 = 0 := by
  rw [show 12 * n - 1 = 8 * n + 4 * (n - 1) + 3 by omega,
    grundyWithPass_one_eight_n_add_four_mul_add hn (n - 1) 3 (by omega) (le_refl _) (by omega)]
  decide

/-- Positions `8 * n + 8 .. 12 * n - 1` equal `wordPow (n - 2) wordB` when `3 ≤ n`. -/
theorem grundyWithPass_one_wordPow_B_second {n : ℕ} (hn : 3 ≤ n) :
    (List.range (4 * (n - 2))).map (fun i ↦ grundyWithPass n (8 * n + 8 + i) 1) =
      wordPow (n - 2) wordB := by
  refine map_range_wordPow_four (by rw [wordB_def]; decide) fun m hm t ht ↦ ?_
  have heq : 8 * n + 8 + (4 * m + t) = 8 * n + 4 * (m + 2) + t := by omega
  rw [heq, grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) t (by omega) (by omega) ht]
  simp only [wordB_def]
  interval_cases t <;> rfl

/-! ### 7. Case 5 (`12 * n ≤ x ≤ 12 * n + 8`, Tables 4–5) -/

/-- Concrete value `grundyWithPass n (12 * n) 1 = 1` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n) 1 = 1 :=
  (grundyWithPass_eval_12n hn 0 (grundyWithPass_one_twelve_n_sub_two hn)
    (grundyWithPass_one_eight_n hn) (grundyWithPass_one_eight_n_sub_two hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 1) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_one {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 1) 1 = 3 :=
  (grundyWithPass_eval_12n hn 1 (grundyWithPass_one_twelve_n_sub_one hn)
    (grundyWithPass_one_eight_n_add_one hn)
    (grundyWithPass_one_eight_n_sub_one hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 2) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_two {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 2) 1 = 2 :=
  (grundyWithPass_eval_12n hn 2 (grundyWithPass_one_twelve_n hn)
    (grundyWithPass_one_eight_n_add_two hn) (grundyWithPass_one_eight_n hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 3) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_three {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 3) 1 = 2 :=
  (grundyWithPass_eval_12n hn 3 (grundyWithPass_one_twelve_n_add_one hn)
    (grundyWithPass_one_eight_n_add_three hn)
    (grundyWithPass_one_eight_n_add_one hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 4) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_four {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 4) 1 = 3 :=
  (grundyWithPass_eval_12n hn 4 (grundyWithPass_one_twelve_n_add_two hn)
    (grundyWithPass_one_eight_n_add_four hn)
    (grundyWithPass_one_eight_n_add_two hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 5) 1 = 3` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_five {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 5) 1 = 3 :=
  (grundyWithPass_eval_12n hn 5 (grundyWithPass_one_twelve_n_add_three hn)
    (grundyWithPass_one_eight_n_add_five hn)
    (grundyWithPass_one_eight_n_add_three hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 6) 1 = 0` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_six {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 6) 1 = 0 :=
  (grundyWithPass_eval_12n hn 6 (grundyWithPass_one_twelve_n_add_four hn)
    (grundyWithPass_one_eight_n_add_six hn)
    (grundyWithPass_one_eight_n_add_four hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 7) 1 = 2` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_seven {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 7) 1 = 2 :=
  (grundyWithPass_eval_12n hn 7 (grundyWithPass_one_twelve_n_add_five hn)
    (grundyWithPass_one_eight_n_add_seven hn)
    (grundyWithPass_one_eight_n_add_five hn)).trans (by decide)

/-- Concrete value `grundyWithPass n (12 * n + 8) 1 = 4` for `3 ≤ n`. -/
theorem grundyWithPass_one_twelve_n_add_eight {n : ℕ} (hn : 3 ≤ n) :
    grundyWithPass n (12 * n + 8) 1 = 4 :=
  (grundyWithPass_eval_12n hn 8 (grundyWithPass_one_twelve_n_add_six hn)
    (grundyWithPass_one_eight_n_add_eight hn)
    (grundyWithPass_one_eight_n_add_six hn)).trans (by decide)

/-- Boundary segment (`12 * n - 4 .. 12 * n + 3`) equals `[1, 1, 0, 0, 1, 3, 2, 2]` when
`3 ≤ n`. -/
theorem grundyWithPass_one_table4 {n : ℕ} (hn : 3 ≤ n) :
    (List.range 8).map (fun i ↦ grundyWithPass n (12 * n - 4 + i) 1) =
      [1, 1, 0, 0, 1, 3, 2, 2] := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [h8]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [show 12 * n - 4 + 1 = 12 * n - 3 by omega,
    show 12 * n - 4 + 2 = 12 * n - 2 by omega,
    show 12 * n - 4 + 3 = 12 * n - 1 by omega,
    show 12 * n - 4 + 4 = 12 * n by omega,
    show 12 * n - 4 + 5 = 12 * n + 1 by omega,
    show 12 * n - 4 + 6 = 12 * n + 2 by omega,
    show 12 * n - 4 + 7 = 12 * n + 3 by omega]
  rw [grundyWithPass_one_twelve_n_sub_four hn, grundyWithPass_one_twelve_n_sub_three hn,
    grundyWithPass_one_twelve_n_sub_two hn, grundyWithPass_one_twelve_n_sub_one hn,
    grundyWithPass_one_twelve_n hn, grundyWithPass_one_twelve_n_add_one hn,
    grundyWithPass_one_twelve_n_add_two hn, grundyWithPass_one_twelve_n_add_three hn]

/-- Terminal prefix segment (`12 * n + 4 .. 12 * n + 8`) equals `[3, 3, 0, 2, 4]` when `3 ≤ n`. -/
theorem grundyWithPass_one_table5 {n : ℕ} (hn : 3 ≤ n) :
    (List.range 5).map (fun i ↦ grundyWithPass n (12 * n + 4 + i) 1) =
      [3, 3, 0, 2, 4] := by
  have h5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [h5]
  simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
  rw [grundyWithPass_one_twelve_n_add_four hn, grundyWithPass_one_twelve_n_add_five hn,
    grundyWithPass_one_twelve_n_add_six hn, grundyWithPass_one_twelve_n_add_seven hn,
    grundyWithPass_one_twelve_n_add_eight hn]

/-- Block `wordG` (`12 * n .. 12 * n + 8`) matches `grundyWithPass n` when `3 ≤ n`. -/
theorem grundyWithPass_one_wordG {n : ℕ} (hn : 3 ≤ n) :
    (List.range 9).map (fun i ↦ grundyWithPass n (12 * n + i) 1) = wordG := by
  have h9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [h9, wordG_def]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [grundyWithPass_one_twelve_n hn, grundyWithPass_one_twelve_n_add_one hn,
    grundyWithPass_one_twelve_n_add_two hn, grundyWithPass_one_twelve_n_add_three hn,
    grundyWithPass_one_twelve_n_add_four hn, grundyWithPass_one_twelve_n_add_five hn,
    grundyWithPass_one_twelve_n_add_six hn, grundyWithPass_one_twelve_n_add_seven hn,
    grundyWithPass_one_twelve_n_add_eight hn]

/-! ### 8. Repaired pre-periodic pattern theorem and pointwise lookup -/

/-- For `3 ≤ n`, the initial Grundy sequence `k = 0 .. 12 * n + 8` of `subtractionNimPass n`
with pass available equals `initialPatternWord n` (`A B^{n-1} C D E^{n-2} F B^{n-2} G`). -/
theorem initialPattern_eq {n : ℕ} (hn : 3 ≤ n) :
    (List.range (12 * n + 9)).map (fun k ↦ grundyWithPass n k 1) = initialPatternWord n := by
  have hlen :
      12 * n + 9 = (4 * n + 4) + (4 * n - 4) + 8 + 4 * (n - 2) + 9 := by omega
  rw [hlen, map_range_add, map_range_add, map_range_add, map_range_add]
  have ha1 : 4 * n + 4 + (4 * n - 4) = 8 * n := by omega
  have ha2 : 8 * n + 8 + 4 * (n - 2) = 12 * n := by omega
  rw [ha1, ha2, grundyWithPass_one_table1 hn, grundyWithPass_one_table2 hn,
    grundyWithPass_one_wordF hn, grundyWithPass_one_wordPow_B_second hn,
    grundyWithPass_one_wordG hn, initialPatternWord_def]
  simp only [List.append_assoc]

/-- Pointwise indexing into `initialPatternWord n` for all `x < 12 * n + 9` when `3 ≤ n`. -/
theorem grundyWithPass_eq_getElem_initialPatternWord {n : ℕ} (hn : 3 ≤ n) {x : ℕ}
    (hx : x < 12 * n + 9) :
    grundyWithPass n x 1 =
      (initialPatternWord n)[x]'(by rw [length_initialPatternWord hn]; exact hx) :=
  (map_range_eq_iff (length_initialPatternWord hn)).mp (initialPattern_eq hn) x hx

end Papers.arxiv_2605_14321
