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

public import Papers.arxiv_2605_14321.PassPeriodicBlocks

/-!
# Subtraction Nim with a Pass: Periodicity Theorem and Loop Shift

This module formalizes Theorems `\label{periodicth}` and
`\label{12n912n10}` in Section 3 of *A Subtraction Nim with a Pass* (`arXiv:2605.14321`) inside
`namespace Papers.arxiv_2605_14321`, establishing that `grundyWithPass n · 1` matches
`periodicPatternWord n` (`P^{n-2} Q R Q^{n-2} P S`) on `[12 * n + 9, 20 * n + 8]` and is
`8 * n`-periodic from `12 * n + 9` onward for every `3 ≤ n`.

## Main declarations

- Theorem `\label{periodicth}`: `periodicPattern_first`,
  `grundyWithPass_eq_getElem_periodicPatternWord`
- Overlap and Theorem `\label{12n912n10}`: `grundyWithPass_overlap_eight_n_add_seven`,
  `grundyWithPass_periodic`, `grundyWithPass_add_eight_n_mul`, `periodicPattern_shift`

## Source correspondence

- `subtraction.tex` (Section 3, L902–1105):
  - Theorem `\label{periodicth}` & Eq. `\label{periodpattern}` (L902–1069):
    `periodicPattern_first`, `grundyWithPass_eq_getElem_periodicPatternWord`.
  - Theorem `\label{12n912n10}` (L1072–1105): `grundyWithPass_overlap_eight_n_add_seven`,
    `grundyWithPass_periodic`, `grundyWithPass_add_eight_n_mul`, `periodicPattern_shift`.

## Formalization Notes

- None for these theorem statements: both Theorem `\label{periodicth}` and Theorem
  `\label{12n912n10}` hold universally for all `3 ≤ n`.
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. First periodic block theorem -/

/-- For `3 ≤ n`, the first `8 * n` periodic values (`12 * n + 9 .. 20 * n + 8`) equal
`periodicPatternWord n` (`P^{n-2} Q R Q^{n-2} P S`). -/
theorem periodicPattern_first {n : ℕ} (hn : 3 ≤ n) :
    (List.range (8 * n)).map (fun i ↦ grundyWithPass n (12 * n + 9 + i) 1) =
      periodicPatternWord n := by
  have hlen : 8 * n = 4 * (n - 2) + 4 + 4 + 4 * (n - 2) + 4 + 4 := by omega
  rw [hlen, map_range_add, map_range_add, map_range_add, map_range_add, map_range_add]
  have h4 : List.range 4 = [0, 1, 2, 3] := by decide
  have hQ : (List.range 4).map (fun i ↦ grundyWithPass n (16 * n + 1 + i) 1) = wordQ := by
    rw [h4, wordQ_def]
    simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
    rw [grundyWithPass_one_sixteen_n_add_one hn, grundyWithPass_one_sixteen_n_add_two hn,
      grundyWithPass_one_sixteen_n_add_three hn, grundyWithPass_one_sixteen_n_add_four hn]
  have hR : (List.range 4).map (fun i ↦ grundyWithPass n (16 * n + 5 + i) 1) = wordR := by
    rw [h4, wordR_def]
    simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
    rw [grundyWithPass_one_sixteen_n_add_five hn, grundyWithPass_one_sixteen_n_add_six hn,
      grundyWithPass_one_sixteen_n_add_seven hn, grundyWithPass_one_sixteen_n_add_eight hn]
  have hP2 : (List.range 4).map (fun i ↦ grundyWithPass n (20 * n + 1 + i) 1) = wordP := by
    rw [h4, wordP_def]
    simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
    rw [grundyWithPass_one_twenty_n_add_one hn, grundyWithPass_one_twenty_n_add_two hn,
      grundyWithPass_one_twenty_n_add_three hn, grundyWithPass_one_twenty_n_add_four hn]
  have hS : (List.range 4).map (fun i ↦ grundyWithPass n (20 * n + 5 + i) 1) = wordS := by
    rw [h4, wordS_def]
    simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.add_assoc]
    rw [grundyWithPass_one_twenty_n_add_five hn, grundyWithPass_one_twenty_n_add_six hn,
      grundyWithPass_one_twenty_n_add_seven hn, grundyWithPass_one_twenty_n_add_eight hn]
  have h0 : (List.range (4 * (n - 2))).map (fun i ↦ grundyWithPass n (12 * n + 9 + i) 1) =
      wordPow (n - 2) wordP := grundyWithPass_one_wordPow_P hn
  have ha1' : (List.range 4).map
      (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + i)) 1) = wordQ := by
    have hfun : (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + i)) 1) =
        (fun i ↦ grundyWithPass n (16 * n + 1 + i) 1) := by
      ext i; rw [show 12 * n + 9 + (4 * (n - 2) + i) = 16 * n + 1 + i by omega]
    rw [hfun, hQ]
  have ha2' : (List.range 4).map
      (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + 4 + i)) 1) = wordR := by
    have hfun : (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + 4 + i)) 1) =
        (fun i ↦ grundyWithPass n (16 * n + 5 + i) 1) := by
      ext i; rw [show 12 * n + 9 + (4 * (n - 2) + 4 + i) = 16 * n + 5 + i by omega]
    rw [hfun, hR]
  have h3 : (List.range (4 * (n - 2))).map
      (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + 4 + 4 + i)) 1) =
      wordPow (n - 2) wordQ := by
    have hfun : (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + 4 + 4 + i)) 1) =
        (fun i ↦ grundyWithPass n (16 * n + 9 + i) 1) := by
      ext i; rw [show 12 * n + 9 + (4 * (n - 2) + 4 + 4 + i) = 16 * n + 9 + i by omega]
    rw [hfun, grundyWithPass_one_wordPow_Q hn]
  have ha4' : (List.range 4).map
      (fun i ↦ grundyWithPass n (12 * n + 9 + (4 * (n - 2) + 4 + 4 + 4 * (n - 2) + i)) 1) =
      wordP := by
    have hfun : (fun i ↦ grundyWithPass n
        (12 * n + 9 + (4 * (n - 2) + 4 + 4 + 4 * (n - 2) + i)) 1) =
        (fun i ↦ grundyWithPass n (20 * n + 1 + i) 1) := by
      ext i
      rw [show 12 * n + 9 + (4 * (n - 2) + 4 + 4 + 4 * (n - 2) + i) = 20 * n + 1 + i by omega]
    rw [hfun, hP2]
  have ha5' : (List.range 4).map
      (fun i ↦ grundyWithPass n
        (12 * n + 9 + (4 * (n - 2) + 4 + 4 + 4 * (n - 2) + 4 + i)) 1) = wordS := by
    have hfun : (fun i ↦ grundyWithPass n
        (12 * n + 9 + (4 * (n - 2) + 4 + 4 + 4 * (n - 2) + 4 + i)) 1) =
        (fun i ↦ grundyWithPass n (20 * n + 5 + i) 1) := by
      ext i
      rw [show 12 * n + 9 + (4 * (n - 2) + 4 + 4 + 4 * (n - 2) + 4 + i) = 20 * n + 5 + i by omega]
    rw [hfun, hS]
  rw [h0, ha1', ha2', h3, ha4', ha5', periodicPatternWord_def]

/-- Pointwise indexing into `periodicPatternWord n` on `12 * n + 9 .. 20 * n + 8` for `3 ≤ n`. -/
theorem grundyWithPass_eq_getElem_periodicPatternWord {n : ℕ} (hn : 3 ≤ n) {i : ℕ}
    (hi : i < 8 * n) :
    grundyWithPass n (12 * n + 9 + i) 1 =
      (periodicPatternWord n)[i]'(by rw [length_periodicPatternWord hn]; exact hi) :=
  (map_range_eq_iff (length_periodicPatternWord hn)).mp (periodicPattern_first hn) i hi

/-! ### 2. Overlap agreement and periodicity from `12 * n + 9` onward -/

private lemma grundyWithPass_one_B2 (n : ℕ) (hn : 3 ≤ n) (m t : ℕ) (hm : m < n - 2)
    (ht : t < 4) :
    grundyWithPass n (8 * n + 9 + 4 * m + t) 1 =
      wordQ[t]'(by rw [wordQ_def]; simp; omega) := by
  interval_cases t
  · rw [show 8 * n + 9 + 4 * m + 0 = 8 * n + 4 * (m + 2) + 1 by omega,
      grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 1 (by omega) (by omega) (by omega)]
    simp [wordQ_def]
  · rw [show 8 * n + 9 + 4 * m + 1 = 8 * n + 4 * (m + 2) + 2 by omega,
      grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 2 (by omega) (by omega) (by omega)]
    simp [wordQ_def]
  · rw [show 8 * n + 9 + 4 * m + 2 = 8 * n + 4 * (m + 2) + 3 by omega,
      grundyWithPass_one_eight_n_add_four_mul_add hn (m + 2) 3 (by omega) (by omega) (by omega)]
    simp [wordQ_def]
  · rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with hm3 | hmlt
    · rw [hm3, show 8 * n + 9 + 4 * (n - 3) + 3 = 12 * n by omega,
        grundyWithPass_one_twelve_n hn]
      simp [wordQ_def]
    · rw [show 8 * n + 9 + 4 * m + 3 = 8 * n + 4 * (m + 3) + 0 by omega,
        grundyWithPass_one_eight_n_add_four_mul_add hn (m + 3) 0 (by omega) (by omega) (by omega)]
      simp [wordQ_def]

/-- Overlap agreement prior to the jump at `12 * n + 8`: for `3 ≤ n` and
`8 * n + 7 ≤ x ≤ 12 * n + 7`, `grundyWithPass n (x + 8 * n) 1 = grundyWithPass n x 1`. -/
theorem grundyWithPass_overlap_eight_n_add_seven {n : ℕ} (hn : 3 ≤ n) {x : ℕ}
    (hx1 : 8 * n + 7 ≤ x) (hx2 : x ≤ 12 * n + 7) :
    grundyWithPass n (x + 8 * n) 1 = grundyWithPass n x 1 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt7
  · rw [show 8 * n + 7 + 8 * n = 16 * n + 7 by omega,
      grundyWithPass_one_sixteen_n_add_seven hn, grundyWithPass_one_eight_n_add_seven hn]
  · rcases eq_or_lt_of_le (show 8 * n + 8 ≤ x by omega) with rfl | hx_gt8
    · rw [show 8 * n + 8 + 8 * n = 16 * n + 8 by omega,
        grundyWithPass_one_sixteen_n_add_eight hn, grundyWithPass_one_eight_n_add_eight hn]
    · rcases le_or_gt x (12 * n) with hx_le12n | hx_gt12n
      · let d := x - (8 * n + 9)
        let m := d / 4
        let t := d % 4
        have hm : m < n - 2 := by omega
        have ht : t < 4 := Nat.mod_lt d (by omega)
        have hdx : x = 8 * n + 9 + 4 * m + t := by omega
        have hR : grundyWithPass n (x + 8 * n) 1 =
            wordQ[t]'(by rw [wordQ_def]; simp; omega) := by
          rw [show x + 8 * n = 16 * n + 9 + 4 * m + t by omega]
          exact grundyWithPass_one_wordPow_Q_elem hn hm ht
        have hL : grundyWithPass n x 1 = wordQ[t]'(by rw [wordQ_def]; simp; omega) := by
          rw [hdx]
          exact grundyWithPass_one_B2 n hn m t hm ht
        exact hR.trans hL.symm
      · obtain ⟨r, hr1, hr7, rfl⟩ : ∃ r, 1 ≤ r ∧ r ≤ 7 ∧ x = 12 * n + r :=
          ⟨x - 12 * n, by omega, by omega, by omega⟩
        interval_cases r
        · rw [show 12 * n + 1 + 8 * n = 20 * n + 1 by omega,
            grundyWithPass_one_twenty_n_add_one hn, grundyWithPass_one_twelve_n_add_one hn]
        · rw [show 12 * n + 2 + 8 * n = 20 * n + 2 by omega,
            grundyWithPass_one_twenty_n_add_two hn, grundyWithPass_one_twelve_n_add_two hn]
        · rw [show 12 * n + 3 + 8 * n = 20 * n + 3 by omega,
            grundyWithPass_one_twenty_n_add_three hn, grundyWithPass_one_twelve_n_add_three hn]
        · rw [show 12 * n + 4 + 8 * n = 20 * n + 4 by omega,
            grundyWithPass_one_twenty_n_add_four hn, grundyWithPass_one_twelve_n_add_four hn]
        · rw [show 12 * n + 5 + 8 * n = 20 * n + 5 by omega,
            grundyWithPass_one_twenty_n_add_five hn, grundyWithPass_one_twelve_n_add_five hn]
        · rw [show 12 * n + 6 + 8 * n = 20 * n + 6 by omega,
            grundyWithPass_one_twenty_n_add_six hn, grundyWithPass_one_twelve_n_add_six hn]
        · rw [show 12 * n + 7 + 8 * n = 20 * n + 7 by omega,
            grundyWithPass_one_twenty_n_add_seven hn, grundyWithPass_one_twelve_n_add_seven hn]

/-- Pure `8 * n`-periodicity for `grundyWithPass n · 1` on `12 * n + 9 ≤ x` when `3 ≤ n`. -/
theorem grundyWithPass_periodic {n : ℕ} (hn : 3 ≤ n) {x : ℕ} (hx : 12 * n + 9 ≤ x) :
    grundyWithPass n (x + 8 * n) 1 = grundyWithPass n x 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h1 : x = 12 * n + 10
    · subst h1
      rw [grundyWithPass_one_twelve_n_add_ten hn,
        show 12 * n + 10 + 8 * n = 20 * n + 10 by omega,
        grundyWithPass_one_four_n_add_two_le (by omega) (by omega),
        show 20 * n + 10 = (12 * n + 10) + 8 * n by omega,
        grundyNoPass_periodic (by omega) (12 * n + 10),
        show grundyNoPass n (12 * n + 10) = 3 by
          rw [grundyNoPass_twelve_n_add (by omega) (by omega)]; decide,
        show (12 * n + 10) + 8 * n - 2 = 20 * n + 8 by omega,
        show (12 * n + 10) + 8 * n - 4 * n = 16 * n + 10 by omega,
        show (12 * n + 10) + 8 * n - (4 * n + 2) = 16 * n + 8 by omega,
        grundyWithPass_one_twenty_n_add_eight hn, grundyWithPass_one_sixteen_n_add_ten hn,
        grundyWithPass_one_sixteen_n_add_eight hn]
      decide
    · by_cases h2 : x = 16 * n + 8
      · subst h2
        have hih : grundyWithPass n (24 * n + 6) 1 = 2 := by
          rw [show 24 * n + 6 = (16 * n + 6) + 8 * n by omega,
            ih (16 * n + 6) (by omega) (by omega), grundyWithPass_one_sixteen_n_add_six hn]
        rw [grundyWithPass_one_sixteen_n_add_eight hn,
          show 16 * n + 8 + 8 * n = 24 * n + 8 by omega,
          grundyWithPass_one_four_n_add_two_le (by omega) (by omega),
          show 24 * n + 8 = (16 * n + 8) + 8 * n by omega,
          grundyNoPass_periodic (by omega) (16 * n + 8),
          show grundyNoPass n (16 * n + 8) = 0 by
            rw [grundyNoPass_sixteen_n_add (by omega) (by omega)]; decide,
          show (16 * n + 8) + 8 * n - 2 = 24 * n + 6 by omega,
          show (16 * n + 8) + 8 * n - 4 * n = 20 * n + 8 by omega,
          show (16 * n + 8) + 8 * n - (4 * n + 2) = 20 * n + 6 by omega,
          hih, grundyWithPass_one_twenty_n_add_eight hn, grundyWithPass_one_twenty_n_add_six hn]
        decide
      · by_cases h3 : x = 16 * n + 10
        · subst h3
          have hih1 : grundyWithPass n (24 * n + 8) 1 = 1 := by
            rw [show 24 * n + 8 = (16 * n + 8) + 8 * n by omega,
              ih (16 * n + 8) (by omega) (by omega), grundyWithPass_one_sixteen_n_add_eight hn]
          have hih2 : grundyWithPass n (20 * n + 10) 1 = 2 := by
            rw [show 20 * n + 10 = (12 * n + 10) + 8 * n by omega,
              ih (12 * n + 10) (by omega) (by omega), grundyWithPass_one_twelve_n_add_ten hn]
          rw [grundyWithPass_one_sixteen_n_add_ten hn,
            show 16 * n + 10 + 8 * n = 24 * n + 10 by omega,
            grundyWithPass_one_four_n_add_two_le (by omega) (by omega),
            show 24 * n + 10 = (16 * n + 10) + 8 * n by omega,
            grundyNoPass_periodic (by omega) (16 * n + 10),
            show grundyNoPass n (16 * n + 10) = 1 by
              rw [grundyNoPass_sixteen_n_add (by omega) (by omega)]; decide,
            show (16 * n + 10) + 8 * n - 2 = 24 * n + 8 by omega,
            show (16 * n + 10) + 8 * n - 4 * n = 20 * n + 10 by omega,
            show (16 * n + 10) + 8 * n - (4 * n + 2) = 20 * n + 8 by omega,
            hih1, hih2, grundyWithPass_one_twenty_n_add_eight hn]
          decide
        · have hstep : ∀ y, 8 * n + 7 ≤ y → y < x → y ≠ 12 * n + 8 →
              grundyWithPass n (y + 8 * n) 1 = grundyWithPass n y 1 := by
            intro y hy1 hy2 hy3
            rcases le_or_gt y (12 * n + 7) with hle | hgt
            · exact grundyWithPass_overlap_eight_n_add_seven hn hy1 hle
            · exact ih y hy2 (by omega)
          conv_lhs => rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
          conv_rhs => rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
          rw [grundyNoPass_periodic (by omega) x,
            show x + 8 * n - 2 = (x - 2) + 8 * n by omega,
            show x + 8 * n - 4 * n = (x - 4 * n) + 8 * n by omega,
            show x + 8 * n - (4 * n + 2) = (x - (4 * n + 2)) + 8 * n by omega,
            hstep (x - 2) (by omega) (by omega) (by omega),
            hstep (x - 4 * n) (by omega) (by omega) (by omega),
            hstep (x - (4 * n + 2)) (by omega) (by omega) (by omega)]

/-- Right-shift periodicity by any multiple `8 * n * t` for `12 * n + 9 ≤ x` when `3 ≤ n`. -/
theorem grundyWithPass_add_eight_n_mul {n : ℕ} (hn : 3 ≤ n) {x : ℕ} (hx : 12 * n + 9 ≤ x)
    (t : ℕ) : grundyWithPass n (x + 8 * n * t) 1 = grundyWithPass n x 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show x + 8 * n * (t + 1) = (x + 8 * n * t) + 8 * n by ring,
      grundyWithPass_periodic hn (by omega), ih]

/-- For `3 ≤ n` and any `t : ℕ`, the `t`-th periodic block of length `8 * n` starting at
`12 * n + 9 + 8 * n * t` equals `periodicPatternWord n`. -/
theorem periodicPattern_shift {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    (List.range (8 * n)).map (fun i ↦ grundyWithPass n (12 * n + 9 + 8 * n * t + i) 1) =
      periodicPatternWord n := by
  have hfun : (fun i ↦ grundyWithPass n (12 * n + 9 + 8 * n * t + i) 1) =
      (fun i ↦ grundyWithPass n (12 * n + 9 + i) 1) := by
    ext i
    rw [show 12 * n + 9 + 8 * n * t + i = (12 * n + 9 + i) + 8 * n * t by omega]
    exact grundyWithPass_add_eight_n_mul hn (by omega) t
  rw [hfun, periodicPattern_first hn]

end Papers.arxiv_2605_14321
