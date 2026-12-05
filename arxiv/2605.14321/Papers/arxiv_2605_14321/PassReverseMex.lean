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

public import Papers.arxiv_2605_14321.PassPeriodic

/-!
# Subtraction Nim with a Pass: Tail Recurrence and Reverse-Mex

This module formalizes the pass-free three-term recurrence, the tail
reverse-mex theorem, and a joint non-vacuity witness
from Section 3 of *A Subtraction Nim with a Pass* (`arXiv:2605.14321`) inside
`namespace Papers.arxiv_2605_14321`.

## Main declarations

- Equation `\label{calgrundy2}`: `grundyWithPass_tail_eq_three_mex`
- Theorem `\label{inversemex}`: `grundyWithPass_reverseMexFrom`,
  `isReverseMexFrom_grundyWithPass`
- Joint witness: `main_theorems_nonvacuity_witness`

## Source correspondence

- `subtraction.tex` (Section 3, L513–528, L1107–1274):
  - Eq. `\label{calgrundy2}` (L515): `grundyWithPass_tail_eq_three_mex`.
  - Theorem `\label{inversemex}` & Eq. `\label{calgrundy3}` (L519, L523–528, L1109–1273):
    `grundyWithPass_reverseMexFrom`, `isReverseMexFrom_grundyWithPass`.

## Formalization Notes

- None for these theorem statements: Eq. `\label{calgrundy2}` and Theorem `\label{inversemex}`
  hold universally for all `3 ≤ n` and `12 * n + 9 ≤ x`.
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. Three-term backward mex on the periodic tail -/

private lemma mex_eq_insert_elim {a b c d : ℕ}
    (h : a = b ∨ a = c ∨ a = d ∨ (insert a ({b, c, d} : Finset ℕ)).mex < a) :
    (insert a ({b, c, d} : Finset ℕ)).mex = ({b, c, d} : Finset ℕ).mex := by
  symm
  rw [Finset.mex_eq_iff]
  refine ⟨fun hmem ↦ Finset.mex_notMem _ (Finset.mem_insert_of_mem hmem), fun k hk ↦ ?_⟩
  rcases Finset.mem_insert.mp (Finset.of_lt_mex hk) with rfl | hk'
  · rcases h with rfl | rfl | rfl | hlt <;> [simp; simp; simp; omega]
  · exact hk'

private lemma three_mex_init_P (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 12 * n + 9 ≤ x) (hx2 : x ≤ 16 * n) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x - 2) 1, grundyWithPass n (x - 4 * n) 1,
        grundyWithPass n (x - (4 * n + 2)) 1} : Finset ℕ).mex := by
  rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
  refine mex_eq_insert_elim ?_
  rw [← grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
  let d := x - (12 * n + 9)
  let m := d / 4
  let t := d % 4
  have hm : m < n - 2 := by omega
  have ht : t < 4 := Nat.mod_lt d (by omega)
  have hdx : x = 12 * n + 9 + 4 * m + t := by omega
  interval_cases t
  · refine .inl ?_
    rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with hm3 | hmlt
    · rw [hdx, hm3, show 12 * n + 9 + 4 * (n - 3) + 0 = 12 * n + (9 + 4 * (n - 3)) by omega,
        grundyNoPass_twelve_n_add (by omega) (by omega),
        show 12 * n + (9 + 4 * (n - 3)) - 2 = 12 * n + 9 + 4 * (n - 3) - 2 by omega]
      rcases Nat.eq_zero_or_pos (n - 3) with hn3 | hn4
      · have hn_eq : n = 3 := by omega
        subst hn_eq
        simp [grundyWithPass_one_twelve_n_add_seven (le_refl 3)]
      · rw [show 12 * n + 9 + 4 * (n - 3) - 2 = 12 * n + 9 + 4 * (n - 4) + 2 by omega,
          grundyWithPass_one_wordPow_P_elem hn (by omega : n - 4 < n - 2) (by omega : 2 < 4)]
        simp [wordP_def]
    · rw [hdx, show 12 * n + 9 + 4 * m + 0 = 12 * n + (9 + 4 * m) by omega,
        grundyNoPass_twelve_n_add (by omega) (by omega)]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0]
        simp [grundyWithPass_one_twelve_n_add_seven hn]
      · rw [show 12 * n + (9 + 4 * m) - 2 = 12 * n + 9 + 4 * (m - 1) + 2 by omega,
          grundyWithPass_one_wordPow_P_elem hn (by omega : m - 1 < n - 2) (by omega : 2 < 4)]
        simp [wordP_def]
  · refine .inr (.inr (.inr ?_))
    rw [hdx, grundyWithPass_one_wordPow_P_elem hn hm (by omega : 1 < 4),
      show 12 * n + 9 + 4 * m + 1 = 12 * n + (10 + 4 * m) by omega,
      grundyNoPass_twelve_n_add (by omega) (by omega)]
    simp [wordP_def]
  · refine .inr (.inr (.inr ?_))
    rw [hdx, grundyWithPass_one_wordPow_P_elem hn hm (by omega : 2 < 4),
      show 12 * n + 9 + 4 * m + 2 = 12 * n + (11 + 4 * m) by omega,
      grundyNoPass_twelve_n_add (by omega) (by omega)]
    simp [wordP_def]
  · rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with hm3 | hmlt
    · refine .inr (.inr (.inl ?_))
      rw [hdx, hm3, show 12 * n + 9 + 4 * (n - 3) + 3 = 16 * n + 0 by omega,
        grundyNoPass_sixteen_n_add (by omega) (by omega),
        show 16 * n + 0 - (4 * n + 2) = 12 * n - 2 by omega,
        grundyWithPass_one_twelve_n_sub_two hn]
      decide
    · refine .inl ?_
      rw [hdx, show 12 * n + 9 + 4 * m + 3 = 12 * n + (12 + 4 * m) by omega,
        grundyNoPass_twelve_n_add (by omega) (by omega),
        show 12 * n + (12 + 4 * m) - 2 = 12 * n + 9 + 4 * m + 1 by omega,
        grundyWithPass_one_wordPow_P_elem hn hm (by omega : 1 < 4)]
      simp [wordP_def]

private lemma three_mex_init_Q (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 16 * n + 9 ≤ x) (hx2 : x ≤ 20 * n) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x - 2) 1, grundyWithPass n (x - 4 * n) 1,
        grundyWithPass n (x - (4 * n + 2)) 1} : Finset ℕ).mex := by
  rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
  refine mex_eq_insert_elim ?_
  rw [← grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
  let d := x - (16 * n + 9)
  let m := d / 4
  let t := d % 4
  have hm : m < n - 2 := by omega
  have ht : t < 4 := Nat.mod_lt d (by omega)
  have hdx : x = 16 * n + 9 + 4 * m + t := by omega
  interval_cases t
  · refine .inl ?_
    rw [hdx, show 16 * n + 9 + 4 * m + 0 = 16 * n + (9 + 4 * m) by omega,
      grundyNoPass_sixteen_n_add (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0]
      simp [grundyWithPass_one_sixteen_n_add_seven hn]
    · rw [show 16 * n + (9 + 4 * m) - 2 = 16 * n + 9 + 4 * (m - 1) + 2 by omega,
        grundyWithPass_one_wordPow_Q_elem hn (by omega : m - 1 < n - 2) (by omega : 2 < 4)]
      simp [wordQ_def]
  · refine .inr (.inr (.inr ?_))
    rw [hdx, grundyWithPass_one_wordPow_Q_elem hn hm (by omega : 1 < 4),
      show 16 * n + 9 + 4 * m + 1 = 16 * n + (10 + 4 * m) by omega,
      grundyNoPass_sixteen_n_add (by omega) (by omega)]
    simp [wordQ_def]
  · refine .inr (.inr (.inr ?_))
    rw [hdx, grundyWithPass_one_wordPow_Q_elem hn hm (by omega : 2 < 4),
      show 16 * n + 9 + 4 * m + 2 = 16 * n + (11 + 4 * m) by omega,
      grundyNoPass_sixteen_n_add (by omega) (by omega)]
    simp [wordQ_def]
  · rcases eq_or_lt_of_le (show m ≤ n - 3 by omega) with hm3 | hmlt
    · refine .inr (.inr (.inl ?_))
      rw [hdx, hm3, show 16 * n + 9 + 4 * (n - 3) + 3 = 20 * n + 0 by omega,
        grundyNoPass_twenty_n_add (by omega) (by omega),
        show 20 * n + 0 - (4 * n + 2) = 16 * n - 2 by omega,
        grundyWithPass_one_sixteen_n_sub_two hn]
      decide
    · refine .inl ?_
      rw [hdx, show 16 * n + 9 + 4 * m + 3 = 16 * n + (12 + 4 * m) by omega,
        grundyNoPass_sixteen_n_add (by omega) (by omega),
        show 16 * n + (12 + 4 * m) - 2 = 16 * n + 9 + 4 * m + 1 by omega,
        grundyWithPass_one_wordPow_Q_elem hn hm (by omega : 1 < 4)]
      simp [wordQ_def]

private lemma grundyWithPass_three_mex_init (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 12 * n + 9 ≤ x) (hx2 : x ≤ 20 * n + 8) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x - 2) 1, grundyWithPass n (x - 4 * n) 1,
        grundyWithPass n (x - (4 * n + 2)) 1} : Finset ℕ).mex := by
  rcases le_or_gt x (16 * n) with hx16 | hx16
  · exact three_mex_init_P n hn x hx1 hx16
  · rcases le_or_gt x (16 * n + 8) with hx168 | hx168
    · rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
      refine mex_eq_insert_elim ?_
      rw [← grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
      obtain ⟨r, hr1, hr8, rfl⟩ : ∃ r, 1 ≤ r ∧ r ≤ 8 ∧ x = 16 * n + r :=
        ⟨x - 16 * n, by omega, by omega, by omega⟩
      interval_cases r
      · refine .inr (.inr (.inl ?_))
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          show 16 * n + 1 - (4 * n + 2) = 12 * n - 1 by omega,
          grundyWithPass_one_twelve_n_sub_one hn]
        decide
      · refine .inr (.inr (.inr ?_))
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          grundyWithPass_one_sixteen_n_add_two hn]
        decide
      · refine .inr (.inr (.inr ?_))
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          grundyWithPass_one_sixteen_n_add_three hn]
        decide
      · refine .inl ?_
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          show 16 * n + 4 - 2 = 16 * n + 2 by omega,
          grundyWithPass_one_sixteen_n_add_two hn]
        decide
      · refine .inl ?_
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          show 16 * n + 5 - 2 = 16 * n + 3 by omega,
          grundyWithPass_one_sixteen_n_add_three hn]
        decide
      · refine .inl ?_
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          show 16 * n + 6 - 2 = 16 * n + 4 by omega,
          grundyWithPass_one_sixteen_n_add_four hn]
        decide
      · refine .inr (.inr (.inr ?_))
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          grundyWithPass_one_sixteen_n_add_seven hn]
        decide
      · refine .inr (.inr (.inl ?_))
        rw [grundyNoPass_sixteen_n_add (by omega) (by omega),
          show 16 * n + 8 - (4 * n + 2) = 12 * n + 6 by omega,
          grundyWithPass_one_twelve_n_add_six hn]
        decide
    · rcases le_or_gt x (20 * n) with hx20 | hx20
      · exact three_mex_init_Q n hn x hx168 hx20
      · rw [grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
        refine mex_eq_insert_elim ?_
        rw [← grundyWithPass_one_four_n_add_two_le (by omega) (by omega)]
        obtain ⟨r, hr1, hr8, rfl⟩ : ∃ r, 1 ≤ r ∧ r ≤ 8 ∧ x = 20 * n + r :=
          ⟨x - 20 * n, by omega, by omega, by omega⟩
        interval_cases r
        · refine .inr (.inr (.inl ?_))
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            show 20 * n + 1 - (4 * n + 2) = 16 * n - 1 by omega,
            grundyWithPass_one_sixteen_n_sub_one hn]
          decide
        · refine .inr (.inr (.inr ?_))
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            grundyWithPass_one_twenty_n_add_two hn]
          decide
        · refine .inr (.inr (.inr ?_))
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            grundyWithPass_one_twenty_n_add_three hn]
          decide
        · refine .inl ?_
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            show 20 * n + 4 - 2 = 20 * n + 2 by omega,
            grundyWithPass_one_twenty_n_add_two hn]
          decide
        · refine .inl ?_
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            show 20 * n + 5 - 2 = 20 * n + 3 by omega,
            grundyWithPass_one_twenty_n_add_three hn]
          decide
        · refine .inr (.inr (.inr ?_))
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            grundyWithPass_one_twenty_n_add_six hn]
          decide
        · refine .inr (.inr (.inr ?_))
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            grundyWithPass_one_twenty_n_add_seven hn]
          decide
        · refine .inr (.inr (.inl ?_))
          rw [grundyNoPass_twenty_n_add (by omega) (by omega),
            show 20 * n + 8 - (4 * n + 2) = 16 * n + 6 by omega,
            grundyWithPass_one_sixteen_n_add_six hn]
          decide

/-- Three-term backward-mex recurrence for `grundyWithPass n x 1` on `12 * n + 9 ≤ x` when
`3 ≤ n`. -/
theorem grundyWithPass_tail_eq_three_mex {n : ℕ} (hn : 3 ≤ n) {x : ℕ} (hx : 12 * n + 9 ≤ x) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x - 2) 1, grundyWithPass n (x - 4 * n) 1,
        grundyWithPass n (x - (4 * n + 2)) 1} : Finset ℕ).mex := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases le_or_gt x (20 * n + 8) with hle | hgt
    · exact grundyWithPass_three_mex_init n hn x hx hle
    · let y := x - 8 * n
      have hy_ge : 12 * n + 9 ≤ y := by omega
      have hxy : x = y + 8 * n := by omega
      by_cases hy1 : y = 12 * n + 10
      · have hx' : x = 20 * n + 10 := by omega
        subst hx'
        rw [show 20 * n + 10 = (12 * n + 10) + 8 * n by omega,
          grundyWithPass_periodic hn (by omega), grundyWithPass_one_twelve_n_add_ten hn,
          show (12 * n + 10) + 8 * n - 2 = 20 * n + 8 by omega,
          show (12 * n + 10) + 8 * n - 4 * n = 16 * n + 10 by omega,
          show (12 * n + 10) + 8 * n - (4 * n + 2) = 16 * n + 8 by omega,
          grundyWithPass_one_twenty_n_add_eight hn, grundyWithPass_one_sixteen_n_add_ten hn,
          grundyWithPass_one_sixteen_n_add_eight hn]
        decide
      · by_cases hy2 : y = 16 * n + 8
        · have hx' : x = 24 * n + 8 := by omega
          subst hx'
          rw [show 24 * n + 8 = (16 * n + 8) + 8 * n by omega,
            grundyWithPass_periodic hn (by omega), grundyWithPass_one_sixteen_n_add_eight hn,
            show (16 * n + 8) + 8 * n - 2 = (16 * n + 6) + 8 * n by omega,
            grundyWithPass_periodic hn (by omega), grundyWithPass_one_sixteen_n_add_six hn,
            show (16 * n + 8) + 8 * n - 4 * n = 20 * n + 8 by omega,
            show (16 * n + 8) + 8 * n - (4 * n + 2) = 20 * n + 6 by omega,
            grundyWithPass_one_twenty_n_add_eight hn, grundyWithPass_one_twenty_n_add_six hn]
          decide
        · by_cases hy3 : y = 16 * n + 10
          · have hx' : x = 24 * n + 10 := by omega
            subst hx'
            rw [show 24 * n + 10 = (16 * n + 10) + 8 * n by omega,
              grundyWithPass_periodic hn (by omega), grundyWithPass_one_sixteen_n_add_ten hn,
              show (16 * n + 10) + 8 * n - 2 = (16 * n + 8) + 8 * n by omega,
              grundyWithPass_periodic hn (by omega), grundyWithPass_one_sixteen_n_add_eight hn,
              show (16 * n + 10) + 8 * n - 4 * n = (12 * n + 10) + 8 * n by omega,
              grundyWithPass_periodic hn (by omega), grundyWithPass_one_twelve_n_add_ten hn,
              show (16 * n + 10) + 8 * n - (4 * n + 2) = 20 * n + 8 by omega,
              grundyWithPass_one_twenty_n_add_eight hn]
            decide
          · have hstep : ∀ z, 8 * n + 7 ≤ z → z ≠ 12 * n + 8 →
                grundyWithPass n (z + 8 * n) 1 = grundyWithPass n z 1 := by
              intro z hz1 hz3
              rcases le_or_gt z (12 * n + 7) with hzle | hzgt
              · exact grundyWithPass_overlap_eight_n_add_seven hn hz1 hzle
              · exact grundyWithPass_periodic hn (by omega)
            rw [hxy, grundyWithPass_periodic hn hy_ge,
              show y + 8 * n - 2 = (y - 2) + 8 * n by omega,
              show y + 8 * n - 4 * n = (y - 4 * n) + 8 * n by omega,
              show y + 8 * n - (4 * n + 2) = (y - (4 * n + 2)) + 8 * n by omega,
              hstep (y - 2) (by omega) (by omega),
              hstep (y - 4 * n) (by omega) (by omega),
              hstep (y - (4 * n + 2)) (by omega) (by omega)]
            exact ih y (by omega) hy_ge

/-! ### 2. Reverse-mex property on the periodic tail -/

private lemma revMex_eval_at {n x x₀ x₁ x₂ x₃ a b c d : ℕ}
    (ha : grundyWithPass n x₀ 1 = a) (hb : grundyWithPass n x₁ 1 = b)
    (hc : grundyWithPass n x₂ 1 = c) (hd : grundyWithPass n x₃ 1 = d)
    (hx₀ : x = x₀ := by omega) (hx₁ : x + 2 = x₁ := by omega)
    (hx₂ : x + 4 * n = x₂ := by omega) (hx₃ : x + 4 * n + 2 = x₃ := by omega)
    (hm : a = ({b, c, d} : Finset ℕ).mex := by decide) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  rw [hx₃, hx₂, hx₁, hx₀, ha, hb, hc, hd, hm]

private lemma reverseMex_init_P (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 12 * n + 9 ≤ x) (hx2 : x ≤ 16 * n - 4) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  let d := x - (12 * n + 9)
  let m := d / 4
  let t := d % 4
  have hm : m < n - 3 := by omega
  have ht : t < 4 := Nat.mod_lt d (by omega)
  rw [show x = 12 * n + 9 + 4 * m + t by omega]
  interval_cases t
  · rw [grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 0 < 4),
      show 12 * n + 9 + 4 * m + 0 + 4 * n + 2 = 16 * n + 9 + 4 * m + 2 by omega,
      show 12 * n + 9 + 4 * m + 0 + 4 * n = 16 * n + 9 + 4 * m + 0 by omega,
      show 12 * n + 9 + 4 * m + 0 + 2 = 12 * n + 9 + 4 * m + 2 by omega,
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 2 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 0 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 2 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · rw [grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 1 < 4),
      show 12 * n + 9 + 4 * m + 1 + 4 * n + 2 = 16 * n + 9 + 4 * m + 3 by omega,
      show 12 * n + 9 + 4 * m + 1 + 4 * n = 16 * n + 9 + 4 * m + 1 by omega,
      show 12 * n + 9 + 4 * m + 1 + 2 = 12 * n + 9 + 4 * m + 3 by omega,
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 3 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 1 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 3 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · rw [grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 2 < 4),
      show 12 * n + 9 + 4 * m + 2 + 4 * n + 2 = 16 * n + 9 + 4 * (m + 1) + 0 by omega,
      show 12 * n + 9 + 4 * m + 2 + 4 * n = 16 * n + 9 + 4 * m + 2 by omega,
      show 12 * n + 9 + 4 * m + 2 + 2 = 12 * n + 9 + 4 * (m + 1) + 0 by omega,
      grundyWithPass_one_wordPow_P_elem hn (by omega : m + 1 < n - 2) (by omega : 0 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 2 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m + 1 < n - 2) (by omega : 0 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · rw [grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 3 < 4),
      show 12 * n + 9 + 4 * m + 3 + 4 * n + 2 = 16 * n + 9 + 4 * (m + 1) + 1 by omega,
      show 12 * n + 9 + 4 * m + 3 + 4 * n = 16 * n + 9 + 4 * m + 3 by omega,
      show 12 * n + 9 + 4 * m + 3 + 2 = 12 * n + 9 + 4 * (m + 1) + 1 by omega,
      grundyWithPass_one_wordPow_P_elem hn (by omega : m + 1 < n - 2) (by omega : 1 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 3 < 4),
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m + 1 < n - 2) (by omega : 1 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide

private lemma reverseMex_init_QR (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 16 * n - 3 ≤ x) (hx2 : x ≤ 16 * n + 8) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  obtain ⟨r, hr0, hr11, rfl⟩ : ∃ r, 0 ≤ r ∧ r ≤ 11 ∧ x = 16 * n - 3 + r :=
    ⟨x - (16 * n - 3), by omega, by omega, by omega⟩
  interval_cases r
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_sub_three hn)
      (grundyWithPass_one_sixteen_n_sub_one hn) (grundyWithPass_one_twenty_n_sub_three hn)
      (grundyWithPass_one_twenty_n_sub_one hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_sub_two hn)
      (grundyWithPass_one_sixteen_n hn) (grundyWithPass_one_twenty_n_sub_two hn)
      (grundyWithPass_one_twenty_n hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_sub_one hn)
      (grundyWithPass_one_sixteen_n_add_one hn) (grundyWithPass_one_twenty_n_sub_one hn)
      (grundyWithPass_one_twenty_n_add_one hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n hn)
      (grundyWithPass_one_sixteen_n_add_two hn) (grundyWithPass_one_twenty_n hn)
      (grundyWithPass_one_twenty_n_add_two hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_one hn)
      (grundyWithPass_one_sixteen_n_add_three hn) (grundyWithPass_one_twenty_n_add_one hn)
      (grundyWithPass_one_twenty_n_add_three hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_two hn)
      (grundyWithPass_one_sixteen_n_add_four hn) (grundyWithPass_one_twenty_n_add_two hn)
      (grundyWithPass_one_twenty_n_add_four hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_three hn)
      (grundyWithPass_one_sixteen_n_add_five hn) (grundyWithPass_one_twenty_n_add_three hn)
      (grundyWithPass_one_twenty_n_add_five hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_four hn)
      (grundyWithPass_one_sixteen_n_add_six hn) (grundyWithPass_one_twenty_n_add_four hn)
      (grundyWithPass_one_twenty_n_add_six hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_five hn)
      (grundyWithPass_one_sixteen_n_add_seven hn) (grundyWithPass_one_twenty_n_add_five hn)
      (grundyWithPass_one_twenty_n_add_seven hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_six hn)
      (grundyWithPass_one_sixteen_n_add_eight hn) (grundyWithPass_one_twenty_n_add_six hn)
      (grundyWithPass_one_twenty_n_add_eight hn)
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_seven hn)
      (grundyWithPass_one_sixteen_n_add_nine hn) (grundyWithPass_one_twenty_n_add_seven hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 12 * n + 9)).trans
        (grundyWithPass_one_twelve_n_add_nine hn))
  · exact revMex_eval_at (grundyWithPass_one_sixteen_n_add_eight hn)
      (grundyWithPass_one_sixteen_n_add_ten hn) (grundyWithPass_one_twenty_n_add_eight hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 12 * n + 10)).trans
        (grundyWithPass_one_twelve_n_add_ten hn))

private lemma reverseMex_init_Q (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 16 * n + 9 ≤ x) (hx2 : x ≤ 20 * n - 4) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  let d := x - (16 * n + 9)
  let m := d / 4
  let t := d % 4
  have hm : m < n - 3 := by omega
  have ht : t < 4 := Nat.mod_lt d (by omega)
  rw [show x = 16 * n + 9 + 4 * m + t by omega]
  interval_cases t
  · rw [grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 0 < 4),
      show 16 * n + 9 + 4 * m + 0 + 4 * n + 2 = (12 * n + 9 + 4 * m + 2) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 0 + 4 * n = (12 * n + 9 + 4 * m + 0) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 0 + 2 = 16 * n + 9 + 4 * m + 2 by omega,
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 2 < 4),
      grundyWithPass_periodic hn (by omega), grundyWithPass_periodic hn (by omega),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 0 < 4),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 2 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · rw [grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 1 < 4),
      show 16 * n + 9 + 4 * m + 1 + 4 * n + 2 = (12 * n + 9 + 4 * m + 3) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 1 + 4 * n = (12 * n + 9 + 4 * m + 1) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 1 + 2 = 16 * n + 9 + 4 * m + 3 by omega,
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 3 < 4),
      grundyWithPass_periodic hn (by omega), grundyWithPass_periodic hn (by omega),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 1 < 4),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 3 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · rw [grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 2 < 4),
      show 16 * n + 9 + 4 * m + 2 + 4 * n + 2 = (12 * n + 9 + 4 * (m + 1) + 0) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 2 + 4 * n = (12 * n + 9 + 4 * m + 2) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 2 + 2 = 16 * n + 9 + 4 * (m + 1) + 0 by omega,
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m + 1 < n - 2) (by omega : 0 < 4),
      grundyWithPass_periodic hn (by omega), grundyWithPass_periodic hn (by omega),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 2 < 4),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m + 1 < n - 2) (by omega : 0 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide
  · rw [grundyWithPass_one_wordPow_Q_elem hn (by omega : m < n - 2) (by omega : 3 < 4),
      show 16 * n + 9 + 4 * m + 3 + 4 * n + 2 = (12 * n + 9 + 4 * (m + 1) + 1) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 3 + 4 * n = (12 * n + 9 + 4 * m + 3) + 8 * n by omega,
      show 16 * n + 9 + 4 * m + 3 + 2 = 16 * n + 9 + 4 * (m + 1) + 1 by omega,
      grundyWithPass_one_wordPow_Q_elem hn (by omega : m + 1 < n - 2) (by omega : 1 < 4),
      grundyWithPass_periodic hn (by omega), grundyWithPass_periodic hn (by omega),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m < n - 2) (by omega : 3 < 4),
      grundyWithPass_one_wordPow_P_elem hn (by omega : m + 1 < n - 2) (by omega : 1 < 4)]
    simp only [wordP_def, wordQ_def, List.getElem_cons_zero, List.getElem_cons_succ]; decide

private lemma reverseMex_init_PS (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 20 * n - 3 ≤ x) (hx2 : x ≤ 20 * n + 8) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  obtain ⟨r, hr0, hr11, rfl⟩ : ∃ r, 0 ≤ r ∧ r ≤ 11 ∧ x = 20 * n - 3 + r :=
    ⟨x - (20 * n - 3), by omega, by omega, by omega⟩
  interval_cases r
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_sub_three hn)
      (grundyWithPass_one_twenty_n_sub_one hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n - 3)).trans
        (grundyWithPass_one_sixteen_n_sub_three hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n - 1)).trans
        (grundyWithPass_one_sixteen_n_sub_one hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_sub_two hn)
      (grundyWithPass_one_twenty_n hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n - 2)).trans
        (grundyWithPass_one_sixteen_n_sub_two hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n)).trans
        (grundyWithPass_one_sixteen_n hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_sub_one hn)
      (grundyWithPass_one_twenty_n_add_one hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n - 1)).trans
        (grundyWithPass_one_sixteen_n_sub_one hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 1)).trans
        (grundyWithPass_one_sixteen_n_add_one hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n hn)
      (grundyWithPass_one_twenty_n_add_two hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n)).trans
        (grundyWithPass_one_sixteen_n hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 2)).trans
        (grundyWithPass_one_sixteen_n_add_two hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_one hn)
      (grundyWithPass_one_twenty_n_add_three hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 1)).trans
        (grundyWithPass_one_sixteen_n_add_one hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 3)).trans
        (grundyWithPass_one_sixteen_n_add_three hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_two hn)
      (grundyWithPass_one_twenty_n_add_four hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 2)).trans
        (grundyWithPass_one_sixteen_n_add_two hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 4)).trans
        (grundyWithPass_one_sixteen_n_add_four hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_three hn)
      (grundyWithPass_one_twenty_n_add_five hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 3)).trans
        (grundyWithPass_one_sixteen_n_add_three hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 5)).trans
        (grundyWithPass_one_sixteen_n_add_five hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_four hn)
      (grundyWithPass_one_twenty_n_add_six hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 4)).trans
        (grundyWithPass_one_sixteen_n_add_four hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 6)).trans
        (grundyWithPass_one_sixteen_n_add_six hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_five hn)
      (grundyWithPass_one_twenty_n_add_seven hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 5)).trans
        (grundyWithPass_one_sixteen_n_add_five hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 7)).trans
        (grundyWithPass_one_sixteen_n_add_seven hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_six hn)
      (grundyWithPass_one_twenty_n_add_eight hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 6)).trans
        (grundyWithPass_one_sixteen_n_add_six hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 8)).trans
        (grundyWithPass_one_sixteen_n_add_eight hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_seven hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 12 * n + 9)).trans
        (grundyWithPass_one_twelve_n_add_nine hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 7)).trans
        (grundyWithPass_one_sixteen_n_add_seven hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 9)).trans
        (grundyWithPass_one_sixteen_n_add_nine hn))
  · exact revMex_eval_at (grundyWithPass_one_twenty_n_add_eight hn)
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 12 * n + 10)).trans
        (grundyWithPass_one_twelve_n_add_ten hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 8)).trans
        (grundyWithPass_one_sixteen_n_add_eight hn))
      ((grundyWithPass_periodic hn (by omega : 12 * n + 9 ≤ 16 * n + 10)).trans
        (grundyWithPass_one_sixteen_n_add_ten hn))

private lemma grundyWithPass_reverseMex_init (n : ℕ) (hn : 3 ≤ n) (x : ℕ)
    (hx1 : 12 * n + 9 ≤ x) (hx2 : x ≤ 20 * n + 8) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  rcases le_or_gt x (16 * n - 4) with h1 | h1
  · exact reverseMex_init_P n hn x hx1 h1
  · rcases le_or_gt x (16 * n + 8) with h2 | h2
    · exact reverseMex_init_QR n hn x (by omega) h2
    · rcases le_or_gt x (20 * n - 4) with h3 | h3
      · exact reverseMex_init_Q n hn x (by omega) h3
      · exact reverseMex_init_PS n hn x (by omega) hx2

/-- Pointwise reverse-mex equation for `grundyWithPass n · 1` on `12 * n + 9 ≤ x` when
`3 ≤ n`. -/
theorem grundyWithPass_reverseMexFrom {n : ℕ} (hn : 3 ≤ n) {x : ℕ} (hx : 12 * n + 9 ≤ x) :
    grundyWithPass n x 1 =
      ({grundyWithPass n (x + 2) 1, grundyWithPass n (x + 4 * n) 1,
        grundyWithPass n (x + 4 * n + 2) 1} : Finset ℕ).mex := by
  let d := x - (12 * n + 9)
  let t := d / (8 * n)
  let k := d % (8 * n)
  have hk : k < 8 * n := Nat.mod_lt d (by omega)
  let y := 12 * n + 9 + k
  have hy1 : 12 * n + 9 ≤ y := by omega
  have hy2 : y ≤ 20 * n + 8 := by omega
  have hxy : x = y + 8 * n * t := by
    have hdm : 8 * n * t + k = d := Nat.div_add_mod d (8 * n)
    omega
  rw [hxy, grundyWithPass_add_eight_n_mul hn hy1 t,
    show y + 8 * n * t + 4 * n + 2 = (y + 4 * n + 2) + 8 * n * t by omega,
    show y + 8 * n * t + 4 * n = (y + 4 * n) + 8 * n * t by omega,
    show y + 8 * n * t + 2 = (y + 2) + 8 * n * t by omega,
    grundyWithPass_add_eight_n_mul hn (by omega) t,
    grundyWithPass_add_eight_n_mul hn (by omega) t,
    grundyWithPass_add_eight_n_mul hn (by omega) t]
  exact grundyWithPass_reverseMex_init n hn y hy1 hy2

/-- Tail reverse-mex property `Digraph.IsReverseMexFrom` for `grundyWithPass n · 1` from
threshold `12 * n + 9` onward when `3 ≤ n`. -/
theorem isReverseMexFrom_grundyWithPass {n : ℕ} (hn : 3 ≤ n) :
    Digraph.IsReverseMexFrom (subtractionSet n) (fun x ↦ grundyWithPass n x 1) (12 * n + 9) := by
  rw [Digraph.isReverseMexFrom_iff]
  intro x hx
  rw [Digraph.isReverseMexAt_def, filter_pos_subtractionSet (by omega), subtractionSet_def]
  simp only [Finset.image_insert, Finset.image_singleton]
  exact grundyWithPass_reverseMexFrom hn hx

/-! ### 3. Joint non-vacuity witness at `n = 3` -/

/-- Joint non-vacuity witness at `n = 3` combining the no-pass reverse-mex property, the initial
pattern, the periodic blocks and shift, the three-term backward mex, the tail reverse-mex
property, and concrete Grundy values. -/
theorem main_theorems_nonvacuity_witness :
    hasReverseMex 3 ∧
      (List.range 45).map (fun k ↦ grundyWithPass 3 k 1) = initialPatternWord 3 ∧
      (List.range 24).map (fun i ↦ grundyWithPass 3 (45 + i) 1) = periodicPatternWord 3 ∧
      (List.range 24).map (fun i ↦ grundyWithPass 3 (69 + i) 1) = periodicPatternWord 3 ∧
      grundyWithPass 3 45 1 =
        ({grundyWithPass 3 43 1, grundyWithPass 3 33 1,
          grundyWithPass 3 31 1} : Finset ℕ).mex ∧
      Digraph.IsReverseMexFrom (subtractionSet 3) (fun x ↦ grundyWithPass 3 x 1) 45 ∧
      grundyWithPass 3 14 1 = 4 ∧
      grundyWithPass 3 44 1 = 4 ∧
      grundyWithPass 3 45 1 = 3 ∧
      grundyWithPass 3 68 1 = 3 := by
  have hn : (3 : ℕ) ≤ 3 := le_refl 3
  exact ⟨hasReverseMex_subtractionNim (by omega),
    by simpa using initialPattern_eq hn,
    by simpa using periodicPattern_first hn,
    by simpa using periodicPattern_shift hn 1,
    by simpa using grundyWithPass_tail_eq_three_mex hn (x := 45) (by omega),
    by simpa using isReverseMexFrom_grundyWithPass hn,
    by simpa using grundyWithPass_one_four_n_add_two (by omega : 2 ≤ 3),
    by simpa using grundyWithPass_one_twelve_n_add_eight hn,
    by simpa using grundyWithPass_one_twelve_n_add_nine hn,
    by simpa using grundyWithPass_one_twenty_n_add_eight hn⟩

end Papers.arxiv_2605_14321
