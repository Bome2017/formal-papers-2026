module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros V. Gerbessiotis, "Calculating
   the floor of y**(1/m)", arXiv:2607.03462, https://arxiv.org/abs/2607.03462. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03462.FirstApproach
public import Papers.arxiv_2607_03462.SecondApproach

import Mathlib.Tactic.NormNum

/-!
# Section 4 Comparison and Source Discrepancy Counterexamples

This module formalizes the Section 4 comparison between the two integer Newton-Raphson
algorithms of Alexandros V. Gerbessiotis, *Calculating the floor of $y^{1/m}$*
(`arXiv:2607.03462`), together with Lean counterexamples and repaired statements for the two
algorithmic/analytic discrepancies identified in Sections 2 and 3. All results are proved under
standard Lean axioms.

## Main declarations

- Section 4 comparison and equivalence:
  - `nrStep2Nat_eq_nrStep1Nat`: equality of the integer Newton-Raphson recurrence steps for
    `m > 0` and `x > 0`.
  - `init2_le_init1`: the second-approach initial guess is always at most `init1 y m`.
  - `seq2_eq_seq1_of_init_eq`: coincidence of the full sequences `seq2` and `seq1` whenever the
    initial guesses match.
  - `findFloor1_eq_findFloor2`: agreement of `findFloor1` and `findFloor2` for `y > 2` and `m > 1`.
- Section 3 counterexamples and repaired statements:
  - `erratum_lemn2_counterexample_small`, `erratum_lemn3_counterexample_small`,
    `erratum_lemn2_counterexample_example8`, `erratum_lemn2_lemn3_repaired`.
- Section 2 candidate-selection counterexample and repaired statement:
  - `alg1CandidateCheckLiteral`, `alg1CandidateCheckLiteral_def`,
    `alg1CandidateCheckRepaired`, `alg1CandidateCheckRepaired_def`,
    `erratum_alg1_candidate_counterexample`, `alg1CandidateCheckRepaired_correct`.

## Source correspondence

- `ag26arxv2a.tex` (compiled lines 31–1260):
  - Section 2, Algorithm `F1` (`FindFloor`, lines 634–649): `alg1CandidateCheckLiteral` and
    `alg1CandidateCheckRepaired`.
  - Section 3, Lemmas `lemn2`–`lemn3`, Case 2, and Example 8 (lines 964–1067, 1192–1196):
    `erratum_lemn2_counterexample_small`, `erratum_lemn3_counterexample_small`,
    `erratum_lemn2_counterexample_example8`, and `erratum_lemn2_lemn3_repaired`.
  - Section 4 (`Conclusion`, lines 1199–1207): `nrStep2Nat_eq_nrStep1Nat`, `init2_le_init1`,
    `seq2_eq_seq1_of_init_eq`, and `findFloor1_eq_findFloor2`.

## Formalization notes

- In `ag26arxv2a.tex`, Section 2, Algorithm `F1` (`FindFloor`,
  lines 638–640 and 646–648) prints `return x_i` instead of `return x_i + 1` in the
  `CheckCandidateSolution(x_i + 1, y, m) = YES` branches (`alg1CandidateCheckLiteral` vs.
  `alg1CandidateCheckRepaired`).
- Section 3, Lemmas `lemn2` and `lemn3` and Case 2 (lines 968, 1017, 1022, 1066) claim
  `x_i ≥ y^{1/m}` and `x_i = ⌊y^{1/m}⌋ = y^{1/m}`; counterexamples occur at `(y, m) = (3, 2)`
  (`x_1 = 1 < 3^{1/2}`) and in Example 8 (`y = 52523350141`, `m = 7`, `x_6 = 33 < y^{1/7}`),
  and the sharp invariant is `⌊y^{1/m}⌋ ≤ seq2 y m i` (`erratum_lemn2_lemn3_repaired`).
-/

namespace Papers.arxiv_2607_03462

public section

/-! ### Section 4 comparison and equivalence -/

/-- For `m > 0` and `x > 0`, the second-approach integer Newton-Raphson step `nrStep2Nat y m x`
equals the first-approach integer Newton-Raphson step `nrStep1Nat y m x`. -/
theorem nrStep2Nat_eq_nrStep1Nat (y : ℕ) {m : ℕ} (hm : 0 < m) {x : ℕ} (hx : 0 < x) :
    nrStep2Nat y m x = nrStep1Nat y m x := by
  rw [nrStep2Nat_def, nrStep1Nat_eq_nat y hm hx]

/-- For `y > 0` and `m > 0`, the second-approach initial guess `init2 y m` is less than or equal
to the first-approach initial guess `init1 y m`. -/
theorem init2_le_init1 {y m : ℕ} (hy : 0 < y) (hm : 0 < m) : init2 y m ≤ init1 y m := by
  rw [init2_def, init1_def]
  apply Nat.pow_le_pow_right (by norm_num)
  have hlog : Nat.log 2 y ≤ ceilLog2Nat y := by
    rw [← Int.ofNat_le, nat_log_two_eq_floor_logb hy, ceilLog2Nat_eq_ceil_logb hy]
    exact Int.cast_le.mp ((Int.floor_le _).trans (Int.le_ceil (Real.logb 2 (y : ℝ))))
  have hnum : Nat.log 2 y + 1 + m - 1 ≤ ceilLog2Nat y + m := by omega
  calc
    (Nat.log 2 y + 1 + m - 1) / m ≤ (ceilLog2Nat y + m) / m := Nat.div_le_div_right hnum
    _ = ceilLog2Nat y / m + 1 := Nat.add_div_right _ hm
    _ = 1 + ceilLog2Nat y / m := Nat.add_comm _ 1

/-- Strict inequality `init2 3 2 < init1 3 2` illustrating that `init2` can be strictly smaller
than `init1`. -/
theorem init2_lt_init1_small : init2 3 2 = 2 ∧ init1 3 2 = 4 ∧ init2 3 2 < init1 3 2 := by
  have hlog : Nat.log 2 3 = 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num : 2 ^ 1 ≤ 3) (by norm_num)
  have h2 : init2 3 2 = 2 := by
    rw [init2_def, hlog]
    norm_num
  have h1 : init1 3 2 = 4 := by
    rw [init1_def, ceilLog2Nat_def, hlog]
    norm_num
  omega

/-- Whenever `init2 y m = init1 y m` (for `y > 0` and `m > 1`), the entire sequences `seq2 y m`
and `seq1 y m` coincide term by term. -/
theorem seq2_eq_seq1_of_init_eq {y m : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hinit : init2 y m = init1 y m) (i : ℕ) : seq2 y m i = seq1 y m i := by
  induction i with
  | zero => exact hinit
  | succ i ih =>
    rw [seq2_succ, seq1_succ, ih]
    exact nrStep2Nat_eq_nrStep1Nat y (lt_trans Nat.zero_lt_one hm) (seq1_pos hy hm i)

/-- For `y > 2` and `m > 1`, the first and second algorithms return the same integer floor
`findFloor1 y m = findFloor2 y m`. -/
theorem findFloor1_eq_findFloor2 {y m : ℕ} (hy : 2 < y) (hm : 1 < m) :
    findFloor1 y m = findFloor2 y m := by
  rw [findFloor1_eq_nthRoot hy hm, findFloor2_eq_nthRoot (by omega) hm]

/-! ### Section 3 counterexamples and repaired lower-bound invariant -/

private lemma seq2_3_2_zero : seq2 3 2 0 = 2 := by
  rw [seq2_zero, init2_def,
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num : 2 ^ 1 ≤ 3) (by norm_num)]
  norm_num

private lemma seq2_3_2_one : seq2 3 2 1 = 1 := by
  rw [seq2_succ, seq2_3_2_zero, nrStep2Nat_def]
  norm_num

private lemma one_lt_three_rpow_half : (1 : ℝ) < (3 : ℝ) ^ (1 / (2 : ℝ)) := by
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Small counterexample `(y, m) = (3, 2)` to the unguarded claim `x_i ≥ y ^ (1 / m)` in the
second approach: `x_0 = 2 ≥ 3 ^ (1 / 2)`, yet `x_1 = 1 < 3 ^ (1 / 2)`. -/
theorem erratum_lemn2_counterexample_small :
    2 < 3 ∧ 1 < 2 ∧ (3 : ℝ) ^ (1 / (2 : ℝ)) ≤ (seq2 3 2 0 : ℝ) ∧
      (seq2 3 2 1 : ℝ) < (3 : ℝ) ^ (1 / (2 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [seq2_3_2_zero]
    exact ((lt_pow_iff_rpow_inv_lt (y := 3) (x := 2) (m := 2) (by norm_num)).mp
      (by norm_num)).le
  · rw [seq2_3_2_one, Nat.cast_one]
    exact one_lt_three_rpow_half

/-- Small counterexample `(y, m) = (3, 2)` to the unguarded claim that `x_i ≤ y ^ (1 / m)`
forces `⌊y ^ (1 / m)⌋ = y ^ (1 / m)`: at `i = 1`, `x_1 = 1 ≤ 3 ^ (1 / 2)` while
`⌊3 ^ (1 / 2)⌋ = 1 ≠ 3 ^ (1 / 2)`. -/
theorem erratum_lemn3_counterexample_small :
    2 < 3 ∧ 1 < 2 ∧ (seq2 3 2 1 : ℝ) ≤ (3 : ℝ) ^ (1 / (2 : ℝ)) ∧
      (⌊(3 : ℝ) ^ (1 / (2 : ℝ))⌋ : ℝ) ≠ (3 : ℝ) ^ (1 / (2 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [seq2_3_2_one, Nat.cast_one]
    exact one_lt_three_rpow_half.le
  · have hfl : ⌊(3 : ℝ) ^ (1 / (2 : ℝ))⌋ = (1 : ℤ) :=
      (floor_rpow_inv_eq_iff (by norm_num)).mpr (by norm_num)
    rw [hfl, Int.cast_one]
    exact one_lt_three_rpow_half.ne

/-- Counterexample from the seventh-root test case `y = 52523350141`, `m = 7`: at `i = 6`,
`seq2 y m 6 = 33 < y ^ (1 / 7)` and `⌊y ^ (1 / 7)⌋ = 33 ≠ y ^ (1 / 7)`. -/
theorem erratum_lemn2_counterexample_example8 :
    2 < 52523350141 ∧ 1 < 7 ∧
      (seq2 52523350141 7 6 : ℝ) < (52523350141 : ℝ) ^ (1 / (7 : ℝ)) ∧
      (⌊(52523350141 : ℝ) ^ (1 / (7 : ℝ))⌋ : ℝ) ≠ (52523350141 : ℝ) ^ (1 / (7 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, example8_seq2_six_lt_rpow, ?_⟩
  have hfl : ⌊(52523350141 : ℝ) ^ (1 / (7 : ℝ))⌋ = (33 : ℤ) :=
    (floor_rpow_inv_eq_iff (by norm_num)).mpr (by norm_num)
  have h6 : seq2 52523350141 7 6 = 33 := example8_seq2_and_findFloor2.2.2.2.2.2.2.1
  rw [hfl, show (33 : ℤ) = (seq2 52523350141 7 6 : ℤ) from by rw [h6]; rfl, Int.cast_natCast]
  exact example8_seq2_six_lt_rpow.ne

/-- Repaired lower-bound invariant for `seq2` when `y > 2` and `m > 1`: every iterate satisfies
`⌊y ^ (1 / m)⌋ ≤ seq2 y m i`, and `seq2 y m i ≤ y ^ (1 / m)` forces
`seq2 y m i = ⌊y ^ (1 / m)⌋`. -/
theorem erratum_lemn2_lemn3_repaired {y m i : ℕ} (hy : 2 < y) (hm : 1 < m) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ ≤ (seq2 y m i : ℤ) ∧
      ((seq2 y m i : ℝ) ≤ (y : ℝ) ^ (1 / (m : ℝ)) →
        (seq2 y m i : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋) :=
  ⟨seq2_ge_floor_rpow (by omega) hm i, fun hle => seq2_eq_floor_of_le_rpow (by omega) hm hle⟩

/-! ### Section 2 candidate-selection counterexample and repaired branch -/

/-- Literal candidate-selection helper matching the printed `return x` in both branches of
`FindFloor`. -/
@[expose] def alg1CandidateCheckLiteral (x y m : ℕ) : Option ℕ :=
  if checkCandidateSolution x y m then some x
  else if checkCandidateSolution (x + 1) y m then some x
  else none

/-- Unfolding lemma for `alg1CandidateCheckLiteral`. -/
theorem alg1CandidateCheckLiteral_def (x y m : ℕ) :
    alg1CandidateCheckLiteral x y m =
      if checkCandidateSolution x y m then some x
      else if checkCandidateSolution (x + 1) y m then some x
      else none :=
  rfl

/-- Repaired candidate-selection helper returning `some (x + 1)` when `x + 1` passes
`checkCandidateSolution`. -/
@[expose] def alg1CandidateCheckRepaired (x y m : ℕ) : Option ℕ :=
  if checkCandidateSolution x y m then some x
  else if checkCandidateSolution (x + 1) y m then some (x + 1)
  else none

/-- Unfolding lemma for `alg1CandidateCheckRepaired`. -/
theorem alg1CandidateCheckRepaired_def (x y m : ℕ) :
    alg1CandidateCheckRepaired x y m =
      if checkCandidateSolution x y m then some x
      else if checkCandidateSolution (x + 1) y m then some (x + 1)
      else none :=
  rfl

/-- Concrete counterexample `(x, y, m) = (2, 27, 3)` (satisfying `x > 1`, `y > 2`, `m > 1`) where
`⌊27 ^ (1 / 3)⌋ = 3`, showing that `alg1CandidateCheckLiteral 2 27 3` returns `some 2` while
`alg1CandidateCheckRepaired 2 27 3` returns `some 3`. -/
theorem erratum_alg1_candidate_counterexample :
    1 < 2 ∧ 2 < 27 ∧ 1 < 3 ∧ alg1CandidateCheckLiteral 2 27 3 = some 2 ∧
      alg1CandidateCheckRepaired 2 27 3 = some 3 ∧ ⌊(27 : ℝ) ^ (1 / (3 : ℝ))⌋ = (3 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_⟩
  exact (floor_rpow_inv_eq_iff (by norm_num)).mpr (by norm_num)

/-- Correctness of `alg1CandidateCheckRepaired`: for `m > 0`, whenever `⌊y ^ (1 / m)⌋₊` lies in
`{x, x + 1}`, `alg1CandidateCheckRepaired x y m` returns `some ⌊y ^ (1 / m)⌋₊`. -/
theorem alg1CandidateCheckRepaired_correct {x y m : ℕ} (hm : 0 < m)
    (hmem : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ ∈ ({x, x + 1} : Set ℕ)) :
    alg1CandidateCheckRepaired x y m = some ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ := by
  have hroot : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ = Nat.nthRoot m y :=
    natFloor_rpow_inv_eq_nthRoot hm
  rw [alg1CandidateCheckRepaired_def]
  split_ifs with h1 h2
  · rw [hroot, (checkCandidateSolution_eq_true_iff_nthRoot hm).mp h1]
  · rw [hroot, (checkCandidateSolution_eq_true_iff_nthRoot hm).mp h2]
  · exfalso
    rcases hmem with hx | hx1
    · exact h1 ((checkCandidateSolution_eq_true_iff_nthRoot hm).mpr (hroot.symm.trans hx))
    · exact h2 ((checkCandidateSolution_eq_true_iff_nthRoot hm).mpr (hroot.symm.trans hx1))

end

end Papers.arxiv_2607_03462
