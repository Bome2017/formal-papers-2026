module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00916.Defs

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2601_00916.Counterexamples
import Papers.arxiv_2601_00916.FiveLinear
import Papers.arxiv_2601_00916.SmallCases
import Papers.arxiv_2601_00916.TripleCubic

/-!
# Complete Classification Table for Variants of the Damascus Inequality

This module assembles the complete Section 1 / Table `\ref{mainresult}` characterization from
Sujsuntinukul and Chesneau (`arXiv:2601.00916v4`), combining the positive results and
counterexamples of Sections 2–4 for all positive integer pairs `(m, n)`:
- `m = 1` (all `n ≥ 1`, Section 2) and `m = 2` (all `n ≥ 1`, Section 2, Theorem 2.1);
- `m = 3`, `n ∈ {1, 2}` (Section 3 background) and `(m, n) = (3, 3)` (Section 3, Theorem 3.2
  `\label{finally}`);
- `(m, n) = (4, 1)` and `(5, 1)` (Section 4, Theorem 4.3 `\label{m=5n=1}` and corollary);
- failure for `m = 3, n ≥ 4` (Section 3, Theorem 3.1 `\label{m=3n>=4}`) and for `m ≥ 4, n ≥ 2` or
  `m ≥ 6, n ≥ 1` (Section 4, Theorem 4.1 `\label{counterexample}`).

## Main declarations

- `Papers.«arxiv-2601.00916».damascus_holds_iff`: necessary and sufficient classification of
  positive integer pairs `(m, n)` (`1 ≤ m`, `1 ≤ n`) for which `S_n^m ≤ 0` holds everywhere on
  `H_m`.
- `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_eq_zero_of_valid`: equality characterization
  `S_n^m(x) = 0 ↔ x = (1, ..., 1)` on `H_m` for every valid pair `(m, n)` from the classification
  table.
-/

public section

namespace Papers.arxiv_2601_00916

/-- Complete classification table (Section 1, Table `\ref{mainresult}`, and Sections 2–4): for
positive integers `m ≥ 1` and `n ≥ 1`, the generalized Damascus inequality `S_n^m ≤ 0` holds on
`H_m` if and only if `m = 1`, `m = 2`, `(m = 3 ∧ n ≤ 3)`, `(m = 4 ∧ n = 1)`, or
`(m = 5 ∧ n = 1)`. -/
theorem damascus_holds_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ x ∈ constraintHypersurface m, damascusSum m n x ≤ 0) ↔
      m = 1 ∨ m = 2 ∨ (m = 3 ∧ n ≤ 3) ∨ (m = 4 ∧ n = 1) ∨ (m = 5 ∧ n = 1) := by
  constructor
  · intro hvalid
    by_contra hnot
    have hcases : (m = 3 ∧ 4 ≤ n) ∨ ((4 ≤ m ∧ 2 ≤ n) ∨ (6 ≤ m ∧ 1 ≤ n)) := by omega
    rcases hcases with ⟨rfl, hn4⟩ | hbad
    · obtain ⟨x, hx, hpos⟩ := exists_violation_three_of_four_le hn4
      linarith [hvalid x hx]
    · obtain ⟨x, hx, hpos⟩ := exists_violation_of_four_le_two_le_or_six_le hbad
      linarith [hvalid x hx]
  · rintro (rfl | rfl | ⟨rfl, hn3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact fun _ hx ↦ damascusSum_one_le_zero n hx
    · exact fun _ hx ↦ damascusSum_two_le_zero hn hx
    · interval_cases n
      · exact fun _ hx ↦ damascusSum_three_one_le_zero hx
      · exact fun _ hx ↦ damascusSum_three_two_le_zero hx
      · exact fun _ hx ↦ damascusSum_three_three_le_zero hx
    · exact fun _ hx ↦ damascusSum_four_one_le_zero hx
    · exact fun _ hx ↦ damascusSum_five_one_le_zero hx

/-- In every valid parameter pair `(m, n)` from the classification table (Section 1, Table
`\ref{mainresult}`, and Sections 2–4; `1 ≤ m, 1 ≤ n`), equality `S_n^m(x) = 0` on `H_m` holds if
and only if `x = (1, ..., 1)`. -/
theorem eq_ones_of_damascusSum_eq_zero_of_valid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hvalid : m = 1 ∨ m = 2 ∨ (m = 3 ∧ n ≤ 3) ∨ (m = 4 ∧ n = 1) ∨ (m = 5 ∧ n = 1))
    {x : Fin m → ℝ} (hx : x ∈ constraintHypersurface m) :
    damascusSum m n x = 0 ↔ x = fun _ ↦ 1 := by
  constructor
  · intro heq
    rcases hvalid with rfl | rfl | ⟨rfl, hn3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eq_ones_of_damascusSum_one_eq_zero hn hx heq
    · exact eq_ones_of_damascusSum_two_eq_zero hn hx heq
    · interval_cases n
      · exact eq_ones_of_damascusSum_three_one_eq_zero hx heq
      · exact eq_ones_of_damascusSum_three_two_eq_zero hx heq
      · exact eq_ones_of_damascusSum_three_three_eq_zero hx heq
    · exact eq_ones_of_damascusSum_four_one_eq_zero hx heq
    · exact eq_ones_of_damascusSum_five_one_eq_zero hx heq
  · rintro rfl
    exact damascusSum_ones m n

end Papers.arxiv_2601_00916
