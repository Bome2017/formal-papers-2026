module

/- Source paper attribution (adapted work):
Authors: Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti
Title: Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$
Source: arXiv:2602.23954 (2026-02-27), https://arxiv.org/abs/2602.23954
Copyright © 2026 Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Neither the original authors nor licensors endorse this work. -/
public import Papers.arxiv_2602_23954.GeneralBounds
public import Papers.arxiv_2602_23954.ParityAndLinearCase

/-!
# Main Theorem for Off-Diagonal Rado Numbers `R_2(c, q)` (`arXiv:2602.23954v1`)

This module combines Cases 1–3 of Rajat Adak, Yash Bakshi, L. Sunil Chandran, and
Saraswati Girish Nanoti, *Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$*, establishing the
exact value of `Papers.arxiv_2602_23954.offDiagRado (c : ℤ) (q : ℤ)` for all positive integers
`c ≥ 1` and `q ≥ 1` (`Papers.arxiv_2602_23954.offDiagRado_eq`). It also provides concrete
branch-inhabitation and separation witnesses together with formal witnesses and arithmetic repairs
for proof-step discrepancies in the source preprint.

## Main declarations

- `Papers.arxiv_2602_23954.offDiagRado_eq`: Theorem 1, giving the complete piecewise formula for
  `offDiagRado (c : ℤ) (q : ℤ)` when `1 ≤ c` and `1 ≤ q`.
- `Papers.arxiv_2602_23954.exists_nontrivial_offDiagRado_branch_witnesses`,
  `Papers.arxiv_2602_23954.offDiagRado_branch_separation`: concrete witnesses across all three
  branches (`⊤`, `2 * c + 4`, and `(q + 1) * (c + 2) + c + 1`) and strict separation between
  branches.
- `Papers.arxiv_2602_23954.erratum_claim31_upper_range_witness`,
  `Papers.arxiv_2602_23954.erratum_case3_heading_c_eq_one_witness`,
  `Papers.arxiv_2602_23954.erratum_claim34_line491_triple_mismatch`,
  `Papers.arxiv_2602_23954.erratum_claim34_four_mul_q_exceeds_bound`: concrete witnesses and
  repairs for proof-step discrepancies in `main.tex`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Theorem 1 (`main.tex:150–168`, `main.tex:549–550`):
  `Papers.arxiv_2602_23954.offDiagRado_eq`.
- Section 3, Case 2, Claim 3.1 (`main.tex:224–226`):
  `Papers.arxiv_2602_23954.erratum_claim31_upper_range_witness`.
- Section 3, Case 3 heading (`main.tex:293–295`):
  `Papers.arxiv_2602_23954.erratum_case3_heading_c_eq_one_witness`.
- Section 3, Case 3, Claim 3.5, Subcase 2 (`main.tex:488–503`):
  `Papers.arxiv_2602_23954.erratum_claim34_line491_triple_mismatch`,
  `Papers.arxiv_2602_23954.erratum_claim34_four_mul_q_exceeds_bound`.
-/

public section

namespace Papers.arxiv_2602_23954

/-! ### 1. Main Theorem -/

/-- Piecewise formula for the two-color off-diagonal Rado number: for `1 ≤ c` and `1 ≤ q`,
`offDiagRado (c : ℤ) (q : ℤ)` equals `⊤` when `q` and `c` are both odd, `2 * c + 4` when `q = 1`
and `c` is even, and `(q + 1) * (c + 2) + c + 1` otherwise. -/
theorem offDiagRado_eq {c q : ℕ} (hc : 1 ≤ c) (hq : 1 ≤ q) :
    offDiagRado (c : ℤ) (q : ℤ) =
      if Odd q ∧ Odd c then ⊤
      else if q = 1 ∧ Even c then ((2 * c + 4 : ℕ) : ℕ∞)
      else (((q + 1) * (c + 2) + c + 1 : ℕ) : ℕ∞) := by
  split_ifs with h_odd h_lin
  · exact offDiagRado_eq_top_of_odd h_odd.2 h_odd.1
  · rcases h_lin with ⟨rfl, hc_even⟩
    simpa only [Nat.cast_one] using offDiagRado_one_eq_of_even hc hc_even
  · have hq_gt : 1 < q := by
      rcases Nat.eq_or_lt_of_le hq with rfl | h_lt
      · exfalso
        rcases Nat.even_or_odd c with hc_even | hc_odd
        · exact h_lin ⟨rfl, hc_even⟩
        · exact h_odd ⟨by decide, hc_odd⟩
      · exact h_lt
    have h_even : Even c ∨ Even q := by
      rcases Nat.even_or_odd c with hc_even | hc_odd
      · exact Or.inl hc_even
      · rcases Nat.even_or_odd q with hq_even | hq_odd
        · exact Or.inr hq_even
        · exact False.elim (h_odd ⟨hq_odd, hc_odd⟩)
    exact offDiagRado_eq_of_one_lt_q hc hq_gt h_even

/-! ### 2. Branch-Inhabitation and Separation Witnesses -/

/-- Concrete branch-inhabitation witnesses covering all three branches of
`Papers.arxiv_2602_23954.offDiagRado_eq` for positive `c` and `q`, including both `c = 1` and
`c ≥ 3` when `c` is odd and `q > 1` is even. -/
theorem exists_nontrivial_offDiagRado_branch_witnesses :
    (offDiagRado 1 1 = ⊤) ∧ (offDiagRado 3 3 = ⊤) ∧ (offDiagRado 2 1 = 8) ∧
      (offDiagRado 4 1 = 12) ∧ (offDiagRado 2 2 = 15) ∧ (offDiagRado 2 3 = 19) ∧
      (offDiagRado 1 2 = 11) ∧ (offDiagRado 1 4 = 17) ∧ (offDiagRado 1 6 = 23) ∧
      (offDiagRado 3 2 = 19) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (offDiagRado_eq (c := 1) (q := 1) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 3) (q := 3) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 2) (q := 1) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 4) (q := 1) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 2) (q := 2) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 2) (q := 3) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 1) (q := 2) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 1) (q := 4) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 1) (q := 6) (by decide) (by decide)).trans (by decide)
  · exact (offDiagRado_eq (c := 3) (q := 2) (by decide) (by decide)).trans (by decide)

/-- Concrete separation between the three branches of `Papers.arxiv_2602_23954.offDiagRado_eq`:
`(1, 1)` lies in the `⊤` branch, `(2, 1)` gives `8 ≠ 11`, and `(2, 2)` gives `15 ≠ 8`. -/
theorem offDiagRado_branch_separation :
    offDiagRado 1 1 = ⊤ ∧ offDiagRado 2 1 = 8 ∧
      offDiagRado 2 1 ≠ (((1 + 1) * (2 + 2) + 2 + 1 : ℕ) : ℕ∞) ∧
      offDiagRado 2 2 = 15 ∧ offDiagRado 2 2 ≠ ((2 * 2 + 4 : ℕ) : ℕ∞) := by
  have hw := exists_nontrivial_offDiagRado_branch_witnesses
  refine ⟨hw.1, hw.2.2.1, ?_, hw.2.2.2.2.1, ?_⟩
  · rw [hw.2.2.1]
    decide
  · rw [hw.2.2.2.2.1]
    decide

/-! ### 3. Source Proof-Step Discrepancy Witnesses and Repairs -/

/-- Upper-range witness for the `q = 1` lower-bound coloring when `1 ≤ c` is even: taking
`x = y = c + 1 ∈ [1, c + 1]` yields `2 * c + 3 < (c + 1) + (c + 1) + c`, exceeding the upper
block `[c + 2, 2 * c + 3]`, while `c + 2 ≤ (c + 1) + (c + 1) + c` still excludes it from
`[1, c + 1]`. -/
theorem erratum_claim31_upper_range_witness :
    ∀ c : ℕ, 1 ≤ c → Even c →
      (c + 1) ∈ Finset.Icc 1 (c + 1) ∧
        2 * c + 3 < (c + 1) + (c + 1) + c ∧
        c + 2 ≤ (c + 1) + (c + 1) + c := by
  intro c hc hc_even
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hc_even
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, by omega⟩

/-- Boundary parameter witness at `(c, q) = (1, 2)`: the pair satisfies `1 ≤ c`, `1 < q`, and
`Even c ∨ Even q` while failing `1 < c`, with `offDiagRado 1 2 = 11`. -/
theorem erratum_case3_heading_c_eq_one_witness :
    1 ≤ (1 : ℕ) ∧ 1 < (2 : ℕ) ∧ (Even (1 : ℕ) ∨ Even (2 : ℕ)) ∧ ¬ (1 < (1 : ℕ)) ∧
      offDiagRado 1 2 = 11 := by
  refine ⟨by decide, by decide, Or.inr (by decide), by decide, ?_⟩
  exact exists_nontrivial_offDiagRado_branch_witnesses.2.2.2.2.2.2.1

/-- Triple mismatch witness and arithmetic repair for even `q`:
`1 + (1 + 5) / 2 + 1 ≠ 2 * (1 + 5) / 2 + 1 + 4` fails at `(c, q) = (1, 2)`, whereas for every
`c` and even `q`, `2` divides `q * (c + 5)` and replacing the middle term with
`q * (c + 5) / 2 + 3` yields `1 + (q * (c + 5) / 2 + 3) + c = q * (c + 5) / 2 + c + 4`. -/
theorem erratum_claim34_line491_triple_mismatch :
    (1 + (1 + 5) / 2 + 1 ≠ 2 * (1 + 5) / 2 + 1 + 4) ∧
      (∀ c q : ℕ, Even q →
        2 ∣ q * (c + 5) ∧ 1 + (q * (c + 5) / 2 + 3) + c = q * (c + 5) / 2 + c + 4) :=
  ⟨by decide, fun c _ hq ↦ ⟨dvd_mul_of_dvd_left (even_iff_two_dvd.mp hq) (c + 5), by omega⟩⟩

/-- Out-of-range forcing-term witness at `c = 1`: `4 * q + c + 1` exceeds the threshold
`(q + 1) * (c + 2) + c + 1` at `q = 4`, and `4 * q` already exceeds it at `q = 6`, while
`offDiagRado 1 4 = 17` and `offDiagRado 1 6 = 23` still hold. -/
theorem erratum_claim34_four_mul_q_exceeds_bound :
    (1 ≤ (1 : ℕ) ∧ Odd (1 : ℕ) ∧ 1 < (4 : ℕ) ∧ Even (4 : ℕ) ∧
      (4 + 1) * (1 + 2) + 1 + 1 < 4 * 4 + 1 + 1 ∧ offDiagRado 1 4 = 17) ∧
    (1 ≤ (1 : ℕ) ∧ Odd (1 : ℕ) ∧ 1 < (6 : ℕ) ∧ Even (6 : ℕ) ∧
      (6 + 1) * (1 + 2) + 1 + 1 < 4 * 6 ∧ offDiagRado 1 6 = 23) := by
  have hw := exists_nontrivial_offDiagRado_branch_witnesses
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, hw.2.2.2.2.2.2.2.1⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, hw.2.2.2.2.2.2.2.2.1⟩⟩

end Papers.arxiv_2602_23954
