module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "Letters of a given type in Catalan words: A continued fraction approach",
arXiv:2603.23378 (v2, 2026), https://arxiv.org/abs/2603.23378. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_23378.SubwordDefs

/-!
# Concrete Subword Witnesses and Expansions in Catalan Words

Formalizes the concrete `n = 3` Catalan-word witnesses and displayed formal power-series
expansions through `z^5` in Section 3 (*Counting subwords 12 and variations*, lines 269–315)
of Helmut Prodinger, *"Letters of a given type in Catalan words: A continued fraction approach"*
(`arXiv:2603.23378v2`), under standard Lean axioms:

* **Concrete `n = 3` subword witnesses** (`countSubword_one_two_three_letters`,
  `countSubword_two_three_three_letters`): explicit evaluations of `countSubword [1, 2]` and
  `countSubword [2, 3]` on the five Catalan words `[1, 2, 3], [1, 2, 2], [1, 1, 2], [1, 2, 1],
  [1, 1, 1]`, explaining the `(4w + 1) z^3` and `(w + 4) z^3` coefficients.
* **Displayed power-series expansions through `z^5`** (`subwordGF_one_two_coeffs`,
  `subwordGF_two_three_coeffs`, `subwordGF_three_four_coeffs`, `subwordGF_one_two_three_coeffs`,
  `subwordGF_one_two_three_four_coeffs`): exact polynomial coefficients in `w` over any
  commutative ring `A` for `F_{12}`, `F_{23}`, `F_{34}`, `F_{123}`, and `F_{1234}`.
-/

public section

namespace Papers.arxiv_2603_23378

open scoped PowerSeries

/-! ### Concrete `n = 3` Catalan-word subword witnesses (lines 273–274 and 281) -/

/-- Explicit `countSubword [1, 2]` values on the five Catalan words of length `3`, accounting for
the `(4w + 1) z^3` term in `F_{12}(z, w)` (Section 3, lines 273–274). -/
theorem countSubword_one_two_three_letters :
    countSubword [1, 2] [1, 2, 3] = 1 ∧
      countSubword [1, 2] [1, 2, 2] = 1 ∧
      countSubword [1, 2] [1, 1, 2] = 1 ∧
      countSubword [1, 2] [1, 2, 1] = 1 ∧
      countSubword [1, 2] [1, 1, 1] = 0 := by
  decide

/-- Explicit `countSubword [2, 3]` values on the five Catalan words of length `3`, accounting for
the `(w + 4) z^3` term in `F_{23}(z, w)` (Section 3, line 281). -/
theorem countSubword_two_three_three_letters :
    countSubword [2, 3] [1, 2, 3] = 1 ∧
      countSubword [2, 3] [1, 2, 2] = 0 ∧
      countSubword [2, 3] [1, 1, 2] = 0 ∧
      countSubword [2, 3] [1, 2, 1] = 0 ∧
      countSubword [2, 3] [1, 1, 1] = 0 := by
  decide

/-! ### Displayed power-series expansions through `z^5` (lines 269–315) -/

section SeriesExpansions

variable {A : Type*} [CommRing A]

private lemma coeff_subwordGF_le_two (pat : List ℕ) (w : A) (n : ℕ)
    (hm : ∀ l ∈ catalanWordListsFrom 0 n, countSubword pat l ≤ 2)
    (c0 c1 c2 : ℕ)
    (h0 : ((catalanWordListsFrom 0 n).map (countSubword pat)).count 0 = c0)
    (h1 : ((catalanWordListsFrom 0 n).map (countSubword pat)).count 1 = c1)
    (h2 : ((catalanWordListsFrom 0 n).map (countSubword pat)).count 2 = c2) :
    PowerSeries.coeff n (subwordGF pat w) = (c0 : A) + (c1 : A) * w + (c2 : A) * w ^ 2 := by
  rw [coeff_subwordGF_eq_list_sum,
    sum_pow_map_eq_sum_count (countSubword pat) w (catalanWordListsFrom 0 n) 2 hm,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  simp only [pow_zero, mul_one, pow_one]

/-- Displayed power-series expansion of `F_{12}(z, w)` through `z^5` (Section 3, lines
269–271). -/
theorem subwordGF_one_two_coeffs (w : A) :
    PowerSeries.coeff 0 (subwordGF [1, 2] w) = 1 ∧
      PowerSeries.coeff 1 (subwordGF [1, 2] w) = 1 ∧
      PowerSeries.coeff 2 (subwordGF [1, 2] w) = w + 1 ∧
      PowerSeries.coeff 3 (subwordGF [1, 2] w) = 4 * w + 1 ∧
      PowerSeries.coeff 4 (subwordGF [1, 2] w) = w ^ 2 + 12 * w + 1 ∧
      PowerSeries.coeff 5 (subwordGF [1, 2] w) = 7 * w ^ 2 + 34 * w + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_subwordGF_le_two [1, 2] w 0 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2] w 1 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2] w 2 (by decide) 1 1 0 (by decide) (by decide) (by decide)]
    norm_num; ring
  · rw [coeff_subwordGF_le_two [1, 2] w 3 (by decide) 1 4 0 (by decide) (by decide) (by decide)]
    norm_num; ring
  · rw [coeff_subwordGF_le_two [1, 2] w 4 (by decide) 1 12 1 (by decide) (by decide) (by decide)]
    norm_num; ring
  · rw [coeff_subwordGF_le_two [1, 2] w 5 (by decide) 1 34 7 (by decide) (by decide) (by decide)]
    norm_num; ring

/-- Displayed power-series expansion of `F_{23}(z, w)` through `z^5` (Section 3, line 279). -/
theorem subwordGF_two_three_coeffs (w : A) :
    PowerSeries.coeff 0 (subwordGF [2, 3] w) = 1 ∧
      PowerSeries.coeff 1 (subwordGF [2, 3] w) = 1 ∧
      PowerSeries.coeff 2 (subwordGF [2, 3] w) = 2 ∧
      PowerSeries.coeff 3 (subwordGF [2, 3] w) = w + 4 ∧
      PowerSeries.coeff 4 (subwordGF [2, 3] w) = 8 + 6 * w ∧
      PowerSeries.coeff 5 (subwordGF [2, 3] w) = 25 * w + 16 + w ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_subwordGF_le_two [2, 3] w 0 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [2, 3] w 1 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [2, 3] w 2 (by decide) 2 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [2, 3] w 3 (by decide) 4 1 0 (by decide) (by decide) (by decide)]
    norm_num; ring
  · rw [coeff_subwordGF_le_two [2, 3] w 4 (by decide) 8 6 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [2, 3] w 5 (by decide) 16 25 1 (by decide) (by decide) (by decide)]
    norm_num; ring

/-- Displayed power-series expansion of `F_{34}(z, w)` through `z^5` (Section 3, lines
285–286). -/
theorem subwordGF_three_four_coeffs (w : A) :
    PowerSeries.coeff 0 (subwordGF [3, 4] w) = 1 ∧
      PowerSeries.coeff 1 (subwordGF [3, 4] w) = 1 ∧
      PowerSeries.coeff 2 (subwordGF [3, 4] w) = 2 ∧
      PowerSeries.coeff 3 (subwordGF [3, 4] w) = 5 ∧
      PowerSeries.coeff 4 (subwordGF [3, 4] w) = 13 + w ∧
      PowerSeries.coeff 5 (subwordGF [3, 4] w) = 34 + 8 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_subwordGF_le_two [3, 4] w 0 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [3, 4] w 1 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [3, 4] w 2 (by decide) 2 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [3, 4] w 3 (by decide) 5 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [3, 4] w 4 (by decide) 13 1 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [3, 4] w 5 (by decide) 34 8 0 (by decide) (by decide) (by decide)]
    norm_num

/-- Displayed power-series expansion of `F_{123}(z, w)` through `z^5` (Section 3, line 301). -/
theorem subwordGF_one_two_three_coeffs (w : A) :
    PowerSeries.coeff 0 (subwordGF [1, 2, 3] w) = 1 ∧
      PowerSeries.coeff 1 (subwordGF [1, 2, 3] w) = 1 ∧
      PowerSeries.coeff 2 (subwordGF [1, 2, 3] w) = 2 ∧
      PowerSeries.coeff 3 (subwordGF [1, 2, 3] w) = w + 4 ∧
      PowerSeries.coeff 4 (subwordGF [1, 2, 3] w) = 9 + 5 * w ∧
      PowerSeries.coeff 5 (subwordGF [1, 2, 3] w) = 22 + 20 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_subwordGF_le_two [1, 2, 3] w 0 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3] w 1 (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3] w 2 (by decide) 2 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3] w 3 (by decide) 4 1 0 (by decide) (by decide) (by decide)]
    norm_num; ring
  · rw [coeff_subwordGF_le_two [1, 2, 3] w 4 (by decide) 9 5 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3] w 5
      (by decide) 22 20 0 (by decide) (by decide) (by decide)]
    norm_num

/-- Displayed power-series expansion of `F_{1234}(z, w)` through `z^5` (Section 3, line 314). -/
theorem subwordGF_one_two_three_four_coeffs (w : A) :
    PowerSeries.coeff 0 (subwordGF [1, 2, 3, 4] w) = 1 ∧
      PowerSeries.coeff 1 (subwordGF [1, 2, 3, 4] w) = 1 ∧
      PowerSeries.coeff 2 (subwordGF [1, 2, 3, 4] w) = 2 ∧
      PowerSeries.coeff 3 (subwordGF [1, 2, 3, 4] w) = 5 ∧
      PowerSeries.coeff 4 (subwordGF [1, 2, 3, 4] w) = 13 + w ∧
      PowerSeries.coeff 5 (subwordGF [1, 2, 3, 4] w) = 36 + 6 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_subwordGF_le_two [1, 2, 3, 4] w 0
      (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3, 4] w 1
      (by decide) 1 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3, 4] w 2
      (by decide) 2 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3, 4] w 3
      (by decide) 5 0 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3, 4] w 4
      (by decide) 13 1 0 (by decide) (by decide) (by decide)]
    norm_num
  · rw [coeff_subwordGF_le_two [1, 2, 3, 4] w 5
      (by decide) 36 6 0 (by decide) (by decide) (by decide)]
    norm_num

end SeriesExpansions

end Papers.arxiv_2603_23378
