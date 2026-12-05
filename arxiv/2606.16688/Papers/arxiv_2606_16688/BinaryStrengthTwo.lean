module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "A Lean-Certified Proof of
   $K_8(4, 2) = 23$", arXiv:2606.16688 (v1), https://arxiv.org/abs/2606.16688v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Nonexistence of Four-Row Binary Strength-Two Arrays of Length Four

Formalization of the binary strength-two array obstruction under standard Lean axioms: any
length-`4` binary array `D : Finset (Fin 4 → Fin 2)` of strength two must realize all four pairs
on the first two coordinates (`4 ≤ D.card`), yet cannot have exactly `4` rows (`D.card ≠ 4`),
yielding `5 ≤ D.card`. A `5`-row witness shows that this lower bound is sharp.

## Main declarations
* `Papers.arxiv_2606_16688.IsStrengthTwoBinaryArray`,
  `Papers.arxiv_2606_16688.isStrengthTwoBinaryArray_def`,
  `Papers.arxiv_2606_16688.isStrengthTwoBinaryArray_iff`: predicate asserting that every pair of
  distinct coordinates `i < j` in `Fin 4` realizes all four binary pairs in `Fin 2 × Fin 2`.
* `Papers.arxiv_2606_16688.four_le_card_of_isStrengthTwoBinaryArray`: every binary strength-two
  array of length `4` has at least `4` rows.
* `Papers.arxiv_2606_16688.no_binary_four_column_strength_two_four_rows`: no binary
  strength-two array of length `4` has exactly `4` rows.
* `Papers.arxiv_2606_16688.no_binary_four_column_strength_two_at_most_four_rows`,
  `Papers.arxiv_2606_16688.five_le_card_of_isStrengthTwoBinaryArray`: no binary strength-two
  array of length `4` has at most `4` rows (equivalently `5 ≤ D.card`).
* `Papers.arxiv_2606_16688.exists_strengthTwoBinaryArray_five_rows`: explicit `5`-row witness
  proving sharpness of `5 ≤ D.card`.

## Source correspondence
* `K8_4_2_exact23_draft.tex` (`arXiv:2606.16688v1`),
  `\label{subsec:common-block-contradiction}` and `\label{prop:block-contradiction}`:
  * Binary strength-two array predicate (`IsStrengthTwoBinaryArray`): matches the condition that
    every two-coordinate projection `i < j` of `D ⊆ (Fin 2)^4` contains all four binary pairs.
  * Four-row lower bound and nonexistence of a four-row array:
    `four_le_card_of_isStrengthTwoBinaryArray`,
    `no_binary_four_column_strength_two_four_rows`, and
    `no_binary_four_column_strength_two_at_most_four_rows`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_16688

/-- A finite set `D` of length-`4` binary words has strength two if for every pair of coordinates
`i < j`, all four pairs `(a, b) : Fin 2 × Fin 2` occur at `(i, j)` in `D`. -/
def IsStrengthTwoBinaryArray (D : Finset (Fin 4 → Fin 2)) : Prop :=
  ∀ i j : Fin 4, i < j → ∀ a b : Fin 2, ∃ d ∈ D, d i = a ∧ d j = b

/-- Definitional unfolding lemma for `IsStrengthTwoBinaryArray`. -/
theorem isStrengthTwoBinaryArray_def (D : Finset (Fin 4 → Fin 2)) :
    IsStrengthTwoBinaryArray D =
      ∀ i j : Fin 4, i < j → ∀ a b : Fin 2, ∃ d ∈ D, d i = a ∧ d j = b := by
  rfl

/-- Characterization of `IsStrengthTwoBinaryArray`. -/
@[simp, grind =]
theorem isStrengthTwoBinaryArray_iff {D : Finset (Fin 4 → Fin 2)} :
    IsStrengthTwoBinaryArray D ↔
      ∀ i j : Fin 4, i < j → ∀ a b : Fin 2, ∃ d ∈ D, d i = a ∧ d j = b := by
  exact Iff.rfl

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Any length-`4` binary strength-two array `D` has at least `4` rows, because projecting onto
coordinates `(0, 1)` surjects `D` onto `Finset.univ : Finset (Fin 2 × Fin 2)`. -/
theorem four_le_card_of_isStrengthTwoBinaryArray {D : Finset (Fin 4 → Fin 2)}
    (hD : IsStrengthTwoBinaryArray D) : 4 ≤ D.card := by
  have hsub :
      (Finset.univ : Finset (Fin 2 × Fin 2)) ⊆ D.image (fun d ↦ (d 0, d 1)) := by
    intro p _
    rcases hD 0 1 (by decide) p.1 p.2 with ⟨d, hd, h0, h1⟩
    exact Finset.mem_image.mpr ⟨d, hd, Prod.ext h0 h1⟩
  have hcard : 4 ≤ (D.image (fun d ↦ (d 0, d 1))).card := by
    calc
      4 = (Finset.univ : Finset (Fin 2 × Fin 2)).card := by decide
      _ ≤ (D.image (fun d ↦ (d 0, d 1))).card := Finset.card_le_card hsub
  exact hcard.trans Finset.card_image_le

/-- No length-`4` binary strength-two array `D` can have exactly `4` rows: projecting onto `(0, 1)`
forces `D` to have unique representatives `d00, d01, d10, d11`, whose columns `2` and `3` must each
agree with `0` and `1` in incompatible ways, preventing all four pairs on `(2, 3)`. -/
theorem no_binary_four_column_strength_two_four_rows {D : Finset (Fin 4 → Fin 2)}
    (hD : IsStrengthTwoBinaryArray D) : D.card ≠ 4 := by
  intro hcard
  have himg_eq : D.image (fun d ↦ (d 0, d 1)) = (Finset.univ : Finset (Fin 2 × Fin 2)) := by
    refine Finset.eq_univ_iff_forall.mpr fun p ↦ ?_
    rcases hD 0 1 (by decide) p.1 p.2 with ⟨d, hd, h0, h1⟩
    exact Finset.mem_image.mpr ⟨d, hd, Prod.ext h0 h1⟩
  have hinj : Set.InjOn (fun d : Fin 4 → Fin 2 ↦ (d 0, d 1)) D := by
    refine Finset.card_image_iff.mp ?_
    rw [himg_eq, hcard]
    decide
  obtain ⟨d00, hd00, hd00_0, hd00_1⟩ := hD 0 1 (by decide) 0 0
  obtain ⟨d01, hd01, hd01_0, hd01_1⟩ := hD 0 1 (by decide) 0 1
  obtain ⟨d10, hd10, hd10_0, hd10_1⟩ := hD 0 1 (by decide) 1 0
  obtain ⟨d11, hd11, hd11_0, hd11_1⟩ := hD 0 1 (by decide) 1 1
  have hmem : ∀ d ∈ D, d = d00 ∨ d = d01 ∨ d = d10 ∨ d = d11 := by
    intro d hd
    rcases fin2_cases (d 0) with h0 | h0 <;> rcases fin2_cases (d 1) with h1 | h1
    · exact Or.inl (hinj hd hd00 (Prod.ext (h0.trans hd00_0.symm) (h1.trans hd00_1.symm)))
    · exact Or.inr <| Or.inl <|
        hinj hd hd01 (Prod.ext (h0.trans hd01_0.symm) (h1.trans hd01_1.symm))
    · exact Or.inr <| Or.inr <| Or.inl <|
        hinj hd hd10 (Prod.ext (h0.trans hd10_0.symm) (h1.trans hd10_1.symm))
    · exact Or.inr <| Or.inr <| Or.inr <|
        hinj hd hd11 (Prod.ext (h0.trans hd11_0.symm) (h1.trans hd11_1.symm))
  have hcol : ∀ k : Fin 4, 1 < k →
      d00 k = d11 k ∧ d01 k = d10 k ∧ d01 k ≠ d00 k := by
    intro k hk
    have h0k : 0 < k := lt_trans (by decide : (0 : Fin 4) < 1) hk
    have h0_0 : ∀ b : Fin 2, d00 k = b ∨ d01 k = b := by
      intro b
      obtain ⟨d, hd, hd0, hdk⟩ := hD 0 k h0k 0 b
      rcases hmem d hd with rfl | rfl | rfl | rfl
      · exact Or.inl hdk
      · exact Or.inr hdk
      · exact absurd (hd10_0.symm.trans hd0) (by decide)
      · exact absurd (hd11_0.symm.trans hd0) (by decide)
    have h0_1 : ∀ b : Fin 2, d10 k = b ∨ d11 k = b := by
      intro b
      obtain ⟨d, hd, hd0, hdk⟩ := hD 0 k h0k 1 b
      rcases hmem d hd with rfl | rfl | rfl | rfl
      · exact absurd (hd00_0.symm.trans hd0) (by decide)
      · exact absurd (hd01_0.symm.trans hd0) (by decide)
      · exact Or.inl hdk
      · exact Or.inr hdk
    have h1_0 : ∀ b : Fin 2, d00 k = b ∨ d10 k = b := by
      intro b
      obtain ⟨d, hd, hd1, hdk⟩ := hD 1 k hk 0 b
      rcases hmem d hd with rfl | rfl | rfl | rfl
      · exact Or.inl hdk
      · exact absurd (hd01_1.symm.trans hd1) (by decide)
      · exact Or.inr hdk
      · exact absurd (hd11_1.symm.trans hd1) (by decide)
    have h1_1 : ∀ b : Fin 2, d01 k = b ∨ d11 k = b := by
      intro b
      obtain ⟨d, hd, hd1, hdk⟩ := hD 1 k hk 1 b
      rcases hmem d hd with rfl | rfl | rfl | rfl
      · exact absurd (hd00_1.symm.trans hd1) (by decide)
      · exact Or.inl hdk
      · exact absurd (hd10_1.symm.trans hd1) (by decide)
      · exact Or.inr hdk
    have ha0 := h0_0 0; have ha1 := h0_0 1
    have hb0 := h0_1 0; have hb1 := h0_1 1
    have hc0 := h1_0 0; have hc1 := h1_0 1
    have hd0 := h1_1 0; have hd1 := h1_1 1
    rcases fin2_cases (d00 k) with h00 | h00 <;>
      rcases fin2_cases (d01 k) with h01 | h01 <;>
      rcases fin2_cases (d10 k) with h10 | h10 <;>
      rcases fin2_cases (d11 k) with h11 | h11 <;> simp_all
  obtain ⟨h2_eq, h2_eq', h2_ne⟩ := hcol 2 (by decide)
  obtain ⟨h3_eq, h3_eq', h3_ne⟩ := hcol 3 (by decide)
  by_cases h23 : d00 2 = d00 3
  · obtain ⟨d, hd, hd2, hd3⟩ := hD 2 3 (by decide) 0 1
    have h01_eq : d01 2 = d01 3 := by
      rcases fin2_cases (d00 2) with ha | ha <;>
        rcases fin2_cases (d01 2) with hb | hb <;>
        rcases fin2_cases (d01 3) with hc | hc <;> simp_all
    have hall : ∀ e ∈ D, e 2 = e 3 := by
      intro e he
      rcases hmem e he with rfl | rfl | rfl | rfl
      · exact h23
      · exact h01_eq
      · rw [← h2_eq', ← h3_eq', h01_eq]
      · rw [← h2_eq, ← h3_eq, h23]
    exact absurd (hd2.symm.trans ((hall d hd).trans hd3)) (by decide)
  · obtain ⟨d, hd, hd2, hd3⟩ := hD 2 3 (by decide) 0 0
    have h01_ne : d01 2 ≠ d01 3 := by
      rcases fin2_cases (d00 2) with ha | ha <;>
        rcases fin2_cases (d00 3) with hb | hb <;>
        rcases fin2_cases (d01 2) with hc | hc <;>
        rcases fin2_cases (d01 3) with hd' | hd' <;> simp_all
    have hall : ∀ e ∈ D, e 2 ≠ e 3 := by
      intro e he
      rcases hmem e he with rfl | rfl | rfl | rfl
      · exact h23
      · exact h01_ne
      · rw [← h2_eq', ← h3_eq']; exact h01_ne
      · rw [← h2_eq, ← h3_eq]; exact h23
    exact (hall d hd) (hd2.trans hd3.symm)

/-- No length-`4` binary strength-two array can have at most `4` rows. -/
theorem no_binary_four_column_strength_two_at_most_four_rows {D : Finset (Fin 4 → Fin 2)}
    (hD : IsStrengthTwoBinaryArray D) : ¬ D.card ≤ 4 := by
  intro hle
  exact no_binary_four_column_strength_two_four_rows hD
    (Nat.le_antisymm hle (four_le_card_of_isStrengthTwoBinaryArray hD))

/-- Any length-`4` binary strength-two array has at least `5` rows. -/
theorem five_le_card_of_isStrengthTwoBinaryArray {D : Finset (Fin 4 → Fin 2)}
    (hD : IsStrengthTwoBinaryArray D) : 5 ≤ D.card :=
  Nat.lt_of_not_ge (no_binary_four_column_strength_two_at_most_four_rows hD)

private def binWord (a b c d : Fin 2) : Fin 4 → Fin 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Sharpness witness: there exists a `5`-row length-`4` binary strength-two array, showing that
the bound `5 ≤ D.card` cannot be improved. -/
theorem exists_strengthTwoBinaryArray_five_rows :
    ∃ D : Finset (Fin 4 → Fin 2), D.card = 5 ∧ IsStrengthTwoBinaryArray D := by
  refine ⟨{binWord 0 0 0 0, binWord 0 1 1 1, binWord 1 0 1 1,
      binWord 1 1 0 1, binWord 1 1 1 0}, ?_⟩
  rw [isStrengthTwoBinaryArray_iff]
  decide

end Papers.arxiv_2606_16688
