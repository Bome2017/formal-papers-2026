module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu, "A disproof of the uniform
   witness conjecture", arXiv:2606.24776, https://arxiv.org/abs/2606.24776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24776.Certificate
public import Mathlib.Data.Rat.Floor

/-!
# Main Lower Bound and Disproof of the Uniform Witness Conjecture

This module combines the extension criterion, cardinality formula, and missing-trace certificate
for `finDisproofFamily` to prove Zixiang Xu's main theorem (`uniformWitnessExtremal_ge_add_choose`),
positivity of the excess binomial term (`excess_choose_pos`), and the consequent disproof of the
uniform witness conjecture (`not_uniformErdosFranklPachConjectureAt` and
`not_uniformErdosFranklPachConjecture`), together with a concrete witness on `Fin 10`.

## Main declarations

* `Papers.arxiv_2606_24776.ceil_add_two_div_two_le_iff`: characterization
  `⌈((d : ℚ) + 2) / 2⌉₊ ≤ s ↔ d + 2 ≤ 2 * s`.
* `Papers.arxiv_2606_24776.uniformWitnessExtremal_ge_add_choose`: for `d ≥ 4`,
  `⌈(d + 2) / 2⌉ ≤ s ≤ d - 1`, and `n ≥ 2 * (d + 1)`,
  `W_{d, s}(n) ≥ (n - 1).choose d + (n - 2 * (d + 1 - s) - 2).choose (2 * s - d - 2)`.
* `Papers.arxiv_2606_24776.uniformWitnessExtremalOn_ge_add_choose`: generalization to any
  finite ground type `α` of cardinality `n ≥ 2 * (d + 1)`.
* `Papers.arxiv_2606_24776.excess_choose_pos`,
  `Papers.arxiv_2606_24776.choose_pred_lt_uniformWitnessExtremal`: positivity of the excess
  term and strict inequality `(n - 1).choose d < W_{d, s}(n)`.
* `Papers.arxiv_2606_24776.not_uniformErdosFranklPachConjectureAt`,
  `Papers.arxiv_2606_24776.not_uniformErdosFranklPachConjecture`: pointwise and global
  disproofs of `Finset.UniformErdosFranklPachConjecture`.
* `Papers.arxiv_2606_24776.exists_nontrivial_disproof_witness_fin_ten`: concrete `[Nontrivial]`
  counterexample witness at `(d, s, n) = (4, 3, 10)` of cardinality `127 > 126 = 9.choose 4`.

## Source correspondence

From `uniform_witness_disproof.tex` (`arXiv:2606.24776`):

* Theorem `\label{thm:main}` (`uniform_witness_disproof.tex:180-186, 263-267`):
  `uniformWitnessExtremal_ge_add_choose`, `uniformWitnessExtremalOn_ge_add_choose`,
  `excess_choose_pos`, and `choose_pred_lt_uniformWitnessExtremal`.
* Disproof of Conjecture `\label{conj:witness}` (`uniform_witness_disproof.tex:172-178`):
  `not_uniformErdosFranklPachConjectureAt` and `not_uniformErdosFranklPachConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24776

open Finset
open scoped Nat

/-- Equivalence between the ceiling bound `⌈((d : ℚ) + 2) / 2⌉₊ ≤ s` and `d + 2 ≤ 2 * s`. -/
theorem ceil_add_two_div_two_le_iff {d s : ℕ} :
    ⌈((d : ℚ) + 2) / 2⌉₊ ≤ s ↔ d + 2 ≤ 2 * s := by
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
  have hcast : (((d : ℕ) + 2 : ℕ) : ℚ) ≤ (((s * 2 : ℕ) : ℕ) : ℚ) ↔ d + 2 ≤ s * 2 :=
    Nat.cast_le
  push_cast at hcast
  rw [hcast, Nat.mul_comm]

/-- **Main Lower Bound**: for every `d ≥ 4`, `⌈(d + 2) / 2⌉ ≤ s ≤ d - 1`, and
`n ≥ 2 * (d + 1)`, the uniform witness extremal number satisfies
`W_{d, s}(n) ≥ (n - 1).choose d + (n - 2 * (d + 1 - s) - 2).choose (2 * s - d - 2)`. -/
theorem uniformWitnessExtremal_ge_add_choose {d s n : ℕ} (hd : 4 ≤ d)
    (hs_lo : ⌈((d : ℚ) + 2) / 2⌉₊ ≤ s) (hs_hi : s ≤ d - 1) (hn : 2 * (d + 1) ≤ n) :
    (n - 1).choose d + (n - 2 * (d + 1 - s) - 2).choose (2 * s - d - 2) ≤
      uniformWitnessExtremal d s n := by
  rw [ceil_add_two_div_two_le_iff] at hs_lo
  have hs : s ≤ d := by omega
  have hr_ge : 2 ≤ d + 1 - s := by omega
  have h2r_le : 2 * (d + 1 - s) ≤ d := by omega
  have hn_core : 2 + 2 * (d + 1 - s) ≤ n := by omega
  obtain ⟨hcard, hsz, hforb⟩ := finDisproofFamily_props hs hr_ge h2r_le hn_core
  have hle := card_le_uniformWitnessExtremal hsz hforb
  rw [hcard, show d - 2 * (d + 1 - s) = 2 * s - d - 2 by omega] at hle
  exact hle

/-- Lower bound for `uniformWitnessExtremalOn d s α` over any finite ground type `α` of
cardinality `n ≥ 2 * (d + 1)`. -/
theorem uniformWitnessExtremalOn_ge_add_choose {α : Type*} [Fintype α] {d s : ℕ}
    (hd : 4 ≤ d) (hs_lo : ⌈((d : ℚ) + 2) / 2⌉₊ ≤ s) (hs_hi : s ≤ d - 1)
    (hn : 2 * (d + 1) ≤ Fintype.card α) :
    (Fintype.card α - 1).choose d +
        (Fintype.card α - 2 * (d + 1 - s) - 2).choose (2 * s - d - 2) ≤
      uniformWitnessExtremalOn d s α := by
  rw [uniformWitnessExtremalOn_eq_of_card_eq (n := Fintype.card α) rfl,
    ← uniformWitnessExtremal_def]
  exact uniformWitnessExtremal_ge_add_choose hd hs_lo hs_hi hn

/-- Positivity of the excess binomial term `(n - 2 * (d + 1 - s) - 2).choose (2 * s - d - 2)`
under the hypotheses of the main theorem. -/
theorem excess_choose_pos {d s n : ℕ} (hd : 4 ≤ d)
    (hs_lo : ⌈((d : ℚ) + 2) / 2⌉₊ ≤ s) (hs_hi : s ≤ d - 1) (hn : 2 * (d + 1) ≤ n) :
    0 < (n - 2 * (d + 1 - s) - 2).choose (2 * s - d - 2) := by
  rw [ceil_add_two_div_two_le_iff] at hs_lo
  exact Nat.choose_pos (by omega)

/-- Strict exceedance over the star bound: `(n - 1).choose d < W_{d, s}(n)` whenever
`d ≥ 4`, `⌈(d + 2) / 2⌉ ≤ s ≤ d - 1`, and `n ≥ 2 * (d + 1)`. -/
theorem choose_pred_lt_uniformWitnessExtremal {d s n : ℕ} (hd : 4 ≤ d)
    (hs_lo : ⌈((d : ℚ) + 2) / 2⌉₊ ≤ s) (hs_hi : s ≤ d - 1) (hn : 2 * (d + 1) ≤ n) :
    (n - 1).choose d < uniformWitnessExtremal d s n := by
  have hge := uniformWitnessExtremal_ge_add_choose hd hs_lo hs_hi hn
  have hpos := excess_choose_pos hd hs_lo hs_hi hn
  omega

/-- Pointwise refutation of `Finset.UniformErdosFranklPachConjectureAt n d s` for every
`d ≥ 4`, `⌈(d + 2) / 2⌉ ≤ s ≤ d - 1`, and `n ≥ 2 * (d + 1)`. -/
theorem not_uniformErdosFranklPachConjectureAt {d s n : ℕ} (hd : 4 ≤ d)
    (hs_lo : ⌈((d : ℚ) + 2) / 2⌉₊ ≤ s) (hs_hi : s ≤ d - 1) (hn : 2 * (d + 1) ≤ n) :
    ¬ Finset.UniformErdosFranklPachConjectureAt n d s := by
  rw [uniformErdosFranklPachConjectureAt_iff_uniformWitnessExtremal_le]
  intro hconj
  have hle := hconj hn (by
    rw [ceil_add_two_div_two_le_iff] at hs_lo
    omega)
  have hlt := choose_pred_lt_uniformWitnessExtremal hd hs_lo hs_hi hn
  omega

/-- **Disproof of the Uniform Witness Conjecture**: `Finset.UniformErdosFranklPachConjecture` is
false. -/
theorem not_uniformErdosFranklPachConjecture :
    ¬ Finset.UniformErdosFranklPachConjecture := by
  intro hconj
  rw [Finset.uniformErdosFranklPachConjecture_def] at hconj
  have hs_lo : ⌈(((4 : ℕ) : ℚ) + 2) / 2⌉₊ ≤ 3 := by
    rw [ceil_add_two_div_two_le_iff]
  exact not_uniformErdosFranklPachConjectureAt (d := 4) (s := 3) (n := 10)
    (by omega) hs_lo (by omega) (by omega) (hconj 10 4 3)

/-- Concrete `[Nontrivial]` counterexample witness at the minimal parameters
`(d, s, n) = (4, 3, 10)`: `finDisproofFamily 4 3 10` is `5`-uniform, satisfies
`HasForbiddenSubsetAt 3`, has cardinality `127 = 9.choose 4 + 4.choose 0 > 126 = 9.choose 4`,
and witnesses `127 ≤ uniformWitnessExtremal 4 3 10`. -/
theorem exists_nontrivial_disproof_witness_fin_ten :
    let ℱ : Finset (Finset (Fin 10)) := finDisproofFamily 4 3 10
    Nontrivial (Fin 10) ∧
      (ℱ : Set (Finset (Fin 10))).Sized 5 ∧
      ℱ.HasForbiddenSubsetAt 3 ∧
      #ℱ = 127 ∧
      (10 - 1).choose 4 = 126 ∧
      (10 - 1).choose 4 < #ℱ ∧
      127 ≤ uniformWitnessExtremal 4 3 10 := by
  dsimp only
  obtain ⟨hcard, hsz, hforb⟩ := finDisproofFamily_props (d := 4) (s := 3) (n := 10)
    (by omega) (by omega) (by omega) (by omega)
  have hval :
      (10 - 1).choose 4 + (10 - 2 * (4 + 1 - 3) - 2).choose (4 - 2 * (4 + 1 - 3)) = 127 := by
    decide
  have hstar : (10 - 1).choose 4 = 126 := by decide
  rw [hval] at hcard
  refine ⟨inferInstance, hsz, hforb, hcard, hstar, by omega,
    hcard ▸ card_le_uniformWitnessExtremal hsz hforb⟩

end Papers.arxiv_2606_24776
