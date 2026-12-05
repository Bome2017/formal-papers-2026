module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Robert Dougherty-Bliss,
   Natalya Ter-Saakov, Doron Zeilberger, "In How Many Ways can a Rectangle be Rectangled?",
   arXiv:2606.05439, https://arxiv.org/abs/2606.05439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05439.Configurations
public import Papers.arxiv_2606_05439.Automaton

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bijection Between Rectangular Grid Tilings and Cross-Section Grammar Words

This module formalizes, under standard Lean axioms, the exact bijection between rectangular
tilings of an `m × n` checkerboard (`gridTilings m n`) and legal `n`-letter words in the deductive
cross-section regular grammar (`grammarWords m n`), together with empirical sufficiency of the
length-`3` corpus `corpus m 3` and per-letter weight decompositions for tile and grid-edge counts,
following Blanco, Dougherty-Bliss, Ter-Saakov, and Zeilberger, *In How Many Ways can a Rectangle be
Rectangled?* (`arXiv:2606.05439`).

## Main declarations

- `Papers.arxiv_2606_05439.shiftEdgeSecond`, `Papers.arxiv_2606_05439.crossSectionStripEdges`,
  `Papers.arxiv_2606_05439.tilingLetter`, `Papers.arxiv_2606_05439.tilingWord`,
  `Papers.arxiv_2606_05439.image_shiftEdgeSecond_tilingCrossSection`,
  `Papers.arxiv_2606_05439.crossSection_shift_by_j_notMem_crossSectionEdges`: extraction of the
  `k`-th cross-section letter from `P ∈ gridTilings m n`, verification that shifting second
  coordinates by `-(k : ℤ)` (`-(j - 1)` for `1`-based column `j = k + 1`) maps the strip edges into
  `crossSectionEdges m`, and a counterexample on every `P ∈ gridTilings 3 3` showing that shifting
  by `-j` at `j = 1` leaves `crossSectionEdges 3`.
- `Papers.arxiv_2606_05439.tilingWord_injective`,
  `Papers.arxiv_2606_05439.tilingWord_mem_grammarWords`,
  `Papers.arxiv_2606_05439.tilingOfGrammarWord`,
  `Papers.arxiv_2606_05439.gridTilingsEquivGrammarWords`,
  `Papers.arxiv_2606_05439.tilingCount_eq_card_grammarWords`: the bijection
  `gridTilings m n ≃ grammarWords m n` and the enumerative identity
  `tilingCount m n = #(grammarWords m n)` for `1 ≤ m`.
- `Papers.arxiv_2606_05439.corpus`, `Papers.arxiv_2606_05439.corpus_eq_grammarWords`,
  `Papers.arxiv_2606_05439.corpus_three_startingLetters`,
  `Papers.arxiv_2606_05439.corpus_three_alefBet`,
  `Papers.arxiv_2606_05439.corpus_three_followers`: equality of the empirical corpus with
  `grammarWords m n` and exact recovery of `startingLetters m`, `alefBet m`, and `followers L₁`
  (`L₁ ∈ alefBet m`) from `corpus m 3` at width `n = 3`.
- `Papers.arxiv_2606_05439.Letter.cornerCount`, `Papers.arxiv_2606_05439.Letter.vertCount`,
  `Papers.arxiv_2606_05439.Letter.horizCount`,
  `Papers.arxiv_2606_05439.numTiles_eq_sum_cornerCount`,
  `Papers.arxiv_2606_05439.numHorizGridEdges_eq_sum_horizCount`,
  `Papers.arxiv_2606_05439.numVertGridEdges_eq_add_sum_vertCount`,
  `Papers.arxiv_2606_05439.numGridEdges_eq_add_sum`: additive letter-weight formulas expressing
  `numTiles`, `numHorizGridEdges`, `numVertGridEdges`, and `numGridEdges` along `tilingWord m n P`.

## Source correspondence

Source file: `recto3.tex` (`arXiv:2606.05439`):
- Cross-section word encoding of tilings (`recto3.tex`, lines 279–292): `shiftEdgeSecond`,
  `crossSectionStripEdges`, `tilingLetter`, `tilingWord`,
  `image_shiftEdgeSecond_tilingCrossSection`, `image_shiftEdgeSecond_tilingCrossSection_oneBased`.
- Bijection between `m × n` rectangular tilings and `n`-letter grammar words (`recto3.tex`,
  lines 279–292, 340–366): `tilingWord_mem_grammarWords`, `tilingOfGrammarWord`,
  `gridTilingsEquivGrammarWords`, `tilingCount_eq_card_grammarWords`.
- Empirical grammar discovery from `Corpus(m, 3)` (`recto3.tex`, lines 296–304, 323–326, 505–508):
  `corpus`, `corpus_eq_grammarWords`, `corpus_three_startingLetters`, `corpus_three_alefBet`,
  `corpus_three_followers`.
- Tile and participating grid-edge counts along grammar words (`recto3.tex`, lines 517–528):
  `Letter.cornerCount`, `Letter.vertCount`, `Letter.horizCount`, `numTiles_eq_sum_cornerCount`,
  `numHorizGridEdges_eq_sum_horizCount`, `numVertGridEdges_eq_add_sum_vertCount`,
  `numGridEdges_eq_add_sum`.

## Formalization Notes

- In `recto3.tex`, lines 290–291 (`arXiv:2606.05439`), for `1 ≤ j ≤ n` the prose describes
  extracting the `j`-th letter by intersecting the tiling with `[0, m] × [j - 1, j)` and
  "subtracting `j` from the second coordinates, making it a subset of `S(m)`". Because the strip
  `[0, m] × [j - 1, j)` already starts at second coordinate `j - 1`, translating it onto `[0, m] ×
  [0, 1)` requires subtracting `j - 1` (`image_shiftEdgeSecond_tilingCrossSection` and
  `image_shiftEdgeSecond_tilingCrossSection_oneBased`); subtracting `j` shifts `horizEdge 0 0` at
  `j = 1` to `{(0, -1), (0, 0)} ∉ crossSectionEdges 3` for every `P ∈ gridTilings 3 3`
  (`crossSection_shift_by_j_notMem_crossSectionEdges`).
-/

public section

namespace Papers.arxiv_2606_05439

open Combinatorics.Grid Finset

/-! ### Cross-Section Word Extraction and Coordinate Translation -/

section CrossSectionExtraction

/-- Translates the second coordinate of each endpoint of a planar grid-edge by `d : ℤ`. -/
def shiftEdgeSecond (d : ℤ) (e : Sym2 (ℤ × ℤ)) : Sym2 (ℤ × ℤ) :=
  e.map fun p ↦ (p.1, p.2 + d)

/-- Definitional unfolding of `shiftEdgeSecond`. -/
theorem shiftEdgeSecond_def (d : ℤ) (e : Sym2 (ℤ × ℤ)) :
    shiftEdgeSecond d e = e.map fun p ↦ (p.1, p.2 + d) := by rfl

@[simp]
theorem shiftEdgeSecond_pair (d : ℤ) (u v : ℤ × ℤ) :
    shiftEdgeSecond d s(u, v) = s((u.1, u.2 + d), (v.1, v.2 + d)) := by rfl

@[simp]
theorem shiftEdgeSecond_vertEdge (d i j : ℤ) :
    shiftEdgeSecond d (vertEdge i j) = vertEdge i (j + d) := by
  rw [vertEdge_def, vertEdge_def, shiftEdgeSecond_pair]

@[simp]
theorem shiftEdgeSecond_horizEdge (d y j : ℤ) :
    shiftEdgeSecond d (horizEdge y j) = horizEdge y (j + d) := by
  rw [horizEdge_def, horizEdge_def, shiftEdgeSecond_pair]
  have h : j + 1 + d = j + d + 1 := by ring
  dsimp only; rw [h]

@[simp]
theorem shiftEdgeSecond_shiftEdgeSecond (d₁ d₂ : ℤ) (e : Sym2 (ℤ × ℤ)) :
    shiftEdgeSecond d₁ (shiftEdgeSecond d₂ e) = shiftEdgeSecond (d₂ + d₁) e := by
  induction e using Sym2.ind with
  | _ u v => simp only [shiftEdgeSecond_pair, add_assoc]

@[simp]
theorem shiftEdgeSecond_zero (e : Sym2 (ℤ × ℤ)) : shiftEdgeSecond 0 e = e := by
  induction e using Sym2.ind with
  | _ u v => simp only [shiftEdgeSecond_pair, add_zero]

/-- `shiftEdgeSecond d` is injective on `Sym2 (ℤ × ℤ)`. -/
theorem shiftEdgeSecond_injective (d : ℤ) : Function.Injective (shiftEdgeSecond d) := by
  intro e₁ e₂ h
  simpa using congrArg (shiftEdgeSecond (-d)) h

/-- The `2m + 1` grid-edges belonging to the column cross-section `[0, m] × [c, c + 1)`: the `m`
vertical unit segments `vertEdge i c` (`0 ≤ i < m`) together with the `m + 1` horizontal unit
segments `horizEdge y c` (`0 ≤ y ≤ m`). -/
def crossSectionStripEdges (m : ℕ) (c : ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.Ico 0 (m : ℤ)).image (fun i ↦ vertEdge i c) ∪
    (Finset.Icc 0 (m : ℤ)).image (fun y ↦ horizEdge y c)

/-- Definitional unfolding of `crossSectionStripEdges`. -/
theorem crossSectionStripEdges_def (m : ℕ) (c : ℤ) :
    crossSectionStripEdges m c =
      (Finset.Ico 0 (m : ℤ)).image (fun i ↦ vertEdge i c) ∪
        (Finset.Icc 0 (m : ℤ)).image (fun y ↦ horizEdge y c) := by rfl

@[simp]
theorem vertEdge_mem_crossSectionStripEdges_iff {m : ℕ} {c i j : ℤ} :
    vertEdge i j ∈ crossSectionStripEdges m c ↔ (0 ≤ i ∧ i < m) ∧ j = c := by
  rw [crossSectionStripEdges_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i', hi', hEq⟩ | ⟨y', _, hEq⟩)
    · rcases vertEdge_inj.mp hEq.symm with ⟨rfl, rfl⟩
      exact ⟨Finset.mem_Ico.mp hi', rfl⟩
    · exact absurd hEq.symm (vertEdge_ne_horizEdge i j y' c)
  · rintro ⟨hi, rfl⟩
    exact Or.inl ⟨i, Finset.mem_Ico.mpr hi, rfl⟩

@[simp]
theorem horizEdge_mem_crossSectionStripEdges_iff {m : ℕ} {c y j : ℤ} :
    horizEdge y j ∈ crossSectionStripEdges m c ↔ (0 ≤ y ∧ y ≤ m) ∧ j = c := by
  rw [crossSectionStripEdges_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i', _, hEq⟩ | ⟨y', hy', hEq⟩)
    · exact absurd hEq (vertEdge_ne_horizEdge i' c y j)
    · rcases horizEdge_inj.mp hEq.symm with ⟨rfl, rfl⟩
      exact ⟨Finset.mem_Icc.mp hy', rfl⟩
  · rintro ⟨hy, rfl⟩
    exact Or.inr ⟨y, Finset.mem_Icc.mpr hy, rfl⟩

/-- At `c = 0`, `crossSectionStripEdges m 0` coincides with `crossSectionEdges m`. -/
@[simp]
theorem crossSectionStripEdges_zero (m : ℕ) :
    crossSectionStripEdges m 0 = crossSectionEdges m := by
  rw [crossSectionStripEdges_def, crossSectionEdges_def]
  congr 1
  · exact Finset.image_congr fun i _ ↦ vertEdge_def i 0
  · refine Finset.image_congr fun y _ ↦ ?_
    rw [horizEdge_def]; simp

/-- Extracts the `k`-th cross-section letter `L = [V, H]` (`0 ≤ k < n`, corresponding to `1`-based
column `j = k + 1`) from a finite partition `P` of `rectBoard m n`. -/
def tilingLetter (m n : ℕ) (P : Finpartition (rectBoard m n)) (k : Fin n) : Letter m where
  vert := Finset.univ.filter fun i : Fin m ↦
    vertEdge (i.val : ℤ) (k.val : ℤ) ∈ tilingVertEdges m n P
  horiz := Finset.univ.filter fun y : Fin (m + 1) ↦
    horizEdge (y.val : ℤ) (k.val : ℤ) ∈ tilingHorizEdges m n P

/-- Definitional unfolding of `tilingLetter`. -/
theorem tilingLetter_def (m n : ℕ) (P : Finpartition (rectBoard m n)) (k : Fin n) :
    tilingLetter m n P k =
      { vert := Finset.univ.filter fun i : Fin m ↦
          vertEdge (i.val : ℤ) (k.val : ℤ) ∈ tilingVertEdges m n P
        horiz := Finset.univ.filter fun y : Fin (m + 1) ↦
          horizEdge (y.val : ℤ) (k.val : ℤ) ∈ tilingHorizEdges m n P } := by rfl

@[simp, grind =]
theorem mem_tilingLetter_vert_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} {k : Fin n}
    {i : Fin m} :
    i ∈ (tilingLetter m n P k).vert ↔
      vertEdge (i.val : ℤ) (k.val : ℤ) ∈ tilingVertEdges m n P := by
  simp only [tilingLetter_def, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_tilingLetter_horiz_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} {k : Fin n}
    {y : Fin (m + 1)} :
    y ∈ (tilingLetter m n P k).horiz ↔
      horizEdge (y.val : ℤ) (k.val : ℤ) ∈ tilingHorizEdges m n P := by
  simp only [tilingLetter_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The `n`-letter cross-section word associated to a finite partition `P` of `rectBoard m n`. -/
def tilingWord (m n : ℕ) (P : Finpartition (rectBoard m n)) : Fin n → Letter m :=
  tilingLetter m n P

/-- Definitional unfolding of `tilingWord`. -/
theorem tilingWord_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingWord m n P = tilingLetter m n P := by rfl

@[simp]
theorem tilingWord_apply (m n : ℕ) (P : Finpartition (rectBoard m n)) (k : Fin n) :
    tilingWord m n P k = tilingLetter m n P k := by rfl

/-- Intersecting `tilingEdges m n P` with the `k`-th column cross-section `[0, m] × [k, k + 1)` and
translating second coordinates by `-(k : ℤ)` recovers `(tilingWord m n P k).toEdgeSet`, which is a
subset of `crossSectionEdges m`. -/
theorem image_shiftEdgeSecond_tilingCrossSection (m n : ℕ) (P : Finpartition (rectBoard m n))
    (k : Fin n) :
    (tilingEdges m n P ∩ crossSectionStripEdges m (k.val : ℤ)).image
        (shiftEdgeSecond (-(k.val : ℤ))) =
      (tilingWord m n P k).toEdgeSet := by
  ext e
  rw [Finset.mem_image, tilingWord_apply, Letter.toEdgeSet_def, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    rcases Finset.mem_inter.mp he₀ with ⟨heTil, heStrip⟩
    rw [crossSectionStripEdges_def, Finset.mem_union, Finset.mem_image, Finset.mem_image] at heStrip
    rcases heStrip with ⟨i, hi, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [Finset.mem_Ico] at hi
      rw [vertEdge_mem_tilingEdges_iff] at heTil
      let i' : Fin m := ⟨i.toNat, by omega⟩
      have hi_eq : (i'.val : ℤ) = i := Int.toNat_of_nonneg hi.1
      refine Or.inl ⟨i', mem_tilingLetter_vert_iff.mpr (hi_eq.symm ▸ heTil), ?_⟩
      rw [shiftEdgeSecond_vertEdge, vertEdge_def, hi_eq, add_neg_cancel]
    · rw [Finset.mem_Icc] at hy
      rw [horizEdge_mem_tilingEdges_iff] at heTil
      let y' : Fin (m + 1) := ⟨y.toNat, by omega⟩
      have hy_eq : (y'.val : ℤ) = y := Int.toNat_of_nonneg hy.1
      refine Or.inr ⟨y', mem_tilingLetter_horiz_iff.mpr (hy_eq.symm ▸ heTil), ?_⟩
      rw [shiftEdgeSecond_horizEdge, horizEdge_def, hy_eq, add_neg_cancel, zero_add]
  · rintro (⟨i, hi, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨vertEdge (i.val : ℤ) (k.val : ℤ), Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact vertEdge_mem_tilingEdges_iff.mpr (mem_tilingLetter_vert_iff.mp hi)
      · exact vertEdge_mem_crossSectionStripEdges_iff.mpr
          ⟨⟨Int.natCast_nonneg i.val, Int.ofNat_lt.mpr i.isLt⟩, rfl⟩
      · rw [shiftEdgeSecond_vertEdge, vertEdge_def, add_neg_cancel]
    · refine ⟨horizEdge (y.val : ℤ) (k.val : ℤ), Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact horizEdge_mem_tilingEdges_iff.mpr (mem_tilingLetter_horiz_iff.mp hy)
      · exact horizEdge_mem_crossSectionStripEdges_iff.mpr
          ⟨⟨Int.natCast_nonneg y.val, Int.ofNat_le.mpr (Nat.le_of_lt_succ y.isLt)⟩, rfl⟩
      · rw [shiftEdgeSecond_horizEdge, horizEdge_def, add_neg_cancel, zero_add]

/-- One-based column formulation (`1 ≤ j ≤ n`): intersecting `tilingEdges m n P` with
`[0, m] × [j - 1, j)` and subtracting `j - 1` from the second coordinates yields the `j`-th letter
edge set `(tilingWord m n P ⟨j - 1, _⟩).toEdgeSet ⊆ crossSectionEdges m`. -/
theorem image_shiftEdgeSecond_tilingCrossSection_oneBased {m n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (P : Finpartition (rectBoard m n)) :
    (tilingEdges m n P ∩ crossSectionStripEdges m ((j : ℤ) - 1)).image
        (shiftEdgeSecond (-((j : ℤ) - 1))) =
      (tilingWord m n P ⟨j - 1, by omega⟩).toEdgeSet ∧
    (tilingWord m n P ⟨j - 1, by omega⟩).toEdgeSet ⊆ crossSectionEdges m := by
  have hj_eq : (((⟨j - 1, by omega⟩ : Fin n).val : ℕ) : ℤ) = (j : ℤ) - 1 := by
    dsimp only; omega
  rw [← hj_eq, image_shiftEdgeSecond_tilingCrossSection]
  exact ⟨rfl, Letter.toEdgeSet_subset_crossSectionEdges _⟩

/-- Counterexample on the non-degenerate `3 × 3` grid demonstrating that subtracting `j` (rather
than `j - 1`) from second coordinates of `[0, m] × [j - 1, j)` fails to map into
`crossSectionEdges`: `gridTilings 3 3` is nonempty, and for every `P ∈ gridTilings 3 3` at `j = 1`,
the mandatory top border edge `horizEdge 0 0` lies in `tilingEdges 3 3 P ∩ crossSectionStripEdges 3
0`, while shifting its second coordinates by `-1` yields `s((0, -1), (0, 0)) ∉ crossSectionEdges 3`.
-/
theorem crossSection_shift_by_j_notMem_crossSectionEdges :
    (gridTilings 3 3).Nonempty ∧
    ∀ P ∈ gridTilings 3 3,
      horizEdge 0 0 ∈ tilingEdges 3 3 P ∩ crossSectionStripEdges 3 0 ∧
      shiftEdgeSecond (-(1 : ℤ)) (horizEdge 0 0) =
        s(((0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ))) ∧
      s(((0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ))) ∉ crossSectionEdges 3 ∧
      ¬ (tilingEdges 3 3 P ∩ crossSectionStripEdges 3 0).image (shiftEdgeSecond (-(1 : ℤ))) ⊆
          crossSectionEdges 3 := by
  have hne : (gridTilings 3 3).Nonempty :=
    ⟨singleRectTiling (by decide) (by decide),
      singleRectTiling_mem_gridTilings (by decide) (by decide)⟩
  have hnotMem : s(((0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ))) ∉ crossSectionEdges 3 := by
    rw [crossSectionEdges_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rintro (⟨i, _, hEq⟩ | ⟨y, _, hEq⟩) <;>
      · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  refine ⟨hne, fun P _ ↦ ?_⟩
  have hmem : horizEdge 0 0 ∈ tilingEdges 3 3 P ∩ crossSectionStripEdges 3 0 :=
    Finset.mem_inter.mpr ⟨horizEdge_mem_tilingEdges_iff.mpr
      (horizEdge_zero_mem_tilingHorizEdges (by decide) le_rfl (by decide) P),
      horizEdge_mem_crossSectionStripEdges_iff.mpr ⟨⟨le_rfl, by decide⟩, rfl⟩⟩
  have hshift : shiftEdgeSecond (-(1 : ℤ)) (horizEdge 0 0) =
      s(((0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ))) := by
    rw [horizEdge_def, shiftEdgeSecond_pair]; norm_num
  exact ⟨hmem, hshift, hnotMem, fun hsub ↦
    hnotMem (hsub (hshift ▸ Finset.mem_image_of_mem (shiftEdgeSecond (-(1 : ℤ))) hmem))⟩

private lemma mem_tilingVertEdges_dest {m n : ℕ} {P : Finpartition (rectBoard m n)}
    {e : Sym2 (ℤ × ℤ)} (he : e ∈ tilingVertEdges m n P) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j ≤ n ∧ e = vertEdge i j := by
  have he' := tilingVertEdges_subset_vertGridEdges m n P he
  rw [vertGridEdges_def] at he'
  rcases Finset.mem_image.mp he' with ⟨⟨i, j⟩, hij, rfl⟩
  rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
  exact ⟨i, j, (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2,
    (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, rfl⟩

private lemma mem_tilingHorizEdges_dest {m n : ℕ} {P : Finpartition (rectBoard m n)}
    {e : Sym2 (ℤ × ℤ)} (he : e ∈ tilingHorizEdges m n P) :
    ∃ y j : ℤ, 0 ≤ y ∧ y ≤ m ∧ 0 ≤ j ∧ j < n ∧ e = horizEdge y j := by
  have he' := tilingHorizEdges_subset_horizGridEdges m n P he
  rw [horizGridEdges_def] at he'
  rcases Finset.mem_image.mp he' with ⟨⟨y, j⟩, hyj, rfl⟩
  rcases Finset.mem_product.mp hyj with ⟨hy, hj⟩
  exact ⟨y, j, (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2,
    (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2, rfl⟩

private lemma tilingEdges_subset_of_tilingWord_eq {m n : ℕ} (hn : 0 < n)
    {P Q : Finpartition (rectBoard m n)} (hw : tilingWord m n P = tilingWord m n Q) :
    tilingEdges m n P ⊆ tilingEdges m n Q := by
  rw [tilingEdges_eq_union, tilingEdges_eq_union]
  refine Finset.union_subset_union (fun e he ↦ ?_) (fun e he ↦ ?_)
  · obtain ⟨i, j, hi0, him, hj0, hjn, rfl⟩ := mem_tilingVertEdges_dest he
    by_cases hjn_eq : j = n
    · subst hjn_eq; exact vertEdge_natCast_mem_tilingVertEdges hn hi0 him Q
    · let i' : Fin m := ⟨i.toNat, by omega⟩
      let k' : Fin n := ⟨j.toNat, by omega⟩
      have hi_eq : (i'.val : ℤ) = i := Int.toNat_of_nonneg hi0
      have hj_eq : (k'.val : ℤ) = j := Int.toNat_of_nonneg hj0
      have hmem : i' ∈ (tilingWord m n P k').vert := by
        rw [tilingWord_apply, mem_tilingLetter_vert_iff, hi_eq, hj_eq]; exact he
      rw [hw, tilingWord_apply, mem_tilingLetter_vert_iff, hi_eq, hj_eq] at hmem
      exact hmem
  · obtain ⟨y, j, hy0, hym, hj0, hjn, rfl⟩ := mem_tilingHorizEdges_dest he
    let y' : Fin (m + 1) := ⟨y.toNat, by omega⟩
    let k' : Fin n := ⟨j.toNat, by omega⟩
    have hy_eq : (y'.val : ℤ) = y := Int.toNat_of_nonneg hy0
    have hj_eq : (k'.val : ℤ) = j := Int.toNat_of_nonneg hj0
    have hmem : y' ∈ (tilingWord m n P k').horiz := by
      rw [tilingWord_apply, mem_tilingLetter_horiz_iff, hy_eq, hj_eq]; exact he
    rw [hw, tilingWord_apply, mem_tilingLetter_horiz_iff, hy_eq, hj_eq] at hmem
    exact hmem

/-- Two rectangular tilings `P, Q ∈ gridTilings m n` have the same `tilingWord` if and only if they
are equal. -/
theorem tilingWord_eq_iff {m n : ℕ} {P Q : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) (hQ : Q ∈ gridTilings m n) :
    tilingWord m n P = tilingWord m n Q ↔ P = Q := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEmpty : rectBoard m 0 = ∅ := rectBoard_zero_right m
    ext A
    exact ⟨fun hA ↦ absurd (hEmpty ▸ P.subset hA) (by simp [(P.nonempty_of_mem_parts hA).ne_empty]),
      fun hA ↦ absurd (hEmpty ▸ Q.subset hA) (by simp [(Q.nonempty_of_mem_parts hA).ne_empty])⟩
  · exact (tilingEdges_eq_iff hP hQ).mp (Finset.Subset.antisymm
      (tilingEdges_subset_of_tilingWord_eq hn hw)
      (tilingEdges_subset_of_tilingWord_eq hn hw.symm))

/-- `tilingWord m n` is injective on `gridTilings m n`. -/
theorem tilingWord_injective {m n : ℕ} {P Q : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) (hQ : Q ∈ gridTilings m n)
    (hw : tilingWord m n P = tilingWord m n Q) : P = Q :=
  (tilingWord_eq_iff hP hQ).mp hw

end CrossSectionExtraction

/-! ### Forward Direction: Every Grid Tiling Produces a Legal Grammar Word -/

section TilingToGrammarWord

/-- Four-corner Cartesian closure of rectangular tiles: if `(r₁, c₁)` and `(r₂, c₂)` belong to
`rectBoard m n` and `(r₁, c₂)` and `(r₂, c₁)` lie in the same rectangular part of `P ∈ gridTilings`
as `(r₁, c₁)`, then the fourth corner `(r₂, c₂)` also lies in that part. -/
private lemma part_fourth_corner_eq {m n : ℕ} {P : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) {r₁ r₂ c₁ c₂ : ℤ}
    (h00 : (r₁, c₁) ∈ rectBoard m n) (h11 : (r₂, c₂) ∈ rectBoard m n)
    (h01 : P.part (r₁, c₂) = P.part (r₁, c₁))
    (h10 : P.part (r₂, c₁) = P.part (r₁, c₁)) :
    P.part (r₂, c₂) = P.part (r₁, c₁) := by
  have hb00 := mem_rectBoard.mp h00
  have hb11 := mem_rectBoard.mp h11
  have h01B : (r₁, c₂) ∈ rectBoard m n :=
    mem_rectBoard.mpr ⟨hb00.1, hb00.2.1, hb11.2.2.1, hb11.2.2.2⟩
  have h10B : (r₂, c₁) ∈ rectBoard m n :=
    mem_rectBoard.mpr ⟨hb11.1, hb11.2.1, hb00.2.2.1, hb00.2.2.2⟩
  have hpart_mem : P.part (r₁, c₁) ∈ P.parts := P.part_mem.mpr h00
  rcases isAxisRect_iff.mp ((isRectTiling_univ_iff.mp (mem_gridTilings_iff.mp hP)) _ hpart_mem) with
    ⟨t, v, hv⟩
  have hm01 : (r₁, c₂) ∈ t.cellsAt v := hv ▸ h01 ▸ P.mem_part h01B
  have hm10 : (r₂, c₁) ∈ t.cellsAt v := hv ▸ h10 ▸ P.mem_part h10B
  rw [RectTile.mem_cellsAt] at hm01 hm10
  have hm11 : (r₂, c₂) ∈ P.part (r₁, c₁) :=
    hv.symm ▸ RectTile.mem_cellsAt.mpr ⟨hm10.1, hm10.2.1, hm01.2.2.1, hm01.2.2.2⟩
  exact P.part_eq_of_mem hpart_mem hm11

/-- For `1 ≤ m` and `0 < n`, the initial cross-section letter `tilingLetter m n P ⟨0, hn⟩` of any
partition `P` of `rectBoard m n` belongs to `startingLetters m`. -/
theorem tilingLetter_zero_mem_startingLetters {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (P : Finpartition (rectBoard m n)) :
    tilingLetter m n P ⟨0, hn⟩ ∈ startingLetters m := by
  rw [mem_startingLetters_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [mem_tilingLetter_vert_iff, Finset.mem_univ, iff_true]
    exact vertEdge_zero_mem_tilingVertEdges hn (Int.natCast_nonneg i.val)
      (Int.ofNat_lt.mpr i.isLt) P
  · rw [mem_tilingLetter_horiz_iff]
    exact horizEdge_zero_mem_tilingHorizEdges hm le_rfl (Int.ofNat_lt.mpr hn) P
  · rw [mem_tilingLetter_horiz_iff]
    exact horizEdge_natCast_mem_tilingHorizEdges hm le_rfl (Int.ofNat_lt.mpr hn) P

/-- For `1 ≤ m` and `P ∈ gridTilings m n`, each consecutive cross-section letter
`tilingLetter m n P ⟨k.val + 1, hk⟩` is a legal follower of `tilingLetter m n P k`. -/
theorem tilingLetter_succ_mem_followers {m n : ℕ} (hm : 1 ≤ m) {P : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) (k : Fin n) (hk : k.val + 1 < n) :
    tilingLetter m n P ⟨k.val + 1, hk⟩ ∈ followers (tilingLetter m n P k) := by
  rw [mem_followers_iff, isLegalFollower_iff_local]
  intro y
  dsimp only
  let c : ℤ := k.val
  have hc0 : 0 ≤ c := Int.natCast_nonneg k.val
  have hc1 : c + 1 < n := by omega
  have hk_cast : (((⟨k.val + 1, hk⟩ : Fin n).val : ℕ) : ℤ) = c + 1 := by simp [c]
  by_cases hy0 : y.val = 0
  · have hL : y ∈ (tilingLetter m n P k).horiz := by
      rw [mem_tilingLetter_horiz_iff, hy0]; simp only [Nat.cast_zero]
      exact horizEdge_zero_mem_tilingHorizEdges hm hc0 (by omega) P
    have hL' : y ∈ (tilingLetter m n P ⟨k.val + 1, hk⟩).horiz := by
      rw [mem_tilingLetter_horiz_iff, hy0, hk_cast]; simp only [Nat.cast_zero]
      exact horizEdge_zero_mem_tilingHorizEdges hm (by omega) hc1 P
    exact ⟨fun _ ↦ ⟨hL, hL'⟩, fun _ ↦ ⟨fun _ ↦ hL, fun _ ↦ hL'⟩⟩
  · by_cases hym : y.val = m
    · have hL : y ∈ (tilingLetter m n P k).horiz := by
        rw [mem_tilingLetter_horiz_iff, hym]
        exact horizEdge_natCast_mem_tilingHorizEdges hm hc0 (by omega) P
      have hL' : y ∈ (tilingLetter m n P ⟨k.val + 1, hk⟩).horiz := by
        rw [mem_tilingLetter_horiz_iff, hym, hk_cast]
        exact horizEdge_natCast_mem_tilingHorizEdges hm (by omega) hc1 P
      exact ⟨fun _ ↦ ⟨hL, hL'⟩, fun _ ↦ ⟨fun _ ↦ hL, fun _ ↦ hL'⟩⟩
    · have hy_pos : 0 < y.val := Nat.pos_of_ne_zero hy0
      have hy_lt : y.val < m := by omega
      let ry : ℤ := y.val
      have hry0 : 0 < ry := by omega
      have hrym : ry < m := by omega
      have hb00 : (ry - 1, c) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨by omega, by omega, hc0, by omega⟩
      have hb01 : (ry - 1, c + 1) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨by omega, by omega, by omega, hc1⟩
      have hb10 : (ry, c) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨by omega, hrym, hc0, by omega⟩
      have hb11 : (ry, c + 1) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨by omega, hrym, by omega, hc1⟩
      have habv_iff :
          (∃ h : 0 < y.val,
            (⟨y.val - 1, by omega⟩ : Fin m) ∈ (tilingLetter m n P ⟨k.val + 1, hk⟩).vert) ↔
            P.part (ry - 1, c) ≠ P.part (ry - 1, c + 1) := by
        simp only [hy_pos, exists_true_left, mem_tilingLetter_vert_iff, hk_cast,
          vertEdge_mem_tilingVertEdges_iff]
        have hy1 : (((y.val - 1 : ℕ) : ℤ)) = ry - 1 := by dsimp [ry]; omega
        have hc_sub : c + 1 - 1 = c := by omega
        rw [hy1, hc_sub]
        exact ⟨fun h ↦ h.2, fun hne ↦ ⟨⟨by omega, by omega, by omega, by omega⟩, hne⟩⟩
      have hbel_iff :
          (∃ h : y.val < m,
            (⟨y.val, h⟩ : Fin m) ∈ (tilingLetter m n P ⟨k.val + 1, hk⟩).vert) ↔
            P.part (ry, c) ≠ P.part (ry, c + 1) := by
        simp only [hy_lt, exists_true_left, mem_tilingLetter_vert_iff, hk_cast,
          vertEdge_mem_tilingVertEdges_iff]
        have hc_sub : c + 1 - 1 = c := by omega
        change (_ ∧ P.part (ry, c + 1 - 1) ≠ P.part (ry, c + 1)) ↔ _
        rw [hc_sub]
        exact ⟨fun h ↦ h.2, fun hne ↦ ⟨⟨by omega, hrym, by omega, by omega⟩, hne⟩⟩
      have hL_iff : y ∈ (tilingLetter m n P k).horiz ↔
          P.part (ry - 1, c) ≠ P.part (ry, c) := by
        rw [mem_tilingLetter_horiz_iff, horizEdge_mem_tilingHorizEdges_iff]
        exact ⟨fun h ↦ h.2, fun hne ↦ ⟨⟨by omega, by omega, hc0, by omega⟩, hne⟩⟩
      have hL'_iff : y ∈ (tilingLetter m n P ⟨k.val + 1, hk⟩).horiz ↔
          P.part (ry - 1, c + 1) ≠ P.part (ry, c + 1) := by
        rw [mem_tilingLetter_horiz_iff, hk_cast, horizEdge_mem_tilingHorizEdges_iff]
        exact ⟨fun h ↦ h.2, fun hne ↦ ⟨⟨by omega, by omega, by omega, hc1⟩, hne⟩⟩
      rw [habv_iff, hbel_iff, hL_iff, hL'_iff]
      refine ⟨fun hne_iff ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · by_cases htop : P.part (ry - 1, c) = P.part (ry - 1, c + 1)
        · have hbot : P.part (ry, c) ≠ P.part (ry, c + 1) :=
            fun hbot_eq ↦ hne_iff ⟨fun h ↦ absurd htop h, fun h ↦ absurd hbot_eq h⟩
          refine ⟨fun hleft ↦ hbot ?_, fun hright ↦ hbot ?_⟩
          · have h4 := part_fourth_corner_eq hP hb00 hb11 htop.symm hleft.symm
            exact hleft.symm.trans h4.symm
          · have h4 := part_fourth_corner_eq hP hb01 hb10 htop hright.symm
            exact h4.trans hright
        · have hbot : P.part (ry, c) = P.part (ry, c + 1) :=
            Classical.byContradiction fun hbot_ne ↦ hne_iff ⟨fun _ ↦ hbot_ne, fun _ ↦ htop⟩
          refine ⟨fun hleft ↦ htop ?_, fun hright ↦ htop ?_⟩
          · have h4 := part_fourth_corner_eq hP hb10 hb01 hbot.symm hleft
            exact hleft.trans h4.symm
          · have h4 := part_fourth_corner_eq hP hb11 hb00 hbot hright
            exact h4.trans hright.symm
      · rw [Classical.not_not] at h1 h2
        rw [← h1, ← h2]

/-- For `1 ≤ m`, every exact rectangular tiling `P ∈ gridTilings m n` produces a legal grammar word
`tilingWord m n P ∈ grammarWords m n`. -/
theorem tilingWord_mem_grammarWords {m n : ℕ} (hm : 1 ≤ m) {P : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) :
    tilingWord m n P ∈ grammarWords m n := by
  rw [mem_grammarWords_iff, isGrammarWord_def]
  exact ⟨fun hn ↦ tilingLetter_zero_mem_startingLetters hm hn P,
    fun k hk ↦ tilingLetter_succ_mem_followers hm hP k hk⟩

end TilingToGrammarWord

/-! ### Reverse Direction: Reconstructing the Unique Grid Tiling from a Grammar Word -/

section GrammarWordToTiling

/-- Predicate indicating whether vertical unit segment `vertEdge i j` is present in the edge
configuration encoded by `w : Fin n → Letter m` (including the mandatory right border `j = n`). -/
private def wordHasVert {m n : ℕ} (w : Fin n → Letter m) (i j : ℤ) : Prop :=
  ∃ hi : 0 ≤ i ∧ i < m,
    j = n ∨ ∃ hj : 0 ≤ j ∧ j < n,
      (⟨i.toNat, by omega⟩ : Fin m) ∈ (w ⟨j.toNat, by omega⟩).vert

/-- Predicate indicating whether horizontal unit segment `horizEdge y j` is present in the edge
configuration encoded by `w : Fin n → Letter m`. -/
private def wordHasHoriz {m n : ℕ} (w : Fin n → Letter m) (y j : ℤ) : Prop :=
  ∃ hy : 0 ≤ y ∧ y ≤ m,
    ∃ hj : 0 ≤ j ∧ j < n,
      (⟨y.toNat, by omega⟩ : Fin (m + 1)) ∈ (w ⟨j.toNat, by omega⟩).horiz

private lemma wordHasVert_fin_iff {m n : ℕ} (w : Fin n → Letter m) (i : Fin m) (k : Fin n) :
    wordHasVert w (i.val : ℤ) (k.val : ℤ) ↔ i ∈ (w k).vert := by
  unfold wordHasVert
  refine ⟨?_, fun h ↦ ⟨⟨Int.natCast_nonneg i.val, Int.ofNat_lt.mpr i.isLt⟩,
    Or.inr ⟨⟨Int.natCast_nonneg k.val, Int.ofNat_lt.mpr k.isLt⟩, by simpa using h⟩⟩⟩
  rintro ⟨_, hkn | ⟨_, h⟩⟩
  · exact absurd hkn (by omega)
  · simpa using h

private lemma wordHasHoriz_fin_iff {m n : ℕ} (w : Fin n → Letter m) (y : Fin (m + 1)) (k : Fin n) :
    wordHasHoriz w (y.val : ℤ) (k.val : ℤ) ↔ y ∈ (w k).horiz := by
  unfold wordHasHoriz
  refine ⟨fun ⟨_, _, h⟩ ↦ by simpa using h, fun h ↦
    ⟨⟨Int.natCast_nonneg y.val, Int.ofNat_le.mpr (Nat.le_of_lt_succ y.isLt)⟩,
     ⟨Int.natCast_nonneg k.val, Int.ofNat_lt.mpr k.isLt⟩, by simpa using h⟩⟩

private lemma wordHasVert_eq_fin_iff {m n : ℕ} (w : Fin n → Letter m) {i j : ℤ}
    {i' : Fin m} {k : Fin n} (hi : i = i'.val) (hj : j = k.val) :
    wordHasVert w i j ↔ i' ∈ (w k).vert := by
  subst hi hj; exact wordHasVert_fin_iff w i' k

private lemma wordHasHoriz_eq_fin_iff {m n : ℕ} (w : Fin n → Letter m) {y j : ℤ}
    {y' : Fin (m + 1)} {k : Fin n} (hy : y = y'.val) (hj : j = k.val) :
    wordHasHoriz w y j ↔ y' ∈ (w k).horiz := by
  subst hy hj; exact wordHasHoriz_fin_iff w y' k

private lemma wordHasVert_natCast {m n : ℕ} (w : Fin n → Letter m) {i : ℤ} (hi0 : 0 ≤ i)
    (him : i < m) : wordHasVert w i n :=
  ⟨⟨hi0, him⟩, Or.inl rfl⟩

private lemma wordHasVert_zero {m n : ℕ} {w : Fin n → Letter m} (hw : w ∈ grammarWords m n)
    (hn : 0 < n) {i : ℤ} (hi0 : 0 ≤ i) (him : i < m) : wordHasVert w i 0 := by
  let i' : Fin m := ⟨i.toNat, by omega⟩
  rw [wordHasVert_eq_fin_iff w (i' := i') (Int.toNat_of_nonneg hi0).symm (k := ⟨0, hn⟩) (by simp),
    (mem_startingLetters_iff.mp ((mem_grammarWords_iff.mp hw).1 hn)).1]
  exact Finset.mem_univ i'

private lemma wordHasHoriz_zero {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) {j : ℤ} (hj0 : 0 ≤ j) (hjn : j < n) :
    wordHasHoriz w 0 j := by
  let k : Fin n := ⟨j.toNat, by omega⟩
  rw [wordHasHoriz_eq_fin_iff w (y' := 0) (by simp) (k := k) (Int.toNat_of_nonneg hj0).symm]
  exact ((mem_alefBet_iff hm).mp (mem_alefBet_of_mem_grammarWords hm hw k)).1

private lemma wordHasHoriz_natCast {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) {j : ℤ} (hj0 : 0 ≤ j) (hjn : j < n) :
    wordHasHoriz w m j := by
  let k : Fin n := ⟨j.toNat, by omega⟩
  rw [wordHasHoriz_eq_fin_iff w (y' := Fin.last m) (by simp) (k := k)
    (Int.toNat_of_nonneg hj0).symm]
  exact ((mem_alefBet_iff hm).mp (mem_alefBet_of_mem_grammarWords hm hw k)).2.1

private lemma wordHasVert_iff_of_not_wordHasHoriz {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) {y j : ℤ} (hy0 : 0 < y) (hym : y < m)
    (hj0 : 0 ≤ j) (hjn : j < n) (hnh : ¬ wordHasHoriz w y j) :
    wordHasVert w (y - 1) j ↔ wordHasVert w y j := by
  let y' : Fin (m + 1) := ⟨y.toNat, by omega⟩
  let k : Fin n := ⟨j.toNat, by omega⟩
  have hy_eq : y = y'.val := (Int.toNat_of_nonneg (by omega)).symm
  have hj_eq : j = k.val := (Int.toNat_of_nonneg hj0).symm
  have hy'_pos : 0 < y'.val := by dsimp [y']; omega
  have hy'_lt : y'.val < m := by dsimp [y']; omega
  have hend := ((mem_alefBet_iff hm).mp (mem_alefBet_of_mem_grammarWords hm hw k)).2.2 y'
  have hnot_mem : y' ∉ (w k).horiz := fun hm_h ↦
    hnh ((wordHasHoriz_eq_fin_iff w hy_eq hj_eq).mpr hm_h)
  have hiff := Classical.not_not.mp (mt hend hnot_mem)
  simp only [hy'_pos, hy'_lt, exists_true_left] at hiff
  have hv1 := wordHasVert_eq_fin_iff w (i := y - 1) (j := j)
    (i' := ⟨y'.val - 1, by omega⟩) (k := k) (by dsimp [y']; omega) hj_eq
  have hv2 := wordHasVert_eq_fin_iff w (i := y) (j := j)
    (i' := ⟨y'.val, hy'_lt⟩) (k := k) (by dsimp [y']; omega) hj_eq
  exact hv1.trans (hiff.trans hv2.symm)

private lemma word_step_local {m n : ℕ} {w : Fin n → Letter m} (hw : w ∈ grammarWords m n)
    {y j : ℤ} (hy0 : 0 < y) (hym : y < m) (hj0 : 0 ≤ j) (hjn1 : j + 1 < n) :
    (¬ (wordHasVert w (y - 1) (j + 1) ↔ wordHasVert w y (j + 1)) →
      wordHasHoriz w y j ∧ wordHasHoriz w y (j + 1)) ∧
    (¬ wordHasVert w (y - 1) (j + 1) ∧ ¬ wordHasVert w y (j + 1) →
      (wordHasHoriz w y (j + 1) ↔ wordHasHoriz w y j)) := by
  let y' : Fin (m + 1) := ⟨y.toNat, by omega⟩
  let k : Fin n := ⟨j.toNat, by omega⟩
  have hk1 : k.val + 1 < n := by dsimp [k]; omega
  let k' : Fin n := ⟨k.val + 1, hk1⟩
  have hy_eq : y = y'.val := (Int.toNat_of_nonneg (by omega)).symm
  have hj_eq : j = k.val := (Int.toNat_of_nonneg hj0).symm
  have hj1_eq : j + 1 = k'.val := by dsimp [k', k]; omega
  have hy'_pos : 0 < y'.val := by dsimp [y']; omega
  have hy'_lt : y'.val < m := by dsimp [y']; omega
  have hfol := (mem_grammarWords_iff.mp hw).2 k hk1
  have hloc := (isLegalFollower_iff_local.mp (mem_followers_iff.mp hfol)) y'
  dsimp only at hloc
  simp only [hy'_pos, hy'_lt, exists_true_left] at hloc
  have hv1 := wordHasVert_eq_fin_iff w (i := y - 1) (j := j + 1)
    (i' := ⟨y'.val - 1, by omega⟩) (k := k') (by dsimp [y']; omega) hj1_eq
  have hv2 := wordHasVert_eq_fin_iff w (i := y) (j := j + 1)
    (i' := ⟨y'.val, hy'_lt⟩) (k := k') (by dsimp [y']; omega) hj1_eq
  have hh0 := wordHasHoriz_eq_fin_iff w hy_eq hj_eq
  have hh1 := wordHasHoriz_eq_fin_iff w hy_eq hj1_eq
  rw [hv1, hv2, hh0, hh1]
  exact hloc

private lemma const_on_Ico_of_step {Q : ℤ → Prop} {r₀ r₁ : ℤ}
    (hstep : ∀ y : ℤ, r₀ < y → y < r₁ → (Q (y - 1) ↔ Q y)) :
    ∀ i₁ i₂ : ℤ, r₀ ≤ i₁ → i₁ < r₁ → r₀ ≤ i₂ → i₂ < r₁ → (Q i₁ ↔ Q i₂) := by
  have hbase : ∀ d : ℕ, r₀ + d < r₁ → (Q (r₀ + d) ↔ Q r₀) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : r₀ + (d + 1 : ℕ) - 1 = r₀ + d := by omega
      have hs := hstep (r₀ + (d + 1 : ℕ)) (by omega) hd
      rw [h1] at hs
      exact hs.symm.trans (ih (by omega))
  intro i₁ i₂ h1lo h1hi h2lo h2hi
  have eq1 : i₁ = r₀ + (i₁ - r₀).toNat := by omega
  have eq2 : i₂ = r₀ + (i₂ - r₀).toNat := by omega
  have b1 := hbase (i₁ - r₀).toNat (by omega)
  have b2 := hbase (i₂ - r₀).toNat (by omega)
  rw [← eq1] at b1
  rw [← eq2] at b2
  exact b1.trans b2.symm

/-- A walled rectangular region `[r₀, r₁) × [c₀, c₁)` inside `rectBoard m n` whose four outer sides
consist entirely of edges in `(wordHasVert w, wordHasHoriz w)` and whose strict interior contains no
edges in `(wordHasVert w, wordHasHoriz w)`. -/
private structure IsWordBox {m n : ℕ} (w : Fin n → Letter m) (r₀ r₁ c₀ c₁ : ℤ) : Prop where
  bounds : 0 ≤ r₀ ∧ r₀ < r₁ ∧ r₁ ≤ m ∧ 0 ≤ c₀ ∧ c₀ < c₁ ∧ c₁ ≤ n
  left_wall : ∀ i : ℤ, r₀ ≤ i → i < r₁ → wordHasVert w i c₀
  right_wall : ∀ i : ℤ, r₀ ≤ i → i < r₁ → wordHasVert w i c₁
  no_int_vert : ∀ i j : ℤ, r₀ ≤ i → i < r₁ → c₀ < j → j < c₁ → ¬ wordHasVert w i j
  top_wall : ∀ j : ℤ, c₀ ≤ j → j < c₁ → wordHasHoriz w r₀ j
  bot_wall : ∀ j : ℤ, c₀ ≤ j → j < c₁ → wordHasHoriz w r₁ j
  no_int_horiz : ∀ y j : ℤ, r₀ < y → y < r₁ → c₀ ≤ j → j < c₁ → ¬ wordHasHoriz w y j

/-- Any two `IsWordBox` regions for the same word `w` that share a common cell coincide. -/
private lemma IsWordBox.eq_of_overlap {m n : ℕ} {w : Fin n → Letter m}
    {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℤ}
    (hb : IsWordBox w r₀ r₁ c₀ c₁) (hb' : IsWordBox w r₀' r₁' c₀' c₁')
    {r c : ℤ} (hrc : r₀ ≤ r ∧ r < r₁ ∧ c₀ ≤ c ∧ c < c₁)
    (hrc' : r₀' ≤ r ∧ r < r₁' ∧ c₀' ≤ c ∧ c < c₁') :
    r₀ = r₀' ∧ r₁ = r₁' ∧ c₀ = c₀' ∧ c₁ = c₁' := by
  have hc₀ : c₀ = c₀' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb.no_int_vert r c₀' hrc.1 hrc.2.1 hlt (by omega) (hb'.left_wall r hrc'.1 hrc'.2.1)
    · exact hb'.no_int_vert r c₀ hrc'.1 hrc'.2.1 hgt (by omega) (hb.left_wall r hrc.1 hrc.2.1)
  have hc₁ : c₁ = c₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb'.no_int_vert r c₁ hrc'.1 hrc'.2.1 (by omega) hlt (hb.right_wall r hrc.1 hrc.2.1)
    · exact hb.no_int_vert r c₁' hrc.1 hrc.2.1 (by omega) hgt (hb'.right_wall r hrc'.1 hrc'.2.1)
  have hr₀ : r₀ = r₀' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb.no_int_horiz r₀' c hlt (by omega) hrc.2.2.1 hrc.2.2.2
        (hb'.top_wall c hrc'.2.2.1 hrc'.2.2.2)
    · exact hb'.no_int_horiz r₀ c hgt (by omega) hrc'.2.2.1 hrc'.2.2.2
        (hb.top_wall c hrc.2.2.1 hrc.2.2.2)
  have hr₁ : r₁ = r₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb'.no_int_horiz r₁ c (by omega) hlt hrc'.2.2.1 hrc'.2.2.2
        (hb.bot_wall c hrc.2.2.1 hrc.2.2.2)
    · exact hb.no_int_horiz r₁' c (by omega) hgt hrc.2.2.1 hrc.2.2.2
        (hb'.bot_wall c hrc'.2.2.1 hrc'.2.2.2)
  exact ⟨hr₀, hr₁, hc₀, hc₁⟩

/-- Every cell `p ∈ rectBoard m n` belongs to an `IsWordBox` for `w ∈ grammarWords m n` (`1 ≤ m`).
-/
private lemma exists_isWordBox_of_mem_rectBoard {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) {p : ℤ × ℤ} (hp : p ∈ rectBoard m n) :
    ∃ r₀ r₁ c₀ c₁ : ℤ,
      (r₀ ≤ p.1 ∧ p.1 < r₁ ∧ c₀ ≤ p.2 ∧ p.2 < c₁) ∧ IsWordBox w r₀ r₁ c₀ c₁ := by
  classical
  have hb := mem_rectBoard.mp hp
  have hn : 0 < n := by omega
  let leftCols := (Finset.Icc 0 p.2).filter fun j ↦ wordHasVert w p.1 j
  have hLeft : leftCols.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hb.2.2.1⟩,
      wordHasVert_zero hw hn hb.1 hb.2.1⟩⟩
  let c₀ := leftCols.max' hLeft
  let rightCols := (Finset.Icc (p.2 + 1) (n : ℤ)).filter fun j ↦ wordHasVert w p.1 j
  have hRight : rightCols.Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      wordHasVert_natCast w hb.1 hb.2.1⟩⟩
  let c₁ := rightCols.min' hRight
  have hc₀_mem := Finset.mem_filter.mp (Finset.max'_mem leftCols hLeft)
  have hc₀_icc := Finset.mem_Icc.mp hc₀_mem.1
  have hc₁_mem := Finset.mem_filter.mp (Finset.min'_mem rightCols hRight)
  have hc₁_icc := Finset.mem_Icc.mp hc₁_mem.1
  let topRows := (Finset.Icc 0 p.1).filter fun y ↦ wordHasHoriz w y c₀
  have hTop : topRows.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hb.1⟩,
      wordHasHoriz_zero hm hw hc₀_icc.1 (by omega)⟩⟩
  let r₀ := topRows.max' hTop
  let botRows := (Finset.Icc (p.1 + 1) (m : ℤ)).filter fun y ↦ wordHasHoriz w y c₀
  have hBot : botRows.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      wordHasHoriz_natCast hm hw hc₀_icc.1 (by omega)⟩⟩
  let r₁ := botRows.min' hBot
  have hr₀_mem := Finset.mem_filter.mp (Finset.max'_mem topRows hTop)
  have hr₀_icc := Finset.mem_Icc.mp hr₀_mem.1
  have hr₁_mem := Finset.mem_filter.mp (Finset.min'_mem botRows hBot)
  have hr₁_icc := Finset.mem_Icc.mp hr₁_mem.1
  have hno_vert_p1 : ∀ j : ℤ, c₀ < j → j < c₁ → ¬ wordHasVert w p.1 j := by
    intro j hjlo hjhi hv
    by_cases hjp : j ≤ p.2
    · have := Finset.le_max' leftCols j
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjp⟩, hv⟩)
      omega
    · have := Finset.min'_le rightCols j
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv⟩)
      omega
  have hno_horiz_c₀ : ∀ y : ℤ, r₀ < y → y < r₁ → ¬ wordHasHoriz w y c₀ := by
    intro y hylo hyhi hh
    by_cases hyp : y ≤ p.1
    · have := Finset.le_max' topRows y
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hyp⟩, hh⟩)
      omega
    · have := Finset.min'_le botRows y
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hh⟩)
      omega
  have hleft_wall : ∀ i : ℤ, r₀ ≤ i → i < r₁ → wordHasVert w i c₀ := by
    have hconst := const_on_Ico_of_step (Q := fun i ↦ wordHasVert w i c₀) (r₀ := r₀) (r₁ := r₁)
      fun y hylo hyhi ↦ wordHasVert_iff_of_not_wordHasHoriz hm hw (by omega) (by omega)
        hc₀_icc.1 (by omega) (hno_horiz_c₀ y hylo hyhi)
    exact fun i hilo hihi ↦ (hconst i p.1 hilo hihi hr₀_icc.2 (by omega)).mpr hc₀_mem.2
  have hprop : ∀ d : ℕ, c₀ + d < c₁ →
      (0 < d → ∀ i : ℤ, r₀ ≤ i → i < r₁ → ¬ wordHasVert w i (c₀ + d)) ∧
      wordHasHoriz w r₀ (c₀ + d) ∧ wordHasHoriz w r₁ (c₀ + d) ∧
      (∀ y : ℤ, r₀ < y → y < r₁ → ¬ wordHasHoriz w y (c₀ + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero, lt_self_iff_false, IsEmpty.forall_iff, true_and]
      exact ⟨hr₀_mem.2, hr₁_mem.2, hno_horiz_c₀⟩
    | succ d ih =>
      intro hd1
      obtain ⟨_, htop_d, hbot_d, hno_h_d⟩ := ih (by omega)
      let j := c₀ + (d : ℤ)
      have hj1_eq : c₀ + ((d + 1 : ℕ) : ℤ) = j + 1 := by dsimp [j]; omega
      rw [hj1_eq]
      have hj0 : 0 ≤ j := by dsimp [j]; omega
      have hjn1 : j + 1 < n := by omega
      have hconst_j1 := const_on_Ico_of_step (Q := fun i ↦ wordHasVert w i (j + 1))
        (r₀ := r₀) (r₁ := r₁) fun y hylo hyhi ↦ by
          by_contra hne
          exact hno_h_d y hylo hyhi
            ((word_step_local hw (by omega) (by omega) hj0 hjn1).1 hne).1
      have hnov_j1 : ∀ i : ℤ, r₀ ≤ i → i < r₁ → ¬ wordHasVert w i (j + 1) := fun i hilo hihi hvi ↦
        hno_vert_p1 (j + 1) (by dsimp [j]; omega) (by omega)
          ((hconst_j1 i p.1 hilo hihi hr₀_icc.2 (by omega)).mp hvi)
      have htop_j1 : wordHasHoriz w r₀ (j + 1) := by
        by_cases hr₀_zero : r₀ = 0
        · rw [hr₀_zero]; exact wordHasHoriz_zero hm hw (by omega) hjn1
        · have hloc := word_step_local hw (y := r₀) (by omega) (by omega) hj0 hjn1
          have hbel : ¬ wordHasVert w r₀ (j + 1) := hnov_j1 r₀ le_rfl (by omega)
          by_cases habv : wordHasVert w (r₀ - 1) (j + 1)
          · exact (hloc.1 fun hiff ↦ hbel (hiff.mp habv)).2
          · exact (hloc.2 ⟨habv, hbel⟩).mpr htop_d
      have hbot_j1 : wordHasHoriz w r₁ (j + 1) := by
        by_cases hr₁_m : r₁ = m
        · rw [hr₁_m]; exact wordHasHoriz_natCast hm hw (by omega) hjn1
        · have hloc := word_step_local hw (y := r₁) (by omega) (by omega) hj0 hjn1
          have habv : ¬ wordHasVert w (r₁ - 1) (j + 1) := hnov_j1 (r₁ - 1) (by omega) (by omega)
          by_cases hbel : wordHasVert w r₁ (j + 1)
          · exact (hloc.1 fun hiff ↦ habv (hiff.mpr hbel)).2
          · exact (hloc.2 ⟨habv, hbel⟩).mpr hbot_d
      have hno_h_j1 : ∀ y : ℤ, r₀ < y → y < r₁ → ¬ wordHasHoriz w y (j + 1) := fun y hylo hyhi ↦ by
        have hloc := word_step_local hw (y := y) (by omega) (by omega) hj0 hjn1
        rw [hloc.2 ⟨hnov_j1 (y - 1) (by omega) (by omega), hnov_j1 y (by omega) hyhi⟩]
        exact hno_h_d y hylo hyhi
      exact ⟨fun _ ↦ hnov_j1, htop_j1, hbot_j1, hno_h_j1⟩
  have hright_wall : ∀ i : ℤ, r₀ ≤ i → i < r₁ → wordHasVert w i c₁ := by
    by_cases hc₁_n : c₁ = n
    · intro i hilo hihi; rw [hc₁_n]; exact wordHasVert_natCast w (by omega) (by omega)
    · let d : ℕ := (c₁ - 1 - c₀).toNat
      have hd_lt : c₀ + d < c₁ := by dsimp [d]; omega
      have hj1_eq : (c₀ + d) + 1 = c₁ := by dsimp [d]; omega
      have hno_h_last := (hprop d hd_lt).2.2.2
      have hconst_c₁ := const_on_Ico_of_step (Q := fun i ↦ wordHasVert w i c₁)
        (r₀ := r₀) (r₁ := r₁) fun y hylo hyhi ↦ by
          by_contra hne
          have hloc := word_step_local hw (y := y) (j := c₀ + d) (by omega) (by omega)
            (by omega) (by omega)
          rw [hj1_eq] at hloc
          exact hno_h_last y hylo hyhi (hloc.1 hne).1
      exact fun i hilo hihi ↦ (hconst_c₁ i p.1 hilo hihi hr₀_icc.2 (by omega)).mpr hc₁_mem.2
  refine ⟨r₀, r₁, c₀, c₁, ⟨hr₀_icc.2, by omega, hc₀_icc.2, by omega⟩,
    ⟨⟨hr₀_icc.1, by omega, hr₁_icc.2, hc₀_icc.1, by omega, hc₁_icc.2⟩,
      hleft_wall, hright_wall, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hilo hihi hjlo hjhi
    let d : ℕ := (j - c₀).toNat
    have hj_eq : j = c₀ + d := by dsimp [d]; omega
    rw [hj_eq]; exact (hprop d (by omega)).1 (by dsimp [d]; omega) i hilo hihi
  · intro j hjlo hjhi
    let d : ℕ := (j - c₀).toNat
    have hj_eq : j = c₀ + d := by dsimp [d]; omega
    rw [hj_eq]; exact (hprop d (by omega)).2.1
  · intro j hjlo hjhi
    let d : ℕ := (j - c₀).toNat
    have hj_eq : j = c₀ + d := by dsimp [d]; omega
    rw [hj_eq]; exact (hprop d (by omega)).2.2.1
  · intro y j hylo hyhi hjlo hjhi
    let d : ℕ := (j - c₀).toNat
    have hj_eq : j = c₀ + d := by dsimp [d]; omega
    rw [hj_eq]; exact (hprop d (by omega)).2.2.2 y hylo hyhi

private def IsValidWordTile {m n : ℕ} (w : Fin n → Letter m) (A : Finset (ℤ × ℤ)) : Prop :=
  ∃ r₀ r₁ c₀ c₁ : ℤ,
    IsWordBox w r₀ r₁ c₀ c₁ ∧ A = rectCells (r₀, c₀) (r₁ - r₀).toNat (c₁ - c₀).toNat

private lemma isValidWordTile_subset_rectBoard {m n : ℕ} {w : Fin n → Letter m}
    {A : Finset (ℤ × ℤ)} (hA : IsValidWordTile w A) :
    A ⊆ rectBoard m n := by
  rcases hA with ⟨r₀, r₁, c₀, c₁, hbox, rfl⟩
  have hb := hbox.bounds
  intro q hq
  rw [mem_rectCells] at hq
  exact mem_rectBoard.mpr ⟨by omega, by omega, by omega, by omega⟩

/-- Reconstructs the unique rectangular tiling `P : Finpartition (rectBoard m n)` whose
cross-section word is `w ∈ grammarWords m n` (`1 ≤ m`). -/
noncomputable def tilingOfGrammarWord {m n : ℕ} (hm : 1 ≤ m) (w : Fin n → Letter m)
    (hw : w ∈ grammarWords m n) : Finpartition (rectBoard m n) where
  parts := @Finset.filter _ (IsValidWordTile w) (Classical.decPred _) (rectBoard m n).powerset
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    rcases (@Finset.mem_filter _ (IsValidWordTile w) (Classical.decPred _) _ _).mp hA with
      ⟨_, r₀, r₁, c₀, c₁, hb₁, rfl⟩
    rcases (@Finset.mem_filter _ (IsValidWordTile w) (Classical.decPred _) _ _).mp hC with
      ⟨_, r₀', r₁', c₀', c₁', hb₂, rfl⟩
    change Disjoint (rectCells (r₀, c₀) (r₁ - r₀).toNat (c₁ - c₀).toNat)
      (rectCells (r₀', c₀') (r₁' - r₀').toNat (c₁' - c₀').toNat)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hs₁ := hb₁.bounds; have hs₂ := hb₂.bounds
    rw [mem_rectCells] at hq₁ hq₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb₁.eq_of_overlap hb₂
      ⟨hq₁.1, by omega, hq₁.2.2.1, by omega⟩ ⟨hq₂.1, by omega, hq₂.2.2.1, by omega⟩
    exact hAC rfl
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext q
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A, hA, hqA⟩
      exact Finset.mem_powerset.mp
        ((@Finset.mem_filter _ (IsValidWordTile w) (Classical.decPred _) _ _).mp hA).1 hqA
    · intro hq
      obtain ⟨r₀, r₁, c₀, c₁, hqm, hbox⟩ := exists_isWordBox_of_mem_rectBoard hm hw hq
      have hs := hbox.bounds
      let A := rectCells (r₀, c₀) (r₁ - r₀).toNat (c₁ - c₀).toNat
      have hval : IsValidWordTile w A := ⟨r₀, r₁, c₀, c₁, hbox, rfl⟩
      refine ⟨A, (@Finset.mem_filter _ (IsValidWordTile w) (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_powerset.mpr (isValidWordTile_subset_rectBoard hval), hval⟩, ?_⟩
      exact mem_rectCells.mpr ⟨hqm.1, by omega, hqm.2.2.1, by omega⟩
  bot_notMem := by
    intro hbot
    rcases (@Finset.mem_filter _ (IsValidWordTile w) (Classical.decPred _) _ _).mp hbot with
      ⟨_, r₀, r₁, c₀, c₁, hbox, hEq⟩
    have hs := hbox.bounds
    have hmem : (r₀, c₀) ∈ (⊥ : Finset (ℤ × ℤ)) :=
      hEq ▸ mem_rectCells.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
    exact Finset.notMem_empty (r₀, c₀) hmem

private lemma mem_parts_tilingOfGrammarWord_iff {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) {A : Finset (ℤ × ℤ)} :
    A ∈ (tilingOfGrammarWord hm w hw).parts ↔ IsValidWordTile w A := by
  change A ∈ @Finset.filter _ (IsValidWordTile w) (Classical.decPred _) (rectBoard m n).powerset ↔ _
  rw [@Finset.mem_filter _ (IsValidWordTile w) (Classical.decPred _), Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isValidWordTile_subset_rectBoard h, h⟩⟩

/-- `tilingOfGrammarWord hm w hw` belongs to `gridTilings m n`. -/
theorem tilingOfGrammarWord_mem_gridTilings {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) :
    tilingOfGrammarWord hm w hw ∈ gridTilings m n := by
  rw [mem_gridTilings_iff, isRectTiling_univ_iff]
  intro A hA
  rcases (mem_parts_tilingOfGrammarWord_iff hm hw).mp hA with ⟨r₀, r₁, c₀, c₁, hbox, rfl⟩
  have hs := hbox.bounds
  exact isAxisRect_iff_eq_rectCells.mpr
    ⟨(r₀, c₀), (r₁ - r₀).toNat, (c₁ - c₀).toNat, by omega, by omega, rfl⟩

/-- Extracting `tilingWord` from `tilingOfGrammarWord hm w hw` recovers `w`. -/
@[simp]
theorem tilingWord_tilingOfGrammarWord {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) :
    tilingWord m n (tilingOfGrammarWord hm w hw) = w := by
  let P := tilingOfGrammarWord hm w hw
  have hpart_box : ∀ q : ℤ × ℤ, ∀ hq : q ∈ rectBoard m n,
      ∃ r₀ r₁ c₀ c₁ : ℤ,
        IsWordBox w r₀ r₁ c₀ c₁ ∧
        (r₀ ≤ q.1 ∧ q.1 < r₁ ∧ c₀ ≤ q.2 ∧ q.2 < c₁) ∧
        P.part q = rectCells (r₀, c₀) (r₁ - r₀).toNat (c₁ - c₀).toNat := by
    intro q hq
    rcases (mem_parts_tilingOfGrammarWord_iff hm hw).mp (P.part_mem.mpr hq) with
      ⟨r₀, r₁, c₀, c₁, hbox, hpEq⟩
    have hs := hbox.bounds
    have hq_in := mem_rectCells.mp (hpEq ▸ P.mem_part hq)
    exact ⟨r₀, r₁, c₀, c₁, hbox, ⟨hq_in.1, by omega, hq_in.2.2.1, by omega⟩, hpEq⟩
  funext k
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  ext x
  · rw [tilingWord_apply, mem_tilingLetter_vert_iff, ← wordHasVert_fin_iff]
    by_cases hk0 : k.val = 0
    · rw [hk0]; simp only [Nat.cast_zero]
      exact ⟨fun _ ↦ wordHasVert_zero hw hn (Int.natCast_nonneg x.val) (Int.ofNat_lt.mpr x.isLt),
        fun _ ↦ vertEdge_zero_mem_tilingVertEdges hn (Int.natCast_nonneg x.val)
          (Int.ofNat_lt.mpr x.isLt) P⟩
    · have hqB : ((x.val : ℤ), (k.val : ℤ)) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨Int.natCast_nonneg x.val, Int.ofNat_lt.mpr x.isLt,
          Int.natCast_nonneg k.val, Int.ofNat_lt.mpr k.isLt⟩
      have hqprevB : ((x.val : ℤ), (k.val : ℤ) - 1) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨Int.natCast_nonneg x.val, Int.ofNat_lt.mpr x.isLt, by omega, by omega⟩
      obtain ⟨r₀, r₁, c₀, c₁, hbox, hqm, hPeq⟩ := hpart_box _ hqB
      dsimp only at hqm
      have hbounds := hbox.bounds
      rw [vertEdge_mem_tilingVertEdges_iff]
      by_cases hc₀_eq : c₀ = k.val
      · subst hc₀_eq
        have hv : wordHasVert w (x.val : ℤ) (k.val : ℤ) := hbox.left_wall _ hqm.1 hqm.2.1
        have hnot_in : ((x.val : ℤ), (k.val : ℤ) - 1) ∉ P.part ((x.val : ℤ), (k.val : ℤ)) := by
          rw [hPeq, mem_rectCells]; omega
        have hne_part : P.part ((x.val : ℤ), (k.val : ℤ) - 1) ≠
            P.part ((x.val : ℤ), (k.val : ℤ)) :=
          fun hEq ↦ hnot_in (hEq ▸ P.mem_part hqprevB)
        exact ⟨fun _ ↦ hv, fun _ ↦ ⟨⟨Int.natCast_nonneg x.val, Int.ofNat_lt.mpr x.isLt,
          Int.natCast_nonneg k.val, Int.ofNat_le.mpr (Nat.le_of_lt k.isLt)⟩, hne_part⟩⟩
      · have hc₀_lt : c₀ < k.val := by omega
        have hnv : ¬ wordHasVert w (x.val : ℤ) (k.val : ℤ) :=
          hbox.no_int_vert _ _ hqm.1 hqm.2.1 hc₀_lt hqm.2.2.2
        have hin : ((x.val : ℤ), (k.val : ℤ) - 1) ∈ P.part ((x.val : ℤ), (k.val : ℤ)) := by
          rw [hPeq, mem_rectCells]; dsimp only; omega
        have heq_part : P.part ((x.val : ℤ), (k.val : ℤ) - 1) =
            P.part ((x.val : ℤ), (k.val : ℤ)) :=
          P.part_eq_of_mem (P.part_mem.mpr hqB) hin
        exact ⟨fun h ↦ absurd heq_part h.2, fun hv ↦ absurd hv hnv⟩
  · rw [tilingWord_apply, mem_tilingLetter_horiz_iff, ← wordHasHoriz_fin_iff]
    by_cases hx0 : x.val = 0
    · rw [hx0]; simp only [Nat.cast_zero]
      exact ⟨fun _ ↦ wordHasHoriz_zero hm hw (Int.natCast_nonneg k.val) (Int.ofNat_lt.mpr k.isLt),
        fun _ ↦ horizEdge_zero_mem_tilingHorizEdges hm (Int.natCast_nonneg k.val)
          (Int.ofNat_lt.mpr k.isLt) P⟩
    · by_cases hxm : x.val = m
      · rw [hxm]
        exact ⟨fun _ ↦ wordHasHoriz_natCast hm hw (Int.natCast_nonneg k.val)
            (Int.ofNat_lt.mpr k.isLt),
          fun _ ↦ horizEdge_natCast_mem_tilingHorizEdges hm (Int.natCast_nonneg k.val)
            (Int.ofNat_lt.mpr k.isLt) P⟩
      · have hx_lt : x.val < m := by omega
        have hqB : ((x.val : ℤ), (k.val : ℤ)) ∈ rectBoard m n :=
          mem_rectBoard.mpr ⟨Int.natCast_nonneg x.val, Int.ofNat_lt.mpr hx_lt,
            Int.natCast_nonneg k.val, Int.ofNat_lt.mpr k.isLt⟩
        have hqprevB : ((x.val : ℤ) - 1, (k.val : ℤ)) ∈ rectBoard m n :=
          mem_rectBoard.mpr ⟨by omega, by omega,
            Int.natCast_nonneg k.val, Int.ofNat_lt.mpr k.isLt⟩
        obtain ⟨r₀, r₁, c₀, c₁, hbox, hqm, hPeq⟩ := hpart_box _ hqB
        dsimp only at hqm
        have hbounds := hbox.bounds
        rw [horizEdge_mem_tilingHorizEdges_iff]
        by_cases hr₀_eq : r₀ = x.val
        · subst hr₀_eq
          have hh : wordHasHoriz w (x.val : ℤ) (k.val : ℤ) :=
            hbox.top_wall _ hqm.2.2.1 hqm.2.2.2
          have hnot_in : ((x.val : ℤ) - 1, (k.val : ℤ)) ∉ P.part ((x.val : ℤ), (k.val : ℤ)) := by
            rw [hPeq, mem_rectCells]; omega
          have hne_part : P.part ((x.val : ℤ) - 1, (k.val : ℤ)) ≠
              P.part ((x.val : ℤ), (k.val : ℤ)) :=
            fun hEq ↦ hnot_in (hEq ▸ P.mem_part hqprevB)
          exact ⟨fun _ ↦ hh, fun _ ↦ ⟨⟨Int.natCast_nonneg x.val, by omega,
            Int.natCast_nonneg k.val, Int.ofNat_lt.mpr k.isLt⟩, hne_part⟩⟩
        · have hr₀_lt : r₀ < x.val := by omega
          have hnh : ¬ wordHasHoriz w (x.val : ℤ) (k.val : ℤ) :=
            hbox.no_int_horiz _ _ hr₀_lt hqm.2.1 hqm.2.2.1 hqm.2.2.2
          have hin : ((x.val : ℤ) - 1, (k.val : ℤ)) ∈ P.part ((x.val : ℤ), (k.val : ℤ)) := by
            rw [hPeq, mem_rectCells]; dsimp only; omega
          have heq_part : P.part ((x.val : ℤ) - 1, (k.val : ℤ)) =
              P.part ((x.val : ℤ), (k.val : ℤ)) :=
            P.part_eq_of_mem (P.part_mem.mpr hqB) hin
          exact ⟨fun h ↦ absurd heq_part h.2, fun hh ↦ absurd hh hnh⟩

/-- Reconstructing the tiling of `tilingWord m n P` for `P ∈ gridTilings m n` recovers `P`. -/
@[simp]
theorem tilingOfGrammarWord_tilingWord {m n : ℕ} (hm : 1 ≤ m) {P : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) :
    tilingOfGrammarWord hm (tilingWord m n P) (tilingWord_mem_grammarWords hm hP) = P :=
  tilingWord_injective (tilingOfGrammarWord_mem_gridTilings hm (tilingWord_mem_grammarWords hm hP))
    hP (tilingWord_tilingOfGrammarWord hm (tilingWord_mem_grammarWords hm hP))

/-- Canonical bijection between exact rectangular tilings `gridTilings m n` and legal `n`-letter
words `grammarWords m n` in the deductive cross-section regular grammar (`1 ≤ m`). -/
noncomputable def gridTilingsEquivGrammarWords {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    gridTilings m n ≃ grammarWords m n where
  toFun P := ⟨tilingWord m n P.1, tilingWord_mem_grammarWords hm P.2⟩
  invFun w := ⟨tilingOfGrammarWord hm w.1 w.2, tilingOfGrammarWord_mem_gridTilings hm w.2⟩
  left_inv P := Subtype.ext (tilingOfGrammarWord_tilingWord hm P.2)
  right_inv w := Subtype.ext (tilingWord_tilingOfGrammarWord hm w.2)

@[simp]
theorem gridTilingsEquivGrammarWords_apply_coe {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (P : gridTilings m n) :
    ((gridTilingsEquivGrammarWords hm n P : grammarWords m n) : Fin n → Letter m) =
      tilingWord m n P.1 := by rfl

@[simp]
theorem gridTilingsEquivGrammarWords_symm_apply_coe {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (w : grammarWords m n) :
    ((gridTilingsEquivGrammarWords hm n).symm w : Finpartition (rectBoard m n)) =
      tilingOfGrammarWord hm w.1 w.2 := by rfl

/-- For `1 ≤ m`, the number `tilingCount m n` of rectangular tilings of an `m × n` grid equals the
cardinality `#(grammarWords m n)` of legal length-`n` words in the cross-section grammar. -/
theorem tilingCount_eq_card_grammarWords {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    tilingCount m n = #(grammarWords m n) := by
  rw [tilingCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (gridTilingsEquivGrammarWords hm n)

end GrammarWordToTiling

/-! ### Empirical `Corpus(m, 3)` Sufficiency -/

section EmpiricalCorpus

/-- The empirical corpus of `n`-letter cross-section words generated directly from all rectangular
tilings in `gridTilings m n`. -/
def corpus (m n : ℕ) : Finset (Fin n → Letter m) :=
  (gridTilings m n).image (tilingWord m n)

/-- Definitional unfolding of `corpus`. -/
theorem corpus_def (m n : ℕ) :
    corpus m n = (gridTilings m n).image (tilingWord m n) := by rfl

@[simp, grind =]
theorem mem_corpus_iff {m n : ℕ} {w : Fin n → Letter m} :
    w ∈ corpus m n ↔ ∃ P ∈ gridTilings m n, tilingWord m n P = w := by
  rw [corpus_def, Finset.mem_image]

/-- The empirical corpus `corpus m n` has cardinality `tilingCount m n`. -/
@[simp]
theorem card_corpus (m n : ℕ) : #(corpus m n) = tilingCount m n := by
  rw [corpus_def, tilingCount_def]
  exact Finset.card_image_of_injOn fun P hP Q hQ hw ↦ tilingWord_injective hP hQ hw

/-- For `1 ≤ m`, the empirical word set `corpus m n` equals the deductive language
`grammarWords m n`. -/
theorem corpus_eq_grammarWords {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    corpus m n = grammarWords m n := by
  ext w
  rw [mem_corpus_iff]
  exact ⟨fun ⟨P, hP, hPw⟩ ↦ hPw ▸ tilingWord_mem_grammarWords hm hP,
    fun hw ↦ ⟨tilingOfGrammarWord hm w hw, tilingOfGrammarWord_mem_gridTilings hm hw,
      tilingWord_tilingOfGrammarWord hm hw⟩⟩

private def word3 {m : ℕ} (L₀ L₁ L₂ : Letter m) : Fin 3 → Letter m
  | ⟨0, _⟩ => L₀
  | ⟨1, _⟩ => L₁
  | ⟨_ + 2, _⟩ => L₂

private lemma word3_mem_grammarWords {m : ℕ} {L₀ L₁ L₂ : Letter m}
    (h₀ : L₀ ∈ startingLetters m) (h₁ : L₁ ∈ followers L₀) (h₂ : L₂ ∈ followers L₁) :
    word3 L₀ L₁ L₂ ∈ grammarWords m 3 := by
  rw [mem_grammarWords_iff, isGrammarWord_def]
  refine ⟨fun _ ↦ h₀, fun k hk ↦ ?_⟩
  rcases k with ⟨_ | _ | k, hklt⟩
  · exact h₁
  · exact h₂
  · dsimp at hk; omega

/-- At width `n = 3` (`1 ≤ m`), projecting `corpus m 3` onto its initial letter recovers the full
deductive set `startingLetters m`. -/
theorem corpus_three_startingLetters {m : ℕ} (hm : 1 ≤ m) :
    (corpus m 3).image (fun w ↦ w 0) = startingLetters m := by
  rw [corpus_eq_grammarWords hm 3]
  ext L₀
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_grammarWords_iff.mp hw).1 (by decide)
  · intro hL₀
    rcases followers_nonempty L₀ with ⟨L₁, hL₁⟩
    rcases followers_nonempty L₁ with ⟨L₂, hL₂⟩
    exact ⟨word3 L₀ L₁ L₂, word3_mem_grammarWords hL₀ hL₁ hL₂, rfl⟩

/-- At width `n = 3` (`1 ≤ m`), the set of all letters appearing anywhere in `corpus m 3` equals
the full deductive alphabet `alefBet m`. -/
theorem corpus_three_alefBet {m : ℕ} (hm : 1 ≤ m) :
    (corpus m 3).biUnion (fun w ↦ Finset.univ.image w) = alefBet m := by
  rw [corpus_eq_grammarWords hm 3]
  ext L₁
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, k, rfl⟩
    exact mem_alefBet_of_mem_grammarWords hm hw k
  · intro hL₁
    rw [alefBet_eq_biUnion_startingLetters hm, Finset.mem_biUnion] at hL₁
    rcases hL₁ with ⟨L₀, hL₀, hL₁⟩
    rcases followers_nonempty L₁ with ⟨L₂, hL₂⟩
    exact ⟨word3 L₀ L₁ L₂, word3_mem_grammarWords hL₀ hL₁ hL₂, 1, rfl⟩

/-- At width `n = 3` (`1 ≤ m`), for every letter `L₁ ∈ alefBet m`, the set of letters immediately
following `L₁` across all adjacent letter pairs in `corpus m 3` equals the full deductive set
`followers L₁`. -/
theorem corpus_three_followers {m : ℕ} (hm : 1 ≤ m) {L₁ : Letter m} (hL₁ : L₁ ∈ alefBet m) :
    ((corpus m 3).biUnion fun w ↦
      (Finset.univ : Finset (Fin 2)).filter (fun k ↦ w k.castSucc = L₁) |>.image
        (fun k ↦ w k.succ)) =
      followers L₁ := by
  rw [corpus_eq_grammarWords hm 3]
  ext L₂
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, ⟨_ | _ | k, hklt⟩, rfl, rfl⟩
    · exact (mem_grammarWords_iff.mp hw).2 ⟨0, by decide⟩ (by decide)
    · exact (mem_grammarWords_iff.mp hw).2 ⟨1, by decide⟩ (by decide)
    · omega
  · intro hL₂
    rw [alefBet_eq_biUnion_startingLetters hm, Finset.mem_biUnion] at hL₁
    rcases hL₁ with ⟨L₀, hL₀, hL₁⟩
    exact ⟨word3 L₀ L₁ L₂, word3_mem_grammarWords hL₀ hL₁ hL₂, 1, rfl, rfl⟩

end EmpiricalCorpus

/-! ### Tile Count and Participating Grid-Edge Counts via `tilingWord` -/

section WeightedLetterCounts

/-- Number of top-left tile corners initiated in a cross-section letter `L : Letter m`, equal to
the number of vertical segments `i ∈ L.vert` whose top endpoint `i.castSucc` also carries a
horizontal segment in `L.horiz`. -/
def Letter.cornerCount {m : ℕ} (L : Letter m) : ℕ :=
  #(L.vert.filter fun i : Fin m ↦ i.castSucc ∈ L.horiz)

/-- Definitional unfolding of `Letter.cornerCount`. -/
theorem Letter.cornerCount_def {m : ℕ} (L : Letter m) :
    L.cornerCount = #(L.vert.filter fun i : Fin m ↦ i.castSucc ∈ L.horiz) := by rfl

/-- Number of vertical unit segments in a cross-section letter `L : Letter m`. -/
def Letter.vertCount {m : ℕ} (L : Letter m) : ℕ := #L.vert

/-- Definitional unfolding of `Letter.vertCount`. -/
theorem Letter.vertCount_def {m : ℕ} (L : Letter m) : L.vertCount = #L.vert := by rfl

/-- Number of horizontal unit segments in a cross-section letter `L : Letter m`. -/
def Letter.horizCount {m : ℕ} (L : Letter m) : ℕ := #L.horiz

/-- Definitional unfolding of `Letter.horizCount`. -/
theorem Letter.horizCount_def {m : ℕ} (L : Letter m) : L.horizCount = #L.horiz := by rfl

/-- The sum of vertical and horizontal edge counts of `L` equals `#L.toEdgeSet`. -/
theorem Letter.vertCount_add_horizCount {m : ℕ} (L : Letter m) :
    L.vertCount + L.horizCount = #L.toEdgeSet := by
  rw [Letter.vertCount_def, Letter.horizCount_def, Letter.card_toEdgeSet]

/-- Every letter has `cornerCount ≤ vertCount`. -/
theorem Letter.cornerCount_le_vertCount {m : ℕ} (L : Letter m) :
    L.cornerCount ≤ L.vertCount := by
  rw [Letter.cornerCount_def, Letter.vertCount_def]
  exact Finset.card_filter_le _ _

/-- For any exact rectangular tiling `P ∈ gridTilings m n`, the number of tiles `numTiles P` equals
the sum of `Letter.cornerCount` across all letters of `tilingWord m n P`. -/
theorem numTiles_eq_sum_cornerCount {m n : ℕ} {P : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) :
    numTiles P = ∑ k : Fin n, (tilingWord m n P k).cornerCount := by
  let corners : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun ik ↦
      ik.1 ∈ (tilingLetter m n P ik.2).vert ∧ ik.1.castSucc ∈ (tilingLetter m n P ik.2).horiz
  have hsum : #corners = ∑ k : Fin n, (tilingWord m n P k).cornerCount := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hflt : ((tilingLetter m n P k).vert.filter fun i : Fin m ↦
          i.castSucc ∈ (tilingLetter m n P k).horiz) =
        Finset.univ.filter fun i : Fin m ↦
          i ∈ (tilingLetter m n P k).vert ∧ i.castSucc ∈ (tilingLetter m n P k).horiz := by
      ext i; simp
    rw [tilingWord_apply, Letter.cornerCount_def, hflt, Finset.card_filter]
  rw [numTiles_def, ← hsum]
  symm
  refine Finset.card_bij (fun ik _ ↦ P.part ((ik.1.val : ℤ), (ik.2.val : ℤ)))
    (fun ik _ ↦ ?_) (fun ik₁ hik₁ ik₂ hik₂ hEq ↦ ?_) (fun A hA ↦ ?_)
  · exact P.part_mem.mpr (mem_rectBoard.mpr
      ⟨Int.natCast_nonneg ik.1.val, Int.ofNat_lt.mpr ik.1.isLt,
       Int.natCast_nonneg ik.2.val, Int.ofNat_lt.mpr ik.2.isLt⟩)
  · have htop_left : ∀ ik : Fin m × Fin n, ik ∈ corners →
        ∀ t : RectTile, ∀ r₀ c₀ : ℤ,
          P.part ((ik.1.val : ℤ), (ik.2.val : ℤ)) = t.cellsAt (r₀, c₀) →
          (ik.1.val : ℤ) = r₀ ∧ (ik.2.val : ℤ) = c₀ := by
      intro ik hik t r₀ c₀ hpartEq
      rcases (Finset.mem_filter.mp hik).2 with ⟨hv, hh⟩
      rw [mem_tilingLetter_vert_iff, vertEdge_mem_tilingVertEdges_iff] at hv
      rw [mem_tilingLetter_horiz_iff, Fin.val_castSucc, horizEdge_mem_tilingHorizEdges_iff] at hh
      have hikB : ((ik.1.val : ℤ), (ik.2.val : ℤ)) ∈ rectBoard m n :=
        mem_rectBoard.mpr ⟨Int.natCast_nonneg ik.1.val, Int.ofNat_lt.mpr ik.1.isLt,
          Int.natCast_nonneg ik.2.val, Int.ofNat_lt.mpr ik.2.isLt⟩
      have hmem_t : ((ik.1.val : ℤ), (ik.2.val : ℤ)) ∈ t.cellsAt (r₀, c₀) :=
        hpartEq ▸ P.mem_part hikB
      have ht_mem : t.cellsAt (r₀, c₀) ∈ P.parts := hpartEq ▸ P.part_mem.mpr hikB
      rw [RectTile.mem_cellsAt] at hmem_t
      dsimp only at hmem_t
      refine ⟨?_, ?_⟩
      · by_contra hr_ne
        have hin_above : ((ik.1.val : ℤ) - 1, (ik.2.val : ℤ)) ∈ t.cellsAt (r₀, c₀) :=
          RectTile.mem_cellsAt.mpr ⟨by omega, by omega, hmem_t.2.2.1, hmem_t.2.2.2⟩
        exact hh.2 ((P.part_eq_of_mem ht_mem hin_above).trans hpartEq.symm)
      · by_contra hc_ne
        have hin_left : ((ik.1.val : ℤ), (ik.2.val : ℤ) - 1) ∈ t.cellsAt (r₀, c₀) :=
          RectTile.mem_cellsAt.mpr ⟨hmem_t.1, hmem_t.2.1, by omega, by omega⟩
        exact hv.2 ((P.part_eq_of_mem ht_mem hin_left).trans hpartEq.symm)
    have hik₁B : ((ik₁.1.val : ℤ), (ik₁.2.val : ℤ)) ∈ rectBoard m n :=
      mem_rectBoard.mpr ⟨Int.natCast_nonneg ik₁.1.val, Int.ofNat_lt.mpr ik₁.1.isLt,
        Int.natCast_nonneg ik₁.2.val, Int.ofNat_lt.mpr ik₁.2.isLt⟩
    rcases isAxisRect_iff.mp
      ((isRectTiling_univ_iff.mp (mem_gridTilings_iff.mp hP)) _ (P.part_mem.mpr hik₁B)) with
      ⟨t, ⟨r₀, c₀⟩, htEq⟩
    obtain ⟨hr₁, hc₁⟩ := htop_left ik₁ hik₁ t r₀ c₀ htEq
    obtain ⟨hr₂, hc₂⟩ := htop_left ik₂ hik₂ t r₀ c₀ (hEq.symm.trans htEq)
    exact Prod.ext (Fin.ext (Nat.cast_injective (hr₁.trans hr₂.symm)))
      (Fin.ext (Nat.cast_injective (hc₁.trans hc₂.symm)))
  · rcases isAxisRect_iff.mp ((isRectTiling_univ_iff.mp (mem_gridTilings_iff.mp hP)) A hA) with
      ⟨t, ⟨r₀, c₀⟩, rfl⟩
    have hw := t.width_pos; have hh := t.height_pos
    have hsub : t.cellsAt (r₀, c₀) ⊆ rectBoard m n := P.subset hA
    have hrc_in : (r₀, c₀) ∈ t.cellsAt (r₀, c₀) :=
      RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
    have hrcB := mem_rectBoard.mp (hsub hrc_in)
    let i : Fin m := ⟨r₀.toNat, by omega⟩
    let k : Fin n := ⟨c₀.toNat, by omega⟩
    have hi_eq : (i.val : ℤ) = r₀ := Int.toNat_of_nonneg hrcB.1
    have hk_eq : (k.val : ℤ) = c₀ := Int.toNat_of_nonneg hrcB.2.2.1
    have hv_part : vertEdge r₀ c₀ ∈ partVertEdges m n (t.cellsAt (r₀, c₀)) :=
      (vertEdge_mem_partVertEdges_cellsAt_iff hsub).mpr ⟨⟨le_rfl, by omega⟩, Or.inl rfl⟩
    have hh_part : horizEdge r₀ c₀ ∈ partHorizEdges m n (t.cellsAt (r₀, c₀)) :=
      (horizEdge_mem_partHorizEdges_cellsAt_iff hsub).mpr ⟨⟨le_rfl, by omega⟩, Or.inl rfl⟩
    have hv_til : vertEdge r₀ c₀ ∈ tilingVertEdges m n P := by
      rw [tilingVertEdges_def]; exact Finset.mem_biUnion.mpr ⟨_, hA, hv_part⟩
    have hh_til : horizEdge r₀ c₀ ∈ tilingHorizEdges m n P := by
      rw [tilingHorizEdges_def]; exact Finset.mem_biUnion.mpr ⟨_, hA, hh_part⟩
    refine ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [mem_tilingLetter_vert_iff, hi_eq, hk_eq]; exact hv_til
    · rw [mem_tilingLetter_horiz_iff, Fin.val_castSucc, hi_eq, hk_eq]; exact hh_til
    · dsimp only; rw [hi_eq, hk_eq]; exact P.part_eq_of_mem hA hrc_in

/-- The number of participating horizontal grid-edges `numHorizGridEdges m n P` equals the sum of
`Letter.horizCount` across all letters of `tilingWord m n P`. -/
theorem numHorizGridEdges_eq_sum_horizCount (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    numHorizGridEdges m n P = ∑ k : Fin n, (tilingWord m n P k).horizCount := by
  have hEq : tilingHorizEdges m n P =
      Finset.univ.biUnion fun k : Fin n ↦
        ((tilingLetter m n P k).horiz).image fun y : Fin (m + 1) ↦
          horizEdge (y.val : ℤ) (k.val : ℤ) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      mem_tilingLetter_horiz_iff]
    constructor
    · intro he
      obtain ⟨y, j, hy0, hym, hj0, hjn, rfl⟩ := mem_tilingHorizEdges_dest he
      let y' : Fin (m + 1) := ⟨y.toNat, by omega⟩
      let k' : Fin n := ⟨j.toNat, by omega⟩
      have hy_eq : (y'.val : ℤ) = y := Int.toNat_of_nonneg hy0
      have hj_eq : (k'.val : ℤ) = j := Int.toNat_of_nonneg hj0
      exact ⟨k', y', by rwa [hy_eq, hj_eq], by rw [hy_eq, hj_eq]⟩
    · rintro ⟨k, y, hy, rfl⟩
      exact hy
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) fun k : Fin n ↦
      ((tilingLetter m n P k).horiz).image fun y : Fin (m + 1) ↦
        horizEdge (y.val : ℤ) (k.val : ℤ) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ ?_
    rcases Finset.mem_image.mp he₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨y₂, _, hEq'⟩
    exact hne (Fin.ext (by have := (horizEdge_inj.mp hEq').2; omega))
  rw [numHorizGridEdges_def, hEq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tilingWord_apply, Letter.horizCount_def]
  exact Finset.card_image_of_injective _ fun y₁ y₂ h ↦
    Fin.ext (by have := (horizEdge_inj.mp h).1; omega)

/-- For `1 ≤ n`, the number of participating vertical grid-edges `numVertGridEdges m n P` equals
`m` (the `m` mandatory right-border segments at column `n`) plus the sum of `Letter.vertCount`
across all letters of `tilingWord m n P`. -/
theorem numVertGridEdges_eq_add_sum_vertCount {m n : ℕ} (hn : 1 ≤ n)
    (P : Finpartition (rectBoard m n)) :
    numVertGridEdges m n P = m + ∑ k : Fin n, (tilingWord m n P k).vertCount := by
  let rightB : Finset (Sym2 (ℤ × ℤ)) := (Finset.Ico 0 (m : ℤ)).image fun i ↦ vertEdge i n
  let cols : Finset (Sym2 (ℤ × ℤ)) :=
    Finset.univ.biUnion fun k : Fin n ↦
      ((tilingLetter m n P k).vert).image fun i : Fin m ↦
        vertEdge (i.val : ℤ) (k.val : ℤ)
  have hEq : tilingVertEdges m n P = rightB ∪ cols := by
    ext e
    simp only [rightB, cols, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
      Finset.mem_biUnion, Finset.mem_univ, true_and, mem_tilingLetter_vert_iff]
    constructor
    · intro he
      obtain ⟨i, j, hi0, him, hj0, hjn, rfl⟩ := mem_tilingVertEdges_dest he
      by_cases hjn_eq : j = n
      · subst hjn_eq; exact Or.inl ⟨i, ⟨hi0, him⟩, rfl⟩
      · let i' : Fin m := ⟨i.toNat, by omega⟩
        let k' : Fin n := ⟨j.toNat, by omega⟩
        have hi_eq : (i'.val : ℤ) = i := Int.toNat_of_nonneg hi0
        have hj_eq : (k'.val : ℤ) = j := Int.toNat_of_nonneg hj0
        exact Or.inr ⟨k', i', by rwa [hi_eq, hj_eq], by rw [hi_eq, hj_eq]⟩
    · rintro (⟨i, ⟨hi0, him⟩, rfl⟩ | ⟨k, i, hi, rfl⟩)
      · exact vertEdge_natCast_mem_tilingVertEdges hn hi0 him P
      · exact hi
  have hdisj_rc : Disjoint rightB cols := by
    refine Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ ?_
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp he₂ with ⟨k, _, hek⟩
    rcases Finset.mem_image.mp hek with ⟨i₂, _, hEq'⟩
    have hk_eq := (vertEdge_inj.mp hEq').2
    have := k.isLt; omega
  have hcard_right : #rightB = m := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (vertEdge_inj.mp h).1, Int.card_Ico]; omega
  have hdisj_cols : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) fun k : Fin n ↦
      ((tilingLetter m n P k).vert).image fun i : Fin m ↦
        vertEdge (i.val : ℤ) (k.val : ℤ) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ ?_
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, hEq'⟩
    exact hne (Fin.ext (by have := (vertEdge_inj.mp hEq').2; omega))
  rw [numVertGridEdges_def, hEq, Finset.card_union_of_disjoint hdisj_rc, hcard_right,
    Finset.card_biUnion hdisj_cols]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tilingWord_apply, Letter.vertCount_def]
  exact Finset.card_image_of_injective _ fun i₁ i₂ h ↦
    Fin.ext (by have := (vertEdge_inj.mp h).1; omega)

/-- For `1 ≤ n`, the total number of participating grid-edges `numGridEdges m n P` equals `m` plus
the sum of `horizCount + vertCount` across all letters of `tilingWord m n P`. -/
theorem numGridEdges_eq_add_sum {m n : ℕ} (hn : 1 ≤ n) (P : Finpartition (rectBoard m n)) :
    numGridEdges m n P =
      m + ∑ k : Fin n, ((tilingWord m n P k).horizCount + (tilingWord m n P k).vertCount) := by
  rw [numGridEdges_eq_add, numHorizGridEdges_eq_sum_horizCount,
    numVertGridEdges_eq_add_sum_vertCount hn, Finset.sum_add_distrib]
  omega

/-- Tile count of the reconstructed tiling `tilingOfGrammarWord hm w hw` in terms of `w`. -/
@[simp]
theorem numTiles_tilingOfGrammarWord {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) :
    numTiles (tilingOfGrammarWord hm w hw) = ∑ k : Fin n, (w k).cornerCount := by
  rw [numTiles_eq_sum_cornerCount (tilingOfGrammarWord_mem_gridTilings hm hw),
    tilingWord_tilingOfGrammarWord]

/-- Participating horizontal grid-edge count of `tilingOfGrammarWord hm w hw` in terms of `w`. -/
@[simp]
theorem numHorizGridEdges_tilingOfGrammarWord {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) :
    numHorizGridEdges m n (tilingOfGrammarWord hm w hw) = ∑ k : Fin n, (w k).horizCount := by
  rw [numHorizGridEdges_eq_sum_horizCount, tilingWord_tilingOfGrammarWord]

/-- Participating vertical grid-edge count of `tilingOfGrammarWord hm w hw` in terms of `w`
(`1 ≤ n`). -/
@[simp]
theorem numVertGridEdges_tilingOfGrammarWord {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {w : Fin n → Letter m} (hw : w ∈ grammarWords m n) :
    numVertGridEdges m n (tilingOfGrammarWord hm w hw) = m + ∑ k : Fin n, (w k).vertCount := by
  rw [numVertGridEdges_eq_add_sum_vertCount hn, tilingWord_tilingOfGrammarWord]

/-- Total participating grid-edge count of `tilingOfGrammarWord hm w hw` in terms of `w`
(`1 ≤ n`). -/
@[simp]
theorem numGridEdges_tilingOfGrammarWord {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {w : Fin n → Letter m} (hw : w ∈ grammarWords m n) :
    numGridEdges m n (tilingOfGrammarWord hm w hw) =
      m + ∑ k : Fin n, ((w k).horizCount + (w k).vertCount) := by
  rw [numGridEdges_eq_add_sum hn, tilingWord_tilingOfGrammarWord]

end WeightedLetterCounts

end Papers.arxiv_2606_05439
