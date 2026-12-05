module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yair Lavi,
"A counterexample to the Foregger-Sinkhorn tie-point conjecture",
arXiv:2608.13025 (v1), https://arxiv.org/abs/2608.13025v1.
Original paper copyright (c) 2026 Yair Lavi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Permanent.Indecomposable
public import Papers.arxiv_2608_13025.FacePermanent

/-!
# Full Indecomposability of the Augmented-Erased Support and Non-Tie-Point Proof

This module formalizes the combinatorial second half of Section 5 of Yair Lavi, *A counterexample
to the Foregger--Sinkhorn tie-point conjecture* (`arXiv:2608.13025v1`, lines 682--707), proving
that the prescribed zero position `(0, 4)` (row $1$, column $5$ in $1$-based indexing) is not a
tie point of the $8 \times 8$ support matrix $D_8$ (`Papers.arxiv_2608_13025.supportD8`).

Augmenting $D_8$ at `(0, 4)` and deleting the nonzero position `(3, 4)` (row $4$, column $5$ in
$1$-based indexing) yields a $19$-entry zero-one matrix
(`Papers.arxiv_2608_13025.augmentedSupportD8`) whose perfect matchings are exhausted by five
explicit permutations covering all $19$ support positions, and whose bipartite support graph
contains an explicit $15$-edge spanning tree on its $16$ vertices. By Hartfiel's characterization,
the augmented-erased matrix has total support, has a connected bipartite support graph, and is
therefore fully indecomposable, refuting the tie-point condition at `(0, 4)`.

## Main declarations

* `Papers.arxiv_2608_13025.augmentedSupportD8Set`,
  `Papers.arxiv_2608_13025.augmentedSupportD8Set_eq_insert_sdiff`,
  `Papers.arxiv_2608_13025.card_augmentedSupportD8Set`: the $19$-element augmented-erased
  support finset `(insert (0, 4) supportD8Set) \ {(3, 4)}` in `Fin 8 × Fin 8`.
* `Papers.arxiv_2608_13025.augmentedSupportD8`,
  `Papers.arxiv_2608_13025.augmentedSupportD8_apply`,
  `Papers.arxiv_2608_13025.augmentedSupportD8_ne_zero_iff`,
  `Papers.arxiv_2608_13025.augmentedSupportD8_eq_zero_iff`: the augmented-erased $8 \times 8$
  real matrix `supportD8.augmentEraseEntry (0, 4) (3, 4)` and its support characterizations.
* `Papers.arxiv_2608_13025.matchingAugD8Five`, `Papers.arxiv_2608_13025.matchingsAugD8`,
  `Papers.arxiv_2608_13025.card_matchingsAugD8`,
  `Papers.arxiv_2608_13025.forall_mem_augmentedSupportD8Set_iff_mem_matchingsAugD8`,
  `Papers.arxiv_2608_13025.exists_mem_matchingsAugD8_of_mem_augmentedSupportD8Set`: the fifth
  perfect matching `51273486`, the five-element finset of perfect matchings of
  `augmentedSupportD8`, and exhaustive characterization and union coverage.
* `Papers.arxiv_2608_13025.hasTotalSupport_augmentedSupportD8`,
  `Papers.arxiv_2608_13025.hasTotalSupport_augmentEraseEntry_supportD8`: total support of the
  augmented-erased matrix.
* `Papers.arxiv_2608_13025.spanningTreeAugD8Edges`,
  `Papers.arxiv_2608_13025.spanningTreeAugD8Graph`,
  `Papers.arxiv_2608_13025.spanningTreeAugD8Graph_le_supportGraph`,
  `Papers.arxiv_2608_13025.connected_spanningTreeAugD8Graph`,
  `Papers.arxiv_2608_13025.isTree_spanningTreeAugD8Graph`,
  `Papers.arxiv_2608_13025.connected_supportGraph_augmentedSupportD8`: the $15$-edge spanning
  tree of the $16$-vertex bipartite support graph and connectivity of
  `augmentedSupportD8.supportGraph`.
* `Papers.arxiv_2608_13025.isFullyIndecomposable_augmentedSupportD8`,
  `Papers.arxiv_2608_13025.isFullyIndecomposable_augmentEraseEntry_supportD8`,
  `Papers.arxiv_2608_13025.supportD8_three_four_ne_zero`,
  `Papers.arxiv_2608_13025.not_isTiePoint_supportD8_zero_four`: full indecomposability of the
  augmented-erased support and the proof that `(0, 4)` is not a tie point of `supportD8`.

## Source correspondence

* Section 5 (`c41-counterexample.tex`, augmented-erased support display, lines 682--689):
  `Papers.arxiv_2608_13025.augmentedSupportD8Set`,
  `Papers.arxiv_2608_13025.augmentedSupportD8Set_eq_insert_sdiff`,
  `Papers.arxiv_2608_13025.card_augmentedSupportD8Set`,
  `Papers.arxiv_2608_13025.augmentedSupportD8`,
  `Papers.arxiv_2608_13025.augmentedSupportD8_ne_zero_iff`,
  `Papers.arxiv_2608_13025.augmentedSupportD8_eq_zero_iff`,
  `Papers.arxiv_2608_13025.entrySupport_augmentedSupportD8`.
* Section 5, Equation (5.4) (`c41-counterexample.tex`, lines 690--697):
  `Papers.arxiv_2608_13025.matchingAugD8Five`, `Papers.arxiv_2608_13025.matchingsAugD8`,
  `Papers.arxiv_2608_13025.card_matchingsAugD8`,
  `Papers.arxiv_2608_13025.forall_mem_augmentedSupportD8Set_iff_mem_matchingsAugD8`,
  `Papers.arxiv_2608_13025.forall_augmentedSupportD8_ne_zero_iff_mem_matchingsAugD8`,
  `Papers.arxiv_2608_13025.exists_mem_matchingsAugD8_of_mem_augmentedSupportD8Set`,
  `Papers.arxiv_2608_13025.hasTotalSupport_augmentedSupportD8`,
  `Papers.arxiv_2608_13025.hasTotalSupport_augmentEraseEntry_supportD8`.
* Section 5, Equation (5.5) (`c41-counterexample.tex`, lines 697--703):
  `Papers.arxiv_2608_13025.spanningTreeAugD8Edges`,
  `Papers.arxiv_2608_13025.card_spanningTreeAugD8Edges`,
  `Papers.arxiv_2608_13025.spanningTreeAugD8Edges_subset_augmentedSupportD8Set`,
  `Papers.arxiv_2608_13025.spanningTreeAugD8Graph`,
  `Papers.arxiv_2608_13025.spanningTreeAugD8Graph_le_supportGraph`,
  `Papers.arxiv_2608_13025.connected_spanningTreeAugD8Graph`,
  `Papers.arxiv_2608_13025.isTree_spanningTreeAugD8Graph`,
  `Papers.arxiv_2608_13025.connected_supportGraph_augmentedSupportD8`.
* Section 5, non-tie-point conclusion (`c41-counterexample.tex`, lines 703--707):
  `Papers.arxiv_2608_13025.isFullyIndecomposable_augmentedSupportD8`,
  `Papers.arxiv_2608_13025.isFullyIndecomposable_augmentEraseEntry_supportD8`,
  `Papers.arxiv_2608_13025.supportD8_three_four_ne_zero`,
  `Papers.arxiv_2608_13025.not_isTiePoint_supportD8_zero_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13025

open Matrix

/-! ### 1. Augmented-erased support `(D_8 ∪ {(0, 4)}) \ {(3, 4)}` -/

/-- The $19$ zero-based positions `(i, j) : Fin 8 × Fin 8` of the augmented-erased zero-one support
obtained from $D_8$ by adding `(0, 4)` and deleting `(3, 4)`, with row strings
`11111000|10000010|01000010|00000110|00100001|00010001|00001001|00000101`. -/
def augmentedSupportD8Set : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
   (1, 0), (1, 6),
   (2, 1), (2, 6),
   (3, 5), (3, 6),
   (4, 2), (4, 7),
   (5, 3), (5, 7),
   (6, 4), (6, 7),
   (7, 5), (7, 7)}

theorem augmentedSupportD8Set_def :
    augmentedSupportD8Set =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
       (1, 0), (1, 6),
       (2, 1), (2, 6),
       (3, 5), (3, 6),
       (4, 2), (4, 7),
       (5, 3), (5, 7),
       (6, 4), (6, 7),
       (7, 5), (7, 7)} :=
  rfl

/-- Adding `(0, 4)` to `supportD8Set` and removing `(3, 4)` produces `augmentedSupportD8Set`. -/
theorem augmentedSupportD8Set_eq_insert_sdiff :
    augmentedSupportD8Set = insert (0, 4) supportD8Set \ {(3, 4)} := by
  rw [augmentedSupportD8Set_def, supportD8Set_def]
  decide

/-- The augmented-erased support finset `augmentedSupportD8Set` has cardinality $19$. -/
theorem card_augmentedSupportD8Set : augmentedSupportD8Set.card = 19 := by decide

/-- The $8 \times 8$ zero-one real matrix obtained from `supportD8` by augmenting at `(0, 4)` and
erasing `(3, 4)`. -/
def augmentedSupportD8 : Matrix (Fin 8) (Fin 8) ℝ :=
  supportD8.augmentEraseEntry (0, 4) (3, 4)

theorem augmentedSupportD8_def :
    augmentedSupportD8 = supportD8.augmentEraseEntry (0, 4) (3, 4) :=
  rfl

@[simp, grind =]
theorem augmentedSupportD8_apply (i j : Fin 8) :
    augmentedSupportD8 i j = if (i, j) ∈ augmentedSupportD8Set then 1 else 0 := by
  rw [augmentedSupportD8_def, augmentEraseEntry_apply, supportD8_apply,
    augmentedSupportD8Set_eq_insert_sdiff]
  by_cases h34 : (i, j) = (3, 4)
  · simp [h34]
  · by_cases h04 : (i, j) = (0, 4)
    · simp [h04]
    · simp [h34, h04]

/-- An entry of `augmentedSupportD8` vanishes if and only if its position lies outside
`augmentedSupportD8Set`. -/
@[grind =]
theorem augmentedSupportD8_eq_zero_iff {i j : Fin 8} :
    augmentedSupportD8 i j = 0 ↔ (i, j) ∉ augmentedSupportD8Set := by
  rw [augmentedSupportD8_apply]
  split_ifs with h <;> simp [h]

/-- An entry of `augmentedSupportD8` is nonzero if and only if its position belongs to
`augmentedSupportD8Set`. -/
@[grind =]
theorem augmentedSupportD8_ne_zero_iff {i j : Fin 8} :
    augmentedSupportD8 i j ≠ 0 ↔ (i, j) ∈ augmentedSupportD8Set := by
  rw [ne_eq, augmentedSupportD8_eq_zero_iff, not_not]

/-- The entry support of `augmentedSupportD8` equals the coercion of `augmentedSupportD8Set`. -/
theorem entrySupport_augmentedSupportD8 :
    augmentedSupportD8.entrySupport = (augmentedSupportD8Set : Set (Fin 8 × Fin 8)) := by
  ext ⟨i, j⟩
  simp [mem_entrySupport]

/-! ### 2. Exhaustive perfect matchings and total support -/

/-- Fifth perfect matching of `augmentedSupportD8`, corresponding to the $1$-based column word
`51273486`. -/
def matchingAugD8Five : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 1, 6, 2, 3, 7, 5]
  invFun := ![1, 2, 4, 5, 0, 7, 3, 6]
  left_inv := by decide
  right_inv := by decide

@[simp, grind =]
theorem matchingAugD8Five_apply (i : Fin 8) :
    matchingAugD8Five i = ![4, 0, 1, 6, 2, 3, 7, 5] i :=
  rfl

/-- The finset of all five perfect matchings of `augmentedSupportD8`, corresponding to the
$1$-based column words `17263458`, `21763458`, `31278456`, `41273856`, and `51273486`. -/
def matchingsAugD8 : Finset (Equiv.Perm (Fin 8)) :=
  {matchingD8Two, matchingD8Four, matchingD8Five, matchingD8Six, matchingAugD8Five}

theorem matchingsAugD8_def :
    matchingsAugD8 =
      {matchingD8Two, matchingD8Four, matchingD8Five, matchingD8Six, matchingAugD8Five} :=
  rfl

@[simp, grind =]
theorem mem_matchingsAugD8_iff {σ : Equiv.Perm (Fin 8)} :
    σ ∈ matchingsAugD8 ↔
      σ = matchingD8Two ∨ σ = matchingD8Four ∨ σ = matchingD8Five ∨
        σ = matchingD8Six ∨ σ = matchingAugD8Five := by
  simp [matchingsAugD8]

/-- The five perfect matchings of `augmentedSupportD8` are pairwise distinct, so `matchingsAugD8`
has cardinality $5$. -/
theorem card_matchingsAugD8 : matchingsAugD8.card = 5 := by decide

private lemma perm_fin8_eq_of_apply {σ τ : Equiv.Perm (Fin 8)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3)
    (h4 : σ 4 = τ 4) (h5 : σ 5 = τ 5) (h6 : σ 6 = τ 6) (h7 : σ 7 = τ 7) :
    σ = τ := by
  apply Equiv.ext
  intro i
  fin_cases i <;> assumption

private lemma row0_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((0 : Fin 8), j) ∈ augmentedSupportD8Set ↔
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  revert j; decide

private lemma row1_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((1 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 0 ∨ j = 6 := by
  revert j; decide

private lemma row2_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((2 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 1 ∨ j = 6 := by
  revert j; decide

private lemma row3_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((3 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 5 ∨ j = 6 := by
  revert j; decide

private lemma row4_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((4 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 2 ∨ j = 7 := by
  revert j; decide

private lemma row5_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((5 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 3 ∨ j = 7 := by
  revert j; decide

private lemma row6_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((6 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 4 ∨ j = 7 := by
  revert j; decide

private lemma row7_mem_augmentedSupportD8Set_iff {j : Fin 8} :
    ((7 : Fin 8), j) ∈ augmentedSupportD8Set ↔ j = 5 ∨ j = 7 := by
  revert j; decide

private lemma perm_ne_of_apply_eq {n : Type*} (σ : Equiv.Perm n) {i k : n} {v : n}
    (hik : i ≠ k) (hk : σ k = v) : σ i ≠ v := by
  intro hi
  exact hik (σ.injective (hi.trans hk.symm))

private lemma rows_of_apply_eq_seven {σ : Equiv.Perm (Fin 8)}
    (h1 : σ 1 = 0 ∨ σ 1 = 6) (h2 : σ 2 = 1 ∨ σ 2 = 6)
    (h3 : σ 3 = 5 ∨ σ 3 = 6) (h7 : σ 7 = 5 ∨ σ 7 = 7)
    {k : Fin 8} (hk7 : (7 : Fin 8) ≠ k) (sk : σ k = 7) :
    σ 7 = 5 ∧ σ 3 = 6 ∧ σ 1 = 0 ∧ σ 2 = 1 := by
  have s7 : σ 7 = 5 := h7.resolve_right (perm_ne_of_apply_eq σ hk7 sk)
  have s3 : σ 3 = 6 := h3.resolve_left (perm_ne_of_apply_eq σ (by decide) s7)
  have s1 : σ 1 = 0 := h1.resolve_right (perm_ne_of_apply_eq σ (by decide) s3)
  have s2 : σ 2 = 1 := h2.resolve_right (perm_ne_of_apply_eq σ (by decide) s3)
  exact ⟨s7, s3, s1, s2⟩

private lemma rows_four_to_seven_of_three_eq_five {σ : Equiv.Perm (Fin 8)}
    (h4 : σ 4 = 2 ∨ σ 4 = 7) (h5 : σ 5 = 3 ∨ σ 5 = 7)
    (h6 : σ 6 = 4 ∨ σ 6 = 7) (h7 : σ 7 = 5 ∨ σ 7 = 7)
    (s3 : σ 3 = 5) :
    σ 4 = 2 ∧ σ 5 = 3 ∧ σ 6 = 4 ∧ σ 7 = 7 := by
  have s7 : σ 7 = 7 := h7.resolve_left (perm_ne_of_apply_eq σ (by decide) s3)
  have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
  have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
  have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
  exact ⟨s4, s5, s6, s7⟩

/-- A permutation of `Fin 8` selects an entry of `augmentedSupportD8Set` in every row if and only
if it belongs to `matchingsAugD8`. -/
theorem forall_mem_augmentedSupportD8Set_iff_mem_matchingsAugD8 (σ : Equiv.Perm (Fin 8)) :
    (∀ i : Fin 8, (i, σ i) ∈ augmentedSupportD8Set) ↔ σ ∈ matchingsAugD8 := by
  constructor
  · intro h
    have h0 := row0_mem_augmentedSupportD8Set_iff.mp (h 0)
    have h1 := row1_mem_augmentedSupportD8Set_iff.mp (h 1)
    have h2 := row2_mem_augmentedSupportD8Set_iff.mp (h 2)
    have h3 := row3_mem_augmentedSupportD8Set_iff.mp (h 3)
    have h4 := row4_mem_augmentedSupportD8Set_iff.mp (h 4)
    have h5 := row5_mem_augmentedSupportD8Set_iff.mp (h 5)
    have h6 := row6_mem_augmentedSupportD8Set_iff.mp (h 6)
    have h7 := row7_mem_augmentedSupportD8Set_iff.mp (h 7)
    rw [mem_matchingsAugD8_iff]
    rcases h0 with s0 | s0 | s0 | s0 | s0
    · have s1 : σ 1 = 6 := h1.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s2 : σ 2 = 1 := h2.resolve_right (perm_ne_of_apply_eq σ (by decide) s1)
      have s3 : σ 3 = 5 := h3.resolve_right (perm_ne_of_apply_eq σ (by decide) s1)
      obtain ⟨s4, s5, s6, s7⟩ := rows_four_to_seven_of_three_eq_five h4 h5 h6 h7 s3
      exact Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7)
    · have s2 : σ 2 = 6 := h2.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s1 : σ 1 = 0 := h1.resolve_right (perm_ne_of_apply_eq σ (by decide) s2)
      have s3 : σ 3 = 5 := h3.resolve_right (perm_ne_of_apply_eq σ (by decide) s2)
      obtain ⟨s4, s5, s6, s7⟩ := rows_four_to_seven_of_three_eq_five h4 h5 h6 h7 s3
      exact Or.inr (Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7))
    · have s4 : σ 4 = 7 := h4.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s4)
      have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s4)
      obtain ⟨s7, s3, s1, s2⟩ := rows_of_apply_eq_seven h1 h2 h3 h7 (by decide) s4
      exact Or.inr (Or.inr (Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7)))
    · have s5 : σ 5 = 7 := h5.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s5)
      have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s5)
      obtain ⟨s7, s3, s1, s2⟩ := rows_of_apply_eq_seven h1 h2 h3 h7 (by decide) s5
      exact Or.inr (Or.inr (Or.inr (Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7))))
    · have s6 : σ 6 = 7 := h6.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
      have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
      obtain ⟨s7, s3, s1, s2⟩ := rows_of_apply_eq_seven h1 h2 h3 h7 (by decide) s6
      exact Or.inr (Or.inr (Or.inr (Or.inr (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7))))
  · rw [mem_matchingsAugD8_iff]
    rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- A permutation of `Fin 8` avoids every zero entry of `augmentedSupportD8` if and only if it
belongs to `matchingsAugD8`. -/
theorem forall_augmentedSupportD8_ne_zero_iff_mem_matchingsAugD8 (σ : Equiv.Perm (Fin 8)) :
    (∀ i : Fin 8, augmentedSupportD8 i (σ i) ≠ 0) ↔ σ ∈ matchingsAugD8 := by
  simp_rw [augmentedSupportD8_ne_zero_iff]
  exact forall_mem_augmentedSupportD8Set_iff_mem_matchingsAugD8 σ

/-- The union of the five perfect matchings in `matchingsAugD8` covers all $19$ positions of
`augmentedSupportD8Set`. -/
theorem exists_mem_matchingsAugD8_of_mem_augmentedSupportD8Set :
    ∀ p ∈ augmentedSupportD8Set, ∃ σ ∈ matchingsAugD8, σ p.1 = p.2 := by
  decide

/-- A position `(i, j)` belongs to `augmentedSupportD8Set` if and only if some matching in
`matchingsAugD8` maps `i` to `j`. -/
theorem mem_augmentedSupportD8Set_iff_exists_mem_matchingsAugD8 {i j : Fin 8} :
    (i, j) ∈ augmentedSupportD8Set ↔ ∃ σ ∈ matchingsAugD8, σ i = j := by
  constructor
  · intro h
    exact exists_mem_matchingsAugD8_of_mem_augmentedSupportD8Set (i, j) h
  · rintro ⟨σ, hσ, rfl⟩
    exact (forall_mem_augmentedSupportD8Set_iff_mem_matchingsAugD8 σ).mpr hσ i

/-- The augmented-erased matrix `augmentedSupportD8` has total support. -/
theorem hasTotalSupport_augmentedSupportD8 : augmentedSupportD8.HasTotalSupport := by
  refine hasTotalSupport_of_finset_perm matchingsAugD8 ⟨matchingAugD8Five, by simp⟩
    (fun σ hσ ↦ (forall_augmentedSupportD8_ne_zero_iff_mem_matchingsAugD8 σ).mpr hσ) ?_
  intro i j hij
  exact exists_mem_matchingsAugD8_of_mem_augmentedSupportD8Set (i, j)
    (augmentedSupportD8_ne_zero_iff.mp hij)

/-- Augmenting `supportD8` at `(0, 4)` and erasing `(3, 4)` yields a matrix with total support. -/
theorem hasTotalSupport_augmentEraseEntry_supportD8 :
    (supportD8.augmentEraseEntry (0, 4) (3, 4)).HasTotalSupport := by
  rw [← augmentedSupportD8_def]
  exact hasTotalSupport_augmentedSupportD8

/-! ### 3. Spanning tree and bipartite connectivity -/

/-- The $15$ zero-based edges `(i, j) : Fin 8 × Fin 8` forming a spanning tree of the $16$-vertex
bipartite support graph of `augmentedSupportD8`, corresponding in $1$-based indexing to
`11, 12, 13, 14, 15, 21, 32, 53, 64, 75, 27, 58, 47, 88, 46`. -/
def spanningTreeAugD8Edges : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
   (1, 0), (2, 1), (4, 2), (5, 3), (6, 4),
   (1, 6), (4, 7), (3, 6), (7, 7), (3, 5)}

theorem spanningTreeAugD8Edges_def :
    spanningTreeAugD8Edges =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
       (1, 0), (2, 1), (4, 2), (5, 3), (6, 4),
       (1, 6), (4, 7), (3, 6), (7, 7), (3, 5)} :=
  rfl

/-- The finset `spanningTreeAugD8Edges` has cardinality $15$. -/
theorem card_spanningTreeAugD8Edges : spanningTreeAugD8Edges.card = 15 := by decide

/-- Every edge in `spanningTreeAugD8Edges` belongs to `augmentedSupportD8Set`. -/
theorem spanningTreeAugD8Edges_subset_augmentedSupportD8Set :
    spanningTreeAugD8Edges ⊆ augmentedSupportD8Set := by
  decide

/-- The bipartite simple graph on `Fin 8 ⊕ Fin 8` induced by `spanningTreeAugD8Edges`. -/
def spanningTreeAugD8Graph : SimpleGraph (Fin 8 ⊕ Fin 8) :=
  SimpleGraph.bipartiteOfRel fun i j ↦ (i, j) ∈ spanningTreeAugD8Edges

theorem spanningTreeAugD8Graph_def :
    spanningTreeAugD8Graph =
      SimpleGraph.bipartiteOfRel fun i j ↦ (i, j) ∈ spanningTreeAugD8Edges :=
  rfl

@[simp, grind =]
theorem spanningTreeAugD8Graph_adj_inl_inr (i j : Fin 8) :
    spanningTreeAugD8Graph.Adj (.inl i) (.inr j) ↔ (i, j) ∈ spanningTreeAugD8Edges :=
  Iff.rfl

@[simp, grind =]
theorem spanningTreeAugD8Graph_adj_inr_inl (j i : Fin 8) :
    spanningTreeAugD8Graph.Adj (.inr j) (.inl i) ↔ (i, j) ∈ spanningTreeAugD8Edges :=
  Iff.rfl

@[simp]
theorem spanningTreeAugD8Graph_not_adj_inl_inl (i i' : Fin 8) :
    ¬ spanningTreeAugD8Graph.Adj (.inl i) (.inl i') := by
  simp [spanningTreeAugD8Graph_def]

@[simp]
theorem spanningTreeAugD8Graph_not_adj_inr_inr (j j' : Fin 8) :
    ¬ spanningTreeAugD8Graph.Adj (.inr j) (.inr j') := by
  simp [spanningTreeAugD8Graph_def]

/-- The graph `spanningTreeAugD8Graph` is a spanning subgraph of
`augmentedSupportD8.supportGraph`. -/
theorem spanningTreeAugD8Graph_le_supportGraph :
    spanningTreeAugD8Graph ≤ augmentedSupportD8.supportGraph := by
  rintro (i | j) (i' | j') h
  · exact (spanningTreeAugD8Graph_not_adj_inl_inl i i' h).elim
  · rw [supportGraph_adj_inl_inr, augmentedSupportD8_ne_zero_iff]
    exact spanningTreeAugD8Edges_subset_augmentedSupportD8Set
      ((spanningTreeAugD8Graph_adj_inl_inr i j').mp h)
  · rw [supportGraph_adj_inr_inl, augmentedSupportD8_ne_zero_iff]
    exact spanningTreeAugD8Edges_subset_augmentedSupportD8Set
      ((spanningTreeAugD8Graph_adj_inr_inl j i').mp h)
  · exact (spanningTreeAugD8Graph_not_adj_inr_inr j j' h).elim

private lemma adj_spanningTreeAugD8Graph_of_mem {i j : Fin 8}
    (h : (i, j) ∈ spanningTreeAugD8Edges) :
    spanningTreeAugD8Graph.Adj (.inl i) (.inr j) :=
  (spanningTreeAugD8Graph_adj_inl_inr i j).mpr h

/-- The $16$-vertex bipartite graph `spanningTreeAugD8Graph` is connected. -/
theorem connected_spanningTreeAugD8Graph : spanningTreeAugD8Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl 0, ?_⟩
  have c0 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 0) :=
    (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have c1 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 1) :=
    (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have c2 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 2) :=
    (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have c3 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 3) :=
    (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have c4 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 4) :=
    (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have r1 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 1) :=
    c0.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have r2 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 2) :=
    c1.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have r4 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 4) :=
    c2.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have r5 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 5) :=
    c3.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have r6 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 6) :=
    c4.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have c6 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 6) :=
    r1.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have c7 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 7) :=
    r4.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  have r3 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 3) :=
    c6.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have r7 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inl 7) :=
    c7.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).symm.reachable
  have c5 : spanningTreeAugD8Graph.Reachable (.inl 0) (.inr 5) :=
    r3.trans (adj_spanningTreeAugD8Graph_of_mem (by decide)).reachable
  rintro (i | j)
  · fin_cases i
    · exact .rfl
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
  · fin_cases j
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7

/-- The edge set of `spanningTreeAugD8Graph` has cardinality $15$. -/
theorem ncard_edgeSet_spanningTreeAugD8Graph : spanningTreeAugD8Graph.edgeSet.ncard = 15 := by
  rw [spanningTreeAugD8Graph_def, SimpleGraph.ncard_edgeSet_bipartiteOfRel]
  have hset : {p : Fin 8 × Fin 8 | (p.1, p.2) ∈ spanningTreeAugD8Edges} =
      (spanningTreeAugD8Edges : Set (Fin 8 × Fin 8)) := by
    ext ⟨i, j⟩
    rfl
  rw [hset, Set.ncard_coe_finset, card_spanningTreeAugD8Edges]

/-- The $15$-edge connected graph `spanningTreeAugD8Graph` on `Fin 8 ⊕ Fin 8` is a tree. -/
theorem isTree_spanningTreeAugD8Graph : spanningTreeAugD8Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_spanningTreeAugD8Graph, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_spanningTreeAugD8Graph, Nat.card_eq_fintype_card]
  decide

/-- The bipartite support graph of `augmentedSupportD8` is connected. -/
theorem connected_supportGraph_augmentedSupportD8 :
    augmentedSupportD8.supportGraph.Connected :=
  connected_spanningTreeAugD8Graph.mono spanningTreeAugD8Graph_le_supportGraph

/-! ### 4. Full indecomposability and non-tie-point conclusion -/

/-- The augmented-erased matrix `augmentedSupportD8` is fully indecomposable. -/
theorem isFullyIndecomposable_augmentedSupportD8 :
    augmentedSupportD8.IsFullyIndecomposable := by
  rw [isFullyIndecomposable_iff_connected_and_hasTotalSupport (by simp)]
  exact ⟨connected_supportGraph_augmentedSupportD8, hasTotalSupport_augmentedSupportD8⟩

/-- Augmenting `supportD8` at `(0, 4)` and erasing `(3, 4)` produces a fully indecomposable
matrix. -/
theorem isFullyIndecomposable_augmentEraseEntry_supportD8 :
    (supportD8.augmentEraseEntry (0, 4) (3, 4)).IsFullyIndecomposable := by
  rw [← augmentedSupportD8_def]
  exact isFullyIndecomposable_augmentedSupportD8

/-- Position `(3, 4)` (row $4$, column $5$ in $1$-based indexing) is a nonzero entry of
`supportD8`. -/
theorem supportD8_three_four_ne_zero : supportD8 3 4 ≠ 0 := by
  rw [supportD8_ne_zero_iff, supportD8Set_def]
  decide

/-- The prescribed zero position `(0, 4)` (row $1$, column $5$ in $1$-based indexing) is not a tie
point of `supportD8`. -/
theorem not_isTiePoint_supportD8_zero_four : ¬ supportD8.IsTiePoint (0, 4) := by
  rw [not_isTiePoint_iff]
  exact ⟨(3, 4), supportD8_three_four_ne_zero, isFullyIndecomposable_augmentEraseEntry_supportD8⟩

end Papers.arxiv_2608_13025
