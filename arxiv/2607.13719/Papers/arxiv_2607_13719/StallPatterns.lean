module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13719.ChannelModels
public import Papers.arxiv_2607_13719.ProductCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Error-Only and Error-and-Erasure Stall Patterns in Product Codes

This module formalizes the 2D stall-pattern geometry, exact minimum-size sharpness, bounded-distance
decoding stall fixed points, and Type-I, Type-II, and Type-III Error-and-Erasure (EaE) stall
patterns from Sections VI-A and VI-B2 of Sisi Miao and Laurent Schmalen, *Low-Complexity Soft-Aided
Error-and-Erasure Decoding for Generalized Product Codes* (`arXiv:2607.13719v1`), under standard
Lean axioms:

1. **Error-Only Stall Patterns, Exact Sharpness of Eq. (3), Figure 5, and BDD Fixed Points
   (Section VI-A, Definition 1, Eq. (3) `\label{eq:smallestS}`, Figure 5
   `\label{fig:minimumSP}`)**:
   - Row and column slices `rowSlice`, `colSlice` and involved row and column sets `involvedRows`,
     `involvedCols` of a 2D bit pattern $\mathcal{S} \subseteq \mathrm{Fin}\,n_1 \times
     \mathrm{Fin}\,n_2$, together with grid containment and double-counting identities.
   - **Definition 1 (`IsErrorOnlyStallPattern`)**: every involved row check node and every involved
     column check node contains at least $t + 1$ erroneous bits.
   - **Proof and exact sharpness of Eq. (3)**
     (`card_ge_minStallPatternSize_of_isErrorOnlyStallPattern`,
     `exists_fullGrid_stallPattern`, `exists_isErrorOnlyStallPattern_card_eq_minStallPatternSize`,
     `isLeast_card_isErrorOnlyStallPattern`): any error-only stall pattern involving $K$ rows and
     $L$ columns has cardinality at least $|\mathcal{S}|_{\min} = \max\{K, L\} \cdot (t + 1)$, and
     for every $t + 1 \le K \le n_1$ and $t + 1 \le L \le n_2$ this bound is attained by an explicit
     cyclic-shift pattern.
   - **Minimum error-only stall patterns (`IsMinErrorOnlyStallPattern`)**: $K = L = t + 1$ forces
     $\mathcal{S} = \mathrm{involvedRows}(\mathcal{S}) \times \mathrm{involvedCols}(\mathcal{S})$
     and $|\mathcal{S}| = (t + 1)^2$, verified on Figure 5 (`fig5MinStallPattern`,
     `isMinErrorOnlyStallPattern_fig5`).
   - **Dynamic BDD fixed-point characterization** (`bdd_row_eq_self_of_isErrorOnlyStallPattern`,
     `bdd_col_eq_self_of_isErrorOnlyStallPattern`): whenever a received 2D array differs from a
     transmitted product codeword on an error-only stall pattern and no component-code BDD
     miscorrection occurs, both row-wise and column-wise bounded-distance decoding leave every row
     and column unchanged.
2. **Type-I, Type-II, and Type-III EaE Stall Patterns and Figure 7 (Section VI-B2, Figure 7
   `\label{fig:EaEstallPatternReverse}`)**:
   - **Type-I stall patterns (`IsTypeIStallPattern`)**: erasure count bound
     $|\mathcal{S}_{\mathrm{era}}| \le K L - \max\{K, L\}(t + 1)$, $4 \times 4$ witness
     (`typeI4x4Errors`, `typeI4x4Erasures`, `isTypeIStallPattern_typeI4x4`), impossibility of
     erasures on a $3 \times 4$ grid for $t = 2$ (`eq_empty_of_isTypeIStallPattern_three_four`),
     and analysis of Figure 7-(a) (`fig7aErrors`, `fig7aErasures`, `fig7a_row_and_col_counts`,
     `colSlice_fig7aErrors_zero`, `not_isErrorOnlyStallPattern_fig7a`,
     `not_isTypeIStallPattern_fig7a`).
   - **Type-II stall patterns (`IsTypeIIStallPattern`)**: $2U + E \ge d_{\mathrm{min}}$ condition,
     multi-iteration survival probability $(1 - p)^m$ (`typeIISurvivalProb`,
     `strictAnti_typeIISurvivalProb`, `typeIISurvivalProb_one_half`), and verification of
     Figure 7-(b) (`fig7bErrors`, `fig7bErasures`, `isTypeIIStallPattern_fig7b`).
   - **Type-III pure-erasure stall patterns (`IsTypeIIIStallPattern`)**: minimum size bound
     $|\mathcal{S}_{\mathrm{era}}| \ge d_{\mathrm{min}}^2$ (`card_ge_sq_of_isTypeIIIStallPattern`),
     approximate BER contribution `minTypeIIIBerContribution` (including the numerical bound
     $\approx 5.1 \times 10^{-42}$ for $n = 256, d_{\mathrm{min}} = 6, \epsilon_{\mathrm{c}} =
     0.02$), and verification of Figure 7-(c) (`fig7cErasures`, `isTypeIIIStallPattern_fig7c`).

## Main declarations

- `Papers.arxiv_2607_13719.rowSlice`, `Papers.arxiv_2607_13719.colSlice`,
  `Papers.arxiv_2607_13719.involvedRows`, `Papers.arxiv_2607_13719.involvedCols`,
  `Papers.arxiv_2607_13719.IsErrorOnlyStallPattern`,
  `Papers.arxiv_2607_13719.minStallPatternSize`,
  `Papers.arxiv_2607_13719.card_ge_minStallPatternSize_of_isErrorOnlyStallPattern`,
  `Papers.arxiv_2607_13719.exists_fullGrid_stallPattern`,
  `Papers.arxiv_2607_13719.exists_isErrorOnlyStallPattern_card_eq_minStallPatternSize`,
  `Papers.arxiv_2607_13719.isLeast_card_isErrorOnlyStallPattern`,
  `Papers.arxiv_2607_13719.IsMinErrorOnlyStallPattern`,
  `Papers.arxiv_2607_13719.eq_product_and_card_eq_sq_of_isMinErrorOnlyStallPattern`,
  `Papers.arxiv_2607_13719.fig5MinStallPattern`,
  `Papers.arxiv_2607_13719.bdd_row_eq_self_of_isErrorOnlyStallPattern`,
  `Papers.arxiv_2607_13719.bdd_col_eq_self_of_isErrorOnlyStallPattern`.
- `Papers.arxiv_2607_13719.IsTypeIStallPattern`,
  `Papers.arxiv_2607_13719.card_erasures_le_of_isTypeIStallPattern`,
  `Papers.arxiv_2607_13719.eq_empty_of_isTypeIStallPattern_three_four`,
  `Papers.arxiv_2607_13719.not_isErrorOnlyStallPattern_fig7a`,
  `Papers.arxiv_2607_13719.not_isTypeIStallPattern_fig7a`,
  `Papers.arxiv_2607_13719.IsTypeIIStallPattern`,
  `Papers.arxiv_2607_13719.typeIISurvivalProb`,
  `Papers.arxiv_2607_13719.IsTypeIIIStallPattern`,
  `Papers.arxiv_2607_13719.card_ge_sq_of_isTypeIIIStallPattern`,
  `Papers.arxiv_2607_13719.minTypeIIIBerContribution`,
  `Papers.arxiv_2607_13719.minTypeIIIBerContribution_ebch256_bounds`.

## Source correspondence

- `content.tex`:
  - Section VI-A (`\label{sec:floor}`, Definition 1, Eq. (3) `\label{eq:smallestS}`, Figure 5
    `\label{fig:minimumSP}`, lines 522–585)
  - Section VI-B2 (Type-I, Type-II, and Type-III stall patterns, Figure 7
    `\label{fig:EaEstallPatternReverse}`, lines 614–654 and 662–728)

## Formalization Notes

- **Figure 7-(a) Type-I diagram on a $3 \times 4$ grid (`arXiv:2607.13719v1`, Section VI-B2,
  lines 626–634, and Figure 7-(a) `\label{fig:EaEstallPatternReverse}`, lines 689–695)**:
  Section VI-B2 defines a Type-I stall pattern for $t = 2$ as a pattern whose error positions
  already form an error-only stall pattern (at least $t + 1 = 3$ errors in every involved row and
  every involved column, irrespective of erasures), and notes on line 632 that the number of
  erasures inside the $K \times L$ grid is bounded above by $K L - \max\{K, L\}(t + 1)$. Figure
  7-(a) depicts a $3 \times 4$ grid with 9 error crosses (`fig7aErrors`) and 3 erasure marks
  (`fig7aErasures`). While each of the 3 rows has 3 errors and 1 erasure and each of the 4 columns
  has 3 non-correct symbols (`fig7a_row_and_col_counts`), columns `0`, `1`, and `3` contain only 2
  errors and 1 erasure (`colSlice_fig7aErrors_zero`), so the error positions alone do not form an
  error-only stall pattern (`not_isErrorOnlyStallPattern_fig7a`, `not_isTypeIStallPattern_fig7a`).
  By `eq_empty_of_isTypeIStallPattern_three_four`, at $(K, L) = (3, 4)$ and $t = 2$ the upper bound
  $3 \cdot 4 - \max\{3, 4\} \cdot 3 = 0$ forces $\mathcal{S}_{\mathrm{era}} = \emptyset$ and
  $\mathcal{S}_{\mathrm{err}} = \mathrm{Fin}\,3 \times \mathrm{Fin}\,4$; on a $4 \times 4$ grid
  ($4 \cdot 4 - \max\{4, 4\} \cdot 3 = 4$), `typeI4x4Errors` and `typeI4x4Erasures` realize a Type-I
  stall pattern with 12 errors and 4 erasures (`isTypeIStallPattern_typeI4x4`).
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset Set TauCeti

/-! ### 2D Grid Slices, Involved Rows and Columns, and Double Counting -/

section GridSlices

variable {n₁ n₂ : ℕ}

/-- The set of column indices $\{j \in \mathrm{Fin}\,n_2 : (i, j) \in S\}$ belonging to row $i$ of
a 2D pattern $S \subseteq \mathrm{Fin}\,n_1 \times \mathrm{Fin}\,n_2$. -/
def rowSlice (S : Finset (Fin n₁ × Fin n₂)) (i : Fin n₁) : Finset (Fin n₂) :=
  Finset.univ.filter fun j ↦ (i, j) ∈ S

/-- Defining equation for `rowSlice`. -/
theorem rowSlice_def (S : Finset (Fin n₁ × Fin n₂)) (i : Fin n₁) :
    rowSlice S i = Finset.univ.filter fun j ↦ (i, j) ∈ S := rfl

@[simp, grind =]
theorem mem_rowSlice_iff {S : Finset (Fin n₁ × Fin n₂)} {i : Fin n₁} {j : Fin n₂} :
    j ∈ rowSlice S i ↔ (i, j) ∈ S := by simp [rowSlice_def]

/-- The set of row indices $\{i \in \mathrm{Fin}\,n_1 : (i, j) \in S\}$ belonging to column $j$ of
a 2D pattern $S \subseteq \mathrm{Fin}\,n_1 \times \mathrm{Fin}\,n_2$. -/
def colSlice (S : Finset (Fin n₁ × Fin n₂)) (j : Fin n₂) : Finset (Fin n₁) :=
  Finset.univ.filter fun i ↦ (i, j) ∈ S

/-- Defining equation for `colSlice`. -/
theorem colSlice_def (S : Finset (Fin n₁ × Fin n₂)) (j : Fin n₂) :
    colSlice S j = Finset.univ.filter fun i ↦ (i, j) ∈ S := rfl

@[simp, grind =]
theorem mem_colSlice_iff {S : Finset (Fin n₁ × Fin n₂)} {j : Fin n₂} {i : Fin n₁} :
    i ∈ colSlice S j ↔ (i, j) ∈ S := by simp [colSlice_def]

/-- The set of involved rows of a 2D pattern $S$: rows containing at least one coordinate in $S$. -/
def involvedRows (S : Finset (Fin n₁ × Fin n₂)) : Finset (Fin n₁) :=
  Finset.univ.filter fun i ↦ (rowSlice S i).Nonempty

/-- Defining equation for `involvedRows`. -/
theorem involvedRows_def (S : Finset (Fin n₁ × Fin n₂)) :
    involvedRows S = Finset.univ.filter fun i ↦ (rowSlice S i).Nonempty := rfl

@[simp, grind =]
theorem mem_involvedRows_iff {S : Finset (Fin n₁ × Fin n₂)} {i : Fin n₁} :
    i ∈ involvedRows S ↔ (rowSlice S i).Nonempty := by simp [involvedRows_def]

/-- The set of involved columns of a 2D pattern $S$: columns containing at least one coordinate in
$S$. -/
def involvedCols (S : Finset (Fin n₁ × Fin n₂)) : Finset (Fin n₂) :=
  Finset.univ.filter fun j ↦ (colSlice S j).Nonempty

/-- Defining equation for `involvedCols`. -/
theorem involvedCols_def (S : Finset (Fin n₁ × Fin n₂)) :
    involvedCols S = Finset.univ.filter fun j ↦ (colSlice S j).Nonempty := rfl

@[simp, grind =]
theorem mem_involvedCols_iff {S : Finset (Fin n₁ × Fin n₂)} {j : Fin n₂} :
    j ∈ involvedCols S ↔ (colSlice S j).Nonempty := by simp [involvedCols_def]

/-- Every element of $S$ lies in the Cartesian product of its involved rows and involved columns. -/
theorem subset_involvedRows_product_involvedCols (S : Finset (Fin n₁ × Fin n₂)) :
    S ⊆ involvedRows S ×ˢ involvedCols S := by
  intro ⟨i, j⟩ hp
  rw [Finset.mem_product, mem_involvedRows_iff, mem_involvedCols_iff]
  exact ⟨⟨j, mem_rowSlice_iff.mpr hp⟩, ⟨i, mem_colSlice_iff.mpr hp⟩⟩

/-- For every row $i$, its slice `rowSlice S i` is contained in `involvedCols S`. -/
theorem rowSlice_subset_involvedCols (S : Finset (Fin n₁ × Fin n₂)) (i : Fin n₁) :
    rowSlice S i ⊆ involvedCols S := fun _ hj ↦
  mem_involvedCols_iff.mpr ⟨i, mem_colSlice_iff.mpr (mem_rowSlice_iff.mp hj)⟩

/-- For every column $j$, its slice `colSlice S j` is contained in `involvedRows S`. -/
theorem colSlice_subset_involvedRows (S : Finset (Fin n₁ × Fin n₂)) (j : Fin n₂) :
    colSlice S j ⊆ involvedRows S := fun _ hi ↦
  mem_involvedRows_iff.mpr ⟨j, mem_rowSlice_iff.mpr (mem_colSlice_iff.mp hi)⟩

/-- The cardinality of any row slice of $S$ is bounded above by $|\mathrm{involvedCols}(S)|$. -/
theorem card_rowSlice_le_card_involvedCols (S : Finset (Fin n₁ × Fin n₂)) (i : Fin n₁) :
    (rowSlice S i).card ≤ (involvedCols S).card :=
  Finset.card_le_card (rowSlice_subset_involvedCols S i)

/-- The cardinality of any column slice of $S$ is bounded above by $|\mathrm{involvedRows}(S)|$. -/
theorem card_colSlice_le_card_involvedRows (S : Finset (Fin n₁ × Fin n₂)) (j : Fin n₂) :
    (colSlice S j).card ≤ (involvedRows S).card :=
  Finset.card_le_card (colSlice_subset_involvedRows S j)

/-- The cardinality of any 2D pattern $S$ is at most $K \cdot L$, where
$K = |\mathrm{involvedRows}(S)|$ and $L = |\mathrm{involvedCols}(S)|$. -/
theorem card_le_card_involvedRows_mul_card_involvedCols (S : Finset (Fin n₁ × Fin n₂)) :
    S.card ≤ (involvedRows S).card * (involvedCols S).card :=
  (Finset.card_le_card (subset_involvedRows_product_involvedCols S)).trans_eq
    (Finset.card_product _ _)

/-- Double-counting decomposition of $|S|$ into the sum of its row-slice cardinalities. -/
theorem card_eq_sum_card_rowSlice (S : Finset (Fin n₁ × Fin n₂)) :
    S.card = ∑ i : Fin n₁, (rowSlice S i).card := by
  have hS : S = (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun p ↦ p ∈ S) := by ext p; simp
  conv_lhs => rw [hS]
  simp only [rowSlice_def, Finset.card_filter, ← Fintype.sum_prod_type']

/-- Double-counting decomposition of $|S|$ over its involved rows. -/
theorem card_eq_sum_involvedRows_card_rowSlice (S : Finset (Fin n₁ × Fin n₂)) :
    S.card = ∑ i ∈ involvedRows S, (rowSlice S i).card := by
  rw [card_eq_sum_card_rowSlice]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [mem_involvedRows_iff, Finset.not_nonempty_iff_eq_empty] at hi; simp [hi]

/-- Double-counting decomposition of $|S|$ into the sum of its column-slice cardinalities. -/
theorem card_eq_sum_card_colSlice (S : Finset (Fin n₁ × Fin n₂)) :
    S.card = ∑ j : Fin n₂, (colSlice S j).card := by
  have hS : S = (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun p ↦ p ∈ S) := by ext p; simp
  conv_lhs => rw [hS]
  simp only [colSlice_def, Finset.card_filter, Fintype.sum_prod_type_right]

/-- Double-counting decomposition of $|S|$ over its involved columns. -/
theorem card_eq_sum_involvedCols_card_colSlice (S : Finset (Fin n₁ × Fin n₂)) :
    S.card = ∑ j ∈ involvedCols S, (colSlice S j).card := by
  rw [card_eq_sum_card_colSlice]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [mem_involvedCols_iff, Finset.not_nonempty_iff_eq_empty] at hj; simp [hj]

end GridSlices

/-! ### Section VI-A: Error-Only Stall Patterns, Sharpness of Eq. (3), Figure 5, and BDD Stalls -/

section StallPatterns

variable {n₁ n₂ : ℕ}

/-- An **error-only stall pattern** $\mathcal{S}$ for error-correcting radius $t$ in a 2D product
code is a set of erroneous bit positions such that every involved row check node and every involved
column check node contains at least $t + 1$ erroneous bits. -/
def IsErrorOnlyStallPattern (t : ℕ) (S : Finset (Fin n₁ × Fin n₂)) : Prop :=
  (∀ i ∈ involvedRows S, t + 1 ≤ (rowSlice S i).card) ∧
    (∀ j ∈ involvedCols S, t + 1 ≤ (colSlice S j).card)

/-- Defining equation for `IsErrorOnlyStallPattern`. -/
theorem isErrorOnlyStallPattern_def (t : ℕ) (S : Finset (Fin n₁ × Fin n₂)) :
    IsErrorOnlyStallPattern t S =
      ((∀ i ∈ involvedRows S, t + 1 ≤ (rowSlice S i).card) ∧
        (∀ j ∈ involvedCols S, t + 1 ≤ (colSlice S j).card)) := rfl

@[simp, grind =]
theorem isErrorOnlyStallPattern_iff {t : ℕ} {S : Finset (Fin n₁ × Fin n₂)} :
    IsErrorOnlyStallPattern t S ↔
      (∀ i ∈ involvedRows S, t + 1 ≤ (rowSlice S i).card) ∧
        (∀ j ∈ involvedCols S, t + 1 ≤ (colSlice S j).card) := Iff.rfl

/-- Decidability of `IsErrorOnlyStallPattern`. -/
instance instDecidableIsErrorOnlyStallPattern (t : ℕ) (S : Finset (Fin n₁ × Fin n₂)) :
    Decidable (IsErrorOnlyStallPattern t S) := by
  rw [isErrorOnlyStallPattern_def]; infer_instance

/-- Minimum size formula $|\mathcal{S}|_{\min} = \max\{K, L\} \cdot (t + 1)$ for an error-only
stall pattern involving $K$ rows and $L$ columns. -/
def minStallPatternSize (t K L : ℕ) : ℕ := max K L * (t + 1)

/-- Defining equation for `minStallPatternSize`. -/
theorem minStallPatternSize_def (t K L : ℕ) :
    minStallPatternSize t K L = max K L * (t + 1) := rfl

/-- Row-sum lower bound for an error-only stall pattern: $|\mathcal{S}| \ge K (t + 1)$. -/
theorem card_ge_mul_involvedRows_of_isErrorOnlyStallPattern {t : ℕ}
    {S : Finset (Fin n₁ × Fin n₂)} (hS : IsErrorOnlyStallPattern t S) :
    (involvedRows S).card * (t + 1) ≤ S.card := by
  rw [card_eq_sum_involvedRows_card_rowSlice]
  exact (by simp : (involvedRows S).card * (t + 1) = ∑ _i ∈ involvedRows S, (t + 1)).trans_le
    (Finset.sum_le_sum hS.1)

/-- Column-sum lower bound for an error-only stall pattern: $|\mathcal{S}| \ge L (t + 1)$. -/
theorem card_ge_mul_involvedCols_of_isErrorOnlyStallPattern {t : ℕ}
    {S : Finset (Fin n₁ × Fin n₂)} (hS : IsErrorOnlyStallPattern t S) :
    (involvedCols S).card * (t + 1) ≤ S.card := by
  rw [card_eq_sum_involvedCols_card_colSlice]
  exact (by simp : (involvedCols S).card * (t + 1) = ∑ _j ∈ involvedCols S, (t + 1)).trans_le
    (Finset.sum_le_sum hS.2)

/-- Any error-only stall pattern $\mathcal{S}$ involving $K = |\mathrm{involvedRows}(\mathcal{S})|$
rows and $L = |\mathrm{involvedCols}(\mathcal{S})|$ columns has cardinality at least
$|\mathcal{S}|_{\min} = \max\{K, L\} \cdot (t + 1)$. -/
theorem card_ge_minStallPatternSize_of_isErrorOnlyStallPattern {t : ℕ}
    {S : Finset (Fin n₁ × Fin n₂)} (hS : IsErrorOnlyStallPattern t S) :
    minStallPatternSize t (involvedRows S).card (involvedCols S).card ≤ S.card := by
  rw [minStallPatternSize_def]
  have hR := card_ge_mul_involvedRows_of_isErrorOnlyStallPattern hS
  have hC := card_ge_mul_involvedCols_of_isErrorOnlyStallPattern hS
  rcases le_total (involvedRows S).card (involvedCols S).card with h | h
  · rw [max_eq_right h]; exact hC
  · rw [max_eq_left h]; exact hR

/-- Every nonempty error-only stall pattern involves at least $t + 1$ rows and at least $t + 1$
columns. -/
theorem involvedRows_and_involvedCols_ge_of_nonempty {t : ℕ}
    {S : Finset (Fin n₁ × Fin n₂)} (hS : IsErrorOnlyStallPattern t S) (hne : S.Nonempty) :
    t + 1 ≤ (involvedRows S).card ∧ t + 1 ≤ (involvedCols S).card := by
  obtain ⟨⟨i, j⟩, hij⟩ := hne
  have hi : i ∈ involvedRows S := mem_involvedRows_iff.mpr ⟨j, mem_rowSlice_iff.mpr hij⟩
  have hj : j ∈ involvedCols S := mem_involvedCols_iff.mpr ⟨i, mem_colSlice_iff.mpr hij⟩
  exact ⟨(hS.2 j hj).trans (card_colSlice_le_card_involvedRows S j),
    (hS.1 i hi).trans (card_rowSlice_le_card_involvedCols S i)⟩

/-- Cyclic subtraction equivalence $i \mapsto (i - a) \bmod K$ on `Fin K` for $a < K$. -/
private def cyclicSubEquiv {K : ℕ} (a : ℕ) (ha : a < K) : Fin K ≃ Fin K where
  toFun i := ⟨if a ≤ i.1 then i.1 - a else i.1 + K - a, by split_ifs <;> omega⟩
  invFun r := ⟨if r.1 + a < K then r.1 + a else r.1 + a - K, by split_ifs <;> omega⟩
  left_inv i := by ext; dsimp; split_ifs <;> omega
  right_inv r := by ext; dsimp; split_ifs <;> omega

/-- Self-inverse cyclic reflection $k \mapsto (i - k) \bmod K$ on `Fin K`. -/
private def cyclicReflectEquiv {K : ℕ} (i : Fin K) : Fin K ≃ Fin K where
  toFun k := ⟨if k.1 ≤ i.1 then i.1 - k.1 else i.1 + K - k.1, by split_ifs <;> omega⟩
  invFun r := ⟨if r.1 ≤ i.1 then i.1 - r.1 else i.1 + K - r.1, by split_ifs <;> omega⟩
  left_inv k := by ext; dsimp; split_ifs <;> omega
  right_inv r := by ext; dsimp; split_ifs <;> omega

/-- Explicit construction on `Fin K × Fin L` for $t + 1 \le K \le L$ of a pattern of cardinality
$L (t + 1)$ having $t + 1$ entries in every column and at least $t + 1$ entries in every row. -/
private lemma exists_fullGrid_stallPattern_of_le {t K L : ℕ} (hK : t + 1 ≤ K) (hKL : K ≤ L) :
    ∃ S₀ : Finset (Fin K × Fin L),
      S₀.card = L * (t + 1) ∧
        (∀ i : Fin K, t + 1 ≤ (rowSlice S₀ i).card) ∧
        (∀ j : Fin L, t + 1 ≤ (colSlice S₀ j).card) := by
  have hKpos : 0 < K := by omega
  let shiftOf (j : Fin L) : ℕ := if j.1 < K then j.1 else 0
  have hshift (j : Fin L) : shiftOf j < K := by
    dsimp [shiftOf]; split_ifs <;> omega
  let S₀ : Finset (Fin K × Fin L) :=
    Finset.univ.filter fun p ↦ (cyclicSubEquiv (shiftOf p.2) (hshift p.2) p.1).1 < t + 1
  have hbase_card : (Finset.univ.filter fun r : Fin K ↦ r.1 < t + 1).card = t + 1 := by
    have hmap :
        (Finset.univ.filter fun r : Fin K ↦ r.1 < t + 1) =
          (Finset.univ : Finset (Fin (t + 1))).map (Fin.castLEEmb hK) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨r₀, hr₀⟩ ↦ hr₀ ▸ r₀.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcol_card (j : Fin L) : (colSlice S₀ j).card = t + 1 := by
    rw [← hbase_card]
    refine Finset.card_bij (fun i _ ↦ cyclicSubEquiv (shiftOf j) (hshift j) i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_colSlice_iff, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (cyclicSubEquiv (shiftOf j) (hshift j)).injective h
    · intro r hr
      refine ⟨(cyclicSubEquiv (shiftOf j) (hshift j)).symm r, ?_,
        (cyclicSubEquiv (shiftOf j) (hshift j)).apply_symm_apply r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [mem_colSlice_iff, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply]
      exact hr
  have hrow_ge (i : Fin K) : t + 1 ≤ (rowSlice S₀ i).card := by
    let emb : Fin (t + 1) ↪ Fin L :=
      ⟨fun r ↦ Fin.castLE hKL (cyclicReflectEquiv i (Fin.castLE hK r)), fun r₁ r₂ h ↦ by
        exact (Fin.castLE_injective hK)
          ((cyclicReflectEquiv i).injective ((Fin.castLE_injective hKL) h))⟩
    have hsub : (Finset.univ : Finset (Fin (t + 1))).map emb ⊆ rowSlice S₀ i := by
      intro j hj
      rw [Finset.mem_map] at hj
      rcases hj with ⟨r, -, rfl⟩
      rw [mem_rowSlice_iff]
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      let k : Fin K := cyclicReflectEquiv i (Fin.castLE hK r)
      have hemb_val : (emb r).1 = k.1 := rfl
      have hshift_eq : shiftOf (emb r) = k.1 := by
        change (if (emb r).1 < K then (emb r).1 else 0) = k.1
        rw [hemb_val]
        simp only [k.2, ↓reduceIte]
      have hval :
          (cyclicSubEquiv (shiftOf (emb r)) (hshift (emb r)) i).1 =
            (cyclicReflectEquiv i k).1 := by
        change (if shiftOf (emb r) ≤ i.1 then i.1 - shiftOf (emb r)
            else i.1 + K - shiftOf (emb r)) =
          (if k.1 ≤ i.1 then i.1 - k.1 else i.1 + K - k.1)
        rw [hshift_eq]
      rw [hval]
      have hk : cyclicReflectEquiv i k = Fin.castLE hK r :=
        (cyclicReflectEquiv i).apply_symm_apply (Fin.castLE hK r)
      rw [hk, Fin.val_castLE]
      exact r.2
    simpa using Finset.card_le_card hsub
  refine ⟨S₀, ?_, hrow_ge, fun j ↦ (hcol_card j).symm.le⟩
  rw [card_eq_sum_card_colSlice]
  simp [hcol_card]

/-- Full-grid existence theorem on `Fin K × Fin L`: for any $t + 1 \le K$ and $t + 1 \le L$, there
exists a subset $S_0 \subseteq \mathrm{Fin}\,K \times \mathrm{Fin}\,L$ of exact cardinality
`minStallPatternSize t K L` having at least $t + 1$ entries in every row and column. -/
theorem exists_fullGrid_stallPattern {t K L : ℕ} (hK : t + 1 ≤ K) (hL : t + 1 ≤ L) :
    ∃ S₀ : Finset (Fin K × Fin L),
      S₀.card = minStallPatternSize t K L ∧
        (∀ i : Fin K, t + 1 ≤ (rowSlice S₀ i).card) ∧
        (∀ j : Fin L, t + 1 ≤ (colSlice S₀ j).card) := by
  rcases le_total K L with hKL | hLK
  · obtain ⟨S₀, hcard, hrow, hcol⟩ := exists_fullGrid_stallPattern_of_le hK hKL
    exact ⟨S₀, by rw [minStallPatternSize_def, max_eq_right hKL, hcard], hrow, hcol⟩
  · obtain ⟨S₀, hcard, hrow, hcol⟩ := exists_fullGrid_stallPattern_of_le hL hLK
    let swapEmb : Fin L × Fin K ↪ Fin K × Fin L := (Equiv.prodComm (Fin L) (Fin K)).toEmbedding
    refine ⟨S₀.map swapEmb, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Finset.card_map, hcard, minStallPatternSize_def, max_eq_left hLK]
    · have hslice : rowSlice (S₀.map swapEmb) i = colSlice S₀ i := by
        ext j
        simp [mem_rowSlice_iff, mem_colSlice_iff, swapEmb]
      rw [hslice]
      exact hcol i
    · have hslice : colSlice (S₀.map swapEmb) j = rowSlice S₀ j := by
        ext i
        simp [mem_colSlice_iff, mem_rowSlice_iff, swapEmb]
      rw [hslice]
      exact hrow j

/-- **Exact sharpness of the minimum stall-pattern size formula**: for any $t, K, L, n_1, n_2 \in
\mathbb{N}$ satisfying $t + 1 \le K \le n_1$ and $t + 1 \le L \le n_2$, there exists an error-only
stall pattern $\mathcal{S} \subseteq \mathrm{Fin}\,n_1 \times \mathrm{Fin}\,n_2$ involving $K$ rows
and $L$ columns with exact cardinality $\max\{K, L\} \cdot (t + 1)$. -/
theorem exists_isErrorOnlyStallPattern_card_eq_minStallPatternSize
    {t K L n₁ n₂ : ℕ} (hK : t + 1 ≤ K) (hKn : K ≤ n₁) (hL : t + 1 ≤ L) (hLn : L ≤ n₂) :
    ∃ S : Finset (Fin n₁ × Fin n₂),
      IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card = K ∧
        (involvedCols S).card = L ∧
        S.card = minStallPatternSize t K L := by
  obtain ⟨S₀, hcard₀, hrow₀, hcol₀⟩ := exists_fullGrid_stallPattern hK hL
  let emb : Fin K × Fin L ↪ Fin n₁ × Fin n₂ :=
    (Fin.castLEEmb hKn).prodMap (Fin.castLEEmb hLn)
  let S : Finset (Fin n₁ × Fin n₂) := S₀.map emb
  have hrow_eq (i : Fin K) :
      rowSlice S (Fin.castLE hKn i) = (rowSlice S₀ i).map (Fin.castLEEmb hLn) := by
    ext j
    simp only [mem_rowSlice_iff, S, Finset.mem_map, Prod.exists]
    constructor
    · rintro ⟨i', j', hp, hij⟩
      have hi' : Fin.castLE hKn i' = Fin.castLE hKn i := (Prod.mk.inj hij).1
      have hj' : Fin.castLE hLn j' = j := (Prod.mk.inj hij).2
      obtain rfl : i' = i := Fin.castLE_injective hKn hi'
      exact ⟨j', hp, hj'⟩
    · rintro ⟨j', hp, rfl⟩
      exact ⟨i, j', hp, rfl⟩
  have hcol_eq (j : Fin L) :
      colSlice S (Fin.castLE hLn j) = (colSlice S₀ j).map (Fin.castLEEmb hKn) := by
    ext i
    simp only [mem_colSlice_iff, S, Finset.mem_map, Prod.exists]
    constructor
    · rintro ⟨i', j', hp, hij⟩
      have hi' : Fin.castLE hKn i' = i := (Prod.mk.inj hij).1
      have hj' : Fin.castLE hLn j' = Fin.castLE hLn j := (Prod.mk.inj hij).2
      obtain rfl : j' = j := Fin.castLE_injective hLn hj'
      exact ⟨i', hp, hi'⟩
    · rintro ⟨i', hp, rfl⟩
      exact ⟨i', j, hp, rfl⟩
  have hinvR : involvedRows S = (Finset.univ : Finset (Fin K)).map (Fin.castLEEmb hKn) := by
    ext r
    simp only [mem_involvedRows_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply]
    constructor
    · rintro ⟨c, hrc⟩
      rw [mem_rowSlice_iff, Finset.mem_map] at hrc
      rcases hrc with ⟨⟨i, j⟩, _, hp⟩
      exact ⟨i, (Prod.mk.inj hp).1⟩
    · rintro ⟨i, rfl⟩
      rw [hrow_eq i, Finset.map_nonempty, ← Finset.card_pos]
      exact Nat.lt_of_lt_of_le (Nat.succ_pos t) (hrow₀ i)
  have hinvC : involvedCols S = (Finset.univ : Finset (Fin L)).map (Fin.castLEEmb hLn) := by
    ext c
    simp only [mem_involvedCols_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply]
    constructor
    · rintro ⟨r, hrc⟩
      rw [mem_colSlice_iff, Finset.mem_map] at hrc
      rcases hrc with ⟨⟨i, j⟩, _, hp⟩
      exact ⟨j, (Prod.mk.inj hp).2⟩
    · rintro ⟨j, rfl⟩
      rw [hcol_eq j, Finset.map_nonempty, ← Finset.card_pos]
      exact Nat.lt_of_lt_of_le (Nat.succ_pos t) (hcol₀ j)
  refine ⟨S, ⟨fun r hr ↦ ?_, fun c hc ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [hinvR, Finset.mem_map] at hr
    rcases hr with ⟨i, -, rfl⟩
    simpa [hrow_eq i] using hrow₀ i
  · rw [hinvC, Finset.mem_map] at hc
    rcases hc with ⟨j, -, rfl⟩
    simpa [hcol_eq j] using hcol₀ j
  · simp [hinvR]
  · simp [hinvC]
  · simpa [S] using hcard₀

/-- `minStallPatternSize t K L` is the exact least cardinality (`IsLeast`) among all error-only
stall patterns in `Fin n₁ × Fin n₂` involving $K$ rows and $L$ columns whenever $t + 1 \le K \le
n_1$ and $t + 1 \le L \le n_2$. -/
theorem isLeast_card_isErrorOnlyStallPattern
    {t K L n₁ n₂ : ℕ} (hK : t + 1 ≤ K) (hKn : K ≤ n₁) (hL : t + 1 ≤ L) (hLn : L ≤ n₂) :
    IsLeast
      {m : ℕ | ∃ S : Finset (Fin n₁ × Fin n₂),
        IsErrorOnlyStallPattern t S ∧
          (involvedRows S).card = K ∧ (involvedCols S).card = L ∧ S.card = m}
      (minStallPatternSize t K L) := by
  refine ⟨exists_isErrorOnlyStallPattern_card_eq_minStallPatternSize hK hKn hL hLn, ?_⟩
  rintro m ⟨S, hS, rfl, rfl, rfl⟩
  exact card_ge_minStallPatternSize_of_isErrorOnlyStallPattern hS

/-- A **minimum error-only stall pattern** is an error-only stall pattern with $K = L = t + 1$
involved rows and columns. -/
def IsMinErrorOnlyStallPattern (t : ℕ) (S : Finset (Fin n₁ × Fin n₂)) : Prop :=
  IsErrorOnlyStallPattern t S ∧ (involvedRows S).card = t + 1 ∧ (involvedCols S).card = t + 1

/-- Defining equation for `IsMinErrorOnlyStallPattern`. -/
theorem isMinErrorOnlyStallPattern_def (t : ℕ) (S : Finset (Fin n₁ × Fin n₂)) :
    IsMinErrorOnlyStallPattern t S =
      (IsErrorOnlyStallPattern t S ∧
        (involvedRows S).card = t + 1 ∧ (involvedCols S).card = t + 1) := rfl

/-- Every minimum error-only stall pattern ($K = L = t + 1$) coincides with the full Cartesian
grid $\mathrm{involvedRows}(\mathcal{S}) \times \mathrm{involvedCols}(\mathcal{S})$ and has exact
cardinality $(t + 1)^2$. -/
theorem eq_product_and_card_eq_sq_of_isMinErrorOnlyStallPattern {t : ℕ}
    {S : Finset (Fin n₁ × Fin n₂)} (hS : IsMinErrorOnlyStallPattern t S) :
    S = involvedRows S ×ˢ involvedCols S ∧ S.card = (t + 1) ^ 2 := by
  rcases hS with ⟨hstall, hK, hL⟩
  have hge := card_ge_minStallPatternSize_of_isErrorOnlyStallPattern hstall
  rw [minStallPatternSize_def, hK, hL, max_self, ← sq] at hge
  have hle := card_le_card_involvedRows_mul_card_involvedCols S
  rw [hK, hL, ← sq] at hle
  have hcard : S.card = (t + 1) ^ 2 := le_antisymm hle hge
  have hprod_card : (involvedRows S ×ˢ involvedCols S).card = (t + 1) ^ 2 := by
    rw [Finset.card_product, hK, hL, sq]
  exact ⟨Finset.eq_of_subset_of_card_le (subset_involvedRows_product_involvedCols S) (by omega),
    hcard⟩

/-- For any row set $R$ of size $t + 1$ and column set $C$ of size $t + 1$, the full product grid
$R \times C$ is a minimum error-only stall pattern with involved rows $R$, involved columns $C$,
and size $(t + 1)^2$. -/
theorem isMinErrorOnlyStallPattern_product {t : ℕ} {R : Finset (Fin n₁)} {C : Finset (Fin n₂)}
    (hR : R.card = t + 1) (hC : C.card = t + 1) :
    IsMinErrorOnlyStallPattern t (R ×ˢ C) := by
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hrow (i : Fin n₁) : rowSlice (R ×ˢ C) i = if i ∈ R then C else ∅ := by
    ext j; by_cases hi : i ∈ R <;> simp [mem_rowSlice_iff, hi]
  have hcol (j : Fin n₂) : colSlice (R ×ˢ C) j = if j ∈ C then R else ∅ := by
    ext i; by_cases hj : j ∈ C <;> simp [mem_colSlice_iff, hj]
  have hinvR : involvedRows (R ×ˢ C) = R := by
    ext i; rw [mem_involvedRows_iff, hrow]; split_ifs with hi <;> simp [hi, hC_ne]
  have hinvC : involvedCols (R ×ˢ C) = C := by
    ext j; rw [mem_involvedCols_iff, hcol]; split_ifs with hj <;> simp [hj, hR_ne]
  refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, by rw [hinvR, hR], by rw [hinvC, hC]⟩
  · rw [hinvR] at hi; simp [hrow, hi, hC]
  · rw [hinvC] at hj; simp [hcol, hj, hR]

/-- Concrete $3 \times 3$ minimum error-only stall pattern on a $6 \times 7$ grid for $t = 2$
(Figure 5), occupying rows $\{1, 4, 5\}$ and columns $\{0, 2, 6\}$. -/
def fig5MinStallPattern : Finset (Fin 6 × Fin 7) :=
  ({1, 4, 5} : Finset (Fin 6)) ×ˢ ({0, 2, 6} : Finset (Fin 7))

/-- Defining equation for `fig5MinStallPattern`. -/
theorem fig5MinStallPattern_def :
    fig5MinStallPattern = ({1, 4, 5} : Finset (Fin 6)) ×ˢ ({0, 2, 6} : Finset (Fin 7)) := rfl

/-- `fig5MinStallPattern` is a minimum error-only stall pattern for $t = 2$ with $K = 3$ involved
rows, $L = 3$ involved columns, and $9$ erroneous positions. -/
theorem isMinErrorOnlyStallPattern_fig5 :
    IsMinErrorOnlyStallPattern 2 fig5MinStallPattern ∧ fig5MinStallPattern.card = 9 :=
  ⟨isMinErrorOnlyStallPattern_product (by decide) (by decide), by decide⟩

/-- **Row-wise BDD fixed-point theorem for error-only stall patterns**: if a transmitted array $x$
belongs to `productCode C`, the error set $\mathcal{S} = \{p : y_p \neq x_p\}$ is an error-only
stall pattern of radius $t$, and row $i$ suffers no BDD miscorrection, then bounded-distance
decoding leaves row $i$ of $y$ unchanged. -/
theorem bdd_row_eq_self_of_isErrorOnlyStallPattern {n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {x y : Fin n × Fin n → ZMod 2}
    (hx : x ∈ productCode C)
    (hS : IsErrorOnlyStallPattern t (Finset.univ.filter fun p : Fin n × Fin n ↦ y p ≠ x p))
    {i : Fin n}
    (hmisc : ¬ isBddMiscorrection (C : Set (Fin n → ZMod 2)) t
      (fun j ↦ x (i, j)) (fun j ↦ y (i, j))) :
    bdd (C : Set (Fin n → ZMod 2)) t (fun j ↦ y (i, j)) = fun j ↦ y (i, j) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ y p ≠ x p
  by_cases hi : i ∈ involvedRows S
  · apply bdd_eq_self_of_forall_gt
    intro c hc
    by_cases hcx : c = fun j ↦ x (i, j)
    · subst hcx
      have hcard : (rowSlice S i).card = hammingDist (fun j ↦ y (i, j)) (fun j ↦ x (i, j)) := by
        simp [rowSlice_def, S, hammingDist]
      have hge : t + 1 ≤ (rowSlice S i).card := hS.1 i hi
      omega
    · by_contra! hle
      exact hmisc (isBddMiscorrection_iff.mpr ⟨c, hc, hcx, hle⟩)
  · have hy_eq : (fun j ↦ y (i, j)) = fun j ↦ x (i, j) := by
      ext j
      rw [mem_involvedRows_iff, Finset.not_nonempty_iff_eq_empty] at hi
      have hj : j ∉ rowSlice S i := by simp [hi]
      simpa [mem_rowSlice_iff, S] using hj
    have hx_row : (fun j ↦ x (i, j)) ∈ (C : Set (Fin n → ZMod 2)) :=
      (mem_productCode_iff.mp hx).1 i
    have hex : ∃ c ∈ (C : Set (Fin n → ZMod 2)), hammingDist (fun j ↦ y (i, j)) c ≤ t :=
      ⟨fun j ↦ x (i, j), hx_row, by simp [hy_eq]⟩
    obtain ⟨hc_mem, hdist⟩ := bdd_mem_and_hammingDist_le hex
    by_contra hne
    have hne' : bdd (C : Set (Fin n → ZMod 2)) t (fun j ↦ y (i, j)) ≠ fun j ↦ x (i, j) := by
      rwa [← hy_eq]
    exact hmisc (isBddMiscorrection_iff.mpr ⟨_, hc_mem, hne', hdist⟩)

/-- **Column-wise BDD fixed-point theorem for error-only stall patterns**: if a transmitted array
$x$ belongs to `productCode C`, the error set $\mathcal{S} = \{p : y_p \neq x_p\}$ is an error-only
stall pattern of radius $t$, and column $j$ suffers no BDD miscorrection, then bounded-distance
decoding leaves column $j$ of $y$ unchanged. -/
theorem bdd_col_eq_self_of_isErrorOnlyStallPattern {n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {x y : Fin n × Fin n → ZMod 2}
    (hx : x ∈ productCode C)
    (hS : IsErrorOnlyStallPattern t (Finset.univ.filter fun p : Fin n × Fin n ↦ y p ≠ x p))
    {j : Fin n}
    (hmisc : ¬ isBddMiscorrection (C : Set (Fin n → ZMod 2)) t
      (fun i ↦ x (i, j)) (fun i ↦ y (i, j))) :
    bdd (C : Set (Fin n → ZMod 2)) t (fun i ↦ y (i, j)) = fun i ↦ y (i, j) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ y p ≠ x p
  by_cases hj : j ∈ involvedCols S
  · apply bdd_eq_self_of_forall_gt
    intro c hc
    by_cases hcx : c = fun i ↦ x (i, j)
    · subst hcx
      have hcard : (colSlice S j).card = hammingDist (fun i ↦ y (i, j)) (fun i ↦ x (i, j)) := by
        simp [colSlice_def, S, hammingDist]
      have hge : t + 1 ≤ (colSlice S j).card := hS.2 j hj
      omega
    · by_contra! hle
      exact hmisc (isBddMiscorrection_iff.mpr ⟨c, hc, hcx, hle⟩)
  · have hy_eq : (fun i ↦ y (i, j)) = fun i ↦ x (i, j) := by
      ext i
      rw [mem_involvedCols_iff, Finset.not_nonempty_iff_eq_empty] at hj
      have hi : i ∉ colSlice S j := by simp [hj]
      simpa [mem_colSlice_iff, S] using hi
    have hx_col : (fun i ↦ x (i, j)) ∈ (C : Set (Fin n → ZMod 2)) :=
      (mem_productCode_iff.mp hx).2 j
    have hex : ∃ c ∈ (C : Set (Fin n → ZMod 2)), hammingDist (fun i ↦ y (i, j)) c ≤ t :=
      ⟨fun i ↦ x (i, j), hx_col, by simp [hy_eq]⟩
    obtain ⟨hc_mem, hdist⟩ := bdd_mem_and_hammingDist_le hex
    by_contra hne
    have hne' : bdd (C : Set (Fin n → ZMod 2)) t (fun i ↦ y (i, j)) ≠ fun i ↦ x (i, j) := by
      rwa [← hy_eq]
    exact hmisc (isBddMiscorrection_iff.mpr ⟨_, hc_mem, hne', hdist⟩)

end StallPatterns

/-! ### Section VI-B2: Type-I, Type-II, and Type-III EaE Stall Patterns and Figure 7 -/

section EaEStallPatterns

variable {n₁ n₂ : ℕ}

/-- A **Type-I EaE stall pattern** consists of disjoint error and erasure sets
$(\mathcal{S}_{\mathrm{err}}, \mathcal{S}_{\mathrm{era}})$ such that $\mathcal{S}_{\mathrm{err}}$ is
a nonempty error-only stall pattern and the erasures lie inside the involved grid
$\mathrm{involvedRows}(\mathcal{S}_{\mathrm{err}}) \times
\mathrm{involvedCols}(\mathcal{S}_{\mathrm{err}})$. -/
def IsTypeIStallPattern (t : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) : Prop :=
  Serr.Nonempty ∧ IsErrorOnlyStallPattern t Serr ∧ Disjoint Serr Sera ∧
    Sera ⊆ involvedRows Serr ×ˢ involvedCols Serr

/-- Defining equation for `IsTypeIStallPattern`. -/
theorem isTypeIStallPattern_def (t : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) :
    IsTypeIStallPattern t Serr Sera =
      (Serr.Nonempty ∧ IsErrorOnlyStallPattern t Serr ∧ Disjoint Serr Sera ∧
        Sera ⊆ involvedRows Serr ×ˢ involvedCols Serr) := rfl

/-- Decidability of `IsTypeIStallPattern`. -/
instance instDecidableIsTypeIStallPattern (t : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) :
    Decidable (IsTypeIStallPattern t Serr Sera) := by
  rw [isTypeIStallPattern_def]
  infer_instance

/-- For any Type-I stall pattern on a $K \times L$ grid
($K = |\mathrm{involvedRows}(\mathcal{S}_{\mathrm{err}})|$,
$L = |\mathrm{involvedCols}(\mathcal{S}_{\mathrm{err}})|$), the number of erasures is bounded above
by $K L - \max\{K, L\}(t + 1)$. -/
theorem card_erasures_le_of_isTypeIStallPattern {t : ℕ}
    {Serr Sera : Finset (Fin n₁ × Fin n₂)} (h : IsTypeIStallPattern t Serr Sera) :
    Sera.card ≤
      (involvedRows Serr).card * (involvedCols Serr).card -
        minStallPatternSize t (involvedRows Serr).card (involvedCols Serr).card := by
  rcases h with ⟨_, hstall, hdisj, hsub⟩
  have hunion_sub : Serr ∪ Sera ⊆ involvedRows Serr ×ˢ involvedCols Serr :=
    Finset.union_subset (subset_involvedRows_product_involvedCols Serr) hsub
  have hunion_le : (Serr ∪ Sera).card ≤ (involvedRows Serr).card * (involvedCols Serr).card := by
    calc
      (Serr ∪ Sera).card ≤ (involvedRows Serr ×ˢ involvedCols Serr).card :=
        Finset.card_le_card hunion_sub
      _ = (involvedRows Serr).card * (involvedCols Serr).card :=
        Finset.card_product _ _
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  have hge := card_ge_minStallPatternSize_of_isErrorOnlyStallPattern hstall
  omega

/-- On a $3 \times 4$ grid with $t = 2$, any Type-I stall pattern involving all $3$ rows and all $4$
columns has zero erasures ($\mathcal{S}_{\mathrm{era}} = \emptyset$) and occupies every grid
position ($\mathcal{S}_{\mathrm{err}} = \mathrm{Fin}\,3 \times \mathrm{Fin}\,4$), since
$3 \cdot 4 - \max\{3, 4\} \cdot 3 = 0$. -/
theorem eq_empty_of_isTypeIStallPattern_three_four
    {Serr Sera : Finset (Fin 3 × Fin 4)}
    (hR : (involvedRows Serr).card = 3)
    (hC : (involvedCols Serr).card = 4)
    (h : IsTypeIStallPattern 2 Serr Sera) :
    Sera = ∅ ∧ Serr = Finset.univ := by
  have hera_le := card_erasures_le_of_isTypeIStallPattern h
  rw [hR, hC, minStallPatternSize_def] at hera_le
  have hera_zero : Sera.card = 0 := by omega
  have herr_ge := card_ge_minStallPatternSize_of_isErrorOnlyStallPattern h.2.1
  rw [hR, hC, minStallPatternSize_def] at herr_ge
  have herr_le : Serr.card ≤ 12 := by simpa using Finset.card_le_univ Serr
  exact ⟨Finset.card_eq_zero.mp hera_zero,
    Finset.eq_univ_of_card Serr (by simpa using le_antisymm herr_le herr_ge)⟩

/-- A **Type-II EaE stall pattern** consists of disjoint error and erasure sets
$(\mathcal{S}_{\mathrm{err}}, \mathcal{S}_{\mathrm{era}})$ whose error positions alone do not form
an error-only stall pattern, while every involved row and column of
$\mathcal{S}_{\mathrm{err}} \cup \mathcal{S}_{\mathrm{era}}$ satisfies $2U + E \ge
d_{\mathrm{min}}$. -/
def IsTypeIIStallPattern (t dmin : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) : Prop :=
  Disjoint Serr Sera ∧ (Serr ∪ Sera).Nonempty ∧ ¬ IsErrorOnlyStallPattern t Serr ∧
    (∀ i ∈ involvedRows (Serr ∪ Sera),
      dmin ≤ 2 * (rowSlice Serr i).card + (rowSlice Sera i).card) ∧
    (∀ j ∈ involvedCols (Serr ∪ Sera),
      dmin ≤ 2 * (colSlice Serr j).card + (colSlice Sera j).card)

/-- Defining equation for `IsTypeIIStallPattern`. -/
theorem isTypeIIStallPattern_def (t dmin : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) :
    IsTypeIIStallPattern t dmin Serr Sera =
      (Disjoint Serr Sera ∧ (Serr ∪ Sera).Nonempty ∧ ¬ IsErrorOnlyStallPattern t Serr ∧
        (∀ i ∈ involvedRows (Serr ∪ Sera),
          dmin ≤ 2 * (rowSlice Serr i).card + (rowSlice Sera i).card) ∧
        (∀ j ∈ involvedCols (Serr ∪ Sera),
          dmin ≤ 2 * (colSlice Serr j).card + (colSlice Sera j).card)) := rfl

/-- Decidability of `IsTypeIIStallPattern`. -/
instance instDecidableIsTypeIIStallPattern (t dmin : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) :
    Decidable (IsTypeIIStallPattern t dmin Serr Sera) := by
  rw [isTypeIIStallPattern_def]
  infer_instance

/-- Multi-iteration survival probability $(1 - p)^m$ of a Type-II stall pattern across $m$
independent ideal EaED trials with per-iteration resolution probability $p$. -/
noncomputable def typeIISurvivalProb (p : ℝ) (m : ℕ) : ℝ :=
  (1 - p) ^ m

/-- Defining equation for `typeIISurvivalProb`. -/
theorem typeIISurvivalProb_def (p : ℝ) (m : ℕ) :
    typeIISurvivalProb p m = (1 - p) ^ m := rfl

/-- For $0 < p < 1$, the Type-II survival probability $(1 - p)^m$ decreases strictly with the
iteration count $m$. -/
theorem strictAnti_typeIISurvivalProb {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    StrictAnti (typeIISurvivalProb p) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  rw [typeIISurvivalProb_def, typeIISurvivalProb_def, pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (by linarith) m) (by linarith)

/-- At per-step resolution probability $p = 1 / 2$, the Type-II survival probability after $m$
iterations equals $(1 / 2)^m$. -/
theorem typeIISurvivalProb_one_half (m : ℕ) :
    typeIISurvivalProb (1 / 2) m = (1 / 2 : ℝ) ^ m := by
  rw [typeIISurvivalProb_def]
  norm_num

/-- A **Type-III EaE stall pattern** is a nonempty pure-erasure stall pattern
($\mathcal{S}_{\mathrm{err}} = \emptyset$, $\mathcal{S}_{\mathrm{era}} \neq \emptyset$) in which
every involved row and every involved column contains at least $d_{\mathrm{min}}$ erasures. -/
def IsTypeIIIStallPattern (dmin : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) : Prop :=
  Serr = ∅ ∧ Sera.Nonempty ∧
    (∀ i ∈ involvedRows Sera, dmin ≤ (rowSlice Sera i).card) ∧
    (∀ j ∈ involvedCols Sera, dmin ≤ (colSlice Sera j).card)

/-- Defining equation for `IsTypeIIIStallPattern`. -/
theorem isTypeIIIStallPattern_def (dmin : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) :
    IsTypeIIIStallPattern dmin Serr Sera =
      (Serr = ∅ ∧ Sera.Nonempty ∧
        (∀ i ∈ involvedRows Sera, dmin ≤ (rowSlice Sera i).card) ∧
        (∀ j ∈ involvedCols Sera, dmin ≤ (colSlice Sera j).card)) := rfl

/-- Decidability of `IsTypeIIIStallPattern`. -/
instance instDecidableIsTypeIIIStallPattern (dmin : ℕ) (Serr Sera : Finset (Fin n₁ × Fin n₂)) :
    Decidable (IsTypeIIIStallPattern dmin Serr Sera) := by
  rw [isTypeIIIStallPattern_def]
  infer_instance

/-- Every Type-III pure-erasure stall pattern involves at least $d_{\mathrm{min}}$ rows, at least
$d_{\mathrm{min}}$ columns, and has total erasure count $|\mathcal{S}_{\mathrm{era}}| \ge
d_{\mathrm{min}}^2$. -/
theorem card_ge_sq_of_isTypeIIIStallPattern {dmin : ℕ}
    {Serr Sera : Finset (Fin n₁ × Fin n₂)} (h : IsTypeIIIStallPattern dmin Serr Sera) :
    dmin ≤ (involvedRows Sera).card ∧
      dmin ≤ (involvedCols Sera).card ∧
      dmin ^ 2 ≤ Sera.card := by
  rcases h with ⟨_, hne, hrow, hcol⟩
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hne
  have hi₀ : i₀ ∈ involvedRows Sera := mem_involvedRows_iff.mpr ⟨j₀, mem_rowSlice_iff.mpr hij₀⟩
  have hj₀ : j₀ ∈ involvedCols Sera := mem_involvedCols_iff.mpr ⟨i₀, mem_colSlice_iff.mpr hij₀⟩
  have hK : dmin ≤ (involvedRows Sera).card :=
    (hcol j₀ hj₀).trans (card_colSlice_le_card_involvedRows Sera j₀)
  have hL : dmin ≤ (involvedCols Sera).card :=
    (hrow i₀ hi₀).trans (card_rowSlice_le_card_involvedCols Sera i₀)
  refine ⟨hK, hL, ?_⟩
  rw [sq, card_eq_sum_involvedRows_card_rowSlice]
  calc
    dmin * dmin ≤ (involvedRows Sera).card * dmin := Nat.mul_le_mul_right dmin hK
    _ = ∑ _i ∈ involvedRows Sera, dmin := by simp
    _ ≤ ∑ i ∈ involvedRows Sera, (rowSlice Sera i).card := Finset.sum_le_sum hrow

/-- Approximate erasure-per-bit contribution
$\binom{n}{d_{\mathrm{min}}}^2 \epsilon_{\mathrm{c}}^{d_{\mathrm{min}}^2}
\frac{d_{\mathrm{min}}^2}{n^2}$ of the smallest $d_{\mathrm{min}} \times d_{\mathrm{min}}$ Type-III
pure-erasure stall patterns. -/
noncomputable def minTypeIIIBerContribution (n dmin : ℕ) (εc : ℝ) : ℝ :=
  ((n.choose dmin : ℝ) ^ 2) * (εc ^ (dmin ^ 2)) * (((dmin : ℝ) ^ 2) / ((n : ℝ) ^ 2))

/-- Defining equation for `minTypeIIIBerContribution`. -/
theorem minTypeIIIBerContribution_def (n dmin : ℕ) (εc : ℝ) :
    minTypeIIIBerContribution n dmin εc =
      ((n.choose dmin : ℝ) ^ 2) * (εc ^ (dmin ^ 2)) * (((dmin : ℝ) ^ 2) / ((n : ℝ) ^ 2)) := rfl

/-- For the $[256, 239, 6]$ eBCH product code ($n = 256, d_{\mathrm{min}} = 6$) at erasure
probability $\epsilon_{\mathrm{c}} = 0.02$, the smallest Type-III pure-erasure contribution
satisfies $5.1 \times 10^{-42} < \binom{256}{6}^2 (0.02)^{36} \frac{36}{256^2} < 5.2 \times
10^{-42}$. -/
theorem minTypeIIIBerContribution_ebch256_bounds :
    (51 : ℝ) / 10 ^ 43 < minTypeIIIBerContribution 256 6 (2 / 100) ∧
      minTypeIIIBerContribution 256 6 (2 / 100) < (52 : ℝ) / 10 ^ 43 := by
  have hchoose : (256 : ℕ).choose 6 = 368532802176 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    change (256 : ℕ).descFactorial (0 + 1 + 1 + 1 + 1 + 1 + 1) /
      Nat.factorial (0 + 1 + 1 + 1 + 1 + 1 + 1) = 368532802176
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
      Nat.factorial_succ, Nat.factorial_zero]
  rw [minTypeIIIBerContribution_def, hchoose]
  norm_num

/-- Concrete $4 \times 4$ Type-I error set for $t = 2$: the 12 off-diagonal coordinates have 3
errors in each of the 4 rows and 4 columns. -/
def typeI4x4Errors : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Concrete $4 \times 4$ Type-I erasure set accompanying `typeI4x4Errors`: the 4 diagonal
coordinates, saturating $4 \cdot 4 - \max\{4, 4\} \cdot 3 = 4$. -/
def typeI4x4Erasures : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p ↦ p.1 = p.2

/-- `typeI4x4Errors` and `typeI4x4Erasures` form a Type-I stall pattern for $t = 2$ with 12 errors
and 4 erasures. -/
theorem isTypeIStallPattern_typeI4x4 :
    IsTypeIStallPattern 2 typeI4x4Errors typeI4x4Erasures ∧
      typeI4x4Errors.card = 12 ∧ typeI4x4Erasures.card = 4 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- Concrete $3 \times 4$ pattern of 9 error coordinates from Figure 7-(a), with 3 errors in
each of the 3 rows. -/
def fig7aErrors : Finset (Fin 3 × Fin 4) :=
  {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3)}

/-- Concrete $3 \times 4$ pattern of 3 erasure coordinates accompanying `fig7aErrors` in
Figure 7-(a). -/
def fig7aErasures : Finset (Fin 3 × Fin 4) :=
  {(0, 3), (1, 0), (2, 1)}

/-- Row and column counts of `fig7aErrors` and `fig7aErasures`: 9 errors and 3 disjoint erasures,
with 3 errors and 1 erasure in each row and 3 combined non-correct symbols in each column. -/
theorem fig7a_row_and_col_counts :
    fig7aErrors.card = 9 ∧ fig7aErasures.card = 3 ∧
      Disjoint fig7aErrors fig7aErasures ∧
      (∀ i : Fin 3, (rowSlice fig7aErrors i).card = 3 ∧ (rowSlice fig7aErasures i).card = 1) ∧
      (∀ j : Fin 4, (colSlice (fig7aErrors ∪ fig7aErasures) j).card = 3) := by
  decide

/-- Column `0` of `fig7aErrors` contains 2 errors (`(0, 0)` and `(2, 0)`), below the threshold
$t + 1 = 3$ for $t = 2$. -/
theorem colSlice_fig7aErrors_zero : (colSlice fig7aErrors 0).card = 2 := by
  decide

/-- Because column `0` of `fig7aErrors` has only 2 errors, `fig7aErrors` is not an error-only stall
pattern for $t = 2$. -/
theorem not_isErrorOnlyStallPattern_fig7a : ¬ IsErrorOnlyStallPattern 2 fig7aErrors := by
  decide

/-- Consequently, `(fig7aErrors, fig7aErasures)` does not satisfy `IsTypeIStallPattern 2`. -/
theorem not_isTypeIStallPattern_fig7a :
    ¬ IsTypeIStallPattern 2 fig7aErrors fig7aErasures := by
  decide

/-- Concrete $5 \times 5$ Type-II error set from Figure 7-(b) for $t = 2, d_{\mathrm{min}} = 6$:
10 error positions, with 2 errors in every row and 2 errors in every column. -/
def fig7bErrors : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 0)}

/-- Concrete $5 \times 5$ Type-II erasure set accompanying `fig7bErrors` in Figure 7-(b):
10 erasure positions, with 2 erasures in every row and 2 erasures in every column. -/
def fig7bErasures : Finset (Fin 5 × Fin 5) :=
  {(0, 2), (0, 4), (1, 0), (1, 3), (2, 1), (2, 4), (3, 2), (3, 0), (4, 3), (4, 1)}

/-- `fig7bErrors` and `fig7bErasures` form a Type-II stall pattern for $t = 2$ and
$d_{\mathrm{min}} = 6$, with $U = 2 \le t$ errors and $E = 2$ erasures ($2U + E = 6 =
d_{\mathrm{min}}$) in every row and column. -/
theorem isTypeIIStallPattern_fig7b :
    IsTypeIIStallPattern 2 6 fig7bErrors fig7bErasures ∧
      fig7bErrors.card = 10 ∧ fig7bErasures.card = 10 := by
  decide

/-- Concrete $6 \times 6$ Type-III pure-erasure stall pattern from Figure 7-(c) for
$d_{\mathrm{min}} = 6$ in which all 36 grid positions are erased. -/
def fig7cErasures : Finset (Fin 6 × Fin 6) :=
  Finset.univ

/-- `fig7cErasures` is a minimal Type-III pure-erasure stall pattern for $d_{\mathrm{min}} = 6$ of
cardinality $36$. -/
theorem isTypeIIIStallPattern_fig7c :
    IsTypeIIIStallPattern 6 ∅ fig7cErasures ∧ fig7cErasures.card = 36 := by
  decide

end EaEStallPatterns

end Papers.arxiv_2607_13719
