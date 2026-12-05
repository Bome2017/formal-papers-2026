module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Saurabh, "Five improved lower
   bounds for Zarankiewicz numbers z(m,n;3,3)", arXiv:2608.26603,
   https://arxiv.org/abs/2608.26603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# Matrix Formulation of Zarankiewicz Numbers, Monotone Padding, and Bitmask Certifiers

This module formalizes the foundational definitions, graph-matrix equivalence, monotone padding
inequalities, and kernel-verifiable bitmask certification infrastructure for Abhishek Saurabh,
*Five improved lower bounds for Zarankiewicz numbers $z(m,n;3,3)$* (`arXiv:2608.26603`), under
standard Lean axioms.

1. **`{0, 1}`-Matrices, Row/Column Sums, All-Ones Submatrix Freeness, and `zarankiewiczMatrix`**:
   Formalizes `{0, 1}`-valued $m \times n$ matrices (`IsZeroOneMatrix`), total ones counts
   (`onesCount`), row and column degree sums (`rowSum`, `colSum`), freeness of $s \times t$
   all-ones submatrices (`IsSubmatrixFree`), and the matrix Zarankiewicz function
   `zarankiewiczMatrix m n s t`, proving that the maximum over `{0, 1}`-matrices is attained
   whenever $0 < s$ and $0 < t$ (`isGreatest_zarankiewiczMatrix`).
2. **Bipartite Incidence Graph Equivalence and Symmetric Coincidence**:
   Constructs the mutually inverse correspondence (`bipartiteGraphOfMatrix` and
   `matrixOfBipartiteGraph`) between `{0, 1}`-matrices and bipartite subgraphs
   `G ≤ completeBipartiteGraph (Fin m) (Fin n)`, relates `IsSubmatrixFree` to part-respecting
   $K_{s, t}$-freeness (`IsLeftBipartiteFree`), proves that in the symmetric regime $s = t \ge 1$
   the matrix convention coincides unconditionally with Mathlib's unoriented
   `SimpleGraph.zarankiewicz m n s s` (`zarankiewiczMatrix_symm_eq_zarankiewicz`,
   `zarankiewiczMatrix_three_three_eq_zarankiewicz`), and exhibits an explicit $(1, 2; 2, 1)$
   separation in the asymmetric case (`zarankiewiczMatrix_one_two_two_one_ne`).
3. **Monotone Padding**:
   Defines zero-column and zero-row padding and column unpadding (`padZeroCol`, `padZeroRow`,
   `dropLastCol`), proves preservation of `{0, 1}` entries, `onesCount`, and `IsSubmatrixFree`,
   and establishes monotone padding for both `zarankiewiczMatrix` and `SimpleGraph.zarankiewicz`
   together with boundary sharpness witnesses when $s = 0$ or $t = 0$.
4. **Kernel-Verified Bitmask Certifier Infrastructure**:
   Defines bitwise row-triple scanning (`hasAtMostTwoBits`, `allPairsWith`, `allRowTriplesValid`),
   bitmask-to-matrix decoding (`matrixOfRowList`), and bit-counting (`maskRowOnes`), proving
   soundness of $3 \times 3$ submatrix-freeness via Kernighan's bit-clearing identity
   (`isSubmatrixFree_three_three_of_allRowTriplesValid`) and exact `onesCount`, `rowSum`, and
   `colSum` multiplicity formulas for fast kernel `rfl` verification of witness matrices.

## Main declarations

- `Papers.arxiv_2608_26603.IsZeroOneMatrix`, `Papers.arxiv_2608_26603.onesCount`,
  `Papers.arxiv_2608_26603.rowSum`, `Papers.arxiv_2608_26603.colSum`,
  `Papers.arxiv_2608_26603.IsSubmatrixFree`, `Papers.arxiv_2608_26603.zarankiewiczMatrix`,
  `Papers.arxiv_2608_26603.isGreatest_zarankiewiczMatrix`
- `Papers.arxiv_2608_26603.bipartiteGraphOfMatrix`,
  `Papers.arxiv_2608_26603.matrixOfBipartiteGraph`,
  `Papers.arxiv_2608_26603.IsLeftBipartiteFree`,
  `Papers.arxiv_2608_26603.zarankiewiczMatrix_eq_sup_leftBipartiteFree`,
  `Papers.arxiv_2608_26603.free_completeBipartiteGraph_symm_iff_isSubmatrixFree`,
  `Papers.arxiv_2608_26603.zarankiewiczMatrix_symm_eq_zarankiewicz`,
  `Papers.arxiv_2608_26603.zarankiewiczMatrix_three_three_eq_zarankiewicz`,
  `Papers.arxiv_2608_26603.zarankiewiczMatrix_one_two_two_one_ne`
- `Papers.arxiv_2608_26603.padZeroCol`, `Papers.arxiv_2608_26603.padZeroRow`,
  `Papers.arxiv_2608_26603.dropLastCol`,
  `Papers.arxiv_2608_26603.zarankiewiczMatrix_monotone_padding`,
  `Papers.arxiv_2608_26603.zarankiewicz_monotone_padding`
- `Papers.arxiv_2608_26603.hasAtMostTwoBits`, `Papers.arxiv_2608_26603.allPairsWith`,
  `Papers.arxiv_2608_26603.allRowTriplesValid`, `Papers.arxiv_2608_26603.matrixOfRowList`,
  `Papers.arxiv_2608_26603.maskRowOnes`,
  `Papers.arxiv_2608_26603.isSubmatrixFree_three_three_of_allRowTriplesValid`,
  `Papers.arxiv_2608_26603.onesCount_matrixOfRowList`,
  `Papers.arxiv_2608_26603.card_filter_rowSum_matrixOfRowList`,
  `Papers.arxiv_2608_26603.card_filter_colSum_matrixOfRowList`

## Source correspondence

All references below correspond to `main.tex` (`arXiv:2608.26603`):

- Section 1 (Introduction, Zarankiewicz matrix and bipartite graph definitions and $s = t$
  symmetry): `IsZeroOneMatrix`, `onesCount`, `rowSum`, `colSum`, `IsSubmatrixFree`,
  `zarankiewiczMatrix`, `isGreatest_zarankiewiczMatrix`, `bipartiteGraphOfMatrix`,
  `matrixOfBipartiteGraph`, `IsLeftBipartiteFree`, `zarankiewiczMatrix_eq_sup_leftBipartiteFree`,
  `free_completeBipartiteGraph_symm_iff_isSubmatrixFree`,
  `zarankiewiczMatrix_symm_eq_zarankiewicz`, `zarankiewiczMatrix_three_three_eq_zarankiewicz`,
  `zarankiewiczMatrix_one_two_two_one_ne`.
- Section 2, Lemma 2 (`\label{lem:pad}`, monotone padding) and Appendix A/B padded-witness
  column deletion: `padZeroCol`, `padZeroRow`, `dropLastCol`, `IsSubmatrixFree.padZeroCol`,
  `IsSubmatrixFree.padZeroRow`, `IsSubmatrixFree.dropLastCol`, `zarankiewiczMatrix_le_succ_right`,
  `zarankiewiczMatrix_le_succ_left`, `zarankiewiczMatrix_monotone_padding`,
  `zarankiewicz_le_succ_right`, `zarankiewicz_le_succ_left`, `zarankiewicz_monotone_padding`.
- Section 4 (degree distributions) and Appendix B (`\label{sec:verify}`, verification recipe):
  `hasAtMostTwoBits`, `allPairsWith`, `allRowTriplesValid`, `matrixOfRowList`, `maskRowOnes`,
  `isSubmatrixFree_three_three_of_allRowTriplesValid`, `rowSum_matrixOfRowList`,
  `onesCount_matrixOfRowList`, `colSum_matrixOfRowList`, `card_filter_rowSum_matrixOfRowList`,
  `card_filter_colSum_matrixOfRowList`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_26603

/-! ### 1. `{0, 1}`-Matrices, Row/Column Sums, Submatrix Freeness, and `zarankiewiczMatrix` -/

/-- An $m \times n$ natural-number matrix has `{0, 1}` entries if every entry is `0` or `1`. -/
def IsZeroOneMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional unfolding of `IsZeroOneMatrix`. -/
theorem isZeroOneMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    IsZeroOneMatrix A = ∀ i j, A i j = 0 ∨ A i j = 1 :=
  rfl

/-- Entrywise characterization of `IsZeroOneMatrix`. -/
@[simp, grind =]
theorem isZeroOneMatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} :
    IsZeroOneMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 :=
  Iff.rfl

/-- Decidability of `IsZeroOneMatrix` on finite index types `Fin m` and `Fin n`. -/
instance instDecidableIsZeroOneMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Decidable (IsZeroOneMatrix A) :=
  decidable_of_iff
    (∀ p : Fin m × Fin n, A p.1 p.2 = 0 ∨ A p.1 p.2 = 1)
    ⟨fun h i j ↦ h (i, j), fun h p ↦ h p.1 p.2⟩

/-- The all-zero $m \times n$ matrix is a `{0, 1}`-matrix. -/
theorem isZeroOneMatrix_zero {m n : ℕ} :
    IsZeroOneMatrix (0 : Matrix (Fin m) (Fin n) ℕ) :=
  fun _ _ ↦ Or.inl rfl

/-- Number of entries equal to `1` in an $m \times n$ matrix. -/
def onesCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : ℕ :=
  #(Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1)

/-- Definitional unfolding of `onesCount`. -/
theorem onesCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount A = #(Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1) :=
  rfl

/-- The all-zero matrix has `0` ones. -/
@[simp]
theorem onesCount_zero {m n : ℕ} :
    onesCount (0 : Matrix (Fin m) (Fin n) ℕ) = 0 := by
  simp [onesCount]

/-- An $m \times n$ matrix has at most `m * n` entries equal to `1`. -/
theorem onesCount_le_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount A ≤ m * n := by
  calc
    onesCount A ≤ #(Finset.univ : Finset (Fin m × Fin n)) := Finset.card_filter_le _ _
    _ = m * n := by simp

/-- For a `{0, 1}`-matrix, `onesCount` equals the sum of all matrix entries. -/
theorem IsZeroOneMatrix.onesCount_eq_sum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) :
    onesCount A = ∑ i : Fin m, ∑ j : Fin n, A i j := by
  rw [onesCount, Finset.card_filter,
    Fintype.sum_prod_type (fun p : Fin m × Fin n ↦ if A p.1 p.2 = 1 then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Sum of entries in row `i` of an $m \times n$ matrix. -/
def rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin n, A i j

/-- Definitional unfolding of `rowSum`. -/
theorem rowSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    rowSum A i = ∑ j : Fin n, A i j :=
  rfl

/-- Sum of entries in column `j` of an $m \times n$ matrix. -/
def colSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) : ℕ :=
  ∑ i : Fin m, A i j

/-- Definitional unfolding of `colSum`. -/
theorem colSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    colSum A j = ∑ i : Fin m, A i j :=
  rfl

/-- Double-counting identity equating total row sums and total column sums. -/
theorem sum_rowSum_eq_sum_colSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    ∑ i : Fin m, rowSum A i = ∑ j : Fin n, colSum A j :=
  Finset.sum_comm

/-- For a `{0, 1}`-matrix, summing `rowSum` across all rows yields `onesCount`. -/
theorem IsZeroOneMatrix.sum_rowSum_eq_onesCount {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) :
    ∑ i : Fin m, rowSum A i = onesCount A :=
  hA.onesCount_eq_sum.symm

/-- For a `{0, 1}`-matrix, summing `colSum` across all columns yields `onesCount`. -/
theorem IsZeroOneMatrix.sum_colSum_eq_onesCount {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) :
    ∑ j : Fin n, colSum A j = onesCount A := by
  rw [← sum_rowSum_eq_sum_colSum, hA.sum_rowSum_eq_onesCount]

/-- An $m \times n$ matrix is $(s, t)$-submatrix-free if no set `S` of `s` rows and set `T` of
`t` columns has `A i j = 1` for all `i ∈ S` and `j ∈ T`. -/
def IsSubmatrixFree {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (s t : ℕ) : Prop :=
  ¬∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
    #S = s ∧ #T = t ∧ ∀ i ∈ S, ∀ j ∈ T, A i j = 1

/-- Definitional unfolding of `IsSubmatrixFree`. -/
theorem isSubmatrixFree_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (s t : ℕ) :
    IsSubmatrixFree A s t =
      (¬∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
        #S = s ∧ #T = t ∧ ∀ i ∈ S, ∀ j ∈ T, A i j = 1) :=
  rfl

/-- Logical characterization of `IsSubmatrixFree`. -/
@[simp, grind =]
theorem isSubmatrixFree_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {s t : ℕ} :
    IsSubmatrixFree A s t ↔
      ¬∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
        #S = s ∧ #T = t ∧ ∀ i ∈ S, ∀ j ∈ T, A i j = 1 :=
  Iff.rfl

/-- Decidability of `IsSubmatrixFree` via finite quantification over `Finset (Fin m)` and
`Finset (Fin n)`. -/
instance instDecidableIsSubmatrixFree {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (s t : ℕ) :
    Decidable (IsSubmatrixFree A s t) :=
  decidable_of_iff
    (¬∃ ST : Finset (Fin m) × Finset (Fin n),
      #ST.1 = s ∧ #ST.2 = t ∧ ∀ p ∈ ST.1 ×ˢ ST.2, A p.1 p.2 = 1)
    (by
      rw [isSubmatrixFree_iff]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨⟨S, T⟩, hS, hT, hall⟩
        exact ⟨S, T, hS, hT, fun i hi j hj ↦ hall (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)⟩
      · rintro ⟨S, T, hS, hT, hall⟩
        exact ⟨(S, T), hS, hT, fun p hp ↦
          hall p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2⟩)

/-- Whenever `0 < s` and `0 < t`, the all-zero matrix contains no all-ones $s \times t$
submatrix. -/
theorem isSubmatrixFree_zero {m n s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    IsSubmatrixFree (0 : Matrix (Fin m) (Fin n) ℕ) s t := by
  rintro ⟨S, T, hS, hT, hall⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hS.symm ▸ hs)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hT.symm ▸ ht)
  have h := hall i hi j hj
  simp at h

/-- Matrix formulation of the Zarankiewicz number $z(m, n; s, t)$: the supremum of `onesCount A`
over all $m \times n$ `{0, 1}`-matrices `A` containing no all-ones $s \times t$ submatrix. -/
noncomputable def zarankiewiczMatrix (m n s t : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
    IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k }

/-- Definitional unfolding of `zarankiewiczMatrix`. -/
theorem zarankiewiczMatrix_def (m n s t : ℕ) :
    zarankiewiczMatrix m n s t =
      sSup { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
        IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k } :=
  rfl

private lemma bddAbove_zarankiewiczMatrix_set (m n s t : ℕ) :
    BddAbove { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k } := by
  refine ⟨m * n, ?_⟩
  rintro _ ⟨A, _, _, rfl⟩
  exact onesCount_le_mul A

/-- Every $(s, t)$-submatrix-free `{0, 1}`-matrix `A` has `onesCount A` at most
`zarankiewiczMatrix m n s t`. -/
theorem onesCount_le_zarankiewiczMatrix {m n s t : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (hfree : IsSubmatrixFree A s t) :
    onesCount A ≤ zarankiewiczMatrix m n s t :=
  le_csSup (bddAbove_zarankiewiczMatrix_set m n s t) ⟨A, h01, hfree, rfl⟩

/-- When `0 < s` and `0 < t`, the supremum defining `zarankiewiczMatrix m n s t` is attained as a
maximum by an explicit `{0, 1}`-matrix. -/
theorem isGreatest_zarankiewiczMatrix {m n s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    IsGreatest
      { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
        IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k }
      (zarankiewiczMatrix m n s t) := by
  have hne : { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k }.Nonempty :=
    ⟨0, 0, isZeroOneMatrix_zero, isSubmatrixFree_zero hs ht, onesCount_zero⟩
  exact ⟨Nat.sSup_mem hne (bddAbove_zarankiewiczMatrix_set m n s t),
    fun _ hk ↦ le_csSup (bddAbove_zarankiewiczMatrix_set m n s t) hk⟩

/-- Upper-bound characterization of `zarankiewiczMatrix m n s t` when `0 < s` and `0 < t`. -/
theorem zarankiewiczMatrix_le_iff {m n s t : ℕ} (hs : 0 < s) (ht : 0 < t) (x : ℕ) :
    zarankiewiczMatrix m n s t ≤ x ↔
      ∀ A : Matrix (Fin m) (Fin n) ℕ, IsZeroOneMatrix A → IsSubmatrixFree A s t →
        onesCount A ≤ x := by
  constructor
  · intro hx A h01 hfree
    exact (onesCount_le_zarankiewiczMatrix h01 hfree).trans hx
  · intro h
    obtain ⟨⟨A, h01, hfree, heq⟩, _⟩ := isGreatest_zarankiewiczMatrix (m := m) (n := n) hs ht
    rw [← heq]
    exact h A h01 hfree

/-! ### 2. Bipartite Incidence Graph Equivalence and Symmetric Coincidence -/

/-- Bipartite incidence graph on `Fin m ⊕ Fin n` associated to an $m \times n$ matrix `A`, with
`Sum.inl i` adjacent to `Sum.inr j` if and only if `A i j = 1`. -/
def bipartiteGraphOfMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj x y :=
    match x, y with
    | .inl i, .inr j => A i j = 1
    | .inr j, .inl i => A i j = 1
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- Definitional unfolding of `bipartiteGraphOfMatrix`. -/
theorem bipartiteGraphOfMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    bipartiteGraphOfMatrix A = {
      Adj x y :=
        match x, y with
        | .inl i, .inr j => A i j = 1
        | .inr j, .inl i => A i j = 1
        | _, _ => False
      symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
      loopless := ⟨by rintro (i | j) h <;> exact h⟩
    } :=
  rfl

/-- Cross-part adjacency from left to right in `bipartiteGraphOfMatrix`. -/
@[simp, grind =]
theorem bipartiteGraphOfMatrix_adj_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) :
    (bipartiteGraphOfMatrix A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j = 1 :=
  Iff.rfl

/-- Cross-part adjacency from right to left in `bipartiteGraphOfMatrix`. -/
@[simp, grind =]
theorem bipartiteGraphOfMatrix_adj_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (j : Fin n) (i : Fin m) :
    (bipartiteGraphOfMatrix A).Adj (Sum.inr j) (Sum.inl i) ↔ A i j = 1 :=
  Iff.rfl

/-- Left-part vertices are non-adjacent in `bipartiteGraphOfMatrix`. -/
@[simp]
theorem bipartiteGraphOfMatrix_adj_inl_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i₁ i₂ : Fin m) :
    ¬(bipartiteGraphOfMatrix A).Adj (Sum.inl i₁) (Sum.inl i₂) :=
  not_false

/-- Right-part vertices are non-adjacent in `bipartiteGraphOfMatrix`. -/
@[simp]
theorem bipartiteGraphOfMatrix_adj_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (j₁ j₂ : Fin n) :
    ¬(bipartiteGraphOfMatrix A).Adj (Sum.inr j₁) (Sum.inr j₂) :=
  not_false

/-- Decidability of adjacency in `bipartiteGraphOfMatrix`. -/
instance instDecidableRelBipartiteGraphOfMatrixAdj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    DecidableRel (bipartiteGraphOfMatrix A).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [bipartiteGraphOfMatrix] <;> infer_instance

/-- Every `bipartiteGraphOfMatrix A` is a subgraph of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem bipartiteGraphOfMatrix_le_completeBipartiteGraph {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℕ) :
    bipartiteGraphOfMatrix A ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  rintro (i | j) (i' | j') h <;> simp [completeBipartiteGraph_adj] at h ⊢

/-- The number of edges of `bipartiteGraphOfMatrix A` equals `onesCount A`. -/
theorem card_edgeFinset_bipartiteGraphOfMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    #(bipartiteGraphOfMatrix A).edgeFinset = onesCount A := by
  rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset
    (bipartiteGraphOfMatrix_le_completeBipartiteGraph A)]
  have hdeg : ∀ i : Fin m,
      (bipartiteGraphOfMatrix A).degree (Sum.inl i) =
        #(Finset.univ.filter fun j : Fin n ↦ A i j = 1) := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (bipartiteGraphOfMatrix A).neighborFinset (Sum.inl i) =
        (Finset.univ.filter fun j : Fin n ↦ A i j = 1).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x <;> simp
    rw [hnb, Finset.card_map]
  simp_rw [hdeg, Finset.card_filter, onesCount, Finset.card_filter]
  exact (Fintype.sum_prod_type fun p : Fin m × Fin n ↦ if A p.1 p.2 = 1 then 1 else 0).symm

/-- Biadjacency `{0, 1}`-matrix associated to a graph on `Fin m ⊕ Fin n`. -/
def matrixOfBipartiteGraph {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if G.Adj (Sum.inl i) (Sum.inr j) then 1 else 0

/-- Entry evaluation for `matrixOfBipartiteGraph`. -/
@[simp, grind =]
theorem matrixOfBipartiteGraph_apply {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] (i : Fin m) (j : Fin n) :
    matrixOfBipartiteGraph G i j = if G.Adj (Sum.inl i) (Sum.inr j) then 1 else 0 :=
  rfl

/-- Every `matrixOfBipartiteGraph G` is a `{0, 1}`-matrix. -/
theorem isZeroOneMatrix_matrixOfBipartiteGraph {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] :
    IsZeroOneMatrix (matrixOfBipartiteGraph G) := by
  intro i j
  simp only [matrixOfBipartiteGraph_apply]
  split_ifs <;> simp

/-- Reconstructing the bipartite incidence graph from `matrixOfBipartiteGraph G` recovers `G`
whenever `G ≤ completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem bipartiteGraphOfMatrix_matrixOfBipartiteGraph {m n : ℕ}
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    bipartiteGraphOfMatrix (matrixOfBipartiteGraph G) = G := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl i' =>
      simp only [bipartiteGraphOfMatrix_adj_inl_inl, false_iff]
      intro hadj
      have h := hG hadj
      simp [completeBipartiteGraph_adj] at h
    | inr j => simp
  | inr j =>
    cases y with
    | inl i => simp [SimpleGraph.adj_comm]
    | inr j' =>
      simp only [bipartiteGraphOfMatrix_adj_inr_inr, false_iff]
      intro hadj
      have h := hG hadj
      simp [completeBipartiteGraph_adj] at h

/-- Taking `matrixOfBipartiteGraph` of `bipartiteGraphOfMatrix A` recovers any `{0, 1}`-matrix
`A`. -/
theorem matrixOfBipartiteGraph_bipartiteGraphOfMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsZeroOneMatrix A) :
    matrixOfBipartiteGraph (bipartiteGraphOfMatrix A) = A := by
  ext i j
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a bipartite subgraph `G ≤ completeBipartiteGraph (Fin m) (Fin n)`, the ones count of
`matrixOfBipartiteGraph G` equals `#G.edgeFinset`. -/
theorem onesCount_matrixOfBipartiteGraph {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)}
    [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    onesCount (matrixOfBipartiteGraph G) = #G.edgeFinset := by
  rw [← card_edgeFinset_bipartiteGraphOfMatrix]
  congr 1
  exact Finset.ext fun e ↦ by
    simp [SimpleGraph.mem_edgeFinset, bipartiteGraphOfMatrix_matrixOfBipartiteGraph hG]

/-- Part-respecting $K_{s, t}$-freeness on `Fin m ⊕ Fin n`: there exist no subset `S` of size `s`
in the left part `Fin m` and subset `T` of size `t` in the right part `Fin n` completely joined in
`G`. -/
def IsLeftBipartiteFree {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (s t : ℕ) : Prop :=
  ¬∃ (S : Finset (Fin m)) (T : Finset (Fin n)), #S = s ∧ #T = t ∧
    G.IsCompleteBetween
      ((S.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))
      ((T.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))

/-- Definitional unfolding of `IsLeftBipartiteFree`. -/
theorem isLeftBipartiteFree_def {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (s t : ℕ) :
    IsLeftBipartiteFree G s t =
      (¬∃ (S : Finset (Fin m)) (T : Finset (Fin n)), #S = s ∧ #T = t ∧
        G.IsCompleteBetween
          ((S.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))
          ((T.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))) :=
  rfl

/-- Logical characterization of `IsLeftBipartiteFree`. -/
@[simp, grind =]
theorem isLeftBipartiteFree_iff {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)} {s t : ℕ} :
    IsLeftBipartiteFree G s t ↔
      ¬∃ (S : Finset (Fin m)) (T : Finset (Fin n)), #S = s ∧ #T = t ∧
        G.IsCompleteBetween
          ((S.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))
          ((T.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n)) :=
  Iff.rfl

/-- Part-respecting $K_{s, t}$-freeness of `bipartiteGraphOfMatrix A` is equivalent to
`IsSubmatrixFree A s t`. -/
theorem isLeftBipartiteFree_bipartiteGraphOfMatrix_iff {m n s t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} :
    IsLeftBipartiteFree (bipartiteGraphOfMatrix A) s t ↔ IsSubmatrixFree A s t := by
  rw [isLeftBipartiteFree_iff, isSubmatrixFree_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨S, T, hS, hT, hcomp⟩
    refine ⟨S, T, hS, hT, fun i hi j hj ↦ ?_⟩
    exact hcomp (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hi))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hj))
  · rintro ⟨S, T, hS, hT, hall⟩
    refine ⟨S, T, hS, hT, fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    exact hall i hi j hj

/-- Graph-theoretic characterization of `zarankiewiczMatrix m n s t` when `0 < s` and `0 < t` as
the maximum number of edges in a subgraph `G ≤ completeBipartiteGraph (Fin m) (Fin n)` satisfying
part-respecting $K_{s, t}$-freeness `IsLeftBipartiteFree G s t`. -/
theorem zarankiewiczMatrix_eq_sup_leftBipartiteFree {m n s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    zarankiewiczMatrix m n s t =
      (let _ := Classical.propDecidable;
        Finset.sup
          { G : SimpleGraph (Fin m ⊕ Fin n) |
            G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
              IsLeftBipartiteFree G s t }
          fun G ↦ #G.edgeFinset) := by
  classical
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff hs ht]
    intro A _ hfree
    rw [← card_edgeFinset_bipartiteGraphOfMatrix A]
    have hmem : bipartiteGraphOfMatrix A ∈
        (Finset.univ.filter fun G : SimpleGraph (Fin m ⊕ Fin n) ↦
          G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
            IsLeftBipartiteFree G s t) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, bipartiteGraphOfMatrix_le_completeBipartiteGraph A,
        isLeftBipartiteFree_bipartiteGraphOfMatrix_iff.mpr hfree⟩
    have hle := Finset.le_sup (f := fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ #G.edgeFinset) hmem
    convert hle
  · simp_rw [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro G ⟨hG, hfree⟩
    have hcard : #G.edgeFinset = onesCount (matrixOfBipartiteGraph G) :=
      (onesCount_matrixOfBipartiteGraph hG).symm
    rw [hcard]
    refine onesCount_le_zarankiewiczMatrix (isZeroOneMatrix_matrixOfBipartiteGraph G) ?_
    rw [← isLeftBipartiteFree_bipartiteGraphOfMatrix_iff,
      bipartiteGraphOfMatrix_matrixOfBipartiteGraph hG]
    exact hfree

/-- In the symmetric case `s = t` with `1 ≤ s`, Mathlib's unoriented subgraph-freeness
`(completeBipartiteGraph (Fin s) (Fin s)).Free (bipartiteGraphOfMatrix A)` is equivalent to
`IsSubmatrixFree A s s`. -/
theorem free_completeBipartiteGraph_symm_iff_isSubmatrixFree {m n s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin m) (Fin n) ℕ) :
    (completeBipartiteGraph (Fin s) (Fin s)).Free (bipartiteGraphOfMatrix A) ↔
      IsSubmatrixFree A s s := by
  classical
  constructor
  · intro hfree ⟨S, T, hS, hT, hall⟩
    apply hfree
    rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
    refine ⟨S.map ⟨Sum.inl, Sum.inl_injective⟩, T.map ⟨Sum.inr, Sum.inr_injective⟩,
      by simp [hS], by simp [hT], ?_⟩
    intro x hx y hy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    exact hall i hi j hj
  · intro hfree ⟨f⟩
    let i₀ : Fin s := ⟨0, hs⟩
    cases h0 : f (Sum.inl i₀) with
    | inl u₀ =>
      have hinr : ∀ j : Fin s, ∃ v : Fin n, f (Sum.inr j) = Sum.inr v := by
        intro j
        have hadj : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl i₀)) (f (Sum.inr j)) :=
          f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
        rw [h0] at hadj
        cases hfj : f (Sum.inr j) with
        | inl u => rw [hfj] at hadj; simp at hadj
        | inr v => exact ⟨v, rfl⟩
      obtain ⟨v₀, hv₀⟩ := hinr i₀
      have hinl : ∀ i : Fin s, ∃ u : Fin m, f (Sum.inl i) = Sum.inl u := by
        intro i
        have hadj : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl i)) (f (Sum.inr i₀)) :=
          f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
        rw [hv₀] at hadj
        cases hfi : f (Sum.inl i) with
        | inl u => exact ⟨u, rfl⟩
        | inr v => rw [hfi] at hadj; simp at hadj
      let gL : Fin s → Fin m := fun i ↦ Classical.choose (hinl i)
      let gR : Fin s → Fin n := fun j ↦ Classical.choose (hinr j)
      have hgL : ∀ i, f (Sum.inl i) = Sum.inl (gL i) := fun i ↦ Classical.choose_spec (hinl i)
      have hgR : ∀ j, f (Sum.inr j) = Sum.inr (gR j) := fun j ↦ Classical.choose_spec (hinr j)
      have hgL_inj : Function.Injective gL := fun i₁ i₂ h ↦
        Sum.inl.inj (f.injective ((hgL i₁).trans ((congrArg Sum.inl h).trans (hgL i₂).symm)))
      have hgR_inj : Function.Injective gR := fun j₁ j₂ h ↦
        Sum.inr.inj (f.injective ((hgR j₁).trans ((congrArg Sum.inr h).trans (hgR j₂).symm)))
      apply hfree
      refine ⟨Finset.univ.map ⟨gL, hgL_inj⟩, Finset.univ.map ⟨gR, hgR_inj⟩,
        by simp, by simp, ?_⟩
      intro u hu v hv
      rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩
      have hadj : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl i)) (f (Sum.inr j)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      simpa [hgL i, hgR j] using hadj
    | inr v₀ =>
      have hinr : ∀ j : Fin s, ∃ u : Fin m, f (Sum.inr j) = Sum.inl u := by
        intro j
        have hadj : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl i₀)) (f (Sum.inr j)) :=
          f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
        rw [h0] at hadj
        cases hfj : f (Sum.inr j) with
        | inl u => exact ⟨u, rfl⟩
        | inr v => rw [hfj] at hadj; simp at hadj
      obtain ⟨u₀, hu₀⟩ := hinr i₀
      have hinl : ∀ i : Fin s, ∃ v : Fin n, f (Sum.inl i) = Sum.inr v := by
        intro i
        have hadj : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl i)) (f (Sum.inr i₀)) :=
          f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
        rw [hu₀] at hadj
        cases hfi : f (Sum.inl i) with
        | inl u => rw [hfi] at hadj; simp at hadj
        | inr v => exact ⟨v, rfl⟩
      let gL : Fin s → Fin m := fun j ↦ Classical.choose (hinr j)
      let gR : Fin s → Fin n := fun i ↦ Classical.choose (hinl i)
      have hgL : ∀ j, f (Sum.inr j) = Sum.inl (gL j) := fun j ↦ Classical.choose_spec (hinr j)
      have hgR : ∀ i, f (Sum.inl i) = Sum.inr (gR i) := fun i ↦ Classical.choose_spec (hinl i)
      have hgL_inj : Function.Injective gL := fun j₁ j₂ h ↦
        Sum.inr.inj (f.injective ((hgL j₁).trans ((congrArg Sum.inl h).trans (hgL j₂).symm)))
      have hgR_inj : Function.Injective gR := fun i₁ i₂ h ↦
        Sum.inl.inj (f.injective ((hgR i₁).trans ((congrArg Sum.inr h).trans (hgR i₂).symm)))
      apply hfree
      refine ⟨Finset.univ.map ⟨gL, hgL_inj⟩, Finset.univ.map ⟨gR, hgR_inj⟩,
        by simp, by simp, ?_⟩
      intro u hu v hv
      rcases Finset.mem_map.mp hu with ⟨j, _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
      have hadj : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl i)) (f (Sum.inr j)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      simpa [hgL j, hgR i] using hadj

/-- Symmetric coincidence theorem: for all `m, n : ℕ` and `1 ≤ s`, the matrix Zarankiewicz number
`zarankiewiczMatrix m n s s` equals Mathlib's `SimpleGraph.zarankiewicz m n s s`. -/
theorem zarankiewiczMatrix_symm_eq_zarankiewicz (m n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    zarankiewiczMatrix m n s s = SimpleGraph.zarankiewicz m n s s := by
  classical
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff hs hs]
    intro A _ hfree
    rw [← card_edgeFinset_bipartiteGraphOfMatrix A]
    have hfreeG := (free_completeBipartiteGraph_symm_iff_isSubmatrixFree hs A).mpr hfree
    exact (SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin s) (Fintype.card_fin s) (SimpleGraph.zarankiewicz m n s s)).mp le_rfl
      (bipartiteGraphOfMatrix_le_completeBipartiteGraph A) hfreeG
  · rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin s) (Fintype.card_fin s)]
    intro G _ hG hfree
    rw [← onesCount_matrixOfBipartiteGraph hG]
    refine onesCount_le_zarankiewiczMatrix (isZeroOneMatrix_matrixOfBipartiteGraph G) ?_
    rw [← free_completeBipartiteGraph_symm_iff_isSubmatrixFree hs,
      bipartiteGraphOfMatrix_matrixOfBipartiteGraph hG]
    exact hfree

/-- Specialization of symmetric coincidence to $s = t = 3$:
`zarankiewiczMatrix m n 3 3 = SimpleGraph.zarankiewicz m n 3 3`. -/
@[simp]
theorem zarankiewiczMatrix_three_three_eq_zarankiewicz (m n : ℕ) :
    zarankiewiczMatrix m n 3 3 = SimpleGraph.zarankiewicz m n 3 3 :=
  zarankiewiczMatrix_symm_eq_zarankiewicz m n (by decide)

/-- Asymmetric separation witness at `(m, n; s, t) = (1, 2; 2, 1)`: the part-respecting matrix
convention gives `zarankiewiczMatrix 1 2 2 1 = 2`, whereas Mathlib's unoriented subgraph-freeness
allows flipping $K_{2, 1}$ into $K_{1, 2}$ and gives `SimpleGraph.zarankiewicz 1 2 2 1 = 1`. -/
theorem zarankiewiczMatrix_one_two_two_one_ne :
    zarankiewiczMatrix 1 2 2 1 = 2 ∧ SimpleGraph.zarankiewicz 1 2 2 1 = 1 := by
  constructor
  · apply le_antisymm
    · rw [zarankiewiczMatrix_le_iff (by decide) (by decide)]
      intro A _ _
      exact onesCount_le_mul A
    · let A : Matrix (Fin 1) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
      have h01 : IsZeroOneMatrix A := fun _ _ ↦ Or.inr rfl
      have hfree : IsSubmatrixFree A 2 1 := by
        rintro ⟨S, _, hS, _, _⟩
        have hle : #S ≤ Fintype.card (Fin 1) := Finset.card_le_univ S
        rw [hS, Fintype.card_fin] at hle
        omega
      have hcnt : onesCount A = 2 := by decide
      rw [← hcnt]
      exact onesCount_le_zarankiewiczMatrix h01 hfree
  · apply le_antisymm
    · rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin 1) (Fintype.card_fin 2)
        (Fintype.card_fin 2) (Fintype.card_fin 1)]
      intro G _ hG hfree
      rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG, Fin.sum_univ_one]
      by_contra hgt
      have hdeg2 : 2 ≤ G.degree (Sum.inl 0) := by omega
      have hsub : G.neighborFinset (Sum.inl 0) ⊆
          (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        have hc := hG hx
        cases x with
        | inl i => simp [completeBipartiteGraph_adj] at hc
        | inr j => exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
      have heq : G.neighborFinset (Sum.inl 0) =
          (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩ :=
        Finset.eq_of_subset_of_card_le hsub (by simpa [SimpleGraph.card_neighborFinset_eq_degree])
      apply hfree
      rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
      refine ⟨{Sum.inr 0, Sum.inr 1}, {Sum.inl 0}, by decide, by decide, ?_⟩
      intro x hx y hy
      rw [Finset.mem_coe, Finset.mem_singleton] at hy
      subst hy
      have hx' : x ∈ (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        rw [Finset.mem_coe] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_map_of_mem _ (Finset.mem_univ 0)
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ 1)
      rw [← heq, SimpleGraph.mem_neighborFinset] at hx'
      exact hx'.symm
    · have hlt : 0 < SimpleGraph.zarankiewicz 1 2 2 1 := by
        rw [SimpleGraph.lt_zarankiewicz_iff (Fintype.card_fin 1) (Fintype.card_fin 2)
          (Fintype.card_fin 2) (Fintype.card_fin 1)]
        let A : Matrix (Fin 1) (Fin 2) ℕ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
        refine ⟨bipartiteGraphOfMatrix A, inferInstance,
          bipartiteGraphOfMatrix_le_completeBipartiteGraph A, ?_, ?_⟩
        · intro ⟨f⟩
          have hadj0 : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl 0)) (f (Sum.inr 0)) :=
            f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
          have hadj1 : (bipartiteGraphOfMatrix A).Adj (f (Sum.inl 1)) (f (Sum.inr 0)) :=
            f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
          have hne01 : f (Sum.inl 0) ≠ f (Sum.inl 1) := f.injective.ne (by decide)
          cases hx : f (Sum.inr 0) with
          | inl i =>
            rw [hx] at hadj0 hadj1
            cases hy0 : f (Sum.inl 0) with
            | inl i0 => rw [hy0] at hadj0; simp at hadj0
            | inr j0 =>
              cases hy1 : f (Sum.inl 1) with
              | inl i1 => rw [hy1] at hadj1; simp at hadj1
              | inr j1 =>
                rw [hy0] at hadj0
                rw [hy1] at hadj1
                simp only [bipartiteGraphOfMatrix_adj_inr_inl, A, Matrix.of_apply,
                  ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at hadj0 hadj1
                exact hne01 (by rw [hy0, hy1, hadj0, hadj1])
          | inr j =>
            rw [hx] at hadj0 hadj1
            cases hy0 : f (Sum.inl 0) with
            | inr j0 => rw [hy0] at hadj0; simp at hadj0
            | inl i0 =>
              cases hy1 : f (Sum.inl 1) with
              | inr j1 => rw [hy1] at hadj1; simp at hadj1
              | inl i1 =>
                exact hne01 (by rw [hy0, hy1, Subsingleton.elim i0 i1])
        · rw [card_edgeFinset_bipartiteGraphOfMatrix]
          decide
      omega

/-! ### 3. Monotone Padding -/

/-- Append one all-zero column at index `Fin.last n` to an $m \times n$ matrix. -/
def padZeroCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin (n + 1)) ℕ :=
  Matrix.of fun i j ↦ if h : j.1 < n then A i ⟨j.1, h⟩ else 0

/-- Append one all-zero row at index `Fin.last m` to an $m \times n$ matrix. -/
def padZeroRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin (m + 1)) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if h : i.1 < m then A ⟨i.1, h⟩ j else 0

/-- Delete the last column `Fin.last n` from an $m \times (n + 1)$ matrix. -/
def dropLastCol {m n : ℕ} (B : Matrix (Fin m) (Fin (n + 1)) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ B i j.castSucc

/-- Definitional unfolding of `padZeroCol`. -/
theorem padZeroCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    padZeroCol A = Matrix.of fun i j ↦ if h : j.1 < n then A i ⟨j.1, h⟩ else 0 :=
  rfl

/-- Definitional unfolding of `padZeroRow`. -/
theorem padZeroRow_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    padZeroRow A = Matrix.of fun i j ↦ if h : i.1 < m then A ⟨i.1, h⟩ j else 0 :=
  rfl

/-- Definitional unfolding of `dropLastCol`. -/
theorem dropLastCol_def {m n : ℕ} (B : Matrix (Fin m) (Fin (n + 1)) ℕ) :
    dropLastCol B = Matrix.of fun i j ↦ B i j.castSucc :=
  rfl

/-- Evaluating `padZeroCol A` at `j.castSucc` recovers `A i j`. -/
@[simp, grind =]
theorem padZeroCol_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    padZeroCol A i j.castSucc = A i j := by
  simp [padZeroCol, j.isLt]

/-- Evaluating `padZeroCol A` at `Fin.last n` gives `0`. -/
@[simp, grind =]
theorem padZeroCol_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    padZeroCol A i (Fin.last n) = 0 := by
  simp [padZeroCol]

/-- Evaluating `padZeroRow A` at `i.castSucc` recovers `A i j`. -/
@[simp, grind =]
theorem padZeroRow_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    padZeroRow A i.castSucc j = A i j := by
  simp [padZeroRow, i.isLt]

/-- Evaluating `padZeroRow A` at `Fin.last m` gives `0`. -/
@[simp, grind =]
theorem padZeroRow_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    padZeroRow A (Fin.last m) j = 0 := by
  simp [padZeroRow]

/-- Deleting the appended zero column recovers the original matrix. -/
@[simp, grind =]
theorem dropLastCol_padZeroCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    dropLastCol (padZeroCol A) = A := by
  ext i j
  simp [dropLastCol]

/-- Appending an all-zero column preserves `{0, 1}` entries. -/
theorem IsZeroOneMatrix.padZeroCol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) :
    IsZeroOneMatrix (_root_.Papers.arxiv_2608_26603.padZeroCol A) := by
  intro i j
  simp only [padZeroCol_def, Matrix.of_apply]
  split_ifs with h
  · exact hA i ⟨j.1, h⟩
  · exact Or.inl rfl

/-- Appending an all-zero row preserves `{0, 1}` entries. -/
theorem IsZeroOneMatrix.padZeroRow {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) :
    IsZeroOneMatrix (_root_.Papers.arxiv_2608_26603.padZeroRow A) := by
  intro i j
  simp only [padZeroRow_def, Matrix.of_apply]
  split_ifs with h
  · exact hA ⟨i.1, h⟩ j
  · exact Or.inl rfl

/-- Deleting the last column preserves `{0, 1}` entries. -/
theorem IsZeroOneMatrix.dropLastCol {m n : ℕ} {B : Matrix (Fin m) (Fin (n + 1)) ℕ}
    (hB : IsZeroOneMatrix B) :
    IsZeroOneMatrix (_root_.Papers.arxiv_2608_26603.dropLastCol B) :=
  fun i j ↦ hB i j.castSucc

/-- Appending an all-zero column preserves `onesCount`. -/
@[simp, grind =]
theorem onesCount_padZeroCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount (padZeroCol A) = onesCount A := by
  simp only [onesCount, Finset.card_filter,
    Fintype.sum_prod_type (fun p : Fin m × Fin (n + 1) ↦ if padZeroCol A p.1 p.2 = 1 then 1 else 0),
    Fintype.sum_prod_type (fun p : Fin m × Fin n ↦ if A p.1 p.2 = 1 then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp

/-- Appending an all-zero row preserves `onesCount`. -/
@[simp, grind =]
theorem onesCount_padZeroRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount (padZeroRow A) = onesCount A := by
  simp only [onesCount, Finset.card_filter,
    Fintype.sum_prod_type (fun p : Fin (m + 1) × Fin n ↦ if padZeroRow A p.1 p.2 = 1 then 1 else 0),
    Fintype.sum_prod_type (fun p : Fin m × Fin n ↦ if A p.1 p.2 = 1 then 1 else 0)]
  rw [Fin.sum_univ_castSucc]
  simp

/-- When `0 < s`, appending an all-zero column preserves $(s, t)$-submatrix-freeness. -/
theorem IsSubmatrixFree.padZeroCol {m n s t : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} (hs : 0 < s)
    (hfree : IsSubmatrixFree A s t) :
    IsSubmatrixFree (_root_.Papers.arxiv_2608_26603.padZeroCol A) s t := by
  rintro ⟨S, T, hS, hT, hall⟩
  by_cases hlast : Fin.last n ∈ T
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (hS.symm ▸ hs)
    have h0 := hall i hi (Fin.last n) hlast
    simp at h0
  · have hlt : ∀ j ∈ T, j.1 < n := fun j hj ↦
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun heq ↦
        hlast (Fin.ext (heq.trans (Fin.val_last n).symm) ▸ hj)
    let T' : Finset (Fin n) := T.attach.map
      ⟨fun j ↦ ⟨j.1.1, hlt j.1 j.2⟩, fun j₁ j₂ h ↦ by
        exact Subtype.ext (Fin.ext (congrArg (fun x : Fin n ↦ x.1) h))⟩
    apply hfree
    refine ⟨S, T', hS, ?_, ?_⟩
    · simp [T', hT]
    · intro i hi j' hj'
      rcases Finset.mem_map.mp hj' with ⟨⟨j, hj⟩, _, rfl⟩
      have h1 := hall i hi j hj
      change A i ⟨j.1, hlt j hj⟩ = 1
      simpa [padZeroCol_def, hlt j hj] using h1

/-- When `0 < t`, appending an all-zero row preserves $(s, t)$-submatrix-freeness. -/
theorem IsSubmatrixFree.padZeroRow {m n s t : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} (ht : 0 < t)
    (hfree : IsSubmatrixFree A s t) :
    IsSubmatrixFree (_root_.Papers.arxiv_2608_26603.padZeroRow A) s t := by
  rintro ⟨S, T, hS, hT, hall⟩
  by_cases hlast : Fin.last m ∈ S
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (hT.symm ▸ ht)
    have h0 := hall (Fin.last m) hlast j hj
    simp at h0
  · have hlt : ∀ i ∈ S, i.1 < m := fun i hi ↦
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun heq ↦
        hlast (Fin.ext (heq.trans (Fin.val_last m).symm) ▸ hi)
    let S' : Finset (Fin m) := S.attach.map
      ⟨fun i ↦ ⟨i.1.1, hlt i.1 i.2⟩, fun i₁ i₂ h ↦ by
        exact Subtype.ext (Fin.ext (congrArg (fun x : Fin m ↦ x.1) h))⟩
    apply hfree
    refine ⟨S', T, ?_, hT, ?_⟩
    · simp [S', hS]
    · intro i' hi' j hj
      rcases Finset.mem_map.mp hi' with ⟨⟨i, hi⟩, _, rfl⟩
      have h1 := hall i hi j hj
      change A ⟨i.1, hlt i hi⟩ j = 1
      simpa [padZeroRow_def, hlt i hi] using h1

/-- Deleting the last column preserves $(s, t)$-submatrix-freeness. -/
theorem IsSubmatrixFree.dropLastCol {m n s t : ℕ} {B : Matrix (Fin m) (Fin (n + 1)) ℕ}
    (hfree : IsSubmatrixFree B s t) :
    IsSubmatrixFree (_root_.Papers.arxiv_2608_26603.dropLastCol B) s t := by
  rintro ⟨S, T, hS, hT, hall⟩
  apply hfree
  refine ⟨S, T.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, hS, by simp [hT], ?_⟩
  intro i hi j' hj'
  rcases Finset.mem_map.mp hj' with ⟨j, hj, rfl⟩
  exact hall i hi j hj

/-- Column monotone padding for `zarankiewiczMatrix`: whenever `0 < s`,
`zarankiewiczMatrix m n s t ≤ zarankiewiczMatrix m (n + 1) s t`. -/
theorem zarankiewiczMatrix_le_succ_right (m n : ℕ) {s t : ℕ} (hs : 0 < s) :
    zarankiewiczMatrix m n s t ≤ zarankiewiczMatrix m (n + 1) s t := by
  by_cases hne : { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k }.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨A, h01, hfree, rfl⟩
    rw [← onesCount_padZeroCol A]
    exact onesCount_le_zarankiewiczMatrix h01.padZeroCol (hfree.padZeroCol hs)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [zarankiewiczMatrix_def, hne, csSup_empty]
    exact Nat.zero_le _

/-- Row monotone padding for `zarankiewiczMatrix`: whenever `0 < t`,
`zarankiewiczMatrix m n s t ≤ zarankiewiczMatrix (m + 1) n s t`. -/
theorem zarankiewiczMatrix_le_succ_left (m n : ℕ) {s t : ℕ} (ht : 0 < t) :
    zarankiewiczMatrix m n s t ≤ zarankiewiczMatrix (m + 1) n s t := by
  by_cases hne : { k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A s t ∧ onesCount A = k }.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨A, h01, hfree, rfl⟩
    rw [← onesCount_padZeroRow A]
    exact onesCount_le_zarankiewiczMatrix h01.padZeroRow (hfree.padZeroRow ht)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [zarankiewiczMatrix_def, hne, csSup_empty]
    exact Nat.zero_le _

/-- Combined monotone padding for `zarankiewiczMatrix` when `0 < s` and `0 < t`. -/
theorem zarankiewiczMatrix_monotone_padding (m n : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    zarankiewiczMatrix m n s t ≤ zarankiewiczMatrix m (n + 1) s t ∧
      zarankiewiczMatrix m n s t ≤ zarankiewiczMatrix (m + 1) n s t :=
  ⟨zarankiewiczMatrix_le_succ_right m n hs, zarankiewiczMatrix_le_succ_left m n ht⟩

/-- Right-part monotone padding for Mathlib's `SimpleGraph.zarankiewicz`: whenever `0 < s` and
`0 < t`, `SimpleGraph.zarankiewicz m n s t ≤ SimpleGraph.zarankiewicz m (n + 1) s t`. -/
theorem zarankiewicz_le_succ_right (m n : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    SimpleGraph.zarankiewicz m n s t ≤ SimpleGraph.zarankiewicz m (n + 1) s t := by
  classical
  rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin s) (Fintype.card_fin t)]
  intro G _ hG hfree
  let A' := padZeroCol (matrixOfBipartiteGraph G)
  let G' := bipartiteGraphOfMatrix A'
  have hcard : #G.edgeFinset = #G'.edgeFinset := by
    rw [card_edgeFinset_bipartiteGraphOfMatrix, onesCount_padZeroCol,
      onesCount_matrixOfBipartiteGraph hG]
  rw [hcard]
  refine (SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin (n + 1))
    (Fintype.card_fin s) (Fintype.card_fin t) (SimpleGraph.zarankiewicz m (n + 1) s t)).mp le_rfl
    (bipartiteGraphOfMatrix_le_completeBipartiteGraph A') ?_
  intro ⟨f⟩
  let i₀ : Fin s := ⟨0, hs⟩
  let j₀ : Fin t := ⟨0, ht⟩
  have hno_last : ∀ x : Fin s ⊕ Fin t, f x ≠ Sum.inr (Fin.last n) := by
    intro x hfx
    cases x with
    | inl i =>
      have hadj : G'.Adj (f (Sum.inl i)) (f (Sum.inr j₀)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      rw [hfx] at hadj
      cases hfy : f (Sum.inr j₀) with
      | inl u =>
        rw [hfy] at hadj
        simp [G', A'] at hadj
      | inr v =>
        rw [hfy] at hadj
        simp [G'] at hadj
    | inr j =>
      have hadj : G'.Adj (f (Sum.inl i₀)) (f (Sum.inr j)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      rw [hfx] at hadj
      cases hfy : f (Sum.inl i₀) with
      | inl u =>
        rw [hfy] at hadj
        simp [G', A'] at hadj
      | inr v =>
        rw [hfy] at hadj
        simp [G'] at hadj
  have hex : ∀ x : Fin s ⊕ Fin t, ∃ z : Fin m ⊕ Fin n,
      Sum.map id (Fin.castSucc (n := n)) z = f x := by
    intro x
    cases hfx : f x with
    | inl u => exact ⟨Sum.inl u, rfl⟩
    | inr v =>
      have hvlt : v.1 < n := by
        refine Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) fun heq ↦ hno_last x ?_
        rw [hfx]
        exact congrArg Sum.inr (Fin.ext (heq.trans (Fin.val_last n).symm))
      exact ⟨Sum.inr ⟨v.1, hvlt⟩, congrArg Sum.inr (Fin.ext rfl)⟩
  let g : Fin s ⊕ Fin t → Fin m ⊕ Fin n := fun x ↦ Classical.choose (hex x)
  have hg_cast : ∀ x : Fin s ⊕ Fin t,
      Sum.map id (Fin.castSucc (n := n)) (g x) = f x :=
    fun x ↦ Classical.choose_spec (hex x)
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h
    have hf_eq : f x₁ = f x₂ := by rw [← hg_cast x₁, ← hg_cast x₂, h]
    exact f.injective hf_eq
  have hg_adj : ∀ {x y : Fin s ⊕ Fin t},
      (completeBipartiteGraph (Fin s) (Fin t)).Adj x y → G.Adj (g x) (g y) := by
    intro x y hxy
    have hadj : G'.Adj (f x) (f y) := f.toHom.map_adj hxy
    rw [← hg_cast x, ← hg_cast y] at hadj
    rw [← bipartiteGraphOfMatrix_matrixOfBipartiteGraph hG]
    cases hgx : g x with
    | inl u =>
      cases hgy : g y with
      | inl u' => rw [hgx, hgy] at hadj; simp [G'] at hadj
      | inr v' => rw [hgx, hgy] at hadj; simpa [G', A'] using hadj
    | inr v =>
      cases hgy : g y with
      | inl u' => rw [hgx, hgy] at hadj; simpa [G', A'] using hadj
      | inr v' => rw [hgx, hgy] at hadj; simp [G'] at hadj
  exact hfree ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩

/-- Left-part monotone padding for Mathlib's `SimpleGraph.zarankiewicz`: whenever `0 < s` and
`0 < t`, `SimpleGraph.zarankiewicz m n s t ≤ SimpleGraph.zarankiewicz (m + 1) n s t`. -/
theorem zarankiewicz_le_succ_left (m n : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    SimpleGraph.zarankiewicz m n s t ≤ SimpleGraph.zarankiewicz (m + 1) n s t := by
  rw [SimpleGraph.zarankiewicz_comm m n s t, SimpleGraph.zarankiewicz_comm (m + 1) n s t]
  exact zarankiewicz_le_succ_right n m ht hs

/-- Combined monotone padding for Mathlib's `SimpleGraph.zarankiewicz` when `0 < s` and `0 < t`. -/
theorem zarankiewicz_monotone_padding (m n : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    SimpleGraph.zarankiewicz m n s t ≤ SimpleGraph.zarankiewicz m (n + 1) s t ∧
      SimpleGraph.zarankiewicz m n s t ≤ SimpleGraph.zarankiewicz (m + 1) n s t :=
  ⟨zarankiewicz_le_succ_right m n hs ht, zarankiewicz_le_succ_left m n hs ht⟩

/-- Boundary sharpness for `zarankiewiczMatrix` when `s = 0`: `zarankiewiczMatrix 1 2 0 2 = 0`
(every $1 \times 2$ matrix contains an empty-row $0 \times 2$ submatrix), whereas
`zarankiewiczMatrix 1 1 0 2 = 1` (no subset of `Fin 1` has cardinality `2`). -/
theorem zarankiewiczMatrix_sharp_zero_left :
    zarankiewiczMatrix 1 2 0 2 < zarankiewiczMatrix 1 1 0 2 := by
  have h12 : zarankiewiczMatrix 1 2 0 2 = 0 := by
    have hempty : { k : ℕ | ∃ A : Matrix (Fin 1) (Fin 2) ℕ,
        IsZeroOneMatrix A ∧ IsSubmatrixFree A 0 2 ∧ onesCount A = k } = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A _ hfree
      exact False.elim (hfree ⟨∅, Finset.univ, by simp, by simp, by simp⟩)
    rw [zarankiewiczMatrix_def, hempty, csSup_empty]
    rfl
  have h11 : 1 ≤ zarankiewiczMatrix 1 1 0 2 := by
    let A : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of fun _ _ ↦ 1
    have h01 : IsZeroOneMatrix A := fun _ _ ↦ Or.inr rfl
    have hfree : IsSubmatrixFree A 0 2 := by
      rintro ⟨_, T, _, hT, _⟩
      have hle : #T ≤ Fintype.card (Fin 1) := Finset.card_le_univ T
      rw [hT, Fintype.card_fin] at hle
      omega
    have hcnt : onesCount A = 1 := by decide
    rw [← hcnt]
    exact onesCount_le_zarankiewiczMatrix h01 hfree
  omega

/-- Boundary sharpness for `SimpleGraph.zarankiewicz` when `t = 0`:
`SimpleGraph.zarankiewicz 1 2 3 0 = 0` (every graph on $3$ vertices embeds the edgeless graph
$K_{3, 0}$), whereas `SimpleGraph.zarankiewicz 1 1 3 0 = 1`. -/
theorem zarankiewicz_sharp_zero_right :
    SimpleGraph.zarankiewicz 1 2 3 0 < SimpleGraph.zarankiewicz 1 1 3 0 := by
  have h12 : SimpleGraph.zarankiewicz 1 2 3 0 = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin 1) (Fintype.card_fin 2)
      (Fintype.card_fin 3) (Fintype.card_fin 0)]
    intro G _ _ hfree
    exfalso
    apply hfree
    rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
    exact ⟨Finset.univ, ∅, by simp, by simp, by simp [SimpleGraph.IsCompleteBetween]⟩
  have h11 : 0 < SimpleGraph.zarankiewicz 1 1 3 0 := by
    rw [SimpleGraph.lt_zarankiewicz_iff (Fintype.card_fin 1) (Fintype.card_fin 1)
      (Fintype.card_fin 3) (Fintype.card_fin 0)]
    let A : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of fun _ _ ↦ 1
    refine ⟨bipartiteGraphOfMatrix A, inferInstance,
      bipartiteGraphOfMatrix_le_completeBipartiteGraph A, ?_, ?_⟩
    · intro ⟨f⟩
      have hcard := Fintype.card_le_of_injective f f.injective
      simp at hcard
    · rw [card_edgeFinset_bipartiteGraphOfMatrix]
      decide
  omega

/-! ### 4. Kernel-Verified Bitmask Certifier Infrastructure -/

/-- Boolean test checking whether `x : ℕ` has at most two set bits via two iterations of
Kernighan's bit-clearing operation `x &&& (x - 1)`. -/
def hasAtMostTwoBits (x : ℕ) : Bool :=
  let y := x &&& (x - 1)
  (y &&& (y - 1)) == 0

/-- Definitional unfolding of `hasAtMostTwoBits`. -/
theorem hasAtMostTwoBits_def (x : ℕ) :
    hasAtMostTwoBits x = (let y := x &&& (x - 1); (y &&& (y - 1)) == 0) :=
  rfl

/-- Check that for a fixed row bitmask `r₁`, every ordered pair `(r₂, r₃)` from the tail list has
at most two common `1` bits in `r₁ &&& r₂ &&& r₃`. -/
def allPairsWith (r₁ : ℕ) : List ℕ → Bool
  | [] => true
  | r₂ :: rest =>
    let r₁₂ := r₁ &&& r₂
    rest.all (fun r₃ ↦ hasAtMostTwoBits (r₁₂ &&& r₃)) && allPairsWith r₁ rest

/-- Check that every ordered triple of rows in a list of row bitmasks has at most two common `1`
bits. -/
def allRowTriplesValid : List ℕ → Bool
  | [] => true
  | r₁ :: rest => allPairsWith r₁ rest && allRowTriplesValid rest

/-- Decode a list of row bitmasks of width `n` (with column `0` at bit `n - 1` and column `n - 1`
at bit `0`) into an $m \times n$ `{0, 1}`-matrix. -/
def matrixOfRowList (m n : ℕ) (rows : List ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if (rows.getD i.1 0).testBit (n - 1 - j.1) then 1 else 0

/-- Definitional unfolding of `matrixOfRowList`. -/
theorem matrixOfRowList_def (m n : ℕ) (rows : List ℕ) :
    matrixOfRowList m n rows =
      Matrix.of fun i j ↦ if (rows.getD i.1 0).testBit (n - 1 - j.1) then 1 else 0 :=
  rfl

/-- Entry evaluation for `matrixOfRowList`. -/
@[simp, grind =]
theorem matrixOfRowList_apply (m n : ℕ) (rows : List ℕ) (i : Fin m) (j : Fin n) :
    matrixOfRowList m n rows i j =
      if (rows.getD i.1 0).testBit (n - 1 - j.1) then 1 else 0 :=
  rfl

/-- Count the number of set bits among the lowest `k` bit positions `0, …, k - 1` of `r`. -/
def maskRowOnes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => (if r.testBit k then 1 else 0) + maskRowOnes k r

/-- Base-case unfolding of `maskRowOnes` at width `0`. -/
theorem maskRowOnes_zero (r : ℕ) : maskRowOnes 0 r = 0 :=
  rfl

/-- Successor unfolding of `maskRowOnes` at width `k + 1`. -/
theorem maskRowOnes_succ (k r : ℕ) :
    maskRowOnes (k + 1) r = (if r.testBit k then 1 else 0) + maskRowOnes k r :=
  rfl

/-- Every `matrixOfRowList m n rows` has `{0, 1}` entries. -/
theorem isZeroOneMatrix_matrixOfRowList (m n : ℕ) (rows : List ℕ) :
    IsZeroOneMatrix (matrixOfRowList m n rows) := by
  intro i j
  simp only [matrixOfRowList_apply]
  split_ifs <;> simp

private lemma testBit_and_sub_one_of_lt {x j₀ j : ℕ} (hlt : j₀ < j)
    (h₀ : x.testBit j₀ = true) (hj : x.testBit j = true) :
    (x &&& (x - 1)).testBit j = true := by
  rw [Nat.testBit_and, hj, Bool.true_and]
  have hmod_bit : (x % 2 ^ j).testBit j₀ = true := by
    simp [Nat.testBit_mod_two_pow, hlt, h₀]
  have hmod_pos : 0 < x % 2 ^ j := by
    have hge := Nat.ge_two_pow_of_testBit hmod_bit
    have hp : 0 < 2 ^ j₀ := Nat.two_pow_pos j₀
    omega
  have hx_eq : x - 1 = (x % 2 ^ j - 1) + 2 ^ j * (x / 2 ^ j) := by
    have hdiv := (Nat.mod_add_div x (2 ^ j)).symm
    omega
  have hlt_pow : x % 2 ^ j - 1 < 2 ^ j := by
    have hlt' : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (Nat.two_pow_pos j)
    omega
  have hdiv_eq : (x - 1) / 2 ^ j = x / 2 ^ j := by
    rw [hx_eq, mul_comm (2 ^ j), Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
      Nat.div_eq_of_lt hlt_pow, zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq]
  exact hj

private lemma hasAtMostTwoBits_eq_false_of_three_bits {x k₁ k₂ k₃ : ℕ}
    (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (hb1 : x.testBit k₁ = true) (hb2 : x.testBit k₂ = true) (hb3 : x.testBit k₃ = true) :
    hasAtMostTwoBits x = false := by
  let y := x &&& (x - 1)
  have hy2 : y.testBit k₂ = true := testBit_and_sub_one_of_lt h12 hb1 hb2
  have hy3 : y.testBit k₃ = true := testBit_and_sub_one_of_lt (h12.trans h23) hb1 hb3
  have hz3 : (y &&& (y - 1)).testBit k₃ = true := testBit_and_sub_one_of_lt h23 hy2 hy3
  have hne : (y &&& (y - 1)) ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_testBit] at hz3
    exact Bool.noConfusion hz3
  simp [hasAtMostTwoBits, y, hne]

private lemma allPairsWith_getD {r₁ : ℕ} :
    ∀ {l : List ℕ} {a b : ℕ}, a < b → b < l.length →
      allPairsWith r₁ l = true →
      hasAtMostTwoBits (r₁ &&& l.getD a 0 &&& l.getD b 0) = true
  | [], _, _, _, hb, _ => by simp at hb
  | r₂ :: rest, 0, b + 1, _, hb, hvalid => by
    simp only [allPairsWith, Bool.and_eq_true, List.all_eq_true] at hvalid
    have hb' : b < rest.length := Nat.lt_of_succ_lt_succ hb
    have hmem : rest.getD b 0 ∈ rest := by
      rw [← List.getElem_eq_getD (h := hb') 0]
      exact List.getElem_mem _
    have h1 := hvalid.1 (rest.getD b 0) hmem
    have hget0 : (r₂ :: rest).getD 0 0 = r₂ := by simp
    have hgetb : (r₂ :: rest).getD (b + 1) 0 = rest.getD b 0 := by simp
    rwa [hget0, hgetb]
  | r₂ :: rest, a + 1, b + 1, hab, hb, hvalid => by
    simp only [allPairsWith, Bool.and_eq_true] at hvalid
    have hgeta : (r₂ :: rest).getD (a + 1) 0 = rest.getD a 0 := by simp
    have hgetb : (r₂ :: rest).getD (b + 1) 0 = rest.getD b 0 := by simp
    rw [hgeta, hgetb]
    exact allPairsWith_getD (Nat.lt_of_succ_lt_succ hab)
      (Nat.lt_of_succ_lt_succ hb) hvalid.2

private lemma allRowTriplesValid_getD :
    ∀ {rows : List ℕ} {i₁ i₂ i₃ : ℕ}, i₁ < i₂ → i₂ < i₃ → i₃ < rows.length →
      allRowTriplesValid rows = true →
      hasAtMostTwoBits (rows.getD i₁ 0 &&& rows.getD i₂ 0 &&& rows.getD i₃ 0) = true
  | [], _, _, _, _, _, hi₃, _ => by simp at hi₃
  | r₁ :: rest, 0, i₂ + 1, i₃ + 1, _, h23, hi₃, hvalid => by
    simp only [allRowTriplesValid, Bool.and_eq_true] at hvalid
    have hget0 : (r₁ :: rest).getD 0 0 = r₁ := by simp
    have hget2 : (r₁ :: rest).getD (i₂ + 1) 0 = rest.getD i₂ 0 := by simp
    have hget3 : (r₁ :: rest).getD (i₃ + 1) 0 = rest.getD i₃ 0 := by simp
    rw [hget0, hget2, hget3]
    exact allPairsWith_getD (Nat.lt_of_succ_lt_succ h23)
      (Nat.lt_of_succ_lt_succ hi₃) hvalid.1
  | r₁ :: rest, i₁ + 1, i₂ + 1, i₃ + 1, h12, h23, hi₃, hvalid => by
    simp only [allRowTriplesValid, Bool.and_eq_true] at hvalid
    have hget1 : (r₁ :: rest).getD (i₁ + 1) 0 = rest.getD i₁ 0 := by simp
    have hget2 : (r₁ :: rest).getD (i₂ + 1) 0 = rest.getD i₂ 0 := by simp
    have hget3 : (r₁ :: rest).getD (i₃ + 1) 0 = rest.getD i₃ 0 := by simp
    rw [hget1, hget2, hget3]
    exact allRowTriplesValid_getD (Nat.lt_of_succ_lt_succ h12)
      (Nat.lt_of_succ_lt_succ h23) (Nat.lt_of_succ_lt_succ hi₃) hvalid.2

private lemma exists_strictMono_three_of_card_eq_three {p : ℕ} {S : Finset (Fin p)}
    (hS : #S = 3) :
    ∃ a b c : Fin p, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a.1 < b.1 ∧ b.1 < c.1 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  rcases lt_trichotomy x.1 y.1 with hxy_lt | hxy_eq | hyx_lt
  · rcases lt_trichotomy y.1 z.1 with hyz_lt | hyz_eq | hzy_lt
    · exact ⟨x, y, z, by simp, by simp, by simp, hxy_lt, hyz_lt⟩
    · exact False.elim (hyz (Fin.ext hyz_eq))
    · rcases lt_trichotomy x.1 z.1 with hxz_lt | hxz_eq | hzx_lt
      · exact ⟨x, z, y, by simp, by simp, by simp, hxz_lt, hzy_lt⟩
      · exact False.elim (hxz (Fin.ext hxz_eq))
      · exact ⟨z, x, y, by simp, by simp, by simp, hzx_lt, hxy_lt⟩
  · exact False.elim (hxy (Fin.ext hxy_eq))
  · rcases lt_trichotomy x.1 z.1 with hxz_lt | hxz_eq | hzx_lt
    · exact ⟨y, x, z, by simp, by simp, by simp, hyx_lt, hxz_lt⟩
    · exact False.elim (hxz (Fin.ext hxz_eq))
    · rcases lt_trichotomy y.1 z.1 with hyz_lt | hyz_eq | hzy_lt
      · exact ⟨y, z, x, by simp, by simp, by simp, hyz_lt, hzx_lt⟩
      · exact False.elim (hyz (Fin.ext hyz_eq))
      · exact ⟨z, y, x, by simp, by simp, by simp, hzy_lt, hyx_lt⟩

/-- Soundness of the bitmask triple certifier: if `rows.length = m` and
`allRowTriplesValid rows = true`, then `matrixOfRowList m n rows` contains no all-ones $3 \times 3$
submatrix. -/
theorem isSubmatrixFree_three_three_of_allRowTriplesValid {m n : ℕ} {rows : List ℕ}
    (hlen : rows.length = m) (hvalid : allRowTriplesValid rows = true) :
    IsSubmatrixFree (matrixOfRowList m n rows) 3 3 := by
  rintro ⟨S, T, hS, hT, hall⟩
  obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h23⟩ := exists_strictMono_three_of_card_eq_three hS
  obtain ⟨j₁, j₂, j₃, hj₁, hj₂, hj₃, hj12, hj23⟩ := exists_strictMono_three_of_card_eq_three hT
  have hbits_ok := allRowTriplesValid_getD h12 h23 (hlen.symm ▸ i₃.isLt) hvalid
  let k₁ := n - 1 - j₃.1
  let k₂ := n - 1 - j₂.1
  let k₃ := n - 1 - j₁.1
  have hk12 : k₁ < k₂ := by
    have := j₃.isLt
    omega
  have hk23 : k₂ < k₃ := by
    have := j₂.isLt
    omega
  have hentry : ∀ i ∈ S, ∀ j ∈ T, (rows.getD i.1 0).testBit (n - 1 - j.1) = true := by
    intro i hi j hj
    have h1 := hall i hi j hj
    simp only [matrixOfRowList_apply, ite_eq_left_iff, zero_ne_one, imp_false,
      Bool.not_eq_true] at h1
    cases hb : (rows.getD i.1 0).testBit (n - 1 - j.1)
    · exact False.elim (h1 hb)
    · rfl
  let x := rows.getD i₁.1 0 &&& rows.getD i₂.1 0 &&& rows.getD i₃.1 0
  have hxk₁ : x.testBit k₁ = true := by
    dsimp only [x, k₁]
    rw [Nat.testBit_and, Nat.testBit_and, hentry i₁ hi₁ j₃ hj₃, hentry i₂ hi₂ j₃ hj₃,
      hentry i₃ hi₃ j₃ hj₃]
    rfl
  have hxk₂ : x.testBit k₂ = true := by
    dsimp only [x, k₂]
    rw [Nat.testBit_and, Nat.testBit_and, hentry i₁ hi₁ j₂ hj₂, hentry i₂ hi₂ j₂ hj₂,
      hentry i₃ hi₃ j₂ hj₂]
    rfl
  have hxk₃ : x.testBit k₃ = true := by
    dsimp only [x, k₃]
    rw [Nat.testBit_and, Nat.testBit_and, hentry i₁ hi₁ j₁ hj₁, hentry i₂ hi₂ j₁ hj₁,
      hentry i₃ hi₃ j₁ hj₁]
    rfl
  have hfalse := hasAtMostTwoBits_eq_false_of_three_bits hk12 hk23 hxk₁ hxk₂ hxk₃
  rw [hfalse] at hbits_ok
  exact Bool.noConfusion hbits_ok

private lemma maskRowOnes_eq_sum_range (r : ℕ) :
    ∀ k : ℕ, maskRowOnes k r = ∑ b ∈ Finset.range k, if r.testBit b then 1 else 0
  | 0 => by simp [maskRowOnes]
  | k + 1 => by
    rw [maskRowOnes_succ, maskRowOnes_eq_sum_range r k, Finset.sum_range_succ, add_comm]

/-- Row sum formula for `matrixOfRowList` in terms of `maskRowOnes`. -/
theorem rowSum_matrixOfRowList {m n : ℕ} (rows : List ℕ) (i : Fin m) :
    rowSum (matrixOfRowList m n rows) i = maskRowOnes n (rows.getD i.1 0) := by
  rw [rowSum_def, maskRowOnes_eq_sum_range]
  simp only [matrixOfRowList_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if (rows.getD i.1 0).testBit (n - 1 - j) then 1 else 0) n]
  refine Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨n - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma sum_fin_eq_list_map_sum {m : ℕ} {rows : List ℕ} (hlen : rows.length = m)
    (f : ℕ → ℕ) :
    (∑ i : Fin m, f (rows.getD i.1 0)) = (rows.map f).sum := by
  subst hlen
  induction rows with
  | nil => simp
  | cons r rest ih =>
    have hsucc := Fin.sum_univ_succ (n := rest.length) (fun i ↦ f ((r :: rest).getD i.1 0))
    change (∑ i : Fin (rest.length + 1), f ((r :: rest).getD i.1 0)) = _
    rw [hsucc, List.map_cons, List.sum_cons, ← ih]
    simp

/-- Total `onesCount` formula for `matrixOfRowList` as the sum of `maskRowOnes n` across `rows`. -/
theorem onesCount_matrixOfRowList {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m) :
    onesCount (matrixOfRowList m n rows) = (rows.map (maskRowOnes n)).sum := by
  rw [← (isZeroOneMatrix_matrixOfRowList m n rows).sum_rowSum_eq_onesCount]
  simp_rw [rowSum_matrixOfRowList]
  exact sum_fin_eq_list_map_sum hlen (maskRowOnes n)

/-- Column sum formula for `matrixOfRowList` via mapping single-bit tests across `rows`. -/
theorem colSum_matrixOfRowList {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m) (j : Fin n) :
    colSum (matrixOfRowList m n rows) j =
      (rows.map fun r ↦ if r.testBit (n - 1 - j.1) then 1 else 0).sum := by
  rw [colSum_def]
  simp only [matrixOfRowList_apply]
  exact sum_fin_eq_list_map_sum hlen (fun r ↦ if r.testBit (n - 1 - j.1) then 1 else 0)

private lemma list_countP_eq_sum {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.countP p = (l.map fun a ↦ if p a then 1 else 0).sum
  | [] => rfl
  | a :: rest => by
    rw [List.countP_cons, list_countP_eq_sum p rest, List.map_cons, List.sum_cons, add_comm]

private lemma sum_range_ite_eq_map_beq (g : ℕ → ℕ) (d : ℕ) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, if g j = d then 1 else 0) =
      ((List.range k).map fun j ↦ if (g j == d) then 1 else 0).sum
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      sum_range_ite_eq_map_beq g d k]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases heq : g k = d
    · simp [heq]
    · simp [heq]

/-- Row degree multiplicity formula for `matrixOfRowList`: the number of rows of degree `d`
equals `rows.countP (fun r ↦ maskRowOnes n r == d)`. -/
theorem card_filter_rowSum_matrixOfRowList {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m)
    (d : ℕ) :
    #(Finset.univ.filter fun i : Fin m ↦ rowSum (matrixOfRowList m n rows) i = d) =
      rows.countP (fun r ↦ maskRowOnes n r == d) := by
  rw [Finset.card_filter, list_countP_eq_sum]
  simp_rw [rowSum_matrixOfRowList]
  have h := sum_fin_eq_list_map_sum hlen (fun r ↦ if (maskRowOnes n r == d) then 1 else 0)
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set v := maskRowOnes n (rows.getD i.1 0)
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (beq_iff_eq.mpr h1))
  · exact False.elim (h1 (beq_iff_eq.mp h2))
  · rfl

/-- Column degree multiplicity formula for `matrixOfRowList`: the number of columns of degree `d`
equals `(List.range n).countP` of the single-bit column sums. -/
theorem card_filter_colSum_matrixOfRowList {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m)
    (d : ℕ) :
    #(Finset.univ.filter fun j : Fin n ↦ colSum (matrixOfRowList m n rows) j = d) =
      (List.range n).countP
        (fun j ↦ (rows.map fun r ↦ if r.testBit (n - 1 - j) then 1 else 0).sum == d) := by
  let g : ℕ → ℕ := fun j ↦ (rows.map fun r ↦ if r.testBit (n - 1 - j) then 1 else 0).sum
  rw [Finset.card_filter, list_countP_eq_sum]
  simp_rw [colSum_matrixOfRowList hlen]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if g j = d then 1 else 0) n]
  exact sum_range_ite_eq_map_beq g d n

end Papers.arxiv_2608_26603
