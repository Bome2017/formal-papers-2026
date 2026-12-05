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

public import Papers.arxiv_2608_26603.Defs

/-!
# Certified Explicit Witness Matrices and Five Improved Zarankiewicz Lower Bounds

This module formalizes the explicit witness matrices, certified $K_{3, 3}$-freeness and edge
counts, degree distributions, and five improved Zarankiewicz lower bounds of Abhishek Saurabh,
*Five improved lower bounds for Zarankiewicz numbers $z(m,n;3,3)$* (`arXiv:2608.26603`), in
standard Lean axioms:

1. **Explicit Witness Matrices and Bipartite Graphs**: Transcribes the three searched witness
   bitstring tables and the two zero-column-padded witnesses from Appendix A, verifies binary
   literal consistency against verbatim bitstrings by
   kernel `rfl`, and constructs their bipartite incidence graphs (`witnessGraph*`).
2. **Kernel-Verified Witness Certifications**: Certifies `{0, 1}`-valuedness, exact `onesCount`
   (`118`, `126`, `136`, `126`, `136`), $3 \times 3$ all-ones submatrix-freeness via kernel
   evaluation of `allRowTriplesValid`, column-deletion recovery for the padded witnesses, and
   bipartite graph $K_{3, 3}$-freeness and edge cardinalities.
3. **Five Improved Lower Bounds (`\label{thm:main}` and `\label{cor:pad}`)**: Proves
   $z(13, 19; 3, 3) \ge 118$, $z(14, 19; 3, 3) \ge 126$, and $z(16, 18; 3, 3) \ge 136$, followed
   by the two-step padded chains $z(14, 20; 3, 3) \ge z(14, 19; 3, 3) \ge 126$ and
   $z(16, 19; 3, 3) \ge z(16, 18; 3, 3) \ge 136$, for both `zarankiewiczMatrix` and
   `SimpleGraph.zarankiewicz`.
4. **Triple-Check Counts and Degree Profiles**: Certifies the exhaustive $3 \times 3$ submatrix
   triple counts (`277134`, `352716`, `456960`) and the exact row and column degree profiles of
   `witness16x18`, `witness13x19`, and `witness14x19`.

## Main declarations

- `Papers.arxiv_2608_26603.bitstringToNat`, `Papers.arxiv_2608_26603.rowsStrings13x19`,
  `Papers.arxiv_2608_26603.rowsStrings14x19`, `Papers.arxiv_2608_26603.rowsStrings16x18`,
  `Papers.arxiv_2608_26603.rows13x19`, `Papers.arxiv_2608_26603.rows14x19`,
  `Papers.arxiv_2608_26603.rows16x18`
- `Papers.arxiv_2608_26603.witness13x19`, `Papers.arxiv_2608_26603.witness14x19`,
  `Papers.arxiv_2608_26603.witness16x18`, `Papers.arxiv_2608_26603.witness14x20`,
  `Papers.arxiv_2608_26603.witness16x19`
- `Papers.arxiv_2608_26603.witnessGraph13x19`, `Papers.arxiv_2608_26603.witnessGraph14x19`,
  `Papers.arxiv_2608_26603.witnessGraph16x18`, `Papers.arxiv_2608_26603.witnessGraph14x20`,
  `Papers.arxiv_2608_26603.witnessGraph16x19`
- `Papers.arxiv_2608_26603.zarankiewicz_13_19_ge`,
  `Papers.arxiv_2608_26603.zarankiewicz_14_19_ge`,
  `Papers.arxiv_2608_26603.zarankiewicz_16_18_ge`,
  `Papers.arxiv_2608_26603.exists_k33Free_zeroOneMatrices_and_bounds`,
  `Papers.arxiv_2608_26603.main_zarankiewicz_lower_bounds`,
  `Papers.arxiv_2608_26603.main_zarankiewiczMatrix_lower_bounds`
- `Papers.arxiv_2608_26603.zarankiewicz_14_20_ge`,
  `Papers.arxiv_2608_26603.zarankiewicz_16_19_ge`,
  `Papers.arxiv_2608_26603.padded_zarankiewicz_lower_bounds`,
  `Papers.arxiv_2608_26603.padded_zarankiewiczMatrix_lower_bounds`,
  `Papers.arxiv_2608_26603.five_improved_zarankiewicz_lower_bounds`
- `Papers.arxiv_2608_26603.submatrix_triple_check_counts`,
  `Papers.arxiv_2608_26603.degreeProfile_witness16x18`,
  `Papers.arxiv_2608_26603.degreeProfile_witness13x19`,
  `Papers.arxiv_2608_26603.degreeProfile_witness14x19`

## Source correspondence

All references below correspond to `main.tex` (`arXiv:2608.26603`):

- Abstract and Table 1: `five_improved_zarankiewicz_lower_bounds`,
  `five_improved_zarankiewiczMatrix_lower_bounds`.
- Section 2, Theorem 1: `zarankiewicz_13_19_ge`, `zarankiewicz_14_19_ge`,
  `zarankiewicz_16_18_ge`, `zarankiewiczMatrix_13_19_ge`, `zarankiewiczMatrix_14_19_ge`,
  `zarankiewiczMatrix_16_18_ge`, `exists_k33Free_zeroOneMatrices_and_bounds`,
  `main_zarankiewicz_lower_bounds`, `main_zarankiewiczMatrix_lower_bounds`,
  `submatrix_triple_check_counts`.
- Section 2, Corollary 3: `zarankiewicz_14_20_ge`, `zarankiewicz_16_19_ge`,
  `zarankiewiczMatrix_14_20_ge`, `zarankiewiczMatrix_16_19_ge`,
  `padded_zarankiewicz_lower_bounds`, `padded_zarankiewiczMatrix_lower_bounds`.
- Section 4 (degree distributions): `degreeProfile_witness16x18`, `degreeProfile_witness13x19`,
  `degreeProfile_witness14x19`.
- Appendix A and Appendix B:
  `bitstringToNat`, `rowsStrings13x19`, `rowsStrings14x19`, `rowsStrings16x18`, `rows13x19`,
  `rows14x19`, `rows16x18`, `witness13x19`, `witness14x19`, `witness16x18`, `witness14x20`,
  `witness16x19`, `witnessGraph13x19`, `witnessGraph14x19`, `witnessGraph16x18`,
  `witnessGraph14x20`, `witnessGraph16x19`, `dropLastCol_witness14x20`, `dropLastCol_witness16x19`,
  and the witness `{0, 1}`, `onesCount`, `IsSubmatrixFree`, and bipartite graph certifications.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26603

open Finset

/-! ### 1. Explicit Witness Matrices and Bipartite Incidence Graphs -/

/-- Parse a string of `'0'` and `'1'` characters (most-significant bit first) into a natural
number. -/
def bitstringToNat (s : String) : ℕ :=
  s.toList.foldl (fun acc c ↦ acc * 2 + if c = '1' then 1 else 0) 0

/-- Definitional unfolding of `bitstringToNat`. -/
theorem bitstringToNat_def (s : String) :
    bitstringToNat s = s.toList.foldl (fun acc c ↦ acc * 2 + if c = '1' then 1 else 0) 0 :=
  rfl

/-- Verbatim row bitstrings of the $13 \times 19$ witness matrix. -/
def rowsStrings13x19 : List String :=
  [ "1010010100111001000"
  , "0000100110101101100"
  , "0101110001110011100"
  , "0010100001111000011"
  , "0110111100100100010"
  , "1001101000011101010"
  , "1000110101000001011"
  , "1111000011100101001"
  , "1111100100001010101"
  , "1010110010010100100"
  , "0010001111010011110"
  , "1000011010101010111"
  , "0100011111011100001"
  ]

/-- Verbatim row bitstrings of the $14 \times 19$ witness matrix. -/
def rowsStrings14x19 : List String :=
  [ "1110110100110010000"
  , "0010110101001001110"
  , "0001010110110000111"
  , "1000100011011110011"
  , "0100000000111011110"
  , "1101010110001101000"
  , "1111001001011000101"
  , "0110011010101000010"
  , "0001111000101110100"
  , "0010011010010101100"
  , "0101111000010001010"
  , "0011100010111001000"
  , "1011001100100111011"
  , "0100101111000011101"
  ]

/-- Verbatim row bitstrings of the $16 \times 18$ witness matrix. -/
def rowsStrings16x18 : List String :=
  [ "100011101010010001"
  , "010000111100011101"
  , "110001011101100000"
  , "100000010111001011"
  , "101100000001111101"
  , "100110111000101010"
  , "110100001011010110"
  , "010010010011101100"
  , "110011000100100111"
  , "001001011001000111"
  , "011101010010010001"
  , "001111001110001100"
  , "011011100001011010"
  , "011000001010101011"
  , "000110100111100001"
  , "001000110110110110"
  ]

/-- Binary-literal row bitmasks of the $13 \times 19$ witness matrix. -/
def rows13x19 : List ℕ :=
  [ 0b1010010100111001000
  , 0b0000100110101101100
  , 0b0101110001110011100
  , 0b0010100001111000011
  , 0b0110111100100100010
  , 0b1001101000011101010
  , 0b1000110101000001011
  , 0b1111000011100101001
  , 0b1111100100001010101
  , 0b1010110010010100100
  , 0b0010001111010011110
  , 0b1000011010101010111
  , 0b0100011111011100001
  ]

/-- Binary-literal row bitmasks of the $14 \times 19$ witness matrix. -/
def rows14x19 : List ℕ :=
  [ 0b1110110100110010000
  , 0b0010110101001001110
  , 0b0001010110110000111
  , 0b1000100011011110011
  , 0b0100000000111011110
  , 0b1101010110001101000
  , 0b1111001001011000101
  , 0b0110011010101000010
  , 0b0001111000101110100
  , 0b0010011010010101100
  , 0b0101111000010001010
  , 0b0011100010111001000
  , 0b1011001100100111011
  , 0b0100101111000011101
  ]

/-- Binary-literal row bitmasks of the $16 \times 18$ witness matrix. -/
def rows16x18 : List ℕ :=
  [ 0b100011101010010001
  , 0b010000111100011101
  , 0b110001011101100000
  , 0b100000010111001011
  , 0b101100000001111101
  , 0b100110111000101010
  , 0b110100001011010110
  , 0b010010010011101100
  , 0b110011000100100111
  , 0b001001011001000111
  , 0b011101010010010001
  , 0b001111001110001100
  , 0b011011100001011010
  , 0b011000001010101011
  , 0b000110100111100001
  , 0b001000110110110110
  ]

/-- Parsing the verbatim $13 \times 19$ bitstring list equals `rows13x19`. -/
theorem rowsStrings13x19_map_bitstringToNat :
    rowsStrings13x19.map bitstringToNat = rows13x19 :=
  rfl

/-- Parsing the verbatim $14 \times 19$ bitstring list equals `rows14x19`. -/
theorem rowsStrings14x19_map_bitstringToNat :
    rowsStrings14x19.map bitstringToNat = rows14x19 :=
  rfl

/-- Parsing the verbatim $16 \times 18$ bitstring list equals `rows16x18`. -/
theorem rowsStrings16x18_map_bitstringToNat :
    rowsStrings16x18.map bitstringToNat = rows16x18 :=
  rfl

/-- Explicit $13 \times 19$ `{0, 1}`-matrix with `118` ones and no $3 \times 3$ all-ones
submatrix. -/
def witness13x19 : Matrix (Fin 13) (Fin 19) ℕ :=
  matrixOfRowList 13 19 rows13x19

/-- Definitional unfolding of `witness13x19`. -/
theorem witness13x19_def : witness13x19 = matrixOfRowList 13 19 rows13x19 :=
  rfl

/-- Explicit $14 \times 19$ `{0, 1}`-matrix with `126` ones and no $3 \times 3$ all-ones
submatrix. -/
def witness14x19 : Matrix (Fin 14) (Fin 19) ℕ :=
  matrixOfRowList 14 19 rows14x19

/-- Definitional unfolding of `witness14x19`. -/
theorem witness14x19_def : witness14x19 = matrixOfRowList 14 19 rows14x19 :=
  rfl

/-- Explicit $16 \times 18$ `{0, 1}`-matrix with `136` ones and no $3 \times 3$ all-ones
submatrix. -/
def witness16x18 : Matrix (Fin 16) (Fin 18) ℕ :=
  matrixOfRowList 16 18 rows16x18

/-- Definitional unfolding of `witness16x18`. -/
theorem witness16x18_def : witness16x18 = matrixOfRowList 16 18 rows16x18 :=
  rfl

/-- Zero-column-padded $14 \times 20$ witness matrix obtained from `witness14x19`. -/
def witness14x20 : Matrix (Fin 14) (Fin 20) ℕ :=
  padZeroCol witness14x19

/-- Definitional unfolding of `witness14x20`. -/
theorem witness14x20_def : witness14x20 = padZeroCol witness14x19 :=
  rfl

/-- Zero-column-padded $16 \times 19$ witness matrix obtained from `witness16x18`. -/
def witness16x19 : Matrix (Fin 16) (Fin 19) ℕ :=
  padZeroCol witness16x18

/-- Definitional unfolding of `witness16x19`. -/
theorem witness16x19_def : witness16x19 = padZeroCol witness16x18 :=
  rfl

/-- Bipartite incidence graph on `Fin 13 ⊕ Fin 19` associated to `witness13x19`. -/
def witnessGraph13x19 : SimpleGraph (Fin 13 ⊕ Fin 19) :=
  bipartiteGraphOfMatrix witness13x19

/-- Definitional unfolding of `witnessGraph13x19`. -/
theorem witnessGraph13x19_def : witnessGraph13x19 = bipartiteGraphOfMatrix witness13x19 :=
  rfl

/-- Decidability of adjacency in `witnessGraph13x19`. -/
instance instDecidableRelWitnessGraph13x19Adj : DecidableRel witnessGraph13x19.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bipartiteGraphOfMatrix witness13x19).Adj x y))

/-- Bipartite incidence graph on `Fin 14 ⊕ Fin 19` associated to `witness14x19`. -/
def witnessGraph14x19 : SimpleGraph (Fin 14 ⊕ Fin 19) :=
  bipartiteGraphOfMatrix witness14x19

/-- Definitional unfolding of `witnessGraph14x19`. -/
theorem witnessGraph14x19_def : witnessGraph14x19 = bipartiteGraphOfMatrix witness14x19 :=
  rfl

/-- Decidability of adjacency in `witnessGraph14x19`. -/
instance instDecidableRelWitnessGraph14x19Adj : DecidableRel witnessGraph14x19.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bipartiteGraphOfMatrix witness14x19).Adj x y))

/-- Bipartite incidence graph on `Fin 16 ⊕ Fin 18` associated to `witness16x18`. -/
def witnessGraph16x18 : SimpleGraph (Fin 16 ⊕ Fin 18) :=
  bipartiteGraphOfMatrix witness16x18

/-- Definitional unfolding of `witnessGraph16x18`. -/
theorem witnessGraph16x18_def : witnessGraph16x18 = bipartiteGraphOfMatrix witness16x18 :=
  rfl

/-- Decidability of adjacency in `witnessGraph16x18`. -/
instance instDecidableRelWitnessGraph16x18Adj : DecidableRel witnessGraph16x18.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bipartiteGraphOfMatrix witness16x18).Adj x y))

/-- Bipartite incidence graph on `Fin 14 ⊕ Fin 20` associated to `witness14x20`. -/
def witnessGraph14x20 : SimpleGraph (Fin 14 ⊕ Fin 20) :=
  bipartiteGraphOfMatrix witness14x20

/-- Definitional unfolding of `witnessGraph14x20`. -/
theorem witnessGraph14x20_def : witnessGraph14x20 = bipartiteGraphOfMatrix witness14x20 :=
  rfl

/-- Decidability of adjacency in `witnessGraph14x20`. -/
instance instDecidableRelWitnessGraph14x20Adj : DecidableRel witnessGraph14x20.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bipartiteGraphOfMatrix witness14x20).Adj x y))

/-- Bipartite incidence graph on `Fin 16 ⊕ Fin 19` associated to `witness16x19`. -/
def witnessGraph16x19 : SimpleGraph (Fin 16 ⊕ Fin 19) :=
  bipartiteGraphOfMatrix witness16x19

/-- Definitional unfolding of `witnessGraph16x19`. -/
theorem witnessGraph16x19_def : witnessGraph16x19 = bipartiteGraphOfMatrix witness16x19 :=
  rfl

/-- Decidability of adjacency in `witnessGraph16x19`. -/
instance instDecidableRelWitnessGraph16x19Adj : DecidableRel witnessGraph16x19.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bipartiteGraphOfMatrix witness16x19).Adj x y))

/-! ### 2. Certified Properties of All Five Witnesses -/

private lemma onesCount_matrixOfRowList_eq {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m)
    {k : ℕ} (hsum : (rows.map (maskRowOnes n)).sum = k) :
    onesCount (matrixOfRowList m n rows) = k :=
  (onesCount_matrixOfRowList hlen).trans hsum

private lemma free_three_three_bipartiteGraphOfMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hfree : IsSubmatrixFree A 3 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free (bipartiteGraphOfMatrix A) :=
  (free_completeBipartiteGraph_symm_iff_isSubmatrixFree (by decide) A).mpr hfree

private lemma card_edgeFinset_bipartiteGraphOfMatrix_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hcnt : onesCount A = k) :
    #(bipartiteGraphOfMatrix A).edgeFinset = k :=
  (card_edgeFinset_bipartiteGraphOfMatrix A).trans hcnt

/-- `witness13x19` has `{0, 1}` entries. -/
theorem isZeroOneMatrix_witness13x19 : IsZeroOneMatrix witness13x19 := by
  rw [witness13x19_def]
  exact isZeroOneMatrix_matrixOfRowList 13 19 rows13x19

/-- `witness14x19` has `{0, 1}` entries. -/
theorem isZeroOneMatrix_witness14x19 : IsZeroOneMatrix witness14x19 := by
  rw [witness14x19_def]
  exact isZeroOneMatrix_matrixOfRowList 14 19 rows14x19

/-- `witness16x18` has `{0, 1}` entries. -/
theorem isZeroOneMatrix_witness16x18 : IsZeroOneMatrix witness16x18 := by
  rw [witness16x18_def]
  exact isZeroOneMatrix_matrixOfRowList 16 18 rows16x18

/-- `witness14x20` has `{0, 1}` entries. -/
theorem isZeroOneMatrix_witness14x20 : IsZeroOneMatrix witness14x20 := by
  rw [witness14x20_def]
  exact isZeroOneMatrix_witness14x19.padZeroCol

/-- `witness16x19` has `{0, 1}` entries. -/
theorem isZeroOneMatrix_witness16x19 : IsZeroOneMatrix witness16x19 := by
  rw [witness16x19_def]
  exact isZeroOneMatrix_witness16x18.padZeroCol

/-- `witness13x19` has exactly `118` entries equal to `1`. -/
@[simp]
theorem onesCount_witness13x19 : onesCount witness13x19 = 118 := by
  rw [witness13x19_def]
  apply onesCount_matrixOfRowList_eq <;> rfl

/-- `witness14x19` has exactly `126` entries equal to `1`. -/
@[simp]
theorem onesCount_witness14x19 : onesCount witness14x19 = 126 := by
  rw [witness14x19_def]
  apply onesCount_matrixOfRowList_eq <;> rfl

/-- `witness16x18` has exactly `136` entries equal to `1`. -/
@[simp]
theorem onesCount_witness16x18 : onesCount witness16x18 = 136 := by
  rw [witness16x18_def]
  apply onesCount_matrixOfRowList_eq <;> rfl

/-- `witness14x20` has exactly `126` entries equal to `1`. -/
@[simp]
theorem onesCount_witness14x20 : onesCount witness14x20 = 126 := by
  rw [witness14x20_def, onesCount_padZeroCol, onesCount_witness14x19]

/-- `witness16x19` has exactly `136` entries equal to `1`. -/
@[simp]
theorem onesCount_witness16x19 : onesCount witness16x19 = 136 := by
  rw [witness16x19_def, onesCount_padZeroCol, onesCount_witness16x18]

/-- `witness13x19` contains no $3 \times 3$ all-ones submatrix. -/
theorem isSubmatrixFree_witness13x19 : IsSubmatrixFree witness13x19 3 3 := by
  rw [witness13x19_def]
  exact isSubmatrixFree_three_three_of_allRowTriplesValid rfl rfl

/-- `witness14x19` contains no $3 \times 3$ all-ones submatrix. -/
theorem isSubmatrixFree_witness14x19 : IsSubmatrixFree witness14x19 3 3 := by
  rw [witness14x19_def]
  exact isSubmatrixFree_three_three_of_allRowTriplesValid rfl rfl

/-- `witness16x18` contains no $3 \times 3$ all-ones submatrix. -/
theorem isSubmatrixFree_witness16x18 : IsSubmatrixFree witness16x18 3 3 := by
  rw [witness16x18_def]
  exact isSubmatrixFree_three_three_of_allRowTriplesValid rfl rfl

/-- `witness14x20` contains no $3 \times 3$ all-ones submatrix. -/
theorem isSubmatrixFree_witness14x20 : IsSubmatrixFree witness14x20 3 3 := by
  rw [witness14x20_def]
  exact isSubmatrixFree_witness14x19.padZeroCol (by decide)

/-- `witness16x19` contains no $3 \times 3$ all-ones submatrix. -/
theorem isSubmatrixFree_witness16x19 : IsSubmatrixFree witness16x19 3 3 := by
  rw [witness16x19_def]
  exact isSubmatrixFree_witness16x18.padZeroCol (by decide)

/-- Deleting the appended zero column from `witness14x20` recovers `witness14x19`. -/
@[simp]
theorem dropLastCol_witness14x20 : dropLastCol witness14x20 = witness14x19 := by
  rw [witness14x20_def, dropLastCol_padZeroCol]

/-- Deleting the appended zero column from `witness16x19` recovers `witness16x18`. -/
@[simp]
theorem dropLastCol_witness16x19 : dropLastCol witness16x19 = witness16x18 := by
  rw [witness16x19_def, dropLastCol_padZeroCol]

/-- `witnessGraph13x19` is a subgraph of `completeBipartiteGraph (Fin 13) (Fin 19)`. -/
theorem witnessGraph13x19_le_completeBipartiteGraph :
    witnessGraph13x19 ≤ completeBipartiteGraph (Fin 13) (Fin 19) := by
  rw [witnessGraph13x19_def]
  exact bipartiteGraphOfMatrix_le_completeBipartiteGraph witness13x19

/-- `witnessGraph14x19` is a subgraph of `completeBipartiteGraph (Fin 14) (Fin 19)`. -/
theorem witnessGraph14x19_le_completeBipartiteGraph :
    witnessGraph14x19 ≤ completeBipartiteGraph (Fin 14) (Fin 19) := by
  rw [witnessGraph14x19_def]
  exact bipartiteGraphOfMatrix_le_completeBipartiteGraph witness14x19

/-- `witnessGraph16x18` is a subgraph of `completeBipartiteGraph (Fin 16) (Fin 18)`. -/
theorem witnessGraph16x18_le_completeBipartiteGraph :
    witnessGraph16x18 ≤ completeBipartiteGraph (Fin 16) (Fin 18) := by
  rw [witnessGraph16x18_def]
  exact bipartiteGraphOfMatrix_le_completeBipartiteGraph witness16x18

/-- `witnessGraph14x20` is a subgraph of `completeBipartiteGraph (Fin 14) (Fin 20)`. -/
theorem witnessGraph14x20_le_completeBipartiteGraph :
    witnessGraph14x20 ≤ completeBipartiteGraph (Fin 14) (Fin 20) := by
  rw [witnessGraph14x20_def]
  exact bipartiteGraphOfMatrix_le_completeBipartiteGraph witness14x20

/-- `witnessGraph16x19` is a subgraph of `completeBipartiteGraph (Fin 16) (Fin 19)`. -/
theorem witnessGraph16x19_le_completeBipartiteGraph :
    witnessGraph16x19 ≤ completeBipartiteGraph (Fin 16) (Fin 19) := by
  rw [witnessGraph16x19_def]
  exact bipartiteGraphOfMatrix_le_completeBipartiteGraph witness16x19

/-- `witnessGraph13x19` is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_witnessGraph13x19 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free witnessGraph13x19 := by
  rw [witnessGraph13x19_def]
  exact free_three_three_bipartiteGraphOfMatrix isSubmatrixFree_witness13x19

/-- `witnessGraph14x19` is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_witnessGraph14x19 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free witnessGraph14x19 := by
  rw [witnessGraph14x19_def]
  exact free_three_three_bipartiteGraphOfMatrix isSubmatrixFree_witness14x19

/-- `witnessGraph16x18` is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_witnessGraph16x18 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free witnessGraph16x18 := by
  rw [witnessGraph16x18_def]
  exact free_three_three_bipartiteGraphOfMatrix isSubmatrixFree_witness16x18

/-- `witnessGraph14x20` is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_witnessGraph14x20 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free witnessGraph14x20 := by
  rw [witnessGraph14x20_def]
  exact free_three_three_bipartiteGraphOfMatrix isSubmatrixFree_witness14x20

/-- `witnessGraph16x19` is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_witnessGraph16x19 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free witnessGraph16x19 := by
  rw [witnessGraph16x19_def]
  exact free_three_three_bipartiteGraphOfMatrix isSubmatrixFree_witness16x19

/-- `witnessGraph13x19` has exactly `118` edges. -/
@[simp]
theorem card_edgeFinset_witnessGraph13x19 : #witnessGraph13x19.edgeFinset = 118 :=
  card_edgeFinset_bipartiteGraphOfMatrix_eq onesCount_witness13x19

/-- `witnessGraph14x19` has exactly `126` edges. -/
@[simp]
theorem card_edgeFinset_witnessGraph14x19 : #witnessGraph14x19.edgeFinset = 126 :=
  card_edgeFinset_bipartiteGraphOfMatrix_eq onesCount_witness14x19

/-- `witnessGraph16x18` has exactly `136` edges. -/
@[simp]
theorem card_edgeFinset_witnessGraph16x18 : #witnessGraph16x18.edgeFinset = 136 :=
  card_edgeFinset_bipartiteGraphOfMatrix_eq onesCount_witness16x18

/-- `witnessGraph14x20` has exactly `126` edges. -/
@[simp]
theorem card_edgeFinset_witnessGraph14x20 : #witnessGraph14x20.edgeFinset = 126 :=
  card_edgeFinset_bipartiteGraphOfMatrix_eq onesCount_witness14x20

/-- `witnessGraph16x19` has exactly `136` edges. -/
@[simp]
theorem card_edgeFinset_witnessGraph16x19 : #witnessGraph16x19.edgeFinset = 136 :=
  card_edgeFinset_bipartiteGraphOfMatrix_eq onesCount_witness16x19

/-! ### 3. Main Zarankiewicz Lower Bounds and Padded Corollaries -/

private lemma le_zarankiewiczMatrix_of_witness {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (hfree : IsSubmatrixFree A 3 3) (hcnt : onesCount A = k) :
    k ≤ zarankiewiczMatrix m n 3 3 := by
  rw [← hcnt]
  exact onesCount_le_zarankiewiczMatrix h01 hfree

private lemma le_zarankiewicz_of_witness {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (hfree : IsSubmatrixFree A 3 3) (hcnt : onesCount A = k) :
    k ≤ SimpleGraph.zarankiewicz m n 3 3 := by
  rw [← zarankiewiczMatrix_three_three_eq_zarankiewicz]
  exact le_zarankiewiczMatrix_of_witness h01 hfree hcnt

/-- Matrix Zarankiewicz lower bound `118 ≤ zarankiewiczMatrix 13 19 3 3`. -/
theorem zarankiewiczMatrix_13_19_ge : 118 ≤ zarankiewiczMatrix 13 19 3 3 :=
  le_zarankiewiczMatrix_of_witness isZeroOneMatrix_witness13x19 isSubmatrixFree_witness13x19
    onesCount_witness13x19

/-- Matrix Zarankiewicz lower bound `126 ≤ zarankiewiczMatrix 14 19 3 3`. -/
theorem zarankiewiczMatrix_14_19_ge : 126 ≤ zarankiewiczMatrix 14 19 3 3 :=
  le_zarankiewiczMatrix_of_witness isZeroOneMatrix_witness14x19 isSubmatrixFree_witness14x19
    onesCount_witness14x19

/-- Matrix Zarankiewicz lower bound `136 ≤ zarankiewiczMatrix 16 18 3 3`. -/
theorem zarankiewiczMatrix_16_18_ge : 136 ≤ zarankiewiczMatrix 16 18 3 3 :=
  le_zarankiewiczMatrix_of_witness isZeroOneMatrix_witness16x18 isSubmatrixFree_witness16x18
    onesCount_witness16x18

/-- Zarankiewicz lower bound `118 ≤ SimpleGraph.zarankiewicz 13 19 3 3`. -/
theorem zarankiewicz_13_19_ge : 118 ≤ SimpleGraph.zarankiewicz 13 19 3 3 :=
  le_zarankiewicz_of_witness isZeroOneMatrix_witness13x19 isSubmatrixFree_witness13x19
    onesCount_witness13x19

/-- Zarankiewicz lower bound `126 ≤ SimpleGraph.zarankiewicz 14 19 3 3`. -/
theorem zarankiewicz_14_19_ge : 126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 :=
  le_zarankiewicz_of_witness isZeroOneMatrix_witness14x19 isSubmatrixFree_witness14x19
    onesCount_witness14x19

/-- Zarankiewicz lower bound `136 ≤ SimpleGraph.zarankiewicz 16 18 3 3`. -/
theorem zarankiewicz_16_18_ge : 136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 :=
  le_zarankiewicz_of_witness isZeroOneMatrix_witness16x18 isSubmatrixFree_witness16x18
    onesCount_witness16x18

/-- Existence of $K_{3, 3}$-free `{0, 1}`-matrices of dimensions $13 \times 19$, $14 \times 19$,
and $16 \times 18$ realizing at least `118`, `126`, and `136` ones respectively, together with the
corresponding `SimpleGraph.zarankiewicz` lower bounds. -/
theorem exists_k33Free_zeroOneMatrices_and_bounds :
    (∃ A : Matrix (Fin 13) (Fin 19) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A 3 3 ∧ 118 ≤ onesCount A) ∧
    (∃ A : Matrix (Fin 14) (Fin 19) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A 3 3 ∧ 126 ≤ onesCount A) ∧
    (∃ A : Matrix (Fin 16) (Fin 18) ℕ,
      IsZeroOneMatrix A ∧ IsSubmatrixFree A 3 3 ∧ 136 ≤ onesCount A) ∧
    118 ≤ SimpleGraph.zarankiewicz 13 19 3 3 ∧
    126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 ∧
    136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 := by
  refine ⟨⟨witness13x19, isZeroOneMatrix_witness13x19, isSubmatrixFree_witness13x19,
    by rw [onesCount_witness13x19]⟩,
    ⟨witness14x19, isZeroOneMatrix_witness14x19, isSubmatrixFree_witness14x19,
    by rw [onesCount_witness14x19]⟩,
    ⟨witness16x18, isZeroOneMatrix_witness16x18, isSubmatrixFree_witness16x18,
    by rw [onesCount_witness16x18]⟩,
    zarankiewicz_13_19_ge, zarankiewicz_14_19_ge, zarankiewicz_16_18_ge⟩

/-- Main triple of improved `SimpleGraph.zarankiewicz` lower bounds at $(13, 19)$, $(14, 19)$,
and $(16, 18)$. -/
theorem main_zarankiewicz_lower_bounds :
    118 ≤ SimpleGraph.zarankiewicz 13 19 3 3 ∧
    126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 ∧
    136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 :=
  ⟨zarankiewicz_13_19_ge, zarankiewicz_14_19_ge, zarankiewicz_16_18_ge⟩

/-- Main triple of improved `zarankiewiczMatrix` lower bounds at $(13, 19)$, $(14, 19)$, and
$(16, 18)$. -/
theorem main_zarankiewiczMatrix_lower_bounds :
    118 ≤ zarankiewiczMatrix 13 19 3 3 ∧
    126 ≤ zarankiewiczMatrix 14 19 3 3 ∧
    136 ≤ zarankiewiczMatrix 16 18 3 3 :=
  ⟨zarankiewiczMatrix_13_19_ge, zarankiewiczMatrix_14_19_ge, zarankiewiczMatrix_16_18_ge⟩

/-- Two-step monotone padding lower-bound chain for `(14, 20; 3, 3)`:
`126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 ≤ SimpleGraph.zarankiewicz 14 20 3 3`. -/
theorem zarankiewicz_14_20_ge :
    126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 ∧
      SimpleGraph.zarankiewicz 14 19 3 3 ≤ SimpleGraph.zarankiewicz 14 20 3 3 :=
  ⟨zarankiewicz_14_19_ge, zarankiewicz_le_succ_right 14 19 (by decide) (by decide)⟩

/-- Two-step monotone padding lower-bound chain for `(16, 19; 3, 3)`:
`136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 ≤ SimpleGraph.zarankiewicz 16 19 3 3`. -/
theorem zarankiewicz_16_19_ge :
    136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 ∧
      SimpleGraph.zarankiewicz 16 18 3 3 ≤ SimpleGraph.zarankiewicz 16 19 3 3 :=
  ⟨zarankiewicz_16_18_ge, zarankiewicz_le_succ_right 16 18 (by decide) (by decide)⟩

/-- Two-step monotone padding lower-bound chain for `zarankiewiczMatrix 14 20 3 3`. -/
theorem zarankiewiczMatrix_14_20_ge :
    126 ≤ zarankiewiczMatrix 14 19 3 3 ∧
      zarankiewiczMatrix 14 19 3 3 ≤ zarankiewiczMatrix 14 20 3 3 :=
  ⟨zarankiewiczMatrix_14_19_ge, zarankiewiczMatrix_le_succ_right 14 19 (by decide)⟩

/-- Two-step monotone padding lower-bound chain for `zarankiewiczMatrix 16 19 3 3`. -/
theorem zarankiewiczMatrix_16_19_ge :
    136 ≤ zarankiewiczMatrix 16 18 3 3 ∧
      zarankiewiczMatrix 16 18 3 3 ≤ zarankiewiczMatrix 16 19 3 3 :=
  ⟨zarankiewiczMatrix_16_18_ge, zarankiewiczMatrix_le_succ_right 16 18 (by decide)⟩

/-- Combined two-step padded lower bounds on `SimpleGraph.zarankiewicz` for `(14, 20; 3, 3)` and
`(16, 19; 3, 3)`. -/
theorem padded_zarankiewicz_lower_bounds :
    (126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 ∧
      SimpleGraph.zarankiewicz 14 19 3 3 ≤ SimpleGraph.zarankiewicz 14 20 3 3 ∧
      126 ≤ SimpleGraph.zarankiewicz 14 20 3 3) ∧
    (136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 ∧
      SimpleGraph.zarankiewicz 16 18 3 3 ≤ SimpleGraph.zarankiewicz 16 19 3 3 ∧
      136 ≤ SimpleGraph.zarankiewicz 16 19 3 3) :=
  ⟨⟨zarankiewicz_14_20_ge.1, zarankiewicz_14_20_ge.2,
      zarankiewicz_14_20_ge.1.trans zarankiewicz_14_20_ge.2⟩,
    ⟨zarankiewicz_16_19_ge.1, zarankiewicz_16_19_ge.2,
      zarankiewicz_16_19_ge.1.trans zarankiewicz_16_19_ge.2⟩⟩

/-- Combined two-step padded lower bounds on `zarankiewiczMatrix` for `(14, 20; 3, 3)` and
`(16, 19; 3, 3)`. -/
theorem padded_zarankiewiczMatrix_lower_bounds :
    (126 ≤ zarankiewiczMatrix 14 19 3 3 ∧
      zarankiewiczMatrix 14 19 3 3 ≤ zarankiewiczMatrix 14 20 3 3 ∧
      126 ≤ zarankiewiczMatrix 14 20 3 3) ∧
    (136 ≤ zarankiewiczMatrix 16 18 3 3 ∧
      zarankiewiczMatrix 16 18 3 3 ≤ zarankiewiczMatrix 16 19 3 3 ∧
      136 ≤ zarankiewiczMatrix 16 19 3 3) :=
  ⟨⟨zarankiewiczMatrix_14_20_ge.1, zarankiewiczMatrix_14_20_ge.2,
      zarankiewiczMatrix_14_20_ge.1.trans zarankiewiczMatrix_14_20_ge.2⟩,
    ⟨zarankiewiczMatrix_16_19_ge.1, zarankiewiczMatrix_16_19_ge.2,
      zarankiewiczMatrix_16_19_ge.1.trans zarankiewiczMatrix_16_19_ge.2⟩⟩

/-- All five improved lower bounds on `SimpleGraph.zarankiewicz` for $s = t = 3$:
`118 ≤ z(13, 19; 3, 3)`, `126 ≤ z(14, 19; 3, 3)`, `136 ≤ z(16, 18; 3, 3)`,
`126 ≤ z(14, 20; 3, 3)`, and `136 ≤ z(16, 19; 3, 3)`. -/
theorem five_improved_zarankiewicz_lower_bounds :
    118 ≤ SimpleGraph.zarankiewicz 13 19 3 3 ∧
    126 ≤ SimpleGraph.zarankiewicz 14 19 3 3 ∧
    136 ≤ SimpleGraph.zarankiewicz 16 18 3 3 ∧
    126 ≤ SimpleGraph.zarankiewicz 14 20 3 3 ∧
    136 ≤ SimpleGraph.zarankiewicz 16 19 3 3 :=
  ⟨zarankiewicz_13_19_ge, zarankiewicz_14_19_ge, zarankiewicz_16_18_ge,
    padded_zarankiewicz_lower_bounds.1.2.2, padded_zarankiewicz_lower_bounds.2.2.2⟩

/-- All five improved lower bounds on `zarankiewiczMatrix` for $s = t = 3$. -/
theorem five_improved_zarankiewiczMatrix_lower_bounds :
    118 ≤ zarankiewiczMatrix 13 19 3 3 ∧
    126 ≤ zarankiewiczMatrix 14 19 3 3 ∧
    136 ≤ zarankiewiczMatrix 16 18 3 3 ∧
    126 ≤ zarankiewiczMatrix 14 20 3 3 ∧
    136 ≤ zarankiewiczMatrix 16 19 3 3 :=
  ⟨zarankiewiczMatrix_13_19_ge, zarankiewiczMatrix_14_19_ge, zarankiewiczMatrix_16_18_ge,
    padded_zarankiewiczMatrix_lower_bounds.1.2.2,
    padded_zarankiewiczMatrix_lower_bounds.2.2.2⟩

/-! ### 4. Submatrix Triple-Check Counts and Witness Degree Distributions -/

private lemma card_filter_rowSum_eq {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m)
    {d c : ℕ} (hc : rows.countP (fun r ↦ maskRowOnes n r == d) = c) :
    #(Finset.univ.filter fun i : Fin m ↦ rowSum (matrixOfRowList m n rows) i = d) = c :=
  (card_filter_rowSum_matrixOfRowList hlen d).trans hc

private lemma card_filter_colSum_eq {m n : ℕ} {rows : List ℕ} (hlen : rows.length = m)
    {d c : ℕ}
    (hc : (List.range n).countP
      (fun j ↦ (rows.map fun r ↦ if r.testBit (n - 1 - j) then 1 else 0).sum == d) = c) :
    #(Finset.univ.filter fun j : Fin n ↦ colSum (matrixOfRowList m n rows) j = d) = c :=
  (card_filter_colSum_matrixOfRowList hlen d).trans hc

/-- Exhaustive $3 \times 3$ submatrix check counts $\binom{m}{3}\binom{n}{3}$ for the three
searched witness dimensions $(13, 19)$, $(14, 19)$, and $(16, 18)$. -/
theorem submatrix_triple_check_counts :
    Nat.choose 13 3 * Nat.choose 19 3 = 277134 ∧
    Nat.choose 14 3 * Nat.choose 19 3 = 352716 ∧
    Nat.choose 16 3 * Nat.choose 18 3 = 456960 := by
  decide

/-- Row and column degree distribution of `witness16x18`: row sums $(9^8, 8^8)$ and column sums
$(9^2, 8^8, 7^6, 6^2)$. -/
theorem degreeProfile_witness16x18 :
    (#(Finset.univ.filter fun i : Fin 16 ↦ rowSum witness16x18 i = 9) = 8 ∧
     #(Finset.univ.filter fun i : Fin 16 ↦ rowSum witness16x18 i = 8) = 8) ∧
    (#(Finset.univ.filter fun j : Fin 18 ↦ colSum witness16x18 j = 9) = 2 ∧
     #(Finset.univ.filter fun j : Fin 18 ↦ colSum witness16x18 j = 8) = 8 ∧
     #(Finset.univ.filter fun j : Fin 18 ↦ colSum witness16x18 j = 7) = 6 ∧
     #(Finset.univ.filter fun j : Fin 18 ↦ colSum witness16x18 j = 6) = 2) := by
  rw [witness16x18_def]
  exact ⟨by (repeat' apply And.intro) <;> apply card_filter_rowSum_eq <;> rfl,
    by (repeat' apply And.intro) <;> apply card_filter_colSum_eq <;> rfl⟩

/-- Row and column degree distribution of `witness13x19`: row sums $(10^6, 9^2, 8^5)$ and column
sums $(8^1, 7^8, 6^6, 5^2, 4^2)$. -/
theorem degreeProfile_witness13x19 :
    (#(Finset.univ.filter fun i : Fin 13 ↦ rowSum witness13x19 i = 10) = 6 ∧
     #(Finset.univ.filter fun i : Fin 13 ↦ rowSum witness13x19 i = 9) = 2 ∧
     #(Finset.univ.filter fun i : Fin 13 ↦ rowSum witness13x19 i = 8) = 5) ∧
    (#(Finset.univ.filter fun j : Fin 19 ↦ colSum witness13x19 j = 8) = 1 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness13x19 j = 7) = 8 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness13x19 j = 6) = 6 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness13x19 j = 5) = 2 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness13x19 j = 4) = 2) := by
  rw [witness13x19_def]
  exact ⟨by (repeat' apply And.intro) <;> apply card_filter_rowSum_eq <;> rfl,
    by (repeat' apply And.intro) <;> apply card_filter_colSum_eq <;> rfl⟩

/-- Row and column degree distribution of `witness14x19`: row sums $(11^1, 10^3, 9^5, 8^5)$ and
column sums $(8^4, 7^9, 6^2, 5^3, 4^1)$. -/
theorem degreeProfile_witness14x19 :
    (#(Finset.univ.filter fun i : Fin 14 ↦ rowSum witness14x19 i = 11) = 1 ∧
     #(Finset.univ.filter fun i : Fin 14 ↦ rowSum witness14x19 i = 10) = 3 ∧
     #(Finset.univ.filter fun i : Fin 14 ↦ rowSum witness14x19 i = 9) = 5 ∧
     #(Finset.univ.filter fun i : Fin 14 ↦ rowSum witness14x19 i = 8) = 5) ∧
    (#(Finset.univ.filter fun j : Fin 19 ↦ colSum witness14x19 j = 8) = 4 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness14x19 j = 7) = 9 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness14x19 j = 6) = 2 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness14x19 j = 5) = 3 ∧
     #(Finset.univ.filter fun j : Fin 19 ↦ colSum witness14x19 j = 4) = 1) := by
  rw [witness14x19_def]
  exact ⟨by (repeat' apply And.intro) <;> apply card_filter_rowSum_eq <;> rfl,
    by (repeat' apply And.intro) <;> apply card_filter_colSum_eq <;> rfl⟩

end Papers.arxiv_2608_26603
