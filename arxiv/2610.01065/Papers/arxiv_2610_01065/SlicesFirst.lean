module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Sho Suda, "A Hadamard Cube
   of Order 22", arXiv:2610.01065, https://arxiv.org/abs/2610.01065. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic

/-!
# Explicit Slices $H_1$ through $H_{11}$ of the Order-22 Hadamard Cube

This module defines the first eleven $22 \times 22$ explicit integer slices $H_1, \dots, H_{11}$
of the Bahmanian--Suda Hadamard cube of order `22` (`arXiv:2610.01065`, Section 2), together with
the cyclic-shift infrastructure relating each slice $H_i$ to a simultaneous cyclic shift of $H_1$.

## Main declarations

- `Papers.arxiv_2610_01065.shiftList`, `Papers.arxiv_2610_01065.shiftMatrixRows`,
  `Papers.arxiv_2610_01065.ofSignRows`: list-shift helpers and `22 × 22` matrix constructor.
- `Papers.arxiv_2610_01065.sliceRows1` .. `Papers.arxiv_2610_01065.sliceRows11`,
  `Papers.arxiv_2610_01065.slice1` .. `Papers.arxiv_2610_01065.slice11`: explicit slices
  $H_1, \dots, H_{11}$ and their cyclic-shift identities `slice2_eq_shift` .. `slice11_eq_shift`.

## Source correspondence

- `hadamard_cube_order22_note_compact_class.tex` (Section 2):
  explicit $22 \times 22$ matrices $H_1, \dots, H_{11}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_01065

/-! ### 1. Cyclic-Shift Infrastructure and Sign-Table Matrix Constructor -/

/-- Cyclically shift a `22`-element list right by `d % 22` positions. -/
def shiftList {α : Type*} (d : ℕ) (xs : List α) : List α :=
  xs.drop (22 - d % 22) ++ xs.take (22 - d % 22)

/-- Definitional unfolding of `shiftList`. -/
lemma shiftList_def {α : Type*} (d : ℕ) (xs : List α) :
    shiftList d xs = xs.drop (22 - d % 22) ++ xs.take (22 - d % 22) :=
  rfl

/-- Shifting a `22`-element list preserves its length `22`. -/
lemma length_shiftList {α : Type*} (d : ℕ) {xs : List α} (hxs : xs.length = 22) :
    (shiftList d xs).length = 22 := by
  simp only [shiftList, List.length_append, List.length_drop, List.length_take]
  omega

/-- Lookup formula for `shiftList d.val xs` at index `j : Fin 22`. -/
lemma getElem?_shiftList {α : Type*} {xs : List α} (hxs : xs.length = 22) (d j : Fin 22) :
    (shiftList d.val xs)[j.val]? = xs[(j - d).val]? := by
  have hd : d.val % 22 = d.val := Nat.mod_eq_of_lt d.isLt
  have hsub : (j - d).val = if d.val ≤ j.val then j.val - d.val else 22 - d.val + j.val := by
    rw [Fin.val_sub]
    split_ifs <;> omega
  rw [shiftList, hd, hsub]
  have hlen : (xs.drop (22 - d.val)).length = d.val := by
    simp [List.length_drop, hxs]; omega
  by_cases h : d.val ≤ j.val
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), hlen, List.getElem?_take]
    split_ifs with hlt
    · rfl
    · omega
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_drop]

/-- Simultaneously shift rows and columns of a `22 × 22` sign table right by `d % 22`. -/
def shiftMatrixRows (d : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  shiftList d (rows.map (shiftList d))

/-- Definitional unfolding of `shiftMatrixRows`. -/
lemma shiftMatrixRows_def (d : ℕ) (rows : List (List ℤ)) :
    shiftMatrixRows d rows = shiftList d (rows.map (shiftList d)) :=
  rfl

/-- Construct a `22 × 22` integer matrix from a `List (List ℤ)` table, defaulting out-of-range
entries to `1`. -/
def ofSignRows (rows : List (List ℤ)) : Matrix (Fin 22) (Fin 22) ℤ :=
  Matrix.of fun j k ↦ ((rows[j.val]?).getD []).getD k.val 1

/-- Definitional unfolding of `ofSignRows`. -/
lemma ofSignRows_def (rows : List (List ℤ)) :
    ofSignRows rows = Matrix.of fun j k ↦ ((rows[j.val]?).getD []).getD k.val 1 :=
  rfl

/-- Entrywise evaluation of `ofSignRows`. -/
@[simp, grind =]
lemma ofSignRows_apply (rows : List (List ℤ)) (j k : Fin 22) :
    ofSignRows rows j k = ((rows[j.val]?).getD [])[k.val]?.getD 1 :=
  rfl

/-- Boolean checker verifying that a table has `22` rows of length `22` with all entries in
`{1, -1}`. -/
def isValidSignTable (rows : List (List ℤ)) : Bool :=
  rows.length == 22 &&
    rows.all fun r ↦ r.length == 22 && r.all fun x ↦ x == 1 || x == -1

/-- Definitional unfolding of `isValidSignTable`. -/
lemma isValidSignTable_def (rows : List (List ℤ)) :
    isValidSignTable rows =
      (rows.length == 22 &&
        rows.all fun r ↦ r.length == 22 && r.all fun x ↦ x == 1 || x == -1) :=
  rfl

/-- Length of a valid sign table equals `22`. -/
lemma length_of_isValidSignTable {rows : List (List ℤ)} (h : isValidSignTable rows = true) :
    rows.length = 22 := by
  simp only [isValidSignTable, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Every row of a valid sign table has length `22`. -/
lemma row_length_of_isValidSignTable {rows : List (List ℤ)} (h : isValidSignTable rows = true)
    {r : List ℤ} (hr : r ∈ rows) : r.length = 22 := by
  simp only [isValidSignTable, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.2 r hr).1

/-- Every entry of `ofSignRows rows` for a valid sign table equals `1` or `-1`. -/
theorem ofSignRows_entry_eq_one_or_neg_one (rows : List (List ℤ))
    (h : isValidSignTable rows = true) (j k : Fin 22) :
    ofSignRows rows j k = 1 ∨ ofSignRows rows j k = -1 := by
  have hlen : rows.length = 22 := length_of_isValidSignTable h
  have hj : j.val < rows.length := Nat.lt_of_lt_of_eq j.isLt hlen.symm
  have hr : rows[j.val] ∈ rows := List.getElem_mem hj
  have hrlen : rows[j.val].length = 22 := row_length_of_isValidSignTable h hr
  have hk : k.val < rows[j.val].length := Nat.lt_of_lt_of_eq k.isLt hrlen.symm
  have hx : rows[j.val][k.val] ∈ rows[j.val] := List.getElem_mem hk
  simp only [isValidSignTable, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  have hmem := (h.2 _ hr).2 _ hx
  simpa [ofSignRows_apply, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] using hmem

/-- Simultaneous row and column cyclic shifting commutes with `ofSignRows`. -/
theorem ofSignRows_shiftMatrixRows (rows : List (List ℤ)) (h : isValidSignTable rows = true)
    (d j k : Fin 22) :
    ofSignRows (shiftMatrixRows d.val rows) j k = ofSignRows rows (j - d) (k - d) := by
  have hlen : rows.length = 22 := length_of_isValidSignTable h
  have hmap_len : (rows.map (shiftList d.val)).length = 22 := by simp [hlen]
  rw [ofSignRows_apply, ofSignRows_apply, shiftMatrixRows, getElem?_shiftList hmap_len d j]
  have hjm : (j - d).val < rows.length := Nat.lt_of_lt_of_eq (j - d).isLt hlen.symm
  rw [List.getElem?_map, List.getElem?_eq_getElem hjm]
  have hrlen : rows[(j - d).val].length = 22 :=
    row_length_of_isValidSignTable h (List.getElem_mem hjm)
  simp only [Option.map_some, Option.getD_some]
  rw [getElem?_shiftList hrlen d k]

/-! ### 2. Explicit Slices $H_1$ through $H_{11}$ -/

/-- Explicit `22 × 22` sign-row table for slice $H_{1}$ of the order-`22` Hadamard cube. -/
def sliceRows1 : List (List ℤ) :=
  [ [-1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1]
  , [-1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1]
  , [-1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1]
  , [-1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1]
  , [1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1]
  , [-1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1]
  , [-1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1]
  , [1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1]
  , [-1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1]
  , [-1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1]
  , [-1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1]
  , [1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1]
  , [1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1]
  , [1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1]
  , [1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1]
  , [-1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1]
  , [1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1]
  , [1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1]
  , [-1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1]
  , [1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1]
  , [1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1]
  , [1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1]
  ]

/-- Slice $H_{1}$ as a `22 × 22` integer matrix. -/
def slice1 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows1

/-- Definitional unfolding of `slice1`. -/
lemma slice1_def : slice1 = ofSignRows sliceRows1 := rfl

/-- Every entry of `slice1` equals `1` or `-1`. -/
theorem slice1_entry_eq_one_or_neg_one (j k : Fin 22) :
    slice1 j k = 1 ∨ slice1 j k = -1 :=
  ofSignRows_entry_eq_one_or_neg_one sliceRows1 rfl j k

/-- Explicit `22 × 22` sign-row table for slice $H_{2}$ of the order-`22` Hadamard cube. -/
def sliceRows2 : List (List ℤ) :=
  [ [-1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1]
  , [-1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1]
  , [1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1]
  , [-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1]
  , [-1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1]
  , [1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1]
  , [1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1]
  , [1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1]
  , [1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1]
  , [-1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1]
  , [-1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1]
  , [1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1]
  , [1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1]
  , [-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1]
  , [-1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1]
  , [-1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1]
  , [1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1]
  , [1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1]
  , [1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1]
  , [1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1]
  , [-1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1]
  , [-1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1]
  ]

/-- Slice $H_{2}$ as a `22 × 22` integer matrix. -/
def slice2 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows2

/-- Definitional unfolding of `slice2`. -/
lemma slice2_def : slice2 = ofSignRows sliceRows2 := rfl

/-- Row-list shift identity relating `sliceRows2` to `sliceRows1`. -/
lemma sliceRows2_eq_shift : sliceRows2 = shiftMatrixRows 1 sliceRows1 := rfl

/-- Slice $H_{2}$ equals the diagonal cyclic shift of $H_1$ by `1` mod `22`. -/
theorem slice2_eq_shift (j k : Fin 22) :
    slice2 j k = slice1 (j - (1 : Fin 22)) (k - (1 : Fin 22)) := by
  rw [slice2_def, slice1_def, sliceRows2_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (1 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{3}$ of the order-`22` Hadamard cube. -/
def sliceRows3 : List (List ℤ) :=
  [ [1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1]
  , [1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1]
  , [1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1]
  , [1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1]
  , [1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1]
  , [-1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1]
  , [-1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1]
  , [1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1]
  , [-1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1]
  , [1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1]
  , [1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1]
  , [-1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1]
  , [1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1]
  , [1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1]
  , [-1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1]
  , [1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1]
  , [1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1]
  , [1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1]
  , [-1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1]
  , [1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1]
  , [-1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1]
  , [1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1]
  ]

/-- Slice $H_{3}$ as a `22 × 22` integer matrix. -/
def slice3 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows3

/-- Definitional unfolding of `slice3`. -/
lemma slice3_def : slice3 = ofSignRows sliceRows3 := rfl

/-- Row-list shift identity relating `sliceRows3` to `sliceRows1`. -/
lemma sliceRows3_eq_shift : sliceRows3 = shiftMatrixRows 2 sliceRows1 := rfl

/-- Slice $H_{3}$ equals the diagonal cyclic shift of $H_1$ by `2` mod `22`. -/
theorem slice3_eq_shift (j k : Fin 22) :
    slice3 j k = slice1 (j - (2 : Fin 22)) (k - (2 : Fin 22)) := by
  rw [slice3_def, slice1_def, sliceRows3_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (2 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{4}$ of the order-`22` Hadamard cube. -/
def sliceRows4 : List (List ℤ) :=
  [ [-1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1]
  , [-1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1]
  , [1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1]
  , [-1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1]
  , [1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1]
  , [-1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1]
  , [1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1]
  , [1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1]
  , [-1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1]
  , [-1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1]
  , [1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  , [1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1]
  , [-1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1]
  , [1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1]
  , [1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1]
  , [1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1]
  , [-1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1]
  , [-1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1]
  , [1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1]
  , [-1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1]
  , [-1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1]
  , [1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1]
  ]

/-- Slice $H_{4}$ as a `22 × 22` integer matrix. -/
def slice4 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows4

/-- Definitional unfolding of `slice4`. -/
lemma slice4_def : slice4 = ofSignRows sliceRows4 := rfl

/-- Row-list shift identity relating `sliceRows4` to `sliceRows1`. -/
lemma sliceRows4_eq_shift : sliceRows4 = shiftMatrixRows 3 sliceRows1 := rfl

/-- Slice $H_{4}$ equals the diagonal cyclic shift of $H_1$ by `3` mod `22`. -/
theorem slice4_eq_shift (j k : Fin 22) :
    slice4 j k = slice1 (j - (3 : Fin 22)) (k - (3 : Fin 22)) := by
  rw [slice4_def, slice1_def, sliceRows4_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (3 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{5}$ of the order-`22` Hadamard cube. -/
def sliceRows5 : List (List ℤ) :=
  [ [-1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1]
  , [-1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1]
  , [1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1]
  , [-1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1]
  , [-1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1]
  , [-1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1]
  , [1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1]
  , [1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1]
  , [-1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1]
  , [-1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1]
  , [1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1]
  , [1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1]
  , [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1]
  , [-1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1]
  , [1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1]
  , [1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1]
  , [1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1]
  , [-1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1]
  , [1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1]
  , [1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1]
  , [1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1]
  , [1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1]
  ]

/-- Slice $H_{5}$ as a `22 × 22` integer matrix. -/
def slice5 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows5

/-- Definitional unfolding of `slice5`. -/
lemma slice5_def : slice5 = ofSignRows sliceRows5 := rfl

/-- Row-list shift identity relating `sliceRows5` to `sliceRows1`. -/
lemma sliceRows5_eq_shift : sliceRows5 = shiftMatrixRows 4 sliceRows1 := rfl

/-- Slice $H_{5}$ equals the diagonal cyclic shift of $H_1$ by `4` mod `22`. -/
theorem slice5_eq_shift (j k : Fin 22) :
    slice5 j k = slice1 (j - (4 : Fin 22)) (k - (4 : Fin 22)) := by
  rw [slice5_def, slice1_def, sliceRows5_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (4 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{6}$ of the order-`22` Hadamard cube. -/
def sliceRows6 : List (List ℤ) :=
  [ [-1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1]
  , [-1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1]
  , [1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1]
  , [1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1]
  , [-1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1]
  , [-1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1]
  , [-1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1]
  , [1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1]
  , [1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1]
  , [-1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1]
  , [1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1]
  , [1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1]
  , [-1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1]
  , [1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1]
  , [1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1]
  , [-1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1]
  , [1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1]
  , [-1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1]
  , [1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1]
  , [1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1]
  , [-1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1]
  , [-1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1]
  ]

/-- Slice $H_{6}$ as a `22 × 22` integer matrix. -/
def slice6 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows6

/-- Definitional unfolding of `slice6`. -/
lemma slice6_def : slice6 = ofSignRows sliceRows6 := rfl

/-- Row-list shift identity relating `sliceRows6` to `sliceRows1`. -/
lemma sliceRows6_eq_shift : sliceRows6 = shiftMatrixRows 5 sliceRows1 := rfl

/-- Slice $H_{6}$ equals the diagonal cyclic shift of $H_1$ by `5` mod `22`. -/
theorem slice6_eq_shift (j k : Fin 22) :
    slice6 j k = slice1 (j - (5 : Fin 22)) (k - (5 : Fin 22)) := by
  rw [slice6_def, slice1_def, sliceRows6_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (5 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{7}$ of the order-`22` Hadamard cube. -/
def sliceRows7 : List (List ℤ) :=
  [ [1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1]
  , [1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1]
  , [-1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1]
  , [1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1]
  , [1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1]
  , [1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1]
  , [1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1]
  , [1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1]
  , [1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1]
  , [1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1]
  , [-1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1]
  , [-1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1]
  , [1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1]
  , [1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1]
  , [1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1]
  , [-1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1]
  , [-1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1]
  , [1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1]
  , [-1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1]
  , [1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1]
  , [-1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1]
  , [1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1]
  ]

/-- Slice $H_{7}$ as a `22 × 22` integer matrix. -/
def slice7 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows7

/-- Definitional unfolding of `slice7`. -/
lemma slice7_def : slice7 = ofSignRows sliceRows7 := rfl

/-- Row-list shift identity relating `sliceRows7` to `sliceRows1`. -/
lemma sliceRows7_eq_shift : sliceRows7 = shiftMatrixRows 6 sliceRows1 := rfl

/-- Slice $H_{7}$ equals the diagonal cyclic shift of $H_1$ by `6` mod `22`. -/
theorem slice7_eq_shift (j k : Fin 22) :
    slice7 j k = slice1 (j - (6 : Fin 22)) (k - (6 : Fin 22)) := by
  rw [slice7_def, slice1_def, sliceRows7_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (6 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{8}$ of the order-`22` Hadamard cube. -/
def sliceRows8 : List (List ℤ) :=
  [ [1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1]
  , [1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1]
  , [1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1]
  , [-1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1]
  , [1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1]
  , [1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1]
  , [-1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1]
  , [-1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1]
  , [-1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1]
  , [1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1]
  , [-1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1]
  , [1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1]
  , [1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1]
  , [1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1]
  , [-1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1]
  , [-1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1]
  , [-1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1]
  , [-1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1]
  , [-1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1]
  , [-1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1]
  , [1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1]
  , [-1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1]
  ]

/-- Slice $H_{8}$ as a `22 × 22` integer matrix. -/
def slice8 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows8

/-- Definitional unfolding of `slice8`. -/
lemma slice8_def : slice8 = ofSignRows sliceRows8 := rfl

/-- Row-list shift identity relating `sliceRows8` to `sliceRows1`. -/
lemma sliceRows8_eq_shift : sliceRows8 = shiftMatrixRows 7 sliceRows1 := rfl

/-- Slice $H_{8}$ equals the diagonal cyclic shift of $H_1$ by `7` mod `22`. -/
theorem slice8_eq_shift (j k : Fin 22) :
    slice8 j k = slice1 (j - (7 : Fin 22)) (k - (7 : Fin 22)) := by
  rw [slice8_def, slice1_def, sliceRows8_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (7 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{9}$ of the order-`22` Hadamard cube. -/
def sliceRows9 : List (List ℤ) :=
  [ [1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1]
  , [1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1]
  , [-1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1]
  , [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1]
  , [1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1]
  , [1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1]
  , [-1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1]
  , [1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1]
  , [1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1]
  , [-1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1]
  , [-1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1]
  , [-1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1]
  , [-1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1]
  , [1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1]
  , [-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1]
  , [1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1]
  , [1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1]
  , [1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1]
  , [1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1]
  , [1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1]
  , [1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1]
  , [1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1]
  ]

/-- Slice $H_{9}$ as a `22 × 22` integer matrix. -/
def slice9 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows9

/-- Definitional unfolding of `slice9`. -/
lemma slice9_def : slice9 = ofSignRows sliceRows9 := rfl

/-- Row-list shift identity relating `sliceRows9` to `sliceRows1`. -/
lemma sliceRows9_eq_shift : sliceRows9 = shiftMatrixRows 8 sliceRows1 := rfl

/-- Slice $H_{9}$ equals the diagonal cyclic shift of $H_1$ by `8` mod `22`. -/
theorem slice9_eq_shift (j k : Fin 22) :
    slice9 j k = slice1 (j - (8 : Fin 22)) (k - (8 : Fin 22)) := by
  rw [slice9_def, slice1_def, sliceRows9_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (8 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{10}$ of the order-`22` Hadamard cube. -/
def sliceRows10 : List (List ℤ) :=
  [ [-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1]
  , [1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1]
  , [-1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1]
  , [-1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1]
  , [-1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1]
  , [-1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1]
  , [1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]
  , [-1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1]
  , [1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1]
  , [-1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1]
  , [1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1]
  , [1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1]
  , [1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1]
  , [-1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1]
  , [-1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1]
  , [-1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1]
  , [-1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1]
  , [1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1]
  , [1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1]
  , [1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1]
  , [1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1]
  , [1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1]
  ]

/-- Slice $H_{10}$ as a `22 × 22` integer matrix. -/
def slice10 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows10

/-- Definitional unfolding of `slice10`. -/
lemma slice10_def : slice10 = ofSignRows sliceRows10 := rfl

/-- Row-list shift identity relating `sliceRows10` to `sliceRows1`. -/
lemma sliceRows10_eq_shift : sliceRows10 = shiftMatrixRows 9 sliceRows1 := rfl

/-- Slice $H_{10}$ equals the diagonal cyclic shift of $H_1$ by `9` mod `22`. -/
theorem slice10_eq_shift (j k : Fin 22) :
    slice10 j k = slice1 (j - (9 : Fin 22)) (k - (9 : Fin 22)) := by
  rw [slice10_def, slice1_def, sliceRows10_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (9 : Fin 22) j k

/-- Explicit `22 × 22` sign-row table for slice $H_{11}$ of the order-`22` Hadamard cube. -/
def sliceRows11 : List (List ℤ) :=
  [ [1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1]
  , [1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1]
  , [-1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1]
  , [-1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1]
  , [-1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1]
  , [1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1]
  , [1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1]
  , [1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1]
  , [-1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1]
  , [1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1]
  , [1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1]
  , [-1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1]
  , [-1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1]
  , [1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1]
  , [1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1]
  , [1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1]
  , [1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1]
  , [1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1]
  , [-1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1]
  , [1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1]
  , [1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1]
  , [1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1]
  ]

/-- Slice $H_{11}$ as a `22 × 22` integer matrix. -/
def slice11 : Matrix (Fin 22) (Fin 22) ℤ := ofSignRows sliceRows11

/-- Definitional unfolding of `slice11`. -/
lemma slice11_def : slice11 = ofSignRows sliceRows11 := rfl

/-- Row-list shift identity relating `sliceRows11` to `sliceRows1`. -/
lemma sliceRows11_eq_shift : sliceRows11 = shiftMatrixRows 10 sliceRows1 := rfl

/-- Slice $H_{11}$ equals the diagonal cyclic shift of $H_1$ by `10` mod `22`. -/
theorem slice11_eq_shift (j k : Fin 22) :
    slice11 j k = slice1 (j - (10 : Fin 22)) (k - (10 : Fin 22)) := by
  rw [slice11_def, slice1_def, sliceRows11_eq_shift]
  exact ofSignRows_shiftMatrixRows sliceRows1 rfl (10 : Fin 22) j k

end Papers.arxiv_2610_01065

end
