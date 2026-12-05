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

public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Cube
public import Papers.arxiv_2610_01065.SlicesSecond

import Mathlib.Tactic.FinCases

/-!
# Explicit Order-22 Hadamard Cube and Class-2 Verification

This module constructs the explicit `22 × 22 × 22` array $H = (H(i, j, k))_{1 \le i, j, k \le 22}$
from the twenty-two slices $H_1, \dots, H_{22}$ displayed in Section 2 of Bahmanian and Suda,
*A Hadamard Cube of Order 22* (`arXiv:2610.01065`), verifies all defining orthogonality equations
in all three coordinate directions, establishes `Matrix.ExistsHadamardCube 22`, and proves that
the example is genuinely of class `2` (cannot be a `(22, 3, 1)`-Hadamard hypercube under either
the slicewise-Hadamard or all-parallel-`1`-layer interpretations) because no ordinary Hadamard
matrix of order `22` exists.

## Main declarations

- `Papers.arxiv_2610_01065.hadamardSlice22`,
  `Papers.arxiv_2610_01065.hadamardCube22`,
  `Papers.arxiv_2610_01065.hadamardCube22Real`: the `22` explicit slices, the integer Hadamard
  cube $H$, and its real cast.
- `Papers.arxiv_2610_01065.hadamardCube22_eq_shift`: cyclic-shift characterization
  `hadamardCube22 i j k = slice1 (j - i) (k - i)`.
- `Papers.arxiv_2610_01065.hadamardCube22_ortho₁`,
  `Papers.arxiv_2610_01065.hadamardCube22_ortho₂`,
  `Papers.arxiv_2610_01065.hadamardCube22_ortho₃`: the three-axis defining orthogonality
  identities.
- `Papers.arxiv_2610_01065.isHadamardCube_hadamardCube22`,
  `Papers.arxiv_2610_01065.isHadamardCube_hadamardCube22Real`,
  `Papers.arxiv_2610_01065.existsHadamardCube_22`: verification that $H$ is a Hadamard cube of
  order `22`.
- `Papers.arxiv_2610_01065.not_existsHadamard_22`,
  `Papers.arxiv_2610_01065.not_isProperHadamardCube_hadamardCube22`,
  `Papers.arxiv_2610_01065.not_isHadamardHypercube3_one_hadamardCube22`,
  `Papers.arxiv_2610_01065.isHadamardHypercube3_two_hadamardCube22`: non-existence of order-`22`
  ordinary Hadamard matrices and proof that $H$ is genuinely of class `2`.

## Source correspondence

- `hadamard_cube_order22_note_compact_class.tex`:
  - Section 1 (`H : [v]^3 → {±1}`, `(v, 3, ℓ)`-Hadamard hypercube): `Matrix.IsHadamardCube`,
    `Matrix.IsProperHadamardCube`, `Matrix.IsHadamardHypercube3`.
  - Section 2 (`H_i = (H(i, j, k))_{1 ≤ j, k ≤ 22}`): `hadamardSlice22`, `hadamardCube22`,
    `hadamardCube22_eq_shift`.
  - Section 2 main claim ("satisfies the defining orthogonality conditions in all three coordinate
    directions, and hence is a Hadamard cube of order 22"): `hadamardCube22_ortho₁`,
    `hadamardCube22_ortho₂`, `hadamardCube22_ortho₃`, `isHadamardCube_hadamardCube22`,
    `isHadamardCube_hadamardCube22Real`, `existsHadamardCube_22`.
  - Section 2 Remark ("Since an ordinary Hadamard matrix of order 22 does not exist, the example
    cannot be a (22, 3, 1)-Hadamard hypercube; in this sense the construction is genuinely of
    class 2"): `not_existsHadamard_22`, `not_isProperHadamardCube_hadamardCube22`,
    `not_isHadamardHypercube3_one_hadamardCube22`, `isHadamardHypercube3_two_hadamardCube22`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01065

open PaperLib

/-! ### 1. Assembly of the Order-22 Cube from Slices $H_1, \dots, H_{22}$ -/

/-- The `i`-th two-dimensional slice $H_{i+1}$ (`i : Fin 22`) of the explicit order-`22` cube. -/
@[expose] def hadamardSlice22 (i : Fin 22) : Matrix (Fin 22) (Fin 22) ℤ :=
  match i.val with
  | 0 => slice1
  | 1 => slice2
  | 2 => slice3
  | 3 => slice4
  | 4 => slice5
  | 5 => slice6
  | 6 => slice7
  | 7 => slice8
  | 8 => slice9
  | 9 => slice10
  | 10 => slice11
  | 11 => slice12
  | 12 => slice13
  | 13 => slice14
  | 14 => slice15
  | 15 => slice16
  | 16 => slice17
  | 17 => slice18
  | 18 => slice19
  | 19 => slice20
  | 20 => slice21
  | 21 => slice22
  | _ => slice1

/-- Definitional unfolding of `hadamardSlice22`. -/
lemma hadamardSlice22_def (i : Fin 22) :
    hadamardSlice22 i =
      match i.val with
      | 0 => slice1 | 1 => slice2 | 2 => slice3 | 3 => slice4
      | 4 => slice5 | 5 => slice6 | 6 => slice7 | 7 => slice8
      | 8 => slice9 | 9 => slice10 | 10 => slice11 | 11 => slice12
      | 12 => slice13 | 13 => slice14 | 14 => slice15 | 15 => slice16
      | 16 => slice17 | 17 => slice18 | 18 => slice19 | 19 => slice20
      | 20 => slice21 | 21 => slice22 | _ => slice1 :=
  rfl

/-- Slice `0` of `hadamardSlice22` is $H_1$. -/
@[simp] lemma hadamardSlice22_zero : hadamardSlice22 0 = slice1 := rfl
/-- Slice `1` of `hadamardSlice22` is $H_2$. -/
@[simp] lemma hadamardSlice22_one : hadamardSlice22 1 = slice2 := rfl
/-- Slice `21` of `hadamardSlice22` is $H_{22}$. -/
@[simp] lemma hadamardSlice22_twentyOne : hadamardSlice22 21 = slice22 := rfl

/-- The explicit order-`22` three-dimensional array $H : [22]^3 \to \{\pm 1\}$ over `ℤ`,
determined by the twenty-two slices `hadamardSlice22`. -/
@[expose] def hadamardCube22 : Fin 22 → Fin 22 → Fin 22 → ℤ :=
  fun i j k ↦ hadamardSlice22 i j k

/-- Definitional unfolding of `hadamardCube22`. -/
lemma hadamardCube22_def :
    hadamardCube22 = fun i j k ↦ hadamardSlice22 i j k :=
  rfl

/-- Entrywise evaluation of `hadamardCube22`. -/
@[simp, grind =]
lemma hadamardCube22_apply (i j k : Fin 22) :
    hadamardCube22 i j k = hadamardSlice22 i j k :=
  rfl

/-- Fixing the first coordinate of `hadamardCube22` to `i` recovers `hadamardSlice22 i`. -/
@[simp]
lemma cubeSlice₁_hadamardCube22 (i : Fin 22) :
    Matrix.cubeSlice₁ hadamardCube22 i = hadamardSlice22 i := by
  ext j k
  simp [Matrix.cubeSlice₁_apply]

/-- The real-valued cast of `hadamardCube22`. -/
@[expose] def hadamardCube22Real : Fin 22 → Fin 22 → Fin 22 → ℝ :=
  fun i j k ↦ (hadamardCube22 i j k : ℝ)

/-- Definitional unfolding of `hadamardCube22Real`. -/
lemma hadamardCube22Real_def :
    hadamardCube22Real = fun i j k ↦ (hadamardCube22 i j k : ℝ) :=
  rfl

/-- Entrywise evaluation of `hadamardCube22Real`. -/
@[simp, grind =]
lemma hadamardCube22Real_apply (i j k : Fin 22) :
    hadamardCube22Real i j k = (hadamardCube22 i j k : ℝ) :=
  rfl

/-- Cyclic-shift characterization of the explicit twenty-two slices:
`hadamardCube22 i j k = slice1 (j - i) (k - i)` for all `i, j, k : Fin 22`. -/
theorem hadamardCube22_eq_shift (i j k : Fin 22) :
    hadamardCube22 i j k = slice1 (j - i) (k - i) := by
  rw [hadamardCube22_apply]
  fin_cases i
  · simp [hadamardSlice22_def]
  · exact slice2_eq_shift j k
  · exact slice3_eq_shift j k
  · exact slice4_eq_shift j k
  · exact slice5_eq_shift j k
  · exact slice6_eq_shift j k
  · exact slice7_eq_shift j k
  · exact slice8_eq_shift j k
  · exact slice9_eq_shift j k
  · exact slice10_eq_shift j k
  · exact slice11_eq_shift j k
  · exact slice12_eq_shift j k
  · exact slice13_eq_shift j k
  · exact slice14_eq_shift j k
  · exact slice15_eq_shift j k
  · exact slice16_eq_shift j k
  · exact slice17_eq_shift j k
  · exact slice18_eq_shift j k
  · exact slice19_eq_shift j k
  · exact slice20_eq_shift j k
  · exact slice21_eq_shift j k
  · exact slice22_eq_shift j k

/-- Every entry of `hadamardCube22` equals `1` or `-1`. -/
theorem hadamardCube22_entry_eq_one_or_neg_one (i j k : Fin 22) :
    hadamardCube22 i j k = 1 ∨ hadamardCube22 i j k = -1 := by
  rw [hadamardCube22_eq_shift]
  exact slice1_entry_eq_one_or_neg_one (j - i) (k - i)

/-! ### 2. List-Based Frobenius Orthogonality Verification -/

private def listDot (xs ys : List ℤ) : ℤ :=
  (List.zipWith (· * ·) xs ys).sum

private def frobDot (A B : List (List ℤ)) : ℤ :=
  (List.zipWith listDot A B).sum

private lemma sum_range_getD_eq_list_sum (ys : List ℤ) :
    ∑ k ∈ Finset.range ys.length, ys[k]?.getD 0 = ys.sum := by
  induction ys with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.sum_cons,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ih, add_comm a]

private lemma sum_fin22_eq_list_sum (xs : List ℤ) (hxs : xs.length = 22) :
    ∑ k : Fin 22, xs[k.val]?.getD 1 = xs.sum := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ xs[n]?.getD 1) 22]
  rw [← sum_range_getD_eq_list_sum xs, hxs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < xs.length := Nat.lt_of_lt_of_eq (Finset.mem_range.mp hk) hxs.symm
  simp only [List.getElem?_eq_getElem hk', Option.getD_some]

private lemma sum_fin22_listDot (xs ys : List ℤ) (hxs : xs.length = 22) (hys : ys.length = 22) :
    ∑ k : Fin 22, xs[k.val]?.getD 1 * ys[k.val]?.getD 1 = listDot xs ys := by
  have hlen : (List.zipWith (· * ·) xs ys).length = 22 := by simp [hxs, hys]
  rw [listDot, ← sum_fin22_eq_list_sum _ hlen]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkx : k.val < xs.length := Nat.lt_of_lt_of_eq k.isLt hxs.symm
  have hky : k.val < ys.length := Nat.lt_of_lt_of_eq k.isLt hys.symm
  have hkz : k.val < (List.zipWith (· * ·) xs ys).length := Nat.lt_of_lt_of_eq k.isLt hlen.symm
  rw [List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hky, List.getElem?_eq_getElem hkz]
  simp [List.getElem_zipWith]

private lemma sum_ofSignRows_mul (A B : List (List ℤ))
    (hA : A.length = 22) (hAr : ∀ r ∈ A, r.length = 22)
    (hB : B.length = 22) (hBr : ∀ s ∈ B, s.length = 22) :
    ∑ j : Fin 22, ∑ k : Fin 22, ofSignRows A j k * ofSignRows B j k = frobDot A B := by
  have hlen : (List.zipWith listDot A B).length = 22 := by simp [hA, hB]
  rw [frobDot, ← sum_fin22_eq_list_sum _ hlen]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjA : j.val < A.length := Nat.lt_of_lt_of_eq j.isLt hA.symm
  have hjB : j.val < B.length := Nat.lt_of_lt_of_eq j.isLt hB.symm
  have hjZ : j.val < (List.zipWith listDot A B).length := Nat.lt_of_lt_of_eq j.isLt hlen.symm
  rw [List.getElem?_eq_getElem hjZ, Option.getD_some, List.getElem_zipWith]
  simp only [ofSignRows_apply, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB,
    Option.getD_some]
  exact sum_fin22_listDot A[j.val] B[j.val] (hAr _ (List.getElem_mem hjA))
    (hBr _ (List.getElem_mem hjB))

private lemma length_shiftList_22 {α : Type*} (d : ℕ) {xs : List α} (hxs : xs.length = 22) :
    (shiftList d xs).length = 22 :=
  length_shiftList d hxs

private lemma all_shift_diag_zero :
    (List.range 21).all
      (fun t ↦ frobDot sliceRows1 (shiftMatrixRows (t + 1) sliceRows1) == 0) = true :=
  rfl

private lemma all_shift_row_zero :
    (List.range 21).all
      (fun t ↦ frobDot sliceRows1 (shiftList (t + 1) sliceRows1) == 0) = true :=
  rfl

private lemma all_shift_col_zero :
    (List.range 21).all
      (fun t ↦ frobDot sliceRows1 (sliceRows1.map (shiftList (t + 1))) == 0) = true :=
  rfl

private lemma slice1_valid : isValidSignTable sliceRows1 = true := rfl

private lemma slice1_shift_diag_sum_zero {d : Fin 22} (hd : d ≠ 0) :
    ∑ j : Fin 22, ∑ k : Fin 22, slice1 j k * slice1 (j - d) (k - d) = 0 := by
  have h1 : ∑ j : Fin 22, ∑ k : Fin 22, slice1 j k * slice1 (j - d) (k - d) =
      ∑ j : Fin 22, ∑ k : Fin 22,
        ofSignRows sliceRows1 j k * ofSignRows (shiftMatrixRows d.val sliceRows1) j k := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [slice1_def, ofSignRows_shiftMatrixRows sliceRows1 slice1_valid d j k]
  rw [h1, sum_ofSignRows_mul sliceRows1 (shiftMatrixRows d.val sliceRows1)
    (length_of_isValidSignTable slice1_valid)
    (fun r hr ↦ row_length_of_isValidSignTable slice1_valid hr)
    (length_shiftList_22 d.val (by simp [length_of_isValidSignTable slice1_valid]))
    (fun s hs ↦ by
      rw [shiftMatrixRows_def, shiftList_def] at hs
      have hs' := List.mem_append.mp hs
      have hmem : s ∈ sliceRows1.map (shiftList d.val) := by
        rcases hs' with h | h
        · exact List.mem_of_mem_drop h
        · exact List.mem_of_mem_take h
      rcases List.mem_map.mp hmem with ⟨r, hr, rfl⟩
      exact length_shiftList_22 d.val (row_length_of_isValidSignTable slice1_valid hr))]
  have hd_pos : 0 < d.val := Fin.pos_iff_ne_zero.mpr hd
  have hmem : d.val - 1 ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hchk := beq_iff_eq.mp (List.all_eq_true.mp all_shift_diag_zero (d.val - 1) hmem)
  rwa [show d.val - 1 + 1 = d.val by omega] at hchk

private lemma slice1_shift_row_sum_zero {d : Fin 22} (hd : d ≠ 0) :
    ∑ j : Fin 22, ∑ k : Fin 22, slice1 j k * slice1 (j - d) k = 0 := by
  have h1 : ∑ j : Fin 22, ∑ k : Fin 22, slice1 j k * slice1 (j - d) k =
      ∑ j : Fin 22, ∑ k : Fin 22,
        ofSignRows sliceRows1 j k * ofSignRows (shiftList d.val sliceRows1) j k := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [slice1_def, ofSignRows_apply]
    rw [getElem?_shiftList (length_of_isValidSignTable slice1_valid) d j]
  rw [h1, sum_ofSignRows_mul sliceRows1 (shiftList d.val sliceRows1)
    (length_of_isValidSignTable slice1_valid)
    (fun r hr ↦ row_length_of_isValidSignTable slice1_valid hr)
    (length_shiftList_22 d.val (length_of_isValidSignTable slice1_valid))
    (fun s hs ↦ by
      rw [shiftList_def] at hs
      rcases List.mem_append.mp hs with h | h
      · exact row_length_of_isValidSignTable slice1_valid (List.mem_of_mem_drop h)
      · exact row_length_of_isValidSignTable slice1_valid (List.mem_of_mem_take h))]
  have hd_pos : 0 < d.val := Fin.pos_iff_ne_zero.mpr hd
  have hmem : d.val - 1 ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hchk := beq_iff_eq.mp (List.all_eq_true.mp all_shift_row_zero (d.val - 1) hmem)
  rwa [show d.val - 1 + 1 = d.val by omega] at hchk

private lemma slice1_shift_col_sum_zero {d : Fin 22} (hd : d ≠ 0) :
    ∑ j : Fin 22, ∑ k : Fin 22, slice1 j k * slice1 j (k - d) = 0 := by
  have h1 : ∑ j : Fin 22, ∑ k : Fin 22, slice1 j k * slice1 j (k - d) =
      ∑ j : Fin 22, ∑ k : Fin 22,
        ofSignRows sliceRows1 j k * ofSignRows (sliceRows1.map (shiftList d.val)) j k := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : j.val < sliceRows1.length :=
      Nat.lt_of_lt_of_eq j.isLt (length_of_isValidSignTable slice1_valid).symm
    have hrlen := row_length_of_isValidSignTable slice1_valid (List.getElem_mem hj)
    simp only [slice1_def, ofSignRows_apply, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rw [getElem?_shiftList hrlen d k]
  rw [h1, sum_ofSignRows_mul sliceRows1 (sliceRows1.map (shiftList d.val))
    (length_of_isValidSignTable slice1_valid)
    (fun r hr ↦ row_length_of_isValidSignTable slice1_valid hr)
    (by simp [length_of_isValidSignTable slice1_valid])
    (fun s hs ↦ by
      rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
      exact length_shiftList_22 d.val (row_length_of_isValidSignTable slice1_valid hr))]
  have hd_pos : 0 < d.val := Fin.pos_iff_ne_zero.mpr hd
  have hmem : d.val - 1 ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hchk := beq_iff_eq.mp (List.all_eq_true.mp all_shift_col_zero (d.val - 1) hmem)
  rwa [show d.val - 1 + 1 = d.val by omega] at hchk

/-! ### 3. Verification of the Three-Axis Orthogonality Equations and Class-2 Property -/

/-- Direction-`1` orthogonality of `hadamardCube22`: any two parallel `2`-layers along the first
coordinate satisfy $\sum_{j, k} H(a, j, k) H(b, j, k) = 22^2 \delta_{a b}$. -/
theorem hadamardCube22_ortho₁ (a b : Fin 22) :
    ∑ j : Fin 22, ∑ k : Fin 22, hadamardCube22 a j k * hadamardCube22 b j k =
      if a = b then (22 : ℤ) ^ 2 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hsq : ∀ j k : Fin 22, hadamardCube22 a j k * hadamardCube22 a j k = 1 := fun j k ↦ by
      rcases hadamardCube22_entry_eq_one_or_neg_one a j k with h | h <;> rw [h] <;> norm_num
    simp only [ite_true]
    simp_rw [hsq]
    norm_num
  · simp only [hab, ↓reduceIte]
    simp_rw [hadamardCube22_eq_shift]
    have hsum : (∑ j : Fin 22, ∑ k : Fin 22, slice1 (j - a) (k - a) * slice1 (j - b) (k - b)) =
        ∑ j' : Fin 22, ∑ k' : Fin 22, slice1 j' k' * slice1 (j' - (b - a)) (k' - (b - a)) := by
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun j ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun k ↦ ?_
      simp [sub_sub_sub_cancel_right]
    rw [hsum]
    exact slice1_shift_diag_sum_zero (sub_ne_zero.mpr (Ne.symm hab))

/-- Direction-`2` orthogonality of `hadamardCube22`: any two parallel `2`-layers along the second
coordinate satisfy $\sum_{i, k} H(i, a, k) H(i, b, k) = 22^2 \delta_{a b}$. -/
theorem hadamardCube22_ortho₂ (a b : Fin 22) :
    ∑ i : Fin 22, ∑ k : Fin 22, hadamardCube22 i a k * hadamardCube22 i b k =
      if a = b then (22 : ℤ) ^ 2 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hsq : ∀ i k : Fin 22, hadamardCube22 i a k * hadamardCube22 i a k = 1 := fun i k ↦ by
      rcases hadamardCube22_entry_eq_one_or_neg_one i a k with h | h <;> rw [h] <;> norm_num
    simp only [ite_true]
    simp_rw [hsq]
    norm_num
  · simp only [hab, ↓reduceIte]
    simp_rw [hadamardCube22_eq_shift]
    have hsum : (∑ i : Fin 22, ∑ k : Fin 22, slice1 (a - i) (k - i) * slice1 (b - i) (k - i)) =
        ∑ j' : Fin 22, ∑ k' : Fin 22, slice1 j' k' * slice1 (j' - (a - b)) k' := by
      refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun i ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
      simp only [Equiv.subLeft_apply, Equiv.subRight_apply, sub_sub_sub_cancel_left]
    rw [hsum]
    exact slice1_shift_row_sum_zero (sub_ne_zero.mpr hab)

/-- Direction-`3` orthogonality of `hadamardCube22`: any two parallel `2`-layers along the third
coordinate satisfy $\sum_{i, j} H(i, j, a) H(i, j, b) = 22^2 \delta_{a b}$. -/
theorem hadamardCube22_ortho₃ (a b : Fin 22) :
    ∑ i : Fin 22, ∑ j : Fin 22, hadamardCube22 i j a * hadamardCube22 i j b =
      if a = b then (22 : ℤ) ^ 2 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hsq : ∀ i j : Fin 22, hadamardCube22 i j a * hadamardCube22 i j a = 1 := fun i j ↦ by
      rcases hadamardCube22_entry_eq_one_or_neg_one i j a with h | h <;> rw [h] <;> norm_num
    simp only [ite_true]
    simp_rw [hsq]
    norm_num
  · simp only [hab, ↓reduceIte]
    simp_rw [hadamardCube22_eq_shift]
    have hsum : (∑ i : Fin 22, ∑ j : Fin 22, slice1 (j - i) (a - i) * slice1 (j - i) (b - i)) =
        ∑ k' : Fin 22, ∑ j' : Fin 22, slice1 j' k' * slice1 j' (k' - (a - b)) := by
      refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun i ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
      simp only [Equiv.subLeft_apply, Equiv.subRight_apply, sub_sub_sub_cancel_left]
    rw [hsum, Finset.sum_comm]
    exact slice1_shift_col_sum_zero (sub_ne_zero.mpr hab)

/-- **Main Theorem** (Section 2): the explicit `22 × 22 × 22` array `hadamardCube22` satisfies all
defining conditions of a Hadamard cube over `ℤ`. -/
theorem isHadamardCube_hadamardCube22 : Matrix.IsHadamardCube hadamardCube22 := by
  rw [Matrix.isHadamardCube_iff_trivialStar]
  exact ⟨hadamardCube22_entry_eq_one_or_neg_one, hadamardCube22_ortho₁,
    hadamardCube22_ortho₂, hadamardCube22_ortho₃⟩

/-- The real cast `hadamardCube22Real` is a real Hadamard cube of order `22`. -/
theorem isHadamardCube_hadamardCube22Real : Matrix.IsHadamardCube hadamardCube22Real :=
  isHadamardCube_hadamardCube22.intCast

/-- **Existence Theorem**: a Hadamard cube of order `22` exists. -/
theorem existsHadamardCube_22 : Matrix.ExistsHadamardCube 22 :=
  ⟨hadamardCube22Real, isHadamardCube_hadamardCube22Real⟩

/-- An ordinary real Hadamard matrix of order `22` does not exist (`22 ≡ 2 (mod 4)`). -/
theorem not_existsHadamard_22 : ¬ Matrix.ExistsHadamard 22 :=
  Matrix.not_existsHadamard_of_mod_four_eq_two rfl (by omega)

/-- **Remark (Class 2, coplanar interpretation)**: since no ordinary Hadamard matrix of order `22`
exists, `hadamardCube22` is not a proper (slicewise Hadamard) cube. -/
theorem not_isProperHadamardCube_hadamardCube22 :
    ¬ Matrix.IsProperHadamardCube hadamardCube22 :=
  fun h ↦ not_existsHadamard_22 (by simpa using h.existsHadamard_of_int)

/-- Real version of `not_isProperHadamardCube_hadamardCube22`. -/
theorem not_isProperHadamardCube_hadamardCube22Real :
    ¬ Matrix.IsProperHadamardCube hadamardCube22Real :=
  fun h ↦ not_existsHadamard_22 (by simpa using h.existsHadamard)

/-- **Remark (Class 2, hypercube class-1 impossibility)**: since no ordinary Hadamard matrix of
order `22` exists, `hadamardCube22` cannot be a `(22, 3, 1)`-Hadamard hypercube. -/
theorem not_isHadamardHypercube3_one_hadamardCube22 :
    ¬ Matrix.IsHadamardHypercube3 1 hadamardCube22 :=
  fun h ↦ not_isProperHadamardCube_hadamardCube22 h.isProperHadamardCube_of_one

/-- Real version of `not_isHadamardHypercube3_one_hadamardCube22`. -/
theorem not_isHadamardHypercube3_one_hadamardCube22Real :
    ¬ Matrix.IsHadamardHypercube3 1 hadamardCube22Real :=
  fun h ↦ not_isProperHadamardCube_hadamardCube22Real h.isProperHadamardCube_of_one

/-- In contrast, `hadamardCube22` is a `(22, 3, 2)`-Hadamard hypercube, hence genuinely of
class `2`. -/
theorem isHadamardHypercube3_two_hadamardCube22 :
    Matrix.IsHadamardHypercube3 2 hadamardCube22 :=
  (Matrix.isHadamardHypercube3_two_iff hadamardCube22).mpr isHadamardCube_hadamardCube22

/-- Real version of `isHadamardHypercube3_two_hadamardCube22`. -/
theorem isHadamardHypercube3_two_hadamardCube22Real :
    Matrix.IsHadamardHypercube3 2 hadamardCube22Real :=
  (Matrix.isHadamardHypercube3_two_iff hadamardCube22Real).mpr isHadamardCube_hadamardCube22Real

/-- Non-vacuity spot check matching explicit entries of $H_1, H_2, H_3$ from Section 2. -/
theorem hadamardCube22_spot_checks :
    hadamardCube22 0 0 0 = -1 ∧
    hadamardCube22 0 0 4 = 1 ∧
    hadamardCube22 1 0 0 = -1 ∧
    hadamardCube22 2 0 0 = 1 := by
  decide

end Papers.arxiv_2610_01065

end
