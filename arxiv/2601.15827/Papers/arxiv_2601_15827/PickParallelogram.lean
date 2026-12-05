module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Pick
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Parallelogram of `A - I` and Boundary Lattice-Point Count

This module formalizes the lattice-segment lemma and fundamental parallelogram geometry from
Subsection 4.2 ("Fixed-point criterion") of *Reversibility and symmetry of affine toral
automorphisms* (`arXiv:2601.15827v2`):

- **Lattice-point count on a segment** (`latticePoints_segment_zero_ncard`): the closed segment
  between `0` and a nonzero integer vector `u : Fin 2 → ℤ` contains `Int.gcd (u 0) (u 1) + 1`
  lattice points.
- **Fundamental parallelogram of `A - I`** (`col1`, `col2`, `fundamentalParallelogram`): the
  positively oriented lattice `4`-gon spanning `(A - I)([0, 1]^2)` when `det(A - I) ≠ 0`, with
  convex-hull Lebesgue area `|(A.val - 1).det| = |A.val.det - A.val.trace + 1|` and boundary
  lattice-point count `2 * (gcd(a - 1, c) + gcd(b, d - 1))` on both the closed convex hull and
  the half-open image `(A - I)([0, 1)^2)`.

## Main declarations

* `Papers.arxiv_2601_15827.latticePoints_segment_zero_ncard`
* `Papers.arxiv_2601_15827.col1`, `Papers.arxiv_2601_15827.col2`,
  `Papers.arxiv_2601_15827.fundamentalParallelogram`
* `Papers.arxiv_2601_15827.isLatticePolygon_fundamentalParallelogram`,
  `Papers.arxiv_2601_15827.isStrictlyPosConvex_fundamentalParallelogram`,
  `Papers.arxiv_2601_15827.fundamentalParallelogram_hull_eq`,
  `Papers.arxiv_2601_15827.signedArea_fundamentalParallelogram`,
  `Papers.arxiv_2601_15827.measureReal_hull_fundamentalParallelogram`,
  `Papers.arxiv_2601_15827.measureReal_hull_fundamentalParallelogram_eq_det_trace`
* `Papers.arxiv_2601_15827.ncard_boundary_latticePoints_fundamentalParallelogram`,
  `Papers.arxiv_2601_15827.frontier_halfOpen_fundamentalParallelogram_eq`,
  `Papers.arxiv_2601_15827.ncard_frontier_halfOpen_fundamentalParallelogram`

## Source correspondence

* `main.tex` (Section 4, Subsection "Fixed-point criterion"):
  - Segment lattice-point lemma: `latticePoints_segment_zero_ncard`.
  - Fundamental parallelogram construction, convexity, and area: `col1`, `col2`,
    `fundamentalParallelogram`, `isLatticePolygon_fundamentalParallelogram`,
    `isStrictlyPosConvex_fundamentalParallelogram`, `fundamentalParallelogram_hull_eq`,
    `signedArea_fundamentalParallelogram`, `measureReal_hull_fundamentalParallelogram`,
    `measureReal_hull_fundamentalParallelogram_eq_det_trace`.
  - Boundary lattice-point proposition (`\label{propb}` for `\mathcal{P} := (A - I)([0, 1)^2)`):
    `ncard_boundary_latticePoints_fundamentalParallelogram`,
    `frontier_halfOpen_fundamentalParallelogram_eq`,
    `ncard_frontier_halfOpen_fundamentalParallelogram`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped EuclideanGeometry Matrix

namespace Papers.arxiv_2601_15827

/-! ### Segment Lattice-Point Count -/

/-- The closed segment joining `0` and a nonzero integer vector `u : Fin 2 → ℤ` contains
`Int.gcd (u 0) (u 1) + 1` lattice points. -/
theorem latticePoints_segment_zero_ncard (u : Fin 2 → ℤ) (hu : u ≠ 0) :
    (Polygon.latticePoints (segment ℝ 0 (AlgebraicGeometry.intToEuclidean 2 u))).ncard =
      Int.gcd (u 0) (u 1) + 1 := by
  have hg : Int.gcd (u 0) (u 1) ≠ 0 := by
    intro hg0
    have h0 := Int.gcd_eq_zero_iff.mp hg0
    exact hu (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  have hseg := Polygon.ncard_latticePoints_segment 0 u
  simpa [hg] using hseg

/-! ### Columns and Fundamental Parallelogram of `A - I` -/

/-- First column `(a - 1, c)` of `A.val - 1` for `A : GL (Fin 2) ℤ`. -/
@[expose] def col1 (A : GL (Fin 2) ℤ) : Fin 2 → ℤ :=
  fun i ↦ (A.val - 1) i 0

/-- Second column `(b, d - 1)` of `A.val - 1` for `A : GL (Fin 2) ℤ`. -/
@[expose] def col2 (A : GL (Fin 2) ℤ) : Fin 2 → ℤ :=
  fun i ↦ (A.val - 1) i 1

/-- Definitional unfolding of `col1`. -/
theorem col1_def (A : GL (Fin 2) ℤ) : col1 A = fun i ↦ (A.val - 1) i 0 :=
  rfl

/-- Definitional unfolding of `col2`. -/
theorem col2_def (A : GL (Fin 2) ℤ) : col2 A = fun i ↦ (A.val - 1) i 1 :=
  rfl

/-- Coordinate evaluation of `col1`. -/
@[simp]
theorem col1_apply (A : GL (Fin 2) ℤ) (i : Fin 2) : col1 A i = (A.val - 1) i 0 :=
  rfl

/-- Coordinate evaluation of `col2`. -/
@[simp]
theorem col2_apply (A : GL (Fin 2) ℤ) (i : Fin 2) : col2 A i = (A.val - 1) i 1 :=
  rfl

/-- Zeroth coordinate of `col1 A` is `A.val 0 0 - 1`. -/
theorem col1_zero (A : GL (Fin 2) ℤ) : col1 A 0 = A.val 0 0 - 1 := by
  simp

/-- First coordinate of `col1 A` is `A.val 1 0`. -/
theorem col1_one (A : GL (Fin 2) ℤ) : col1 A 1 = A.val 1 0 := by
  simp

/-- Zeroth coordinate of `col2 A` is `A.val 0 1`. -/
theorem col2_zero (A : GL (Fin 2) ℤ) : col2 A 0 = A.val 0 1 := by
  simp

/-- First coordinate of `col2 A` is `A.val 1 1 - 1`. -/
theorem col2_one (A : GL (Fin 2) ℤ) : col2 A 1 = A.val 1 1 - 1 := by
  simp

/-- The integer determinant of the columns `(col1 A, col2 A)` equals `(A.val - 1).det`. -/
theorem intDet2_col1_col2 (A : GL (Fin 2) ℤ) :
    Polygon.intDet2 (col1 A) (col2 A) = (A.val - 1).det := by
  rw [Polygon.intDet2_def, Matrix.det_fin_two, col1_apply, col1_apply, col2_apply, col2_apply]
  ring

/-- The standard plane area form on `(intToEuclidean 2 (col1 A), intToEuclidean 2 (col2 A))`
equals `(A.val - 1).det`. -/
theorem areaForm_col1_col2 (A : GL (Fin 2) ℤ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
        (AlgebraicGeometry.intToEuclidean 2 (col1 A))
        (AlgebraicGeometry.intToEuclidean 2 (col2 A)) =
      ((A.val - 1).det : ℝ) := by
  rw [← Polygon.intDet2_cast_eq_stdPlaneOrientation_areaForm, intDet2_col1_col2]

/-- The counterclockwise-oriented fundamental parallelogram `4`-gon in
`EuclideanSpace ℝ (Fin 2)` spanned by the columns of `A.val - 1`. -/
@[expose] def fundamentalParallelogram (A : GL (Fin 2) ℤ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  if 0 < (A.val - 1).det then
    ⟨![0, AlgebraicGeometry.intToEuclidean 2 (col1 A),
      AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
      AlgebraicGeometry.intToEuclidean 2 (col2 A)]⟩
  else
    ⟨![0, AlgebraicGeometry.intToEuclidean 2 (col2 A),
      AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
      AlgebraicGeometry.intToEuclidean 2 (col1 A)]⟩

/-- Definitional unfolding of `fundamentalParallelogram`. -/
theorem fundamentalParallelogram_def (A : GL (Fin 2) ℤ) :
    fundamentalParallelogram A =
      if 0 < (A.val - 1).det then
        ⟨![0, AlgebraicGeometry.intToEuclidean 2 (col1 A),
          AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
          AlgebraicGeometry.intToEuclidean 2 (col2 A)]⟩
      else
        ⟨![0, AlgebraicGeometry.intToEuclidean 2 (col2 A),
          AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
          AlgebraicGeometry.intToEuclidean 2 (col1 A)]⟩ :=
  rfl

/-- Vertex `0` of `fundamentalParallelogram A` is always `0`. -/
@[simp]
theorem fundamentalParallelogram_zero (A : GL (Fin 2) ℤ) :
    fundamentalParallelogram A 0 = 0 := by
  rw [fundamentalParallelogram_def]
  split_ifs <;> rfl

/-- Vertex `2` of `fundamentalParallelogram A` is always `intToEuclidean 2 (col1 A + col2 A)`. -/
@[simp]
theorem fundamentalParallelogram_two (A : GL (Fin 2) ℤ) :
    fundamentalParallelogram A 2 = AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A) := by
  rw [fundamentalParallelogram_def]
  split_ifs <;> rfl

/-- Vertex `1` of `fundamentalParallelogram A` when `0 < (A.val - 1).det`. -/
theorem fundamentalParallelogram_one_of_pos {A : GL (Fin 2) ℤ} (hpos : 0 < (A.val - 1).det) :
    fundamentalParallelogram A 1 = AlgebraicGeometry.intToEuclidean 2 (col1 A) := by
  rw [fundamentalParallelogram_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
  rfl

/-- Vertex `3` of `fundamentalParallelogram A` when `0 < (A.val - 1).det`. -/
theorem fundamentalParallelogram_three_of_pos {A : GL (Fin 2) ℤ} (hpos : 0 < (A.val - 1).det) :
    fundamentalParallelogram A 3 = AlgebraicGeometry.intToEuclidean 2 (col2 A) := by
  rw [fundamentalParallelogram_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
  rfl

/-- Vertex `1` of `fundamentalParallelogram A` when `(A.val - 1).det ≤ 0`. -/
theorem fundamentalParallelogram_one_of_nonpos {A : GL (Fin 2) ℤ} (hnonpos : (A.val - 1).det ≤ 0) :
    fundamentalParallelogram A 1 = AlgebraicGeometry.intToEuclidean 2 (col2 A) := by
  rw [fundamentalParallelogram_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hnonpos h).elim]
  rfl

/-- Vertex `3` of `fundamentalParallelogram A` when `(A.val - 1).det ≤ 0`. -/
theorem fundamentalParallelogram_three_of_nonpos {A : GL (Fin 2) ℤ}
    (hnonpos : (A.val - 1).det ≤ 0) :
    fundamentalParallelogram A 3 = AlgebraicGeometry.intToEuclidean 2 (col1 A) := by
  rw [fundamentalParallelogram_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hnonpos h).elim]
  rfl

/-- Vertex evaluation of `fundamentalParallelogram A` when `0 < (A.val - 1).det`. -/
theorem fundamentalParallelogram_of_pos {A : GL (Fin 2) ℤ} (hpos : 0 < (A.val - 1).det) :
    fundamentalParallelogram A =
      ⟨![0, AlgebraicGeometry.intToEuclidean 2 (col1 A),
        AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
        AlgebraicGeometry.intToEuclidean 2 (col2 A)]⟩ := by
  rw [fundamentalParallelogram_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]

/-- Vertex evaluation of `fundamentalParallelogram A` when `(A.val - 1).det ≤ 0`. -/
theorem fundamentalParallelogram_of_nonpos {A : GL (Fin 2) ℤ} (hnonpos : (A.val - 1).det ≤ 0) :
    fundamentalParallelogram A =
      ⟨![0, AlgebraicGeometry.intToEuclidean 2 (col2 A),
        AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
        AlgebraicGeometry.intToEuclidean 2 (col1 A)]⟩ := by
  rw [fundamentalParallelogram_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hnonpos h).elim]

/-- `fundamentalParallelogram A` is a lattice polygon for every `A : GL (Fin 2) ℤ`. -/
theorem isLatticePolygon_fundamentalParallelogram (A : GL (Fin 2) ℤ) :
    (fundamentalParallelogram A).IsLatticePolygon := by
  rw [Polygon.isLatticePolygon_iff]
  intro i
  by_cases hpos : 0 < (A.val - 1).det
  · fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨col1 A, fundamentalParallelogram_one_of_pos hpos⟩
    · exact ⟨col1 A + col2 A, fundamentalParallelogram_two A⟩
    · exact ⟨col2 A, fundamentalParallelogram_three_of_pos hpos⟩
  · have hle : (A.val - 1).det ≤ 0 := not_lt.mp hpos
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨col2 A, fundamentalParallelogram_one_of_nonpos hle⟩
    · exact ⟨col1 A + col2 A, fundamentalParallelogram_two A⟩
    · exact ⟨col1 A, fundamentalParallelogram_three_of_nonpos hle⟩

/-- When `(A.val - 1).det ≠ 0`, `fundamentalParallelogram A` is strictly positively convex under
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_fundamentalParallelogram {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    (fundamentalParallelogram A).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  have harea : (col1 A 0 : ℝ) * (col2 A 1 : ℝ) - (col1 A 1 : ℝ) * (col2 A 0 : ℝ) =
      ((A.val - 1).det : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) (intDet2_col1_col2 A)
    simpa [Polygon.intDet2_def] using this
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hD : (0 : ℝ) < -((A.val - 1).det : ℝ) := by exact_mod_cast (neg_pos.mpr hneg)
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd] at hki hkr ⊢
    all_goals first
      | exact (hki rfl).elim
      | exact (hkr rfl).elim
      | (simp only [fundamentalParallelogram_zero, fundamentalParallelogram_two,
            fundamentalParallelogram_one_of_nonpos hneg.le,
            fundamentalParallelogram_three_of_nonpos hneg.le,
            EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
            PiLp.zero_apply, AlgebraicGeometry.intToEuclidean_apply, map_add,
            PiLp.add_apply];
          ring_nf;
          linarith)
  · have hD : (0 : ℝ) < ((A.val - 1).det : ℝ) := by exact_mod_cast hpos
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd] at hki hkr ⊢
    all_goals first
      | exact (hki rfl).elim
      | exact (hkr rfl).elim
      | (simp only [fundamentalParallelogram_zero, fundamentalParallelogram_two,
            fundamentalParallelogram_one_of_pos hpos,
            fundamentalParallelogram_three_of_pos hpos,
            EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
            PiLp.zero_apply, AlgebraicGeometry.intToEuclidean_apply, map_add,
            PiLp.add_apply];
          ring_nf;
          linarith)

private def subOneLinear (A : GL (Fin 2) ℤ) : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' r x := by
    ext i
    simp [Matrix.mulVec_smul]

private lemma subOneLinear_apply (A : GL (Fin 2) ℤ) (x : Fin 2 → ℝ) :
    subOneLinear A x = WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x) :=
  rfl

private lemma subOneLinear_e0 (A : GL (Fin 2) ℤ) :
    subOneLinear A ![1, 0] = AlgebraicGeometry.intToEuclidean 2 (col1 A) := by
  ext i
  simp [subOneLinear_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma subOneLinear_e1 (A : GL (Fin 2) ℤ) :
    subOneLinear A ![0, 1] = AlgebraicGeometry.intToEuclidean 2 (col2 A) := by
  ext i
  simp [subOneLinear_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma subOneLinear_e01 (A : GL (Fin 2) ℤ) :
    subOneLinear A ![1, 1] = AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A) := by
  have heq : (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [heq, map_add, subOneLinear_e0, subOneLinear_e1, map_add]

private lemma unitSquare_eq_convexHull :
    (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) =
      convexHull ℝ ({![0, 0], ![1, 0], ![1, 1], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_pi fun _ _ ↦ convex_Icc 0 1))
  · intro x hx
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx 0 (mem_univ 0)
    have hx1 : 0 ≤ x 1 ∧ x 1 ≤ 1 := hx 1 (mem_univ 1)
    let pts : Fin 4 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
    let w : Fin 4 → ℝ :=
      ![(1 - x 0) * (1 - x 1), x 0 * (1 - x 1), x 0 * x 1, (1 - x 0) * x 1]
    have hp0 : pts 0 = ![0, 0] := rfl
    have hp1 : pts 1 = ![1, 0] := rfl
    have hp2 : pts 2 = ![1, 1] := rfl
    have hp3 : pts 3 = ![0, 1] := rfl
    have hw0 : w 0 = (1 - x 0) * (1 - x 1) := rfl
    have hw1 : w 1 = x 0 * (1 - x 1) := rfl
    have hw2 : w 2 = x 0 * x 1 := rfl
    have hw3 : w 3 = (1 - x 0) * x 1 := rfl
    have hw_nn : ∀ j : Fin 4, 0 ≤ w j := fun j ↦ by
      fin_cases j <;> dsimp [w] <;> nlinarith
    have hw_sum : ∑ j : Fin 4, w j = 1 := by
      rw [Fin.sum_univ_four, hw0, hw1, hw2, hw3]
      ring
    have hcomb : Finset.univ.affineCombination ℝ pts w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_four,
        hp0, hp1, hp2, hp3, hw0, hw1, hw2, hw3]
      ext i
      fin_cases i <;> simp <;> ring
    rw [← hcomb]
    have hmem : Finset.univ.affineCombination ℝ pts w ∈ convexHull ℝ (Set.range pts) :=
      affineCombination_mem_convexHull (fun j _ ↦ hw_nn j) hw_sum
    refine convexHull_mono ?_ hmem
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_insert _ _)
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  · rintro _ (rfl | rfl | rfl | rfl) i _ <;> fin_cases i <;> simp

/-- The convex hull of `fundamentalParallelogram A` equals the image of `[0, 1]^2` under
`(A.val - 1)`. -/
theorem fundamentalParallelogram_hull_eq (A : GL (Fin 2) ℤ) :
    (fundamentalParallelogram A).hull ℝ =
      (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x)) ''
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc 0 1) := by
  let L := subOneLinear A
  have hvset : (fundamentalParallelogram A).vertexSet =
      L.toAffineMap '' ({![0, 0], ![1, 0], ![1, 1], ![0, 1]} : Set (Fin 2 → ℝ)) := by
    have h0 : L ![0, 0] = 0 := by
      have : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> simp
      rw [this, map_zero]
    have himg : L.toAffineMap '' ({![0, 0], ![1, 0], ![1, 1], ![0, 1]} : Set (Fin 2 → ℝ)) =
        {0, AlgebraicGeometry.intToEuclidean 2 (col1 A),
          AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A),
          AlgebraicGeometry.intToEuclidean 2 (col2 A)} := by
      ext y
      simp only [mem_image, mem_insert_iff, mem_singleton_iff, LinearMap.coe_toAffineMap]
      constructor
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (subOneLinear_e0 A))
        · exact Or.inr (Or.inr (Or.inl (subOneLinear_e01 A)))
        · exact Or.inr (Or.inr (Or.inr (subOneLinear_e1 A)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨![0, 0], Or.inl rfl, h0⟩
        · exact ⟨![1, 0], Or.inr (Or.inl rfl), subOneLinear_e0 A⟩
        · exact ⟨![1, 1], Or.inr (Or.inr (Or.inl rfl)), subOneLinear_e01 A⟩
        · exact ⟨![0, 1], Or.inr (Or.inr (Or.inr rfl)), subOneLinear_e1 A⟩
    rw [himg]
    ext y
    simp only [Polygon.mem_vertexSet_iff, mem_insert_iff, mem_singleton_iff]
    by_cases hpos : 0 < (A.val - 1).det
    · constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl (fundamentalParallelogram_zero A)
        · exact Or.inr (Or.inl (fundamentalParallelogram_one_of_pos hpos))
        · exact Or.inr (Or.inr (Or.inl (fundamentalParallelogram_two A)))
        · exact Or.inr (Or.inr (Or.inr (fundamentalParallelogram_three_of_pos hpos)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, fundamentalParallelogram_zero A⟩
        · exact ⟨1, fundamentalParallelogram_one_of_pos hpos⟩
        · exact ⟨2, fundamentalParallelogram_two A⟩
        · exact ⟨3, fundamentalParallelogram_three_of_pos hpos⟩
    · have hle : (A.val - 1).det ≤ 0 := not_lt.mp hpos
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl (fundamentalParallelogram_zero A)
        · exact Or.inr (Or.inr (Or.inr (fundamentalParallelogram_one_of_nonpos hle)))
        · exact Or.inr (Or.inr (Or.inl (fundamentalParallelogram_two A)))
        · exact Or.inr (Or.inl (fundamentalParallelogram_three_of_nonpos hle))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, fundamentalParallelogram_zero A⟩
        · exact ⟨3, fundamentalParallelogram_three_of_nonpos hle⟩
        · exact ⟨2, fundamentalParallelogram_two A⟩
        · exact ⟨1, fundamentalParallelogram_one_of_nonpos hle⟩
  rw [Polygon.hull_def, hvset, ← L.toAffineMap.image_convexHull, ← unitSquare_eq_convexHull]
  rfl

/-- The signed area of `fundamentalParallelogram A` equals `|(A.val - 1).det|`. -/
theorem signedArea_fundamentalParallelogram (A : GL (Fin 2) ℤ) :
    (fundamentalParallelogram A).signedArea EuclideanGeometry.stdPlaneOrientation =
      |(A.val - 1).det| := by
  rw [Polygon.signedArea_four_eq_diag, vsub_eq_sub, vsub_eq_sub, fundamentalParallelogram_two,
    fundamentalParallelogram_zero, sub_zero]
  have harea : (col1 A 0 : ℝ) * (col2 A 1 : ℝ) - (col1 A 1 : ℝ) * (col2 A 0 : ℝ) =
      ((A.val - 1).det : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) (intDet2_col1_col2 A)
    simpa [Polygon.intDet2_def] using this
  by_cases hpos : 0 < (A.val - 1).det
  · rw [fundamentalParallelogram_one_of_pos hpos, fundamentalParallelogram_three_of_pos hpos,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [PiLp.sub_apply, AlgebraicGeometry.intToEuclidean_apply, Pi.add_apply, Int.cast_add]
    rw [abs_of_pos hpos]
    linear_combination harea
  · have hle : (A.val - 1).det ≤ 0 := not_lt.mp hpos
    rw [fundamentalParallelogram_one_of_nonpos hle, fundamentalParallelogram_three_of_nonpos hle,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [PiLp.sub_apply, AlgebraicGeometry.intToEuclidean_apply, Pi.add_apply, Int.cast_add]
    rw [abs_of_nonpos hle, Int.cast_neg]
    linear_combination -harea

/-- The Lebesgue area of the convex hull of `fundamentalParallelogram A` equals
`|(A.val - 1).det|`. -/
theorem measureReal_hull_fundamentalParallelogram (A : GL (Fin 2) ℤ) :
    volume.real ((fundamentalParallelogram A).hull ℝ) = |(A.val - 1).det| := by
  by_cases hdet : (A.val - 1).det = 0
  · let v₁ := AlgebraicGeometry.intToEuclidean 2 (col1 A)
    let v₂ := AlgebraicGeometry.intToEuclidean 2 (col2 A)
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₁, v₂}
    have hnot_ind : ¬ LinearIndependent ℝ ![v₁, v₂] := by
      rw [← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent]
      push Not
      rw [areaForm_col1_col2 A, hdet, Int.cast_zero]
    have hfin_le : Module.finrank ℝ S ≤ 1 := by
      rw [Fintype.linearIndependent_iff] at hnot_ind
      push Not at hnot_ind
      obtain ⟨c, hc0, j, hcj⟩ := hnot_ind
      have hc_sum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc0
      have exists_span_one : ∃ w : EuclideanSpace ℝ (Fin 2), S ≤ Submodule.span ℝ {w} := by
        fin_cases j
        · have hcj0 : c 0 ≠ 0 := hcj
          refine ⟨v₂, Submodule.span_le.mpr ?_⟩
          rintro _ (rfl | rfl)
          · have hv1_eq : v₁ = (-c 1 / c 0) • v₂ := by
              have hsmul : c 0 • v₁ = (-c 1) • v₂ := by
                rw [neg_smul]
                exact eq_neg_of_add_eq_zero_left hc_sum
              calc v₁ = (c 0)⁻¹ • (c 0 • v₁) := by rw [smul_smul, inv_mul_cancel₀ hcj0, one_smul]
                _ = (c 0)⁻¹ • ((-c 1) • v₂) := by rw [hsmul]
                _ = (-c 1 / c 0) • v₂ := by rw [smul_smul, div_eq_inv_mul]
            rw [hv1_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v₂))
          · exact Submodule.subset_span (mem_singleton v₂)
        · have hcj1 : c 1 ≠ 0 := hcj
          refine ⟨v₁, Submodule.span_le.mpr ?_⟩
          rintro _ (rfl | rfl)
          · exact Submodule.subset_span (mem_singleton v₁)
          · have hv2_eq : v₂ = (-c 0 / c 1) • v₁ := by
              have hsmul : c 1 • v₂ = (-c 0) • v₁ := by
                rw [neg_smul]
                exact eq_neg_of_add_eq_zero_right hc_sum
              calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := by rw [smul_smul, inv_mul_cancel₀ hcj1, one_smul]
                _ = (c 1)⁻¹ • ((-c 0) • v₁) := by rw [hsmul]
                _ = (-c 0 / c 1) • v₁ := by rw [smul_smul, div_eq_inv_mul]
            rw [hv2_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v₁))
      obtain ⟨w, hw⟩ := exists_span_one
      have hspan_le : Module.finrank ℝ (Submodule.span ℝ ({w} : Set _)) ≤ 1 := by
        by_cases hw0 : w = 0
        · rw [hw0, Set.singleton_zero, Submodule.span_zero, finrank_bot]
          exact zero_le_one
        · rw [finrank_span_singleton hw0]
      exact (Submodule.finrank_mono hw).trans hspan_le
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin_le
      omega
    have hsub : (fundamentalParallelogram A).hull ℝ ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [Polygon.hull_def]
      refine convexHull_min ?_ S.convex
      rintro _ ⟨i, rfl⟩
      have hv1 : v₁ ∈ S := Submodule.subset_span (by simp)
      have hv2 : v₂ ∈ S := Submodule.subset_span (by simp)
      have hv12 : v₁ + v₂ ∈ S := S.add_mem hv1 hv2
      by_cases hpos : 0 < (A.val - 1).det
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, fundamentalParallelogram_zero]; exact S.zero_mem
        · simp only [Fin.mk_one, Fin.isValue, fundamentalParallelogram_one_of_pos hpos]
          exact hv1
        · simp only [Fin.reduceFinMk, fundamentalParallelogram_two, map_add]; exact hv12
        · simp only [Fin.reduceFinMk, fundamentalParallelogram_three_of_pos hpos]
          exact hv2
      · have hle : (A.val - 1).det ≤ 0 := not_lt.mp hpos
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, fundamentalParallelogram_zero]; exact S.zero_mem
        · simp only [Fin.mk_one, Fin.isValue, fundamentalParallelogram_one_of_nonpos hle]
          exact hv2
        · simp only [Fin.reduceFinMk, fundamentalParallelogram_two, map_add]; exact hv12
        · simp only [Fin.reduceFinMk, fundamentalParallelogram_three_of_nonpos hle]
          exact hv1
    have hvol0 : volume ((fundamentalParallelogram A).hull ℝ) = 0 :=
      measure_mono_null hsub (Measure.addHaar_submodule volume S hS_ne_top)
    simp [measureReal_def, hvol0, hdet]
  · rw [(isStrictlyPosConvex_fundamentalParallelogram hdet).measureReal_hull_eq_signedArea,
      signedArea_fundamentalParallelogram]

/-- In terms of determinant and trace of `A`, the area of the fundamental parallelogram equals
`|A.val.det - A.val.trace + 1|`. -/
theorem measureReal_hull_fundamentalParallelogram_eq_det_trace (A : GL (Fin 2) ℤ) :
    volume.real ((fundamentalParallelogram A).hull ℝ) = |A.val.det - A.val.trace + 1| := by
  rw [measureReal_hull_fundamentalParallelogram, det_sub_one_eq]

/-! ### Boundary Lattice-Point Count of the Fundamental Parallelogram -/

private lemma ncard_lat_union {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S) (hT : Bornology.IsBounded T) :
    ((Polygon.latticePoints (S ∪ T)).ncard : ℤ) +
        ((Polygon.latticePoints (S ∩ T)).ncard : ℤ) =
      ((Polygon.latticePoints S).ncard : ℤ) + ((Polygon.latticePoints T).ncard : ℤ) := by
  rw [Polygon.latticePoints_union, Polygon.latticePoints_inter]
  exact_mod_cast Set.ncard_union_add_ncard_inter
    (Polygon.latticePoints S) (Polygon.latticePoints T)
    (Polygon.finite_latticePoints_of_isBounded hS)
    (Polygon.finite_latticePoints_of_isBounded hT)

private lemma edgeSet_inter_consec_four {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hsimp : poly.IsSimple ℝ) (i : Fin 4) :
    poly.edgeSet ℝ i ∩ poly.edgeSet ℝ (finRotate 4 i) = {poly (finRotate 4 i)} := by
  have hne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
  have hcyc : ∀ k : Fin 4, k ≠ finRotate 4 (finRotate 4 k) := by decide
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨poly.apply_finRotate_mem_edgeSet ℝ i, poly.apply_mem_edgeSet_self ℝ (finRotate 4 i)⟩)
  rintro x ⟨hxi, hxr⟩
  rcases hsimp.eq_vertex_of_mem_edgeSet (hne i) hxi hxr with ⟨_, rfl⟩ | ⟨hc, _⟩
  · rfl
  · exact (hcyc i hc).elim

private lemma edgeSet_inter_opp_four {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hsimp : poly.IsSimple ℝ) {i j : Fin 4}
    (hij : i ≠ j) (hjr : j ≠ finRotate 4 i) (hir : i ≠ finRotate 4 j) :
    poly.edgeSet ℝ i ∩ poly.edgeSet ℝ j = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hxi, hxj⟩
  rcases hsimp.eq_vertex_of_mem_edgeSet hij hxi hxj with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hjr h1
  · exact hir h2

/-- The boundary of `fundamentalParallelogram A` contains
`2 * (Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1))` lattice
points whenever `(A.val - 1).det ≠ 0`. -/
theorem ncard_boundary_latticePoints_fundamentalParallelogram {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    (Polygon.latticePoints (frontier ((fundamentalParallelogram A).hull ℝ))).ncard =
      2 * (Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1)) := by
  set poly := fundamentalParallelogram A
  have hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_fundamentalParallelogram hdet
  have hsimp : poly.IsSimple ℝ := hconv.isSimple
  have hlat : poly.IsLatticePolygon := isLatticePolygon_fundamentalParallelogram A
  choose z hz using Polygon.isLatticePolygon_iff.mp hlat
  have hE_bdd : ∀ i : Fin 4, Bornology.IsBounded (poly.edgeSet ℝ i) := fun i ↦
    poly.isBounded_boundary.subset (subset_iUnion (poly.edgeSet ℝ) i)
  have hbd_eq : poly.boundary ℝ =
      (poly.edgeSet ℝ 0 ∪ poly.edgeSet ℝ 1) ∪ (poly.edgeSet ℝ 2 ∪ poly.edgeSet ℝ 3) := by
    ext x
    simp only [Polygon.boundary, mem_iUnion, mem_union]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · fin_cases i <;> tauto
    · rintro ((h | h) | (h | h))
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  have h01 : poly.edgeSet ℝ 0 ∩ poly.edgeSet ℝ 1 = {poly 1} := by
    simpa [finRotate_apply] using edgeSet_inter_consec_four hsimp 0
  have h23 : poly.edgeSet ℝ 2 ∩ poly.edgeSet ℝ 3 = {poly 3} := by
    simpa [finRotate_apply] using edgeSet_inter_consec_four hsimp 2
  have h30 : poly.edgeSet ℝ 3 ∩ poly.edgeSet ℝ 0 = {poly 0} := by
    simpa [finRotate_apply] using edgeSet_inter_consec_four hsimp 3
  have h12 : poly.edgeSet ℝ 1 ∩ poly.edgeSet ℝ 2 = {poly 2} := by
    simpa [finRotate_apply] using edgeSet_inter_consec_four hsimp 1
  have h02 : poly.edgeSet ℝ 0 ∩ poly.edgeSet ℝ 2 = ∅ :=
    edgeSet_inter_opp_four hsimp (by decide) (by decide) (by decide)
  have h13 : poly.edgeSet ℝ 1 ∩ poly.edgeSet ℝ 3 = ∅ :=
    edgeSet_inter_opp_four hsimp (by decide) (by decide) (by decide)
  have h01_23 : (poly.edgeSet ℝ 0 ∪ poly.edgeSet ℝ 1) ∩ (poly.edgeSet ℝ 2 ∪ poly.edgeSet ℝ 3) =
      {poly 0, poly 2} := by
    rw [union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left, h02,
      inter_comm (poly.edgeSet ℝ 0), h30, h12, h13, empty_union, union_empty]
    ext x
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  have hlat_pt : ∀ i : Fin 4,
      Polygon.latticePoints {poly i} = {z i} := fun i ↦ by
    ext w
    simp [hz i]
  have hz02 : z 0 ≠ z 2 := by
    intro heq
    have h02_poly : poly 0 = poly 2 := by rw [hz 0, hz 2, heq]
    exact (by decide : (0 : Fin 4) ≠ 2) (hconv.injective h02_poly)
  have hlat_02 : Polygon.latticePoints ({poly 0, poly 2} : Set _) = {z 0, z 2} := by
    ext w
    simp only [Polygon.mem_latticePoints, mem_insert_iff, mem_singleton_iff, hz 0, hz 2,
      AlgebraicGeometry.intToEuclidean_eq_iff]
  have hU1 := ncard_lat_union (hE_bdd 0) (hE_bdd 1)
  have hU2 := ncard_lat_union (hE_bdd 2) (hE_bdd 3)
  have hU12 := ncard_lat_union ((hE_bdd 0).union (hE_bdd 1)) ((hE_bdd 2).union (hE_bdd 3))
  rw [h01, hlat_pt 1, ncard_singleton] at hU1
  rw [h23, hlat_pt 3, ncard_singleton] at hU2
  rw [← hbd_eq, h01_23, hlat_02, Set.ncard_pair hz02] at hU12
  have hsum : (Polygon.latticePoints (poly.boundary ℝ)).ncard + 4 =
      (Polygon.latticePoints (poly.edgeSet ℝ 0)).ncard +
      (Polygon.latticePoints (poly.edgeSet ℝ 1)).ncard +
      (Polygon.latticePoints (poly.edgeSet ℝ 2)).ncard +
      (Polygon.latticePoints (poly.edgeSet ℝ 3)).ncard := by
    omega
  have hseg : ∀ (u v : Fin 2 → ℤ),
      (Polygon.latticePoints (segment ℝ (AlgebraicGeometry.intToEuclidean 2 u)
        (AlgebraicGeometry.intToEuclidean 2 v))).ncard =
        Int.gcd (v 0 - u 0) (v 1 - u 1) + 1 :=
    Polygon.ncard_latticePoints_segment
  have hE_seg : ∀ i : Fin 4, poly.edgeSet ℝ i =
      segment ℝ (poly i) (poly (finRotate 4 i)) := fun i ↦ by
    rw [Polygon.edgeSet, affineSegment_eq_segment]
  have hgcd_neg : ∀ x y : ℤ, Int.gcd (-x) (-y) = Int.gcd x y := fun x y ↦ by
    rw [Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]
  have hsub_add_l : ∀ x y : ℤ, x - (x + y) = -y := fun x y ↦ by ring
  have hsub_add_r : ∀ x y : ℤ, y - (x + y) = -x := fun x y ↦ by ring
  have hc1_gcd : Int.gcd (col1 A 0) (col1 A 1) = Int.gcd (A.val 0 0 - 1) (A.val 1 0) := by
    rw [col1_zero, col1_one]
  have hc2_gcd : Int.gcd (col2 A 0) (col2 A 1) = Int.gcd (A.val 0 1) (A.val 1 1 - 1) := by
    rw [col2_zero, col2_one]
  have hrot0 : finRotate 4 0 = 1 := by decide
  have hrot1 : finRotate 4 1 = 2 := by decide
  have hrot2 : finRotate 4 2 = 3 := by decide
  have hrot3 : finRotate 4 3 = 0 := by decide
  have hp0 : poly 0 = AlgebraicGeometry.intToEuclidean 2 0 := by
    simp [poly, fundamentalParallelogram_zero]
  have hp2 : poly 2 = AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A) :=
    fundamentalParallelogram_two A
  rw [hconv.frontier_hull_eq_boundary]
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hp1 : poly 1 = AlgebraicGeometry.intToEuclidean 2 (col2 A) :=
      fundamentalParallelogram_one_of_nonpos hneg.le
    have hp3 : poly 3 = AlgebraicGeometry.intToEuclidean 2 (col1 A) :=
      fundamentalParallelogram_three_of_nonpos hneg.le
    have he0 : poly.edgeSet ℝ 0 = segment ℝ (AlgebraicGeometry.intToEuclidean 2 0)
        (AlgebraicGeometry.intToEuclidean 2 (col2 A)) := by
      rw [hE_seg, hrot0, hp0, hp1]
    have he1 : poly.edgeSet ℝ 1 = segment ℝ (AlgebraicGeometry.intToEuclidean 2 (col2 A))
        (AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A)) := by
      rw [hE_seg, hrot1, hp1, hp2]
    have he2 : poly.edgeSet ℝ 2 =
        segment ℝ (AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A))
          (AlgebraicGeometry.intToEuclidean 2 (col1 A)) := by
      rw [hE_seg, hrot2, hp2, hp3]
    have he3 : poly.edgeSet ℝ 3 = segment ℝ (AlgebraicGeometry.intToEuclidean 2 (col1 A))
        (AlgebraicGeometry.intToEuclidean 2 0) := by
      rw [hE_seg, hrot3, hp3, hp0]
    rw [he0, he1, he2, he3, hseg, hseg, hseg, hseg] at hsum
    simp only [Pi.zero_apply, sub_zero, zero_sub, Pi.add_apply, add_sub_cancel_right,
      hsub_add_l, hgcd_neg] at hsum
    rw [hc1_gcd, hc2_gcd] at hsum
    omega
  · have hp1 : poly 1 = AlgebraicGeometry.intToEuclidean 2 (col1 A) :=
      fundamentalParallelogram_one_of_pos hpos
    have hp3 : poly 3 = AlgebraicGeometry.intToEuclidean 2 (col2 A) :=
      fundamentalParallelogram_three_of_pos hpos
    have he0 : poly.edgeSet ℝ 0 = segment ℝ (AlgebraicGeometry.intToEuclidean 2 0)
        (AlgebraicGeometry.intToEuclidean 2 (col1 A)) := by
      rw [hE_seg, hrot0, hp0, hp1]
    have he1 : poly.edgeSet ℝ 1 = segment ℝ (AlgebraicGeometry.intToEuclidean 2 (col1 A))
        (AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A)) := by
      rw [hE_seg, hrot1, hp1, hp2]
    have he2 : poly.edgeSet ℝ 2 =
        segment ℝ (AlgebraicGeometry.intToEuclidean 2 (col1 A + col2 A))
          (AlgebraicGeometry.intToEuclidean 2 (col2 A)) := by
      rw [hE_seg, hrot2, hp2, hp3]
    have he3 : poly.edgeSet ℝ 3 = segment ℝ (AlgebraicGeometry.intToEuclidean 2 (col2 A))
        (AlgebraicGeometry.intToEuclidean 2 0) := by
      rw [hE_seg, hrot3, hp3, hp0]
    rw [he0, he1, he2, he3, hseg, hseg, hseg, hseg] at hsum
    simp only [Pi.zero_apply, sub_zero, zero_sub, Pi.add_apply, add_sub_cancel_left,
      hsub_add_r, hgcd_neg] at hsum
    rw [hc1_gcd, hc2_gcd] at hsum
    omega

private def subOneHomeomorph {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0) :
    (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A.val - 1).map Int.cast
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  have hM : Continuous (fun x ↦ M *ᵥ x) := by
    simp only [← Matrix.mulVecCLM_apply]
    exact M.mulVecCLM.continuous
  have hMinv : Continuous (fun x ↦ M⁻¹ *ᵥ x) := by
    simp only [← Matrix.mulVecCLM_apply]
    exact M⁻¹.mulVecCLM.continuous
  { toFun := subOneLinear A
    invFun := fun y ↦ M⁻¹ *ᵥ WithLp.ofLp y
    left_inv := fun x ↦ by
      dsimp only
      rw [subOneLinear_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    right_inv := fun y ↦ by
      dsimp only
      rw [subOneLinear_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit,
        Matrix.one_mulVec, WithLp.toLp_ofLp]
    continuous_toFun :=
      (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp hM
    continuous_invFun :=
      hMinv.comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ) }

/-- The frontier of the half-open fundamental parallelogram `(A - I)([0, 1)^2)` equals the
frontier of the convex hull of `fundamentalParallelogram A` whenever `(A.val - 1).det ≠ 0`. -/
theorem frontier_halfOpen_fundamentalParallelogram_eq {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    frontier ((fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x)) ''
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico 0 1)) =
      frontier ((fundamentalParallelogram A).hull ℝ) := by
  let L : (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) := subOneHomeomorph hdet
  have hL : (⇑L : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x) :=
    rfl
  let s : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico 0 1
  let t : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc 0 1
  have hcl : closure s = closure t := by
    simp only [s, t, closure_pi_set, closure_Ico zero_ne_one, isClosed_Icc.closure_eq]
  have hint : interior s = interior t := by
    simp only [s, t, interior_pi_set Set.finite_univ, interior_Ico, interior_Icc]
  have hfr : frontier s = frontier t := by
    rw [← closure_sdiff_interior, ← closure_sdiff_interior, hcl, hint]
  rw [← hL, ← L.image_frontier, hfr, L.image_frontier, hL, ← fundamentalParallelogram_hull_eq A]

/-- The boundary of the half-open fundamental parallelogram `(A - I)([0, 1)^2)` contains
`2 * (Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1))` lattice
points whenever `(A.val - 1).det ≠ 0`. -/
theorem ncard_frontier_halfOpen_fundamentalParallelogram {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    (Polygon.latticePoints (frontier ((fun x : Fin 2 → ℝ ↦
      WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x)) ''
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico 0 1)))).ncard =
      2 * (Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1)) := by
  rw [frontier_halfOpen_fundamentalParallelogram_eq hdet,
    ncard_boundary_latticePoints_fundamentalParallelogram hdet]

end Papers.arxiv_2601_15827
