module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opaque-Scalar Real-Geometry Computation Model and Combinatorial Tools

This module sets up the computational foundation for Section 4 (`sec:algorithms`,
`main.tex:393-478`) of `arXiv:2604.23330`:

* `GeomOp R`: an algebraic/comparison/step query functor polymorphic in an abstract scalar type
  `R : Type`, executed in `Cslib.FreeM (GeomOp R)`. Because algorithms are polymorphic in `R`,
  they cannot inspect real numbers non-constructively; every arithmetic operation, scalar
  comparison, and structural loop step (`tick`) is charged unit cost by
  `Cslib.FreeM.countQueries realGeomOracle`.
* `mergeSortByKeyM`: comparison-based merge sort via `List.mergeSortM` with exact correctness and
  `n * ⌈log₂ n⌉` operation count via `Cslib.Query.mergeSortM_countQueries_le`.
* `HalfPlaneData`, `ConvexRegionData`, `PlanarRegionData`, `DoubleWedgeData`, `SegmentData`:
  concrete polymorphic input/output geometric representations with exact point-set semantics in
  `ℝ²`.
* `ds2_length_le`: Davenport–Schinzel bound `DS(m, 2) ≤ 2 * m - 1` for lists with no adjacent
  duplicates and no `a, b, a, b` alternating subsequence (`a ≠ b`).
* `divConq_linear_bound`: standard `O(n log n)` recurrence bound for divide-and-conquer with
  linear merge cost.

## Main definitions

* `GeomOp`, `GeomM`, `realGeomOracle`: opaque-scalar real-geometry computation model.
* `HalfPlaneData`, `ConvexRegionData`, `PlanarRegionData`: explicit polygonal domain outputs.
* `DoubleWedgeData`, `SegmentData`: concrete polymorphic input encodings.
* `mergeSortByKeyM`: `O(n log n)` merge sort in `GeomM R`.

## Main results

* `eval_mergeSortByKeyM`, `countQueries_mergeSortByKeyM_le`: exactness and `n * ⌈log₂ n⌉` bound.
* `ds2_length_le`: Davenport–Schinzel order-2 bound `L.length ≤ 2 * m - 1`.
* `divConq_linear_bound`: `O(n log n)` master-theorem bound for linear-merge divide-and-conquer.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Opaque-scalar real-geometry query model (`Cslib.FreeM`) -/

/-- Primitive operations of an opaque-scalar real-geometry algorithm over scalar type `R`.
Every arithmetic operation, order/equality test, and structural loop `tick` has unit cost. -/
inductive GeomOp (R : Type) : Type → Type where
  | const (q : ℚ) : GeomOp R R
  | add (x y : R) : GeomOp R R
  | sub (x y : R) : GeomOp R R
  | mul (x y : R) : GeomOp R R
  | div (x y : R) : GeomOp R R
  | neg (x : R) : GeomOp R R
  | lt (x y : R) : GeomOp R Bool
  | eq (x y : R) : GeomOp R Bool
  | tick : GeomOp R Unit

/-- Free monad for polymorphic real-geometry algorithms. -/
abbrev GeomM (R : Type) := FreeM (GeomOp R)

/-- Classical real-number oracle interpreting `GeomOp ℝ`. -/
@[expose] noncomputable def realGeomOracle : {ι : Type} → GeomOp ℝ ι → ι
  | _, .const q => (q : ℝ)
  | _, .add x y => x + y
  | _, .sub x y => x - y
  | _, .mul x y => x * y
  | _, .div x y => x / y
  | _, .neg x => -x
  | _, .lt x y => @decide (x < y) (Classical.propDecidable _)
  | _, .eq x y => @decide (x = y) (Classical.propDecidable _)
  | _, .tick => ()

/-- Emit a rational constant in `GeomM R`. -/
@[expose] def gConst {R : Type} (q : ℚ) : GeomM R R := FreeM.lift (.const q)
/-- Add two scalars in `GeomM R`. -/
@[expose] def gAdd {R : Type} (x y : R) : GeomM R R := FreeM.lift (.add x y)
/-- Subtract two scalars in `GeomM R`. -/
@[expose] def gSub {R : Type} (x y : R) : GeomM R R := FreeM.lift (.sub x y)
/-- Multiply two scalars in `GeomM R`. -/
@[expose] def gMul {R : Type} (x y : R) : GeomM R R := FreeM.lift (.mul x y)
/-- Divide two scalars in `GeomM R`. -/
@[expose] def gDiv {R : Type} (x y : R) : GeomM R R := FreeM.lift (.div x y)
/-- Negate a scalar in `GeomM R`. -/
@[expose] def gNeg {R : Type} (x : R) : GeomM R R := FreeM.lift (.neg x)
/-- Compare `x < y` in `GeomM R`. -/
@[expose] def gLt {R : Type} (x y : R) : GeomM R Bool := FreeM.lift (.lt x y)
/-- Test `x = y` in `GeomM R`. -/
@[expose] def gEq {R : Type} (x y : R) : GeomM R Bool := FreeM.lift (.eq x y)
/-- Record one unit-cost bookkeeping tick in `GeomM R`. -/
@[expose] def gTick {R : Type} : GeomM R Unit := FreeM.lift .tick

/-- Non-strict comparison `x ≤ y` implemented via a single `lt` query `!(y < x)`. -/
@[expose] def gLe {R : Type} (x y : R) : GeomM R Bool := do
  let b ← gLt y x
  pure (!b)

/-- Maximum of two scalars using one comparison query. -/
@[expose] def gMax {R : Type} (x y : R) : GeomM R R := do
  let b ← gLt x y
  pure (if b then y else x)

/-- Minimum of two scalars using one comparison query. -/
@[expose] def gMin {R : Type} (x y : R) : GeomM R R := do
  let b ← gLt x y
  pure (if b then x else y)

/-- Absolute value `|x|` using constant `0`, one comparison, and at most one negation. -/
@[expose] def gAbs {R : Type} (x : R) : GeomM R R := do
  let z ← gConst 0
  let b ← gLt x z
  if b then gNeg x else pure x

@[simp] theorem eval_gConst (q : ℚ) : (gConst (R := ℝ) q).eval realGeomOracle = (q : ℝ) := rfl
@[simp] theorem eval_gAdd (x y : ℝ) : (gAdd x y).eval realGeomOracle = x + y := rfl
@[simp] theorem eval_gSub (x y : ℝ) : (gSub x y).eval realGeomOracle = x - y := rfl
@[simp] theorem eval_gMul (x y : ℝ) : (gMul x y).eval realGeomOracle = x * y := rfl
@[simp] theorem eval_gDiv (x y : ℝ) : (gDiv x y).eval realGeomOracle = x / y := rfl
@[simp] theorem eval_gNeg (x : ℝ) : (gNeg x).eval realGeomOracle = -x := rfl
@[simp] theorem eval_gTick : (gTick (R := ℝ)).eval realGeomOracle = () := rfl

@[simp] theorem eval_gLt_eq_true (x y : ℝ) :
    (gLt x y).eval realGeomOracle = true ↔ x < y := by
  simp [gLt, realGeomOracle]

@[simp] theorem eval_gLt_eq_false (x y : ℝ) :
    (gLt x y).eval realGeomOracle = false ↔ ¬x < y := by
  simp [gLt, realGeomOracle]

@[simp] theorem eval_gEq_eq_true (x y : ℝ) :
    (gEq x y).eval realGeomOracle = true ↔ x = y := by
  simp [gEq, realGeomOracle]

@[simp] theorem eval_gEq_eq_false (x y : ℝ) :
    (gEq x y).eval realGeomOracle = false ↔ x ≠ y := by
  simp [gEq, realGeomOracle]

@[simp] theorem eval_gLe_eq_true (x y : ℝ) :
    (gLe x y).eval realGeomOracle = true ↔ x ≤ y := by
  simp [gLe, gLt, realGeomOracle]

@[simp] theorem eval_gLe_eq_false (x y : ℝ) :
    (gLe x y).eval realGeomOracle = false ↔ y < x := by
  simp [gLe, gLt, realGeomOracle]

@[simp] theorem eval_gMax (x y : ℝ) : (gMax x y).eval realGeomOracle = max x y := by
  simp only [gMax, eval_bind, eval_pure]
  by_cases h : x < y
  · have ht : (gLt x y).eval realGeomOracle = true := (eval_gLt_eq_true x y).2 h
    rw [ht, max_eq_right h.le]; rfl
  · have hf : (gLt x y).eval realGeomOracle = false := (eval_gLt_eq_false x y).2 h
    rw [hf, max_eq_left (le_of_not_gt h)]; rfl

@[simp] theorem eval_gMin (x y : ℝ) : (gMin x y).eval realGeomOracle = min x y := by
  simp only [gMin, eval_bind, eval_pure]
  by_cases h : x < y
  · have ht : (gLt x y).eval realGeomOracle = true := (eval_gLt_eq_true x y).2 h
    rw [ht, min_eq_left h.le]; rfl
  · have hf : (gLt x y).eval realGeomOracle = false := (eval_gLt_eq_false x y).2 h
    rw [hf, min_eq_right (le_of_not_gt h)]; rfl

@[simp] theorem eval_gAbs (x : ℝ) : (gAbs x).eval realGeomOracle = |x| := by
  simp only [gAbs, eval_bind, eval_gConst, Rat.cast_zero]
  by_cases h : x < 0
  · have ht : (gLt x 0).eval realGeomOracle = true := (eval_gLt_eq_true x 0).2 h
    rw [ht]; simp [abs_of_neg h]
  · have hf : (gLt x 0).eval realGeomOracle = false := (eval_gLt_eq_false x 0).2 h
    rw [hf]; simp [abs_of_nonneg (le_of_not_gt h)]

@[simp] theorem countQueries_gConst (q : ℚ) :
    (gConst (R := ℝ) q).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gAdd (x y : ℝ) :
    (gAdd x y).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gSub (x y : ℝ) :
    (gSub x y).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gMul (x y : ℝ) :
    (gMul x y).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gDiv (x y : ℝ) :
    (gDiv x y).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gNeg (x : ℝ) :
    (gNeg x).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gLt (x y : ℝ) :
    (gLt x y).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gEq (x y : ℝ) :
    (gEq x y).countQueries realGeomOracle = 1 := rfl
@[simp] theorem countQueries_gTick :
    (gTick (R := ℝ)).countQueries realGeomOracle = 1 := rfl

@[simp] theorem countQueries_gLe (x y : ℝ) :
    (gLe x y).countQueries realGeomOracle = 1 := by
  simp [gLe]

@[simp] theorem countQueries_gMax (x y : ℝ) :
    (gMax x y).countQueries realGeomOracle = 1 := by
  simp [gMax]

@[simp] theorem countQueries_gMin (x y : ℝ) :
    (gMin x y).countQueries realGeomOracle = 1 := by
  simp [gMin]

theorem countQueries_gAbs_le (x : ℝ) :
    (gAbs x).countQueries realGeomOracle ≤ 3 := by
  simp only [gAbs, countQueries_bind, countQueries_gConst, eval_gConst, Rat.cast_zero,
    countQueries_gLt]
  split_ifs <;> simp

/-! ### Comparison merge sort by scalar key (`Cslib.Query.mergeSortM_countQueries_le`) -/

/-- Polymorphic comparison merge sort by scalar key `key : α → R` inside `GeomM R`. -/
@[expose] def mergeSortByKeyM {R α : Type} (key : α → R) (xs : List α) : GeomM R (List α) :=
  List.mergeSortM xs (fun a b ↦ gLe (key a) (key b))

theorem eval_mergeSortByKeyM {α : Type} (key : α → ℝ) (xs : List α) :
    (mergeSortByKeyM key xs).eval realGeomOracle =
      xs.mergeSort (fun a b ↦ @decide (key a ≤ key b) (Classical.propDecidable _)) := by
  dsimp only [mergeSortByKeyM]
  rw [Cslib.Query.eval_mergeSortM]
  congr 1; funext a b
  apply Bool.eq_iff_iff.2
  simp [eval_gLe_eq_true]

theorem eval_mergeSortByKeyM_perm {α : Type} (key : α → ℝ) (xs : List α) :
    ((mergeSortByKeyM key xs).eval realGeomOracle).Perm xs := by
  rw [eval_mergeSortByKeyM]
  exact List.mergeSort_perm xs _

theorem eval_mergeSortByKeyM_pairwise {α : Type} (key : α → ℝ) (xs : List α) :
    ((mergeSortByKeyM key xs).eval realGeomOracle).Pairwise (fun a b ↦ key a ≤ key b) := by
  rw [eval_mergeSortByKeyM]
  have hp := List.pairwise_mergeSort
    (le := fun a b ↦ @decide (key a ≤ key b) (Classical.propDecidable _))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) xs
  exact hp.imp fun h ↦ by simpa only [decide_eq_true_eq] using h

theorem countQueries_mergeSortByKeyM_le {α : Type} (key : α → ℝ) (xs : List α) :
    (mergeSortByKeyM key xs).countQueries realGeomOracle ≤
      xs.length * Nat.clog 2 xs.length := by
  dsimp only [mergeSortByKeyM]
  exact Cslib.Query.mergeSortM_countQueries_le realGeomOracle xs
    (fun a b ↦ gLe (key a) (key b)) (fun a b ↦ by simp)

/-! ### Concrete polymorphic geometric input/output representations -/

/-- Closed half-plane `{ (x, y) | a * x + b * y ≤ c }` parameterized over scalar type `R`. -/
structure HalfPlaneData (R : Type) where
  /-- Coefficient of `x` in `a * x + b * y ≤ c`. -/
  a : R
  /-- Coefficient of `y` in `a * x + b * y ≤ c`. -/
  b : R
  /-- Right-hand constant `c` in `a * x + b * y ≤ c`. -/
  c : R
  deriving DecidableEq

/-- Exact closed half-plane in `ℝ²` denoted by `HalfPlaneData ℝ`. -/
@[expose] def HalfPlaneData.toSet (h : HalfPlaneData ℝ) : Set Pt :=
  {p : Pt | h.a * p 0 + h.b * p 1 ≤ h.c}

theorem mem_halfPlaneData_toSet {h : HalfPlaneData ℝ} {p : Pt} :
    p ∈ h.toSet ↔ h.a * p 0 + h.b * p 1 ≤ h.c := Iff.rfl

/-- A convex polygonal region (2D cell, 1D segment, or 0D point) given as a finite intersection
of explicit closed half-planes. -/
abbrev ConvexRegionData (R : Type) := List (HalfPlaneData R)

/-- Exact closed convex set in `ℝ²` denoted by a list of half-planes. -/
@[expose] def ConvexRegionData.toSet (P : ConvexRegionData ℝ) : Set Pt :=
  ⋂ h ∈ P, h.toSet

@[simp] theorem convexRegionData_toSet_nil :
    ConvexRegionData.toSet ([] : ConvexRegionData ℝ) = Set.univ := by
  ext p; simp [ConvexRegionData.toSet]

/-- A planar polygonal domain given as an explicit finite list of convex polygonal regions. -/
abbrev PlanarRegionData (R : Type) := List (ConvexRegionData R)

/-- Exact point set in `ℝ²` denoted by a `PlanarRegionData ℝ`. -/
@[expose] def PlanarRegionData.toSet (D : PlanarRegionData ℝ) : Set Pt :=
  ⋃ P ∈ D, P.toSet

@[simp] theorem planarRegionData_toSet_nil :
    PlanarRegionData.toSet ([] : PlanarRegionData ℝ) = ∅ := by
  simp [PlanarRegionData.toSet]

@[simp] theorem planarRegionData_toSet_cons (P : ConvexRegionData ℝ) (D : PlanarRegionData ℝ) :
    PlanarRegionData.toSet (P :: D) = P.toSet ∪ D.toSet := by
  ext p; simp [PlanarRegionData.toSet]

/-- Concrete polymorphic representation of a double-wedge (two non-vertical lines + kind). -/
structure DoubleWedgeData (R : Type) where
  /-- Slope of the first bounding line. -/
  a₁ : R
  /-- Intercept of the first bounding line. -/
  b₁ : R
  /-- Slope of the second bounding line. -/
  a₂ : R
  /-- Intercept of the second bounding line. -/
  b₂ : R
  /-- Kind (bowtie or hourglass) of the double-wedge. -/
  kind : WedgeKind
  deriving DecidableEq

/-- Exact data extraction from a canonical `DoubleWedge`. -/
@[expose] def DoubleWedge.toData (d : DoubleWedge) : DoubleWedgeData ℝ :=
  ⟨d.line₁.slope, d.line₁.intercept, d.line₂.slope, d.line₂.intercept, d.kind⟩

@[simp] theorem DoubleWedge.toData_a₁ (d : DoubleWedge) : d.toData.a₁ = d.line₁.slope := rfl
@[simp] theorem DoubleWedge.toData_b₁ (d : DoubleWedge) : d.toData.b₁ = d.line₁.intercept := rfl
@[simp] theorem DoubleWedge.toData_a₂ (d : DoubleWedge) : d.toData.a₂ = d.line₂.slope := rfl
@[simp] theorem DoubleWedge.toData_b₂ (d : DoubleWedge) : d.toData.b₂ = d.line₂.intercept := rfl
@[simp] theorem DoubleWedge.toData_kind (d : DoubleWedge) : d.toData.kind = d.kind := rfl

/-- Concrete polymorphic representation of a line segment `[(px, py), (qx, qy)]`. -/
structure SegmentData (R : Type) where
  /-- X-coordinate of the first endpoint. -/
  px : R
  /-- Y-coordinate of the first endpoint. -/
  py : R
  /-- X-coordinate of the second endpoint. -/
  qx : R
  /-- Y-coordinate of the second endpoint. -/
  qy : R
  deriving DecidableEq

/-- Exact data extraction from a canonical `Segment2D`. -/
@[expose] def Segment2D.toData (s : Segment2D) : SegmentData ℝ :=
  ⟨s.p 0, s.p 1, s.q 0, s.q 1⟩

@[simp] theorem Segment2D.toData_px (s : Segment2D) : s.toData.px = s.p 0 := rfl
@[simp] theorem Segment2D.toData_py (s : Segment2D) : s.toData.py = s.p 1 := rfl
@[simp] theorem Segment2D.toData_qx (s : Segment2D) : s.toData.qx = s.q 0 := rfl
@[simp] theorem Segment2D.toData_qy (s : Segment2D) : s.toData.qy = s.q 1 := rfl

@[simp] theorem mem_convexRegionData_toSet {P : ConvexRegionData ℝ} {p : Pt} :
    p ∈ P.toSet ↔ ∀ h ∈ P, h.a * p 0 + h.b * p 1 ≤ h.c := by
  simp [ConvexRegionData.toSet, HalfPlaneData.toSet]

@[simp] theorem mem_planarRegionData_toSet {D : PlanarRegionData ℝ} {p : Pt} :
    p ∈ D.toSet ↔ ∃ P ∈ D, p ∈ P.toSet := by
  simp [PlanarRegionData.toSet]

/-! ### Davenport–Schinzel order-2 bound `DS(m, 2) ≤ 2m - 1` -/

/-- A list has no alternating `a, b, a, b` (`a ≠ b`) subsequence. -/
@[expose] def NoABAB {α : Type*} (L : List α) : Prop :=
  ∀ (i₁ i₂ i₃ i₄ : Fin L.length), i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
    L[i₁] = L[i₃] → L[i₂] = L[i₄] → L[i₁] = L[i₂]

/-- No adjacent equal elements in a list. -/
@[expose] def NoAdjDup {α : Type*} (L : List α) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < L.length), L[i] ≠ L[i + 1]

theorem noAdjDup_nil {α : Type*} : NoAdjDup ([] : List α) := by
  intro i hi; simp at hi

theorem noAdjDup_singleton {α : Type*} (a : α) : NoAdjDup [a] := by
  intro i hi; simp at hi

theorem noAdjDup_cons_cons_iff {α : Type*} (a b : α) (bs : List α) :
    NoAdjDup (a :: b :: bs) ↔ a ≠ b ∧ NoAdjDup (b :: bs) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi ↦ ?_⟩
    exact h (i + 1) (by simp at hi ⊢; omega)
  · rintro ⟨hab, htl⟩ i hi
    cases i with
    | zero => exact hab
    | succ k => exact htl k (by simp at hi ⊢; omega)

/-- Erase all occurrences of `x` and collapse any newly adjacent duplicate. -/
private def eraseCollapse {α : Type*} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: rest =>
    if a = x then eraseCollapse x rest
    else
      match eraseCollapse x rest with
      | [] => [a]
      | b :: bs => if a = b then b :: bs else a :: b :: bs

private theorem eraseCollapse_subset {α : Type*} [DecidableEq α] (x : α) (L : List α) :
    ∀ y ∈ eraseCollapse x L, y ∈ L ∧ y ≠ x := by
  induction L with
  | nil => simp [eraseCollapse]
  | cons a rest ih =>
    intro y hy
    simp only [eraseCollapse] at hy
    split_ifs at hy with hax
    · obtain ⟨h1, h2⟩ := ih y hy; exact ⟨List.mem_cons_of_mem a h1, h2⟩
    · cases hrc : eraseCollapse x rest with
      | nil =>
        rw [hrc] at hy; simp only [List.mem_singleton] at hy; subst hy
        exact ⟨List.mem_cons_self, hax⟩
      | cons b bs =>
        rw [hrc] at hy; dsimp only at hy
        split_ifs at hy with hab
        · obtain ⟨h1, h2⟩ := ih y (hrc ▸ hy); exact ⟨List.mem_cons_of_mem a h1, h2⟩
        · rw [List.mem_cons] at hy
          rcases hy with rfl | hrest
          · exact ⟨List.mem_cons_self, hax⟩
          · obtain ⟨h1, h2⟩ := ih y (hrc ▸ hrest); exact ⟨List.mem_cons_of_mem a h1, h2⟩

private theorem eraseCollapse_noAdjDup {α : Type*} [DecidableEq α] (x : α) (L : List α) :
    NoAdjDup (eraseCollapse x L) := by
  induction L with
  | nil => intro i hi; simp [eraseCollapse] at hi
  | cons a rest ih =>
    simp only [eraseCollapse]
    split_ifs with hax
    · exact ih
    · cases hrc : eraseCollapse x rest with
      | nil => intro i hi; simp at hi
      | cons b bs =>
        dsimp only
        split_ifs with hab
        · rw [hrc] at ih; exact ih
        · intro i hi
          cases i with
          | zero => exact hab
          | succ j =>
            rw [hrc] at ih
            exact ih j (by simpa using hi)

private theorem eraseCollapse_sublist {α : Type*} [DecidableEq α] (x : α) (L : List α) :
    (eraseCollapse x L).Sublist L := by
  induction L with
  | nil => simp [eraseCollapse]
  | cons a rest ih =>
    simp only [eraseCollapse]
    split_ifs with hax
    · exact ih.trans (List.sublist_cons_self a rest)
    · cases hrc : eraseCollapse x rest with
      | nil => exact List.Sublist.cons_cons a (List.nil_sublist rest)
      | cons b bs =>
        dsimp only
        split_ifs with hab
        · rw [hrc] at ih; exact ih.trans (List.sublist_cons_self a rest)
        · rw [hrc] at ih; exact List.Sublist.cons_cons a ih

private theorem sublist_exists_strictMono {α : Type*} {L₁ L₂ : List α} (hsub : L₁.Sublist L₂) :
    ∃ f : Fin L₁.length → Fin L₂.length, StrictMono f ∧ ∀ i, L₁[i] = L₂[f i] := by
  induction hsub with
  | slnil => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons a _ ih =>
    obtain ⟨f, hmono, heq⟩ := ih
    refine ⟨fun i ↦ (f i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.2 (hmono hij), fun i ↦ ?_⟩
    simpa using heq i
  | cons_cons a _ ih =>
    obtain ⟨f, hmono, heq⟩ := ih
    refine ⟨fun i ↦ i.cases 0 (fun j ↦ (f j).succ), ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun hij ↦ by simp at hij) (fun j' _ ↦ Fin.succ_pos _) j
      · refine Fin.cases (fun hij ↦ by simp at hij) (fun j' hij ↦ ?_) j
        exact Fin.succ_lt_succ_iff.2 (hmono (Fin.succ_lt_succ_iff.1 hij))
    · intro i
      refine Fin.cases rfl (fun i' ↦ ?_) i
      simpa using heq i'

private theorem noABAB_of_sublist {α : Type*} {L₁ L₂ : List α} (hsub : L₁.Sublist L₂)
    (h : NoABAB L₂) : NoABAB L₁ := by
  obtain ⟨f, hmono, heq⟩ := sublist_exists_strictMono hsub
  intro i₁ i₂ i₃ i₄ h12 h23 h34 h13 h24
  rw [heq i₁, heq i₂]
  exact h (f i₁) (f i₂) (f i₃) (f i₄) (hmono h12) (hmono h23) (hmono h34)
    (by rw [← heq i₁, ← heq i₃, h13]) (by rw [← heq i₂, ← heq i₄, h24])

/-- Deleting a unique occurrence of `x` from a `NoAdjDup` list shortens it by at most `2`. -/
private theorem eraseCollapse_length_of_count_one {α : Type*} [DecidableEq α] (x : α)
    (L : List α) (hadj : NoAdjDup L) (hcnt : L.count x = 1) :
    L.length ≤ (eraseCollapse x L).length + 2 := by
  have hnot_mem_collapse : ∀ M : List α, x ∉ M → NoAdjDup M → eraseCollapse x M = M := by
    intro M hnm hM
    induction M with
    | nil => rfl
    | cons a rest ih =>
      have hax : a ≠ x := fun h ↦ hnm (h ▸ List.mem_cons_self)
      have hnm' : x ∉ rest := fun h ↦ hnm (List.mem_cons_of_mem a h)
      have hM' : NoAdjDup rest := fun i hi ↦ hM (i + 1) (by simpa using hi)
      have hrec := ih hnm' hM'
      simp only [eraseCollapse, hax, ↓reduceIte, hrec]
      cases rest with
      | nil => rfl
      | cons b bs =>
        have hab : a ≠ b := hM 0 (by simp)
        simp [hab]
  induction L with
  | nil => simp at hcnt
  | cons a rest ih =>
    have hrest_adj : NoAdjDup rest := fun i hi ↦ hadj (i + 1) (by simpa using hi)
    by_cases hax : a = x
    · subst hax
      have hcnt0 : rest.count a = 0 := by
        simp only [List.count_cons_self] at hcnt; omega
      have hnm : a ∉ rest := List.count_eq_zero.1 hcnt0
      simp only [eraseCollapse, ↓reduceIte, hnot_mem_collapse rest hnm hrest_adj, List.length_cons]
      omega
    · have hcnt' : rest.count x = 1 := by
        have hbeq : (a == x) = false := beq_false_of_ne hax
        simp only [List.count_cons, hbeq, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
        exact hcnt
      have ih' := ih hrest_adj hcnt'
      simp only [eraseCollapse, hax, ↓reduceIte]
      cases hrc : eraseCollapse x rest with
      | nil => rw [hrc] at ih'; simp at ih' ⊢; omega
      | cons b bs =>
        rw [hrc] at ih'; dsimp only
        split_ifs with hab
        · -- `a = b`: this happens only when `a` was immediately followed by `x` and then `b = a`,
          -- which means `rest = x :: b :: ...` so `rest` has NO other `x`, giving length + 2!
          -- Wait: in general `rest` had `a` at index 0 of `eraseCollapse`, so `rest = x :: rest'`!
          cases rest with
          | nil => simp [eraseCollapse] at hrc
          | cons c cs =>
            by_cases hcx : c = x
            · subst hcx
              have hcs0 : cs.count c = 0 := by simp only [List.count_cons_self] at hcnt'; omega
              have hcs_adj : NoAdjDup cs := fun i hi ↦ hrest_adj (i + 1) (by simpa using hi)
              have hcs_eq : eraseCollapse c cs = cs :=
                hnot_mem_collapse cs (List.count_eq_zero.1 hcs0) hcs_adj
              simp only [eraseCollapse, ↓reduceIte, hcs_eq] at hrc
              rw [hrc]
              simp only [List.length_cons]; omega
            · exfalso
              have hcs_eq : (eraseCollapse x (c :: cs)).head? = some c := by
                simp only [eraseCollapse, hcx, ↓reduceIte]
                cases eraseCollapse x cs with
                | nil => rfl
                | cons d ds => dsimp only; split_ifs with hcd <;> simp [hcd]
              rw [hrc] at hcs_eq
              simp only [List.head?_cons, Option.some.injEq] at hcs_eq
              have hac : a ≠ c := hadj 0 (by simp)
              exact hac (hab.trans hcs_eq)
        · simp only [List.length_cons] at ih' ⊢; omega

/-- Every nonempty `NoAdjDup` + `NoABAB` list contains some element occurring exactly once. -/
private theorem exists_count_one_of_noABAB {α : Type*} [DecidableEq α] (L : List α)
    (hne : L ≠ []) (hadj : NoAdjDup L) (hno : NoABAB L) :
    ∃ x ∈ L, L.count x = 1 := by
  by_contra hnone
  push Not at hnone
  -- Every x ∈ L occurs at least twice, so has distinct first and last indices `first x < last x`.
  have hge2 : ∀ x ∈ L, 2 ≤ L.count x := by
    intro x hx
    have hpos : 0 < L.count x := List.count_pos_iff.2 hx
    have hne1 := hnone x hx
    omega
  have hpair_idx : ∀ x ∈ L, ∃ i j : Fin L.length, i < j ∧ L[i] = x ∧ L[j] = x ∧
      ∀ k : Fin L.length, L[k] = x → i ≤ k ∧ k ≤ j := by
    intro x hx
    let S : Finset (Fin L.length) := Finset.univ.filter fun i ↦ L[i] = x
    have hScard : 2 ≤ S.card := by
      have hcnt : L.count x = S.card := by
        rw [List.count_eq_length_filter]
        have hlen : (L.filter (· == x)).length =
            ((List.finRange L.length).filter fun i ↦ (L[i] == x)).length := by
          have h1 : L = (List.finRange L.length).map fun i ↦ L[i] := by
            refine (List.ofFn_getElem (xs := L)).symm.trans ?_
            rw [List.ofFn_eq_map]; rfl
          conv_lhs => rw [h1, List.filter_map, List.length_map]
          rfl
        rw [hlen, ← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
        congr 1; ext i; simp [S]
      linarith [hge2 x hx]
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    let i := S.min' hSne
    let j := S.max' hSne
    have hiS : i ∈ S := Finset.min'_mem S hSne
    have hjS : j ∈ S := Finset.max'_mem S hSne
    have hij : i < j := by
      have hle : i ≤ j := Finset.min'_le S j hjS
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hsub : S ⊆ {i} := fun k hk ↦ Finset.mem_singleton.2
        (le_antisymm ((Finset.le_max' S k hk).trans heq.symm.le) (Finset.min'_le S k hk))
      have := Finset.card_le_card hsub; simp at this; omega
    exact ⟨i, j, hij, (Finset.mem_filter.1 hiS).2, (Finset.mem_filter.1 hjS).2, fun k hk ↦
      ⟨Finset.min'_le S k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩),
       Finset.le_max' S k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)⟩⟩
  -- Pick `x ∈ L` minimizing span `j.val - i.val`!
  let span : α → ℕ := fun x ↦
    if hx : x ∈ L then
      let S := Finset.univ.filter fun i : Fin L.length ↦ L[i] = x
      if hS : S.Nonempty then (S.max' hS).val - (S.min' hS).val else L.length
    else L.length
  have hLne : L.toFinset.Nonempty := by
    cases L with
    | nil => contradiction
    | cons a _ => exact ⟨a, by simp⟩
  obtain ⟨x, hxF, hxmin⟩ := Finset.exists_min_image L.toFinset span hLne
  have hx : x ∈ L := List.mem_toFinset.1 hxF
  obtain ⟨ix, jx, hix_lt, hLix, hLjx, hx_bounds⟩ := hpair_idx x hx
  -- By `NoAdjDup`, `ix.val + 1 < jx.val`, so there is `m` with `ix < m < jx` and `y = L[m] ≠ x`!
  have hgap : ix.val + 1 < jx.val := by
    have hne_adj : ix.val + 1 ≠ jx.val := by
      intro heq
      have h1 : L[ix.val] ≠ L[ix.val + 1] := hadj ix.val (by omega)
      have h2 : L[ix.val + 1] = L[jx] := by congr 1
      exact h1 (by rw [← h2] at hLjx; exact hLix.trans hLjx.symm)
    have : ix.val < jx.val := hix_lt
    omega
  let m : Fin L.length := ⟨ix.val + 1, by omega⟩
  let y : α := L[m]
  have hy : y ∈ L := List.getElem_mem m.isLt
  have hyx : y ≠ x := by
    intro heq
    exact hadj ix.val (by omega) (hLix.trans heq.symm)
  obtain ⟨iy, jy, hiy_lt, hLiy, hLjy, hy_bounds⟩ := hpair_idx y hy
  have hiy_le_m : iy ≤ m := (hy_bounds m rfl).1
  have hm_le_jy : m ≤ jy := (hy_bounds m rfl).2
  -- Show `ix < iy` and `jy < jx` using `NoABAB`!
  have hix_lt_iy : ix < iy := by
    by_contra hle; push Not at hle
    have hiy_lt_ix : iy < ix := lt_of_le_of_ne hle fun heq ↦ hyx (hLiy.symm.trans (heq ▸ hLix))
    have hneq_jy : jy ≠ jx := fun heq ↦ hyx (hLjy.symm.trans (heq ▸ hLjx))
    rcases lt_or_gt_of_ne hneq_jy with hlt | hgt
    · have hix_lt_jy : ix < jy := lt_of_lt_of_le (show ix < m from Nat.lt_succ_self _) hm_le_jy
      have heq := hno iy ix jy jx hiy_lt_ix hix_lt_jy hlt (hLiy.trans hLjy.symm)
        (hLix.trans hLjx.symm)
      exact hyx (hLiy.symm.trans (heq.trans hLix))
    · have hix_lt_m : ix < m := Nat.lt_succ_self _
      have hm_lt_jx : m < jx := hgap
      have heq := hno ix m jx jy hix_lt_m hm_lt_jx hgt (hLix.trans hLjx.symm) hLjy.symm
      exact hyx.symm (hLix.symm.trans heq)
  have hjy_lt_jx : jy < jx := by
    by_contra hle; push Not at hle
    have hjx_lt_jy : jx < jy := lt_of_le_of_ne hle fun heq ↦ hyx (hLjy.symm.trans (heq ▸ hLjx))
    have hix_lt_m : ix < m := Nat.lt_succ_self _
    have hm_lt_jx : m < jx := hgap
    have heq := hno ix m jx jy hix_lt_m hm_lt_jx hjx_lt_jy (hLix.trans hLjx.symm) hLjy.symm
    exact hyx.symm (hLix.symm.trans heq)
  have hspan_eq : ∀ (z : α) (hz : z ∈ L) (iz jz : Fin L.length),
      L[iz] = z → L[jz] = z → (∀ k : Fin L.length, L[k] = z → iz ≤ k ∧ k ≤ jz) →
      span z = jz.val - iz.val := by
    intro z hz iz jz hiz hjz hzb
    simp only [span, hz, ↓reduceDIte]
    set S := Finset.univ.filter fun i : Fin L.length ↦ L[i] = z
    have hSne : S.Nonempty := ⟨iz, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiz⟩⟩
    simp only [hSne, ↓reduceDIte]
    have hmin : S.min' hSne = iz := le_antisymm
      (Finset.min'_le S iz (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiz⟩))
      ((hzb _ (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2).1)
    have hmax : S.max' hSne = jz := le_antisymm
      ((hzb _ (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2).2)
      (Finset.le_max' S jz (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjz⟩))
    rw [hmin, hmax]
  have hle_span := hxmin y (List.mem_toFinset.2 hy)
  rw [hspan_eq x hx ix jx hLix hLjx hx_bounds, hspan_eq y hy iy jy hLiy hLjy hy_bounds] at hle_span
  have h1 : ix.val < iy.val := hix_lt_iy
  have h2 : jy.val < jx.val := hjy_lt_jx
  have h3 : iy.val < jy.val := hiy_lt
  omega

/-- **Davenport–Schinzel order-2 bound (`DS(m, 2) ≤ 2m - 1`)**:
any list over at most `m` distinct symbols with no adjacent duplicates and no alternating
`a, b, a, b` (`a ≠ b`) subsequence has length at most `2 * m - 1`. -/
theorem ds2_length_le {α : Type*} [DecidableEq α] (L : List α)
    (hadj : NoAdjDup L) (hno : NoABAB L) :
    L.length ≤ 2 * L.toFinset.card - 1 := by
  suffices h : ∀ m : ℕ, ∀ M : List α, M.toFinset.card = m → NoAdjDup M → NoABAB M →
      M.length ≤ 2 * m - 1 from h L.toFinset.card L rfl hadj hno
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M hcard hM_adj hM_no
    cases m with
    | zero =>
      have hnil : M = [] := by
        cases M with
        | nil => rfl
        | cons a rest =>
          have : 0 < (a :: rest).toFinset.card := Finset.card_pos.2 ⟨a, by simp⟩
          omega
      simp [hnil]
    | succ m' =>
      by_cases hne : M = []
      · simp [hne]
      · cases m' with
        | zero =>
          -- `M.toFinset.card = 1` and `NoAdjDup M` implies `M.length ≤ 1`!
          match M with
          | [] => simp
          | [_] => simp
          | a :: b :: rest =>
            exfalso
            have hab : a ≠ b := hM_adj 0 (by simp)
            have hsub : ({a, b} : Finset α) ⊆ (a :: b :: rest).toFinset := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp
            have hc2 : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
            have := Finset.card_le_card hsub
            omega
        | succ m'' =>
          obtain ⟨x, hxM, hcnt1⟩ := exists_count_one_of_noABAB M hne hM_adj hM_no
          let M' := eraseCollapse x M
          have hsub : M'.toFinset ⊆ M.toFinset.erase x := by
            intro y hy
            obtain ⟨h1, h2⟩ := eraseCollapse_subset x M y (List.mem_toFinset.1 hy)
            exact Finset.mem_erase.2 ⟨h2, List.mem_toFinset.2 h1⟩
          have hcard_lt : M'.toFinset.card < m'' + 2 := by
            have hxF : x ∈ M.toFinset := List.mem_toFinset.2 hxM
            have he := Finset.card_erase_of_mem hxF
            have hc := Finset.card_le_card hsub
            omega
          have hlen' : M'.length ≤ 2 * M'.toFinset.card - 1 :=
            ih M'.toFinset.card hcard_lt M' rfl (eraseCollapse_noAdjDup x M)
              (noABAB_of_sublist (eraseCollapse_sublist x M) hM_no)
          have hdel : M.length ≤ M'.length + 2 :=
            eraseCollapse_length_of_count_one x M hM_adj hcnt1
          omega

/-! ### Divide-and-conquer `O(n log n)` recurrence lemma -/

/-- Standard divide-and-conquer bound: if `T(n) ≤ T(⌈n/2⌉) + T(⌊n/2⌋) + A * n + B` for `n ≥ 2`,
then `T(n) ≤ (A + B) * n * ⌈log₂ n⌉ + T 1 * n + T 0`. -/
theorem divConq_linear_bound (T : ℕ → ℕ) (A B : ℕ)
    (hstep : ∀ n : ℕ, 2 ≤ n → T n ≤ T ((n + 1) / 2) + T (n / 2) + A * n + B) :
    ∀ n : ℕ, T n ≤ (A + B) * (n * Nat.clog 2 n) + T 1 * n + T 0 := by
  have hpos : ∀ n : ℕ, 1 ≤ n → T n ≤ (A + B) * (n * Nat.clog 2 n) + T 1 * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | k
      · omega
      · simp
      · have hceil : Nat.clog 2 ((k + 3) / 2) + 1 ≤ Nat.clog 2 (k + 2) :=
          (Nat.clog_of_one_lt Nat.one_lt_two (by omega : 2 ≤ k + 2)).symm.le
        have h1 := ih ((k + 3) / 2) (by omega) (by omega)
        have h2 := ih ((k + 2) / 2) (by omega) (by omega)
        have hlog2 : Nat.clog 2 ((k + 2) / 2) + 1 ≤ Nat.clog 2 (k + 2) :=
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans hceil
        have hm1 : (k + 3) / 2 * Nat.clog 2 ((k + 3) / 2) + (k + 3) / 2 ≤
            (k + 3) / 2 * Nat.clog 2 (k + 2) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hceil
        have hm2 : (k + 2) / 2 * Nat.clog 2 ((k + 2) / 2) + (k + 2) / 2 ≤
            (k + 2) / 2 * Nat.clog 2 (k + 2) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlog2
        have hsum_half : (k + 3) / 2 + (k + 2) / 2 = k + 2 := by omega
        have hmul_sum : (k + 3) / 2 * Nat.clog 2 (k + 2) + (k + 2) / 2 * Nat.clog 2 (k + 2) =
            (k + 2) * Nat.clog 2 (k + 2) := by
          rw [← Nat.add_mul, hsum_half]
        have hs := hstep (k + 2) (by omega)
        have hB_le : A * (k + 2) + B ≤ (A + B) * (k + 2) := by
          rw [Nat.add_mul]; nlinarith
        have hstep1 : (k + 3) / 2 * Nat.clog 2 ((k + 3) / 2) +
            (k + 2) / 2 * Nat.clog 2 ((k + 2) / 2) + (k + 2) ≤
            (k + 2) * Nat.clog 2 (k + 2) := by omega
        have hlog_tot : (A + B) * ((k + 3) / 2 * Nat.clog 2 ((k + 3) / 2)) +
            (A + B) * ((k + 2) / 2 * Nat.clog 2 ((k + 2) / 2)) + (A + B) * (k + 2) ≤
            (A + B) * ((k + 2) * Nat.clog 2 (k + 2)) := by
          calc (A + B) * ((k + 3) / 2 * Nat.clog 2 ((k + 3) / 2)) +
                (A + B) * ((k + 2) / 2 * Nat.clog 2 ((k + 2) / 2)) + (A + B) * (k + 2)
              = (A + B) * ((k + 3) / 2 * Nat.clog 2 ((k + 3) / 2) +
                  (k + 2) / 2 * Nat.clog 2 ((k + 2) / 2) + (k + 2)) := by ring
            _ ≤ (A + B) * ((k + 2) * Nat.clog 2 (k + 2)) := Nat.mul_le_mul_left _ hstep1
        have ht1_sum : T 1 * ((k + 3) / 2) + T 1 * ((k + 2) / 2) = T 1 * (k + 2) := by
          rw [← Nat.mul_add, hsum_half]
        have hk2 : k + 1 + 1 = k + 2 := rfl
        have hk3 : k + 2 + 1 = k + 3 := rfl
        rw [hk2]
        rw [hk3] at hs
        omega
  intro n
  cases n with
  | zero => simp
  | succ k => exact (hpos (k + 1) (by omega)).trans (Nat.le_add_right _ _)

end Papers.arxiv_2604_23330
