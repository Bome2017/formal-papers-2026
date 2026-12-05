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

public import Papers.arxiv_2604_23330.GeomAlgoBase
public import Papers.arxiv_2604_23330.ZoneTheorem
public import Papers.arxiv_2604_23330.ArrBBox

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core DCEL Data Structures, Bounding Box, and Convex Polygon Geometry

This module defines the Doubly-Connected Edge List (`LineArrDCEL`) and convex-geometric invariants
for the incremental `O(n²)` planar line-arrangement construction of Section 4.2
(`sec:algoHourglass`, `main.tex:423-451`) of `arXiv:2604.23330`:

* `LineData R`, `EdgeSupport`, `HalfEdge R`, `LineArrDCEL R`: concrete polymorphic DCEL data
  structure over opaque scalar type `R`.
* `computeBBoxM`: `O(m²)` algorithm computing a strict bounding box `[-XM, XM] × [-YM, YM]`
  containing all pairwise intersections of `m` non-vertical lines (`BBoxValid`).
* `initBoxDCEL` and `ValidDCEL`: initial box DCEL and full arrangement invariant.
* `sum_zone_deg_le` and `sum_all_deg_le`: direct bridge from `ValidDCEL` face degrees to the 2D
  Zone Theorem (`zone_facet_sum_le`) and global complexity bound (`arr_facet_sum_le`).
* `det2`, `det2_shift_eq`, `cw_vertex_cot_strictMono`, `cw_vertex_stop_enters`,
  `face_centroid_mem_open`: exact algebraic convex-polygon tools for `LineArrDCEL.lean` and
  `AlgoGeneral.lean`.

## Main definitions

* `LineData`, `EdgeSupport`, `HalfEdge`, `LineArrDCEL`: polymorphic DCEL representation.
* `computeBBoxM`, `initBoxDCEL`: bounding-box computation and initial 1-face box DCEL.
* `FaceValid`, `ValidDCEL`: geometric, topological, and twin invariants of a clipped line
  arrangement.

## Main results

* `eval_computeBBoxM`, `countQueries_computeBBoxM_le`: `BBoxValid` correctness and `O(m²)` bound.
* `validDCEL_init`: base-case DCEL invariant for `0` lines.
* `sum_zone_deg_le`, `sum_all_deg_le`: `O(k)` zone degree sum and `O(k²)` total degree sum.
* `cw_vertex_cot_strictMono`, `cw_vertex_stop_enters`: algebraic correctness of clockwise vertex
  rotation around concurrent vertices.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Polymorphic DCEL types and bounding-box computation -/

/-- Polymorphic data for a non-vertical line `y = slope * x + intercept`. -/
structure LineData (R : Type) where
  /-- Slope `a` of the line `y = a * x + b`. -/
  slope : R
  /-- Intercept `b` of the line `y = a * x + b`. -/
  intercept : R
  deriving DecidableEq

/-- Extract `LineData ℝ` from a canonical `NonVerticalLine`. -/
@[expose] def NonVerticalLine.toData (ℓ : NonVerticalLine) : LineData ℝ :=
  ⟨ℓ.slope, ℓ.intercept⟩

@[simp] theorem NonVerticalLine.toData_slope (ℓ : NonVerticalLine) :
    ℓ.toData.slope = ℓ.slope := rfl
@[simp] theorem NonVerticalLine.toData_intercept (ℓ : NonVerticalLine) :
    ℓ.toData.intercept = ℓ.intercept := rfl

/-- Supporting line of a DCEL half-edge: one of the 4 bounding-box walls or an arrangement line. -/
inductive EdgeSupport where
  | boxLeft
  | boxBottom
  | boxRight
  | boxTop
  | arrLine (idx : ℕ)
  deriving DecidableEq, Inhabited

/-- Whether a support is one of the 4 bounding-box walls. -/
@[expose] def EdgeSupport.isBox : EdgeSupport → Bool
  | .arrLine _ => false
  | _ => true

@[simp] theorem EdgeSupport.isBox_boxLeft : EdgeSupport.boxLeft.isBox = true := rfl
@[simp] theorem EdgeSupport.isBox_boxBottom : EdgeSupport.boxBottom.isBox = true := rfl
@[simp] theorem EdgeSupport.isBox_boxRight : EdgeSupport.boxRight.isBox = true := rfl
@[simp] theorem EdgeSupport.isBox_boxTop : EdgeSupport.boxTop.isBox = true := rfl
@[simp] theorem EdgeSupport.isBox_arrLine (i : ℕ) : (EdgeSupport.arrLine i).isBox = false := rfl

/-- A directed half-edge in the planar line-arrangement DCEL (`main.tex:427-432`). -/
structure HalfEdge (R : Type) where
  /-- X-coordinate of the half-edge origin vertex. -/
  origX : R
  /-- Y-coordinate of the half-edge origin vertex. -/
  origY : R
  /-- X-coordinate of the half-edge destination vertex. -/
  dstX : R
  /-- Y-coordinate of the half-edge destination vertex. -/
  dstY : R
  /-- Supporting bounding-box wall or arrangement line. -/
  supp : EdgeSupport
  /-- `true` iff the incident face satisfies `suppLine.eval > 0`; `false` iff `< 0`. -/
  sign : Bool
  /-- Optional index of the opposite twin half-edge (`none` on the outer box boundary). -/
  twin : Option ℕ
  /-- Index of the incident face to the left of this half-edge. -/
  face : ℕ

instance {R : Type} [Inhabited R] : Inhabited (HalfEdge R) :=
  ⟨⟨default, default, default, default, .boxLeft, true, none, 0⟩⟩

/-- Doubly-Connected Edge List storing a line arrangement clipped to `[-xm, xm] × [-ym, ym]`. -/
structure LineArrDCEL (R : Type) where
  /-- Horizontal half-width `xm` of the clipping box `[-xm, xm] × [-ym, ym]`. -/
  xm : R
  /-- Vertical half-height `ym` of the clipping box `[-xm, xm] × [-ym, ym]`. -/
  ym : R
  /-- Array of all directed half-edges in the arrangement. -/
  hedges : Array (HalfEdge R)
  /-- Array mapping each face ID to its cyclic boundary list of half-edge IDs. -/
  faces : Array (List ℕ)
  /-- Half-edge IDs along the left bounding wall `x = -xm`. -/
  leftEdges : List ℕ

/-- Origin endpoint of a real half-edge as a planar point `Pt`. -/
@[expose] def HalfEdge.origPt (e : HalfEdge ℝ) : Pt := mkPt e.origX e.origY

theorem HalfEdge.origPt_eq (e : HalfEdge ℝ) : e.origPt = mkPt e.origX e.origY := rfl
@[simp] theorem HalfEdge.origPt_coord0 (e : HalfEdge ℝ) : e.origPt 0 = e.origX := mkPt_zero _ _
@[simp] theorem HalfEdge.origPt_coord1 (e : HalfEdge ℝ) : e.origPt 1 = e.origY := mkPt_one _ _

/-- Destination endpoint of a real half-edge as a planar point `Pt`. -/
@[expose] def HalfEdge.dstPt (e : HalfEdge ℝ) : Pt := mkPt e.dstX e.dstY

theorem HalfEdge.dstPt_eq (e : HalfEdge ℝ) : e.dstPt = mkPt e.dstX e.dstY := rfl
@[simp] theorem HalfEdge.dstPt_coord0 (e : HalfEdge ℝ) : e.dstPt 0 = e.dstX := mkPt_zero _ _
@[simp] theorem HalfEdge.dstPt_coord1 (e : HalfEdge ℝ) : e.dstPt 1 = e.dstY := mkPt_one _ _

/-- Midpoint `(orig + dst) / 2` of a real half-edge. -/
@[expose] noncomputable def HalfEdge.midPt (e : HalfEdge ℝ) : Pt :=
  mkPt ((e.origX + e.dstX) / 2) ((e.origY + e.dstY) / 2)

theorem HalfEdge.midPt_eq (e : HalfEdge ℝ) :
    e.midPt = mkPt ((e.origX + e.dstX) / 2) ((e.origY + e.dstY) / 2) := rfl
@[simp] theorem HalfEdge.midPt_coord0 (e : HalfEdge ℝ) :
    e.midPt 0 = (e.origX + e.dstX) / 2 := mkPt_zero _ _
@[simp] theorem HalfEdge.midPt_coord1 (e : HalfEdge ℝ) :
    e.midPt 1 = (e.origY + e.dstY) / 2 := mkPt_one _ _

/-- 2D determinant (signed cross product) `u_x v_y - u_y v_x`. -/
@[expose] def det2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

theorem det2_coords (u v : Pt) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- Exact shift identity `det2 (u - q) (v - q) = det2 (v - u) (q - u)`. -/
theorem det2_shift_eq (u v q : Pt) : det2 (u - q) (v - q) = det2 (v - u) (q - u) := by
  simp only [det2, PiLp.sub_apply]; ring

/-- Helper: compute maximum `|(l2.b - l1.b) / (l1.a - l2.a)|` against one line `l1`. -/
private def maxCrossOneM {R : Type} (l1 : LineData R) (acc : R) : List (LineData R) → GeomM R R
  | [] => pure acc
  | l2 :: rest => do
    let _ ← gTick
    let same ← gEq l1.slope l2.slope
    if same then
      maxCrossOneM l1 acc rest
    else
      let num ← gSub l2.intercept l1.intercept
      let den ← gSub l1.slope l2.slope
      let x ← gDiv num den
      let ax ← gAbs x
      let acc' ← gMax acc ax
      maxCrossOneM l1 acc' rest

private theorem eval_maxCrossOneM (l1 : NonVerticalLine) (acc : ℝ) (Ls : List NonVerticalLine) :
    acc ≤ (maxCrossOneM l1.toData acc (Ls.map NonVerticalLine.toData)).eval realGeomOracle ∧
    ∀ l2 ∈ Ls, l1.slope ≠ l2.slope →
      |(l2.intercept - l1.intercept) / (l1.slope - l2.slope)| ≤
        (maxCrossOneM l1.toData acc (Ls.map NonVerticalLine.toData)).eval realGeomOracle := by
  induction Ls generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons l2 rest ih =>
    simp only [List.map_cons, maxCrossOneM, eval_bind, NonVerticalLine.toData]
    by_cases hs : l1.slope = l2.slope
    · have ht : (gEq l1.slope l2.slope).eval realGeomOracle = true :=
        (eval_gEq_eq_true _ _).2 hs
      rw [ht]; simp only [↓reduceIte]
      obtain ⟨hacc, hrest⟩ := ih acc
      refine ⟨hacc, fun l hmem hne ↦ ?_⟩
      rcases List.mem_cons.1 hmem with rfl | hr
      · exact absurd hs hne
      · exact hrest l hr hne
    · have hf : (gEq l1.slope l2.slope).eval realGeomOracle = false :=
        (eval_gEq_eq_false _ _).2 hs
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_gSub, eval_gDiv,
        eval_gAbs, eval_gMax]
      obtain ⟨hacc, hrest⟩ := ih (max acc |(l2.intercept - l1.intercept) / (l1.slope - l2.slope)|)
      refine ⟨(le_max_left _ _).trans hacc, fun l hmem hne ↦ ?_⟩
      rcases List.mem_cons.1 hmem with rfl | hr
      · exact (le_max_right _ _).trans hacc
      · exact hrest l hr hne

private theorem countQueries_maxCrossOneM_le (l1 : LineData ℝ) (acc : ℝ) (Ls : List (LineData ℝ)) :
    (maxCrossOneM l1 acc Ls).countQueries realGeomOracle ≤ 9 * Ls.length := by
  induction Ls generalizing acc with
  | nil => simp [maxCrossOneM]
  | cons l2 rest ih =>
    simp only [maxCrossOneM, countQueries_bind, countQueries_gTick, countQueries_gEq,
      List.length_cons]
    by_cases hs : l1.slope = l2.slope
    · have ht : (gEq l1.slope l2.slope).eval realGeomOracle = true :=
        (eval_gEq_eq_true _ _).2 hs
      rw [ht]; simp only [↓reduceIte]; have := ih acc; omega
    · have hf : (gEq l1.slope l2.slope).eval realGeomOracle = false :=
        (eval_gEq_eq_false _ _).2 hs
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_gSub,
        countQueries_gDiv, countQueries_gMax, eval_gSub, eval_gDiv, eval_gAbs, eval_gMax]
      have h1 := countQueries_gAbs_le ((l2.intercept - l1.intercept) / (l1.slope - l2.slope))
      have h2 := ih (max acc |(l2.intercept - l1.intercept) / (l1.slope - l2.slope)|)
      omega

private def maxCrossAllM {R : Type} (all : List (LineData R)) (acc : R) :
    List (LineData R) → GeomM R R
  | [] => pure acc
  | l1 :: rest => do
    let _ ← gTick
    let acc' ← maxCrossOneM l1 acc all
    maxCrossAllM all acc' rest

private theorem eval_maxCrossAllM (all : List NonVerticalLine) (acc : ℝ)
    (Ls : List NonVerticalLine) :
    acc ≤ (maxCrossAllM (all.map NonVerticalLine.toData) acc
        (Ls.map NonVerticalLine.toData)).eval realGeomOracle ∧
    ∀ l1 ∈ Ls, ∀ l2 ∈ all, l1.slope ≠ l2.slope →
      |(l2.intercept - l1.intercept) / (l1.slope - l2.slope)| ≤
        (maxCrossAllM (all.map NonVerticalLine.toData) acc
          (Ls.map NonVerticalLine.toData)).eval realGeomOracle := by
  induction Ls generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons l1 rest ih =>
    simp only [List.map_cons, maxCrossAllM, eval_bind]
    set acc' := (maxCrossOneM l1.toData acc (all.map NonVerticalLine.toData)).eval realGeomOracle
    obtain ⟨h1_le, h1_all⟩ := eval_maxCrossOneM l1 acc all
    obtain ⟨h2_le, h2_all⟩ := ih acc'
    refine ⟨h1_le.trans h2_le, fun l hmem l2 hl2 hne ↦ ?_⟩
    rcases List.mem_cons.1 hmem with rfl | hr
    · exact (h1_all l2 hl2 hne).trans h2_le
    · exact h2_all l hr l2 hl2 hne

private theorem countQueries_maxCrossAllM_le (all : List (LineData ℝ)) (acc : ℝ)
    (Ls : List (LineData ℝ)) :
    (maxCrossAllM all acc Ls).countQueries realGeomOracle ≤ Ls.length * (9 * all.length + 1) := by
  induction Ls generalizing acc with
  | nil => simp [maxCrossAllM]
  | cons l1 rest ih =>
    simp only [maxCrossAllM, countQueries_bind, countQueries_gTick, List.length_cons]
    have h1 := countQueries_maxCrossOneM_le l1 acc all
    have h2 := ih ((maxCrossOneM l1 acc all).eval realGeomOracle)
    nlinarith

private def maxWallYM {R : Type} (xm acc : R) : List (LineData R) → GeomM R R
  | [] => pure acc
  | l :: rest => do
    let _ ← gTick
    let aa ← gAbs l.slope
    let prod ← gMul aa xm
    let ab ← gAbs l.intercept
    let sum ← gAdd prod ab
    let acc' ← gMax acc sum
    maxWallYM xm acc' rest

private theorem eval_maxWallYM (xm acc : ℝ) (Ls : List NonVerticalLine) :
    acc ≤ (maxWallYM xm acc (Ls.map NonVerticalLine.toData)).eval realGeomOracle ∧
    ∀ l ∈ Ls, |l.slope| * xm + |l.intercept| ≤
      (maxWallYM xm acc (Ls.map NonVerticalLine.toData)).eval realGeomOracle := by
  induction Ls generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons l rest ih =>
    simp only [List.map_cons, maxWallYM, eval_bind, eval_gAbs, eval_gMul, eval_gAdd, eval_gMax,
      NonVerticalLine.toData]
    obtain ⟨h1, h2⟩ := ih (max acc (|l.slope| * xm + |l.intercept|))
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hr
    · exact (le_max_right _ _).trans h1
    · exact h2 x hr

private theorem countQueries_maxWallYM_le (xm acc : ℝ) (Ls : List (LineData ℝ)) :
    (maxWallYM xm acc Ls).countQueries realGeomOracle ≤ 10 * Ls.length := by
  induction Ls generalizing acc with
  | nil => simp [maxWallYM]
  | cons l rest ih =>
    simp only [maxWallYM, countQueries_bind, countQueries_gTick, countQueries_gMul,
      countQueries_gAdd, countQueries_gMax, eval_gAbs, eval_gMul, eval_gAdd, eval_gMax,
      List.length_cons]
    have h1 := countQueries_gAbs_le l.slope
    have h2 := countQueries_gAbs_le l.intercept
    have h3 := ih (max acc (|l.slope| * xm + |l.intercept|))
    omega

/-- Compute a strict bounding box `(xm, ym)` in `O(m²)` geometric operations. -/
def computeBBoxM {R : Type} (lines : List (LineData R)) : GeomM R (R × R) := do
  let z ← gConst 0
  let one ← gConst 1
  let maxX ← maxCrossAllM lines z lines
  let xm ← gAdd maxX one
  let maxY ← maxWallYM xm z lines
  let ym ← gAdd maxY one
  pure (xm, ym)

theorem eval_computeBBoxM (Ls : List NonVerticalLine) :
    let res := (computeBBoxM (Ls.map NonVerticalLine.toData)).eval realGeomOracle
    BBoxValid Ls res.1 res.2 := by
  simp only [computeBBoxM, eval_bind, eval_gConst, Rat.cast_zero, Rat.cast_one, eval_gAdd,
    eval_pure]
  obtain ⟨hx0, hxall⟩ := eval_maxCrossAllM Ls 0 Ls
  set xm := (maxCrossAllM (Ls.map NonVerticalLine.toData) 0
    (Ls.map NonVerticalLine.toData)).eval realGeomOracle + 1
  obtain ⟨hy0, hyall⟩ := eval_maxWallYM xm 0 Ls
  refine ⟨by linarith, by linarith, fun l1 h1 l2 h2 hs ↦ ?_, fun l hl ↦ ?_⟩
  · have := hxall l1 h1 l2 h2 hs; linarith
  · have := hyall l hl; linarith

theorem countQueries_computeBBoxM_le (Ls : List (LineData ℝ)) :
    (computeBBoxM Ls).countQueries realGeomOracle ≤ 9 * Ls.length ^ 2 + 11 * Ls.length + 4 := by
  simp only [computeBBoxM, countQueries_bind, countQueries_gConst, countQueries_gAdd,
    countQueries_pure, eval_gConst, Rat.cast_zero, Rat.cast_one, eval_gAdd]
  have h1 := countQueries_maxCrossAllM_le Ls 0 Ls
  set xm := (maxCrossAllM Ls 0 Ls).eval realGeomOracle + 1
  have h2 := countQueries_maxWallYM_le xm 0 Ls
  nlinarith

/-! ### Part 2: Initial box DCEL and full `ValidDCEL` invariant -/

/-- Build the initial 1-face DCEL for the bounding box `[-xm, xm] × [-ym, ym]`. -/
def initBoxDCELM {R : Type} (xm ym : R) : GeomM R (LineArrDCEL R) := do
  let nxm ← gNeg xm
  let nym ← gNeg ym
  let eL : HalfEdge R := ⟨nxm, ym, nxm, nym, .boxLeft, true, none, 0⟩
  let eB : HalfEdge R := ⟨nxm, nym, xm, nym, .boxBottom, true, none, 0⟩
  let eR : HalfEdge R := ⟨xm, nym, xm, ym, .boxRight, false, none, 0⟩
  let eT : HalfEdge R := ⟨xm, ym, nxm, ym, .boxTop, false, none, 0⟩
  pure ⟨xm, ym, #[eL, eB, eR, eT], #[[0, 1, 2, 3]], [0]⟩

theorem countQueries_initBoxDCELM (xm ym : ℝ) :
    (initBoxDCELM xm ym).countQueries realGeomOracle = 2 := by
  simp [initBoxDCELM]

theorem eval_initBoxDCELM_fields (xm ym : ℝ) :
    let D0 := (initBoxDCELM xm ym).eval realGeomOracle
    D0.xm = xm ∧ D0.ym = ym ∧ D0.leftEdges.length = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Whether an edge support index is valid for the first `k` lines. -/
@[expose] def ValidSupport (k : ℕ) : EdgeSupport → Prop
  | .arrLine i => i < k
  | _ => True

@[simp] theorem validSupport_boxLeft (k : ℕ) : ValidSupport k .boxLeft := trivial
@[simp] theorem validSupport_boxRight (k : ℕ) : ValidSupport k .boxRight := trivial
@[simp] theorem validSupport_boxBottom (k : ℕ) : ValidSupport k .boxBottom := trivial
@[simp] theorem validSupport_boxTop (k : ℕ) : ValidSupport k .boxTop := trivial
@[simp] theorem validSupport_arrLine (k i : ℕ) : ValidSupport k (.arrLine i) ↔ i < k := Iff.rfl

/-- Safe lookup of line `i` in `Ls`, defaulting to the horizontal axis `y = 0`. -/
@[expose] def getLine (Ls : List NonVerticalLine) (i : ℕ) : NonVerticalLine :=
  Ls.getD i ⟨0, 0⟩

theorem getLine_eq_getElem {Ls : List NonVerticalLine} {i : ℕ} (hi : i < Ls.length) :
    getLine Ls i = Ls[i] := by
  simp [getLine, List.getD_eq_getElem?_getD, hi]

@[simp] theorem getLine_cons_zero (a : NonVerticalLine) (as : List NonVerticalLine) :
    getLine (a :: as) 0 = a := rfl

@[simp] theorem getLine_cons_succ (a : NonVerticalLine) (as : List NonVerticalLine) (i : ℕ) :
    getLine (a :: as) (i + 1) = getLine as i := rfl

/-- Supporting `Line2D` associated with an `EdgeSupport`. -/
@[expose] def EdgeSupport.toLine (Ls : List NonVerticalLine) (xm ym : ℝ) : EdgeSupport → Line2D
  | .boxLeft => Line2D.vertical (-xm)
  | .boxRight => Line2D.vertical xm
  | .boxBottom => Line2D.horizontal (-ym)
  | .boxTop => Line2D.horizontal ym
  | .arrLine i => (getLine Ls i).toLine2D

@[simp] theorem EdgeSupport.toLine_boxLeft (Ls : List NonVerticalLine) (xm ym : ℝ) :
    EdgeSupport.boxLeft.toLine Ls xm ym = Line2D.vertical (-xm) := rfl
@[simp] theorem EdgeSupport.toLine_boxRight (Ls : List NonVerticalLine) (xm ym : ℝ) :
    EdgeSupport.boxRight.toLine Ls xm ym = Line2D.vertical xm := rfl
@[simp] theorem EdgeSupport.toLine_boxBottom (Ls : List NonVerticalLine) (xm ym : ℝ) :
    EdgeSupport.boxBottom.toLine Ls xm ym = Line2D.horizontal (-ym) := rfl
@[simp] theorem EdgeSupport.toLine_boxTop (Ls : List NonVerticalLine) (xm ym : ℝ) :
    EdgeSupport.boxTop.toLine Ls xm ym = Line2D.horizontal ym := rfl
@[simp] theorem EdgeSupport.toLine_arrLine (Ls : List NonVerticalLine) (xm ym : ℝ) (i : ℕ) :
    (EdgeSupport.arrLine i).toLine Ls xm ym = (getLine Ls i).toLine2D := rfl

/-- Canonical sign bit of a cell with sign vector `σ : ℕ → Bool` on a support `s`. -/
@[expose] def suppSign (σ : ℕ → Bool) : EdgeSupport → Bool
  | .boxLeft => true
  | .boxRight => false
  | .boxBottom => true
  | .boxTop => false
  | .arrLine i => σ i

@[simp] theorem suppSign_boxLeft (σ : ℕ → Bool) : suppSign σ .boxLeft = true := rfl
@[simp] theorem suppSign_boxRight (σ : ℕ → Bool) : suppSign σ .boxRight = false := rfl
@[simp] theorem suppSign_boxBottom (σ : ℕ → Bool) : suppSign σ .boxBottom = true := rfl
@[simp] theorem suppSign_boxTop (σ : ℕ → Bool) : suppSign σ .boxTop = false := rfl
@[simp] theorem suppSign_arrLine (σ : ℕ → Bool) (i : ℕ) : suppSign σ (.arrLine i) = σ i := rfl

/-- Open clipped cell of `𝒜(Ls.take k)` inside `(-xm, xm) × (-ym, ym)` with sign vector `σ`. -/
@[expose] def cellOpen (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ)
    (σ : ℕ → Bool) (p : Pt) : Prop :=
  ∀ s : EdgeSupport, ValidSupport k s → lineSat (suppSign σ s) (s.toLine Ls xm ym) p

theorem cellOpen_iff_forall (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ)
    (σ : ℕ → Bool) (p : Pt) :
    cellOpen Ls k xm ym σ p ↔
      ∀ s : EdgeSupport, ValidSupport k s → lineSat (suppSign σ s) (s.toLine Ls xm ym) p :=
  Iff.rfl

/-- Closed clipped cell of `𝒜(Ls.take k)` inside `[-xm, xm] × [-ym, ym]` with sign vector `σ`. -/
@[expose] def cellClosed (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ)
    (σ : ℕ → Bool) (p : Pt) : Prop :=
  ∀ s : EdgeSupport, ValidSupport k s → lineSatClosed (suppSign σ s) (s.toLine Ls xm ym) p

theorem cellOpen_iff (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ)
    (σ : ℕ → Bool) (p : Pt) :
    cellOpen Ls k xm ym σ p ↔
      (-xm < p 0 ∧ p 0 < xm ∧ -ym < p 1 ∧ p 1 < ym) ∧
      ∀ i, i < k → lineSat (σ i) (getLine Ls i).toLine2D p := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ h (.arrLine i) hi⟩
    · have := h .boxLeft trivial; simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
    · have := h .boxRight trivial; simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
    · have := h .boxBottom trivial; simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
    · have := h .boxTop trivial; simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
  · rintro ⟨⟨hx1, hx2, hy1, hy2⟩, hall⟩ s hs
    cases s with
    | boxLeft =>
      simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | boxRight =>
      simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | boxBottom =>
      simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | boxTop =>
      simp [lineSat_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | arrLine i => exact hall i hs

theorem cellClosed_iff (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ)
    (σ : ℕ → Bool) (p : Pt) :
    cellClosed Ls k xm ym σ p ↔
      (-xm ≤ p 0 ∧ p 0 ≤ xm ∧ -ym ≤ p 1 ∧ p 1 ≤ ym) ∧
      ∀ i, i < k → lineSatClosed (σ i) (getLine Ls i).toLine2D p := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ h (.arrLine i) hi⟩
    · have := h .boxLeft trivial; simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
    · have := h .boxRight trivial; simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
    · have := h .boxBottom trivial; simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
    · have := h .boxTop trivial; simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine,
      Line2D.eval_coords] at this; linarith
  · rintro ⟨⟨hx1, hx2, hy1, hy2⟩, hall⟩ s hs
    cases s with
    | boxLeft =>
      simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | boxRight =>
      simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | boxBottom =>
      simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | boxTop =>
      simp [lineSatClosed_iff_eval, suppSign, EdgeSupport.toLine, Line2D.eval_coords]; linarith
    | arrLine i => exact hall i hs

theorem cellOpen_subset_cellClosed {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} {p : Pt} (h : cellOpen Ls k xm ym σ p) : cellClosed Ls k xm ym σ p := by
  intro s hs
  have h1 := h s hs
  rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval]
  split_ifs at h1 ⊢ <;> linarith

/-- Full geometric invariant on a single face `f` of `D` with sign vector `σ`. -/
structure FaceValid (Ls : List NonVerticalLine) (k : ℕ) (D : LineArrDCEL ℝ)
    (f : ℕ) (σ : ℕ → Bool) : Prop where
  f_lt : f < D.faces.size
  open_nonempty : ∃ q : Pt, cellOpen Ls k D.xm D.ym σ q
  cyc_ne : D.faces[f]! ≠ []
  hedges_valid : ∀ h ∈ D.faces[f]!, h < D.hedges.size ∧ (D.hedges[h]!).face = f
  supp_valid : ∀ h ∈ D.faces[f]!,
    ValidSupport k (D.hedges[h]!).supp ∧ (D.hedges[h]!).sign = suppSign σ (D.hedges[h]!).supp
  supp_nodup : ((D.faces[f]!).map fun h ↦ (D.hedges[h]!).supp).Nodup
  edge_geom : ∀ h ∈ D.faces[f]!,
    (D.hedges[h]!).origPt ≠ (D.hedges[h]!).dstPt ∧
    ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval (D.hedges[h]!).origPt = 0 ∧
    ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval (D.hedges[h]!).dstPt = 0 ∧
    cellClosed Ls k D.xm D.ym σ (D.hedges[h]!).origPt ∧
    cellClosed Ls k D.xm D.ym σ (D.hedges[h]!).dstPt
  edge_facet : ∀ h ∈ D.faces[f]!,
    ∀ s : EdgeSupport, ValidSupport k s → s ≠ (D.hedges[h]!).supp →
      lineSat (suppSign σ s) (s.toLine Ls D.xm D.ym) (D.hedges[h]!).midPt
  edge_ccw : ∀ h ∈ D.faces[f]!,
    ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q →
      0 < det2 ((D.hedges[h]!).dstPt - (D.hedges[h]!).origPt) (q - (D.hedges[h]!).origPt)
  cyc_chain : ∀ (i : ℕ) (hi : i < (D.faces[f]!).length),
    (D.hedges[(D.faces[f]!)[i]]!).dstPt =
      (D.hedges[(D.faces[f]!)[(i + 1) % (D.faces[f]!).length]!]!).origPt
  facet_covered : ∀ s : EdgeSupport, ValidSupport k s →
    (∃ p : Pt, (s.toLine Ls D.xm D.ym).eval p = 0 ∧
      ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ s →
        lineSat (suppSign σ s') (s'.toLine Ls D.xm D.ym) p) →
    ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = s

/-- Global invariant of `LineArrDCEL ℝ` after inserting the first `k` distinct lines of `Ls`,
parameterized by the face sign-vector map `faceSign : ℕ → ℕ → Bool`. -/
structure ValidDCEL (Ls : List NonVerticalLine) (k : ℕ) (D : LineArrDCEL ℝ)
    (faceSign : ℕ → ℕ → Bool) : Prop where
  hk : k ≤ Ls.length
  hnodup : Ls.Nodup
  hbbox : BBoxValid Ls D.xm D.ym
  face_valid : ∀ f, f < D.faces.size → FaceValid Ls k D f (faceSign f)
  faces_disjoint : ∀ f₁ f₂, f₁ < D.faces.size → f₂ < D.faces.size → f₁ ≠ f₂ →
    ∃ i, i < k ∧ faceSign f₁ i ≠ faceSign f₂ i
  faces_cover : ∀ p : Pt, -D.xm < p 0 → p 0 < D.xm → -D.ym < p 1 → p 1 < D.ym →
    (∀ i, i < k → (getLine Ls i).toLine2D.eval p ≠ 0) →
    ∃ f, f < D.faces.size ∧ cellOpen Ls k D.xm D.ym (faceSign f) p
  twin_symm : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
    match (D.hedges[h]!).supp with
    | .arrLine i =>
      ∃ h', (D.hedges[h]!).twin = some h' ∧ h' < D.hedges.size ∧
        (D.hedges[h']!).face < D.faces.size ∧ h' ∈ D.faces[(D.hedges[h']!).face]! ∧
        (D.hedges[h']!).twin = some h ∧
        (D.hedges[h']!).origPt = (D.hedges[h]!).dstPt ∧
        (D.hedges[h']!).dstPt = (D.hedges[h]!).origPt ∧
        (D.hedges[h']!).supp = .arrLine i ∧ (D.hedges[h']!).sign = !(D.hedges[h]!).sign ∧
        (D.hedges[h']!).face ≠ f ∧
        (∀ j, j < k → j ≠ i → faceSign (D.hedges[h']!).face j = faceSign f j)
    | _ => (D.hedges[h]!).twin = none
  left_nodup : D.leftEdges.Nodup
  left_mem_iff : ∀ h, h ∈ D.leftEdges ↔
    ∃ f, f < D.faces.size ∧ h ∈ D.faces[f]! ∧ (D.hedges[h]!).supp = .boxLeft

/-- Base case: `initBoxDCELM` satisfies `ValidDCEL Ls 0`. -/
theorem validDCEL_init {Ls : List NonVerticalLine} {xm ym : ℝ}
    (hnodup : Ls.Nodup) (hB : BBoxValid Ls xm ym) :
    ValidDCEL Ls 0 ((initBoxDCELM xm ym).eval realGeomOracle) (fun _ _ ↦ true) := by
  have hxm : 0 < xm := hB.1
  have hym : 0 < ym := hB.2.1
  set D0 := (initBoxDCELM xm ym).eval realGeomOracle
  have hxm_eq : D0.xm = xm := rfl
  have hym_eq : D0.ym = ym := rfl
  have hf_sz : D0.faces.size = 1 := rfl
  have hh_sz : D0.hedges.size = 4 := rfl
  have hf0 : D0.faces[0]! = [0, 1, 2, 3] := rfl
  have he0 : D0.hedges[0]! = ⟨-xm, ym, -xm, -ym, .boxLeft, true, none, 0⟩ := rfl
  have he1 : D0.hedges[1]! = ⟨-xm, -ym, xm, -ym, .boxBottom, true, none, 0⟩ := rfl
  have he2 : D0.hedges[2]! = ⟨xm, -ym, xm, ym, .boxRight, false, none, 0⟩ := rfl
  have he3 : D0.hedges[3]! = ⟨xm, ym, -xm, ym, .boxTop, false, none, 0⟩ := rfl
  have hle0 : D0.leftEdges = [0] := rfl
  refine ⟨Nat.zero_le _, hnodup, by simpa [hxm_eq, hym_eq] using hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hfz : f = 0 := by omega
    subst hfz
    refine ⟨hf, ⟨mkPt 0 0, (cellOpen_iff _ _ _ _ _ _).2
      ⟨⟨by simp [hxm_eq]; linarith, by simp [hxm_eq]; linarith,
        by simp [hym_eq]; linarith, by simp [hym_eq]; linarith⟩,
       fun _ h ↦ by omega⟩⟩, by simp [hf0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h hh
      rw [hf0] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact ⟨by omega, by rw [he0]⟩
      · exact ⟨by omega, by rw [he1]⟩
      · exact ⟨by omega, by rw [he2]⟩
      · exact ⟨by omega, by rw [he3]⟩
    · intro h hh
      rw [hf0] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · simp [he0, ValidSupport, suppSign]
      · simp [he1, ValidSupport, suppSign]
      · simp [he2, ValidSupport, suppSign]
      · simp [he3, ValidSupport, suppSign]
    · simp [hf0, he0, he1, he2, he3]
    · intro h hh
      rw [hf0] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      have hbox : ∀ x y : ℝ, -xm ≤ x → x ≤ xm → -ym ≤ y → y ≤ ym →
          cellClosed Ls 0 D0.xm D0.ym (fun _ ↦ true) (mkPt x y) := by
        intro x y hx1 hx2 hy1 hy2
        rw [cellClosed_iff, hxm_eq, hym_eq, mkPt_zero, mkPt_one]
        exact ⟨⟨hx1, hx2, hy1, hy2⟩, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      rcases hh with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [he0, HalfEdge.origPt, HalfEdge.dstPt, mkPt_inj]; linarith
        · simp [he0, hxm_eq, HalfEdge.origPt, EdgeSupport.toLine, Line2D.eval_coords]
        · simp [he0, hxm_eq, HalfEdge.dstPt, EdgeSupport.toLine, Line2D.eval_coords]
        · rw [he0]; exact hbox _ _ le_rfl (by linarith) (by linarith) le_rfl
        · rw [he0]; exact hbox _ _ le_rfl (by linarith) le_rfl (by linarith)
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [he1, HalfEdge.origPt, HalfEdge.dstPt, mkPt_inj]; linarith
        · simp [he1, hym_eq, HalfEdge.origPt, EdgeSupport.toLine, Line2D.eval_coords]
        · simp [he1, hym_eq, HalfEdge.dstPt, EdgeSupport.toLine, Line2D.eval_coords]
        · rw [he1]; exact hbox _ _ le_rfl (by linarith) le_rfl (by linarith)
        · rw [he1]; exact hbox _ _ (by linarith) le_rfl le_rfl (by linarith)
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [he2, HalfEdge.origPt, HalfEdge.dstPt, mkPt_inj]; linarith
        · simp [he2, hxm_eq, HalfEdge.origPt, EdgeSupport.toLine, Line2D.eval_coords]
        · simp [he2, hxm_eq, HalfEdge.dstPt, EdgeSupport.toLine, Line2D.eval_coords]
        · rw [he2]; exact hbox _ _ (by linarith) le_rfl le_rfl (by linarith)
        · rw [he2]; exact hbox _ _ (by linarith) le_rfl (by linarith) le_rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [he3, HalfEdge.origPt, HalfEdge.dstPt, mkPt_inj]; linarith
        · simp [he3, hym_eq, HalfEdge.origPt, EdgeSupport.toLine, Line2D.eval_coords]
        · simp [he3, hym_eq, HalfEdge.dstPt, EdgeSupport.toLine, Line2D.eval_coords]
        · rw [he3]; exact hbox _ _ (by linarith) le_rfl (by linarith) le_rfl
        · rw [he3]; exact hbox _ _ le_rfl (by linarith) (by linarith) le_rfl
    · intro h hh s hs hne
      rw [hf0] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        simp only [he0, he1, he2, he3] at hne ⊢ <;> cases s with
      | arrLine i => exact absurd hs (by simp [ValidSupport])
      | boxLeft =>
        first
        | exact absurd rfl hne
        | (simp [hxm_eq, HalfEdge.midPt, EdgeSupport.toLine, Line2D.eval_coords, lineSat_iff_eval,
          suppSign]; linarith)
      | boxBottom =>
        first
        | exact absurd rfl hne
        | (simp [hym_eq, HalfEdge.midPt, EdgeSupport.toLine, Line2D.eval_coords, lineSat_iff_eval,
          suppSign]; linarith)
      | boxRight =>
        first
        | exact absurd rfl hne
        | (simp [hxm_eq, HalfEdge.midPt, EdgeSupport.toLine, Line2D.eval_coords, lineSat_iff_eval,
          suppSign]; linarith)
      | boxTop =>
        first
        | exact absurd rfl hne
        | (simp [hym_eq, HalfEdge.midPt, EdgeSupport.toLine, Line2D.eval_coords, lineSat_iff_eval,
          suppSign]; linarith)
    · intro h hh q hq
      rw [cellOpen_iff] at hq
      rw [hxm_eq, hym_eq] at hq
      rcases hq.1 with ⟨hx1, hx2, hy1, hy2⟩
      rw [hf0] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        simp [he0, he1, he2, he3, HalfEdge.origPt, HalfEdge.dstPt, det2] <;> nlinarith
    · intro i hi
      simp only [hf0, List.length_cons, List.length_nil] at hi
      interval_cases i <;>
        simp [hf0, he0, he1, he2, he3, HalfEdge.origPt, HalfEdge.dstPt]
    · intro s hs _
      cases s with
      | arrLine i => exact absurd hs (by simp [ValidSupport])
      | boxLeft => exact ⟨0, by simp [hf0], by simp [he0]⟩
      | boxBottom => exact ⟨1, by simp [hf0], by simp [he1]⟩
      | boxRight => exact ⟨2, by simp [hf0], by simp [he2]⟩
      | boxTop => exact ⟨3, by simp [hf0], by simp [he3]⟩
  · intro f1 f2 hf1 hf2 hne; omega
  · intro p hx1 hx2 hy1 hy2 _
    exact ⟨0, by omega, (cellOpen_iff _ _ _ _ _ _).2
      ⟨⟨hx1, hx2, hy1, hy2⟩, fun _ h ↦ by omega⟩⟩
  · intro f hf h hh
    have hfz : f = 0 := by omega
    subst hfz
    rw [hf0] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> simp [he0, he1, he2, he3]
  · simp [hle0]
  · intro h
    rw [hle0, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, by omega, by simp [hf0], by simp [he0]⟩
    · rintro ⟨f, hf, hh, hsupp⟩
      have hfz : f = 0 := by omega
      subst hfz
      rw [hf0] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> simp [he0, he1, he2, he3] at hsupp ⊢

/-! ### Part 3: Bridge to 2D Zone Theorem and global complexity bounds -/

/-- Canonical `Finset Line2D` of the `k + 4` active lines (4 box walls + first `k` lines). -/
private noncomputable def activeLineList (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ) :
    List Line2D :=
  [Line2D.vertical (-xm), Line2D.vertical xm, Line2D.horizontal (-ym), Line2D.horizontal ym] ++
    (Ls.take k).map NonVerticalLine.toLine2D

private theorem activeLineList_length (Ls : List NonVerticalLine) (k : ℕ) (xm ym : ℝ)
    (hk : k ≤ Ls.length) :
    (activeLineList Ls k xm ym).length = k + 4 := by
  simp [activeLineList, List.length_take, Nat.min_eq_left hk]

/-- All `k + 4` active lines have pairwise distinct point sets under `BBoxValid` + `Ls.Nodup`. -/
theorem suppLine_inj {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    (hk : k ≤ Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls xm ym)
    {s₁ s₂ : EdgeSupport} (h1 : ValidSupport k s₁) (h2 : ValidSupport k s₂)
    (hset : (s₁.toLine Ls xm ym).toSet = (s₂.toLine Ls xm ym).toSet) :
    s₁ = s₂ := by
  have hxm := hB.1
  have hym := hB.2.1
  have hnv_ne_vert : ∀ (ℓ : NonVerticalLine) (x0 : ℝ),
      ℓ.toLine2D.toSet ≠ (Line2D.vertical x0).toSet := by
    intro ℓ x0 heq
    have hmem : mkPt (x0 + 1) (ℓ.eval (x0 + 1)) ∈ (Line2D.vertical x0).toSet := by
      rw [← heq, NonVerticalLine.toLine2D_toSet, NonVerticalLine.mem_toSet_iff]
      simp [NonVerticalLine.eval_coords]
    rw [Line2D.mem_vertical_iff] at hmem; simp at hmem
  have hnv_ne_horiz : ∀ (i : ℕ) (hi : i < k) (y0 : ℝ), |y0| = ym →
      (getLine Ls i).toLine2D.toSet ≠ (Line2D.horizontal y0).toSet := by
    intro i hi y0 hy0 heq
    have hlt_len : i < Ls.length := hi.trans_le hk
    have hmemL : getLine Ls i ∈ Ls := by
      rw [getLine_eq_getElem hlt_len]; exact List.getElem_mem hlt_len
    have h0 : mkPt 0 ((getLine Ls i).eval 0) ∈ (Line2D.horizontal y0).toSet := by
      rw [← heq, NonVerticalLine.toLine2D_toSet, NonVerticalLine.mem_toSet_iff]
      simp [NonVerticalLine.eval_coords]
    rw [Line2D.mem_horizontal_iff] at h0; simp only [mkPt_one] at h0
    have hlt := bbox_abs_eval_lt hB hmemL (x := 0) (by simp; linarith)
    rw [h0, hy0] at hlt; linarith
  cases s₁ with
  | boxLeft =>
    cases s₂ with
    | boxLeft => rfl
    | boxRight =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt (-xm) 0 ∈ (Line2D.vertical xm).toSet := by
        rw [← hset, Line2D.mem_vertical_iff]; simp
      rw [Line2D.mem_vertical_iff] at hm; simp at hm; linarith
    | boxBottom =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt (-xm) 0 ∈ (Line2D.horizontal (-ym)).toSet := by
        rw [← hset, Line2D.mem_vertical_iff]; simp
      rw [Line2D.mem_horizontal_iff] at hm; simp at hm; linarith
    | boxTop =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt (-xm) 0 ∈ (Line2D.horizontal ym).toSet := by
        rw [← hset, Line2D.mem_vertical_iff]; simp
      rw [Line2D.mem_horizontal_iff] at hm; simp at hm; linarith
    | arrLine i => exact absurd hset.symm (hnv_ne_vert _ _)
  | boxRight =>
    cases s₂ with
    | boxLeft =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt xm 0 ∈ (Line2D.vertical (-xm)).toSet := by
        rw [← hset, Line2D.mem_vertical_iff]; simp
      rw [Line2D.mem_vertical_iff] at hm; simp at hm; linarith
    | boxRight => rfl
    | boxBottom =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt xm 0 ∈ (Line2D.horizontal (-ym)).toSet := by
        rw [← hset, Line2D.mem_vertical_iff]; simp
      rw [Line2D.mem_horizontal_iff] at hm; simp at hm; linarith
    | boxTop =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt xm 0 ∈ (Line2D.horizontal ym).toSet := by
        rw [← hset, Line2D.mem_vertical_iff]; simp
      rw [Line2D.mem_horizontal_iff] at hm; simp at hm; linarith
    | arrLine i => exact absurd hset.symm (hnv_ne_vert _ _)
  | boxBottom =>
    cases s₂ with
    | boxLeft =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt 0 (-ym) ∈ (Line2D.vertical (-xm)).toSet := by
        rw [← hset, Line2D.mem_horizontal_iff]; simp
      rw [Line2D.mem_vertical_iff] at hm; simp at hm; linarith
    | boxRight =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt 0 (-ym) ∈ (Line2D.vertical xm).toSet := by
        rw [← hset, Line2D.mem_horizontal_iff]; simp
      rw [Line2D.mem_vertical_iff] at hm; simp at hm; linarith
    | boxBottom => rfl
    | boxTop =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt 0 (-ym) ∈ (Line2D.horizontal ym).toSet := by
        rw [← hset, Line2D.mem_horizontal_iff]; simp
      rw [Line2D.mem_horizontal_iff] at hm; simp at hm; linarith
    | arrLine i =>
      exact absurd hset.symm (hnv_ne_horiz i h2 (-ym) (by rw [abs_neg, abs_of_pos hym]))
  | boxTop =>
    cases s₂ with
    | boxLeft =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt 0 ym ∈ (Line2D.vertical (-xm)).toSet := by
        rw [← hset, Line2D.mem_horizontal_iff]; simp
      rw [Line2D.mem_vertical_iff] at hm; simp at hm; linarith
    | boxRight =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt 0 ym ∈ (Line2D.vertical xm).toSet := by
        rw [← hset, Line2D.mem_horizontal_iff]; simp
      rw [Line2D.mem_vertical_iff] at hm; simp at hm; linarith
    | boxBottom =>
      exfalso; simp only [EdgeSupport.toLine] at hset
      have hm : mkPt 0 ym ∈ (Line2D.horizontal (-ym)).toSet := by
        rw [← hset, Line2D.mem_horizontal_iff]; simp
      rw [Line2D.mem_horizontal_iff] at hm; simp at hm; linarith
    | boxTop => rfl
    | arrLine i => exact absurd hset.symm (hnv_ne_horiz i h2 ym (abs_of_pos hym))
  | arrLine i =>
    cases s₂ with
    | boxLeft => exact absurd hset (hnv_ne_vert _ _)
    | boxRight => exact absurd hset (hnv_ne_vert _ _)
    | boxBottom => exact absurd hset (hnv_ne_horiz i h1 (-ym) (by rw [abs_neg, abs_of_pos hym]))
    | boxTop => exact absurd hset (hnv_ne_horiz i h1 ym (abs_of_pos hym))
    | arrLine j =>
      congr 1
      have hi : i < Ls.length := h1.trans_le hk
      have hj : j < Ls.length := h2.trans_le hk
      simp only [EdgeSupport.toLine, NonVerticalLine.toLine2D_toSet] at hset
      have heq0 : (getLine Ls i).eval 0 = (getLine Ls j).eval 0 := by
        have hmem : mkPt 0 ((getLine Ls i).eval 0) ∈ (getLine Ls j).toSet := by
          rw [← hset, NonVerticalLine.mem_toSet_iff]; simp [NonVerticalLine.eval_coords]
        rw [NonVerticalLine.mem_toSet_iff] at hmem
        simpa [NonVerticalLine.eval_coords] using hmem
      have heq1 : (getLine Ls i).eval 1 = (getLine Ls j).eval 1 := by
        have hmem : mkPt 1 ((getLine Ls i).eval 1) ∈ (getLine Ls j).toSet := by
          rw [← hset, NonVerticalLine.mem_toSet_iff]; simp [NonVerticalLine.eval_coords]
        rw [NonVerticalLine.mem_toSet_iff] at hmem
        simpa [NonVerticalLine.eval_coords] using hmem
      simp only [NonVerticalLine.eval_coords, mul_zero, zero_add, mul_one] at heq0 heq1
      have hline_eq : Ls[i] = Ls[j] := by
        rw [getLine_eq_getElem hi, getLine_eq_getElem hj] at heq0 heq1
        exact NonVerticalLine.ext (by linarith) heq0
      exact (List.Nodup.getElem_inj_iff hnodup).1 hline_eq

private theorem flatMap_pair_length (fs : List ℕ) (g : ℕ → List ℕ) :
    (fs.flatMap fun f ↦ (g f).map fun h ↦ (f, h)).length =
      (fs.map fun f ↦ (g f).length).sum := by
  induction fs with
  | nil => rfl
  | cons f rest ih => simp [ih]

/-- **Zone Degree Bound on `ValidDCEL`**: for any duplicate-free list `fs` of face IDs in `D`
whose closed cells all meet the new line `Ls[k]`, the sum of their degrees is at most
`10 * k + 42`. -/
theorem sum_zone_deg_le {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls k D faceSign) (hk : k < Ls.length)
    (fs : List ℕ) (hnd : fs.Nodup)
    (hzone : ∀ f ∈ fs, f < D.faces.size ∧
      ∃ p : Pt, (Ls[k]).toLine2D.eval p = 0 ∧ cellClosed Ls k D.xm D.ym (faceSign f) p) :
    (fs.map fun f ↦ (D.faces[f]!).length).sum ≤ 10 * k + 42 := by
  classical
  set L : Finset Line2D := (activeLineList Ls k D.xm D.ym).toFinset
  have hL_card : L.card ≤ k + 4 := by
    calc L.card ≤ (activeLineList Ls k D.xm D.ym).length := List.toFinset_card_le _
      _ = k + 4 := activeLineList_length Ls k D.xm D.ym hV.hk
  have hmem_L : ∀ s : EdgeSupport, ValidSupport k s → s.toLine Ls D.xm D.ym ∈ L := by
    intro s hs
    refine List.mem_toFinset.2 ?_
    cases s with
    | boxLeft => simp [activeLineList, EdgeSupport.toLine]
    | boxRight => simp [activeLineList, EdgeSupport.toLine]
    | boxBottom => simp [activeLineList, EdgeSupport.toLine]
    | boxTop => simp [activeLineList, EdgeSupport.toLine]
    | arrLine i =>
      simp only [activeLineList, EdgeSupport.toLine, List.mem_append, List.mem_map]
      right
      have hi : i < Ls.length := hs.trans_le hV.hk
      refine ⟨Ls[i], ?_, by rw [getLine_eq_getElem hi]⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take, Nat.min_eq_left hV.hk]; exact hs, by simp⟩
  have hfrom_L : ∀ ℓ ∈ L, ∃ s : EdgeSupport, ValidSupport k s ∧ s.toLine Ls D.xm D.ym = ℓ := by
    intro ℓ hℓ
    have hmem := List.mem_toFinset.1 hℓ
    simp only [activeLineList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hmem
    rcases hmem with (rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩
    · exact ⟨.boxLeft, trivial, rfl⟩
    · exact ⟨.boxRight, trivial, rfl⟩
    · exact ⟨.boxBottom, trivial, rfl⟩
    · exact ⟨.boxTop, trivial, rfl⟩
    · rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hik : i < k := by rw [List.length_take, Nat.min_eq_left hV.hk] at hi; exact hi
      have hil : i < Ls.length := hik.trans_le hV.hk
      exact ⟨.arrLine i, hik, by simp [EdgeSupport.toLine, getLine_eq_getElem hil]⟩
  have hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂ := by
    intro ℓ₁ h1 ℓ₂ h2 hset
    obtain ⟨s₁, hs₁, rfl⟩ := hfrom_L ℓ₁ h1
    obtain ⟨s₂, hs₂, rfl⟩ := hfrom_L ℓ₂ h2
    rw [suppLine_inj hV.hk hV.hnodup hV.hbbox hs₁ hs₂ hset]
  have hne_k : ∀ ℓ ∈ L, ℓ.toSet ≠ (Ls[k]).toLine2D.toSet := by
    intro ℓ hℓ heq
    obtain ⟨s, hs, rfl⟩ := hfrom_L ℓ hℓ
    have hseq : s = .arrLine k :=
      suppLine_inj (Nat.succ_le_of_lt hk) hV.hnodup hV.hbbox
        (by cases s with | arrLine i => exact Nat.lt_succ_of_lt hs | _ => trivial)
        (Nat.lt_succ_self k)
        (by simpa [EdgeSupport.toLine, getLine_eq_getElem hk] using heq)
    cases s with
    | arrLine i => simp only [EdgeSupport.arrLine.injEq] at hseq; exact absurd hseq (ne_of_lt hs)
    | _ => cases hseq
  have hzone_bound := zone_facet_sum_le L Ls[k] hdist hne_k
  set pairs : List (ℕ × ℕ) := fs.flatMap fun f ↦ (D.faces[f]!).map fun h ↦ (f, h)
  have hpairs_len : pairs.length = (fs.map fun f ↦ (D.faces[f]!).length).sum :=
    flatMap_pair_length fs fun f ↦ D.faces[f]!
  let toSign : ℕ → (L → Bool) := fun f ℓ ↦
    let s := Classical.choose (hfrom_L ℓ.1 ℓ.2)
    suppSign (faceSign f) s
  have htoSign_eq : ∀ (f : ℕ) (s : EdgeSupport) (hs : ValidSupport k s),
      toSign f ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩ = suppSign (faceSign f) s := by
    intro f s hs
    dsimp only [toSign]
    set ℓ : L := ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩
    have hch_v := (Classical.choose_spec (hfrom_L ℓ.1 ℓ.2)).1
    have hch_e := (Classical.choose_spec (hfrom_L ℓ.1 ℓ.2)).2
    have heq : Classical.choose (hfrom_L ℓ.1 ℓ.2) = s :=
      suppLine_inj hV.hk hV.hnodup hV.hbbox hch_v hs (congrArg Line2D.toSet hch_e)
    rw [heq]
  set S_zone := Finset.univ.filter fun p : (L → Bool) × L ↦
    ArrInZone L (Ls[k]).toLine2D p.1 ∧ ArrIsFacet L p.1 p.2
  have hpairs_nodup : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · have hf_lt := (hzone f hf).1
      have hfv := hV.face_valid f hf_lt
      have hnd_h : (D.faces[f]!).Nodup := by
        exact List.Nodup.of_map _ hfv.supp_nodup
      exact hnd_h.map (fun _ _ h ↦ congrArg Prod.snd h)
    · exact hnd.imp fun hne x hx1 hx2 ↦ by
        simp only [List.mem_map] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne (congrArg Prod.fst h2).symm
  let emb : {p // p ∈ pairs.toFinset} → (L → Bool) × L := fun ⟨⟨f, h⟩, hp⟩ ↦
    let hf_lt : f < D.faces.size := by
      have hm := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨f', hf', hmap⟩ := hm
      obtain ⟨_, _, heq⟩ := List.mem_map.1 hmap
      have : f = f' := (congrArg Prod.fst heq).symm
      rw [this]; exact (hzone f' hf').1
    let hh : h ∈ D.faces[f]! := by
      have hm := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨f', _, hmap⟩ := hm
      obtain ⟨h', hh', heq⟩ := List.mem_map.1 hmap
      have hf' : f = f' := (congrArg Prod.fst heq).symm
      have hh'' : h = h' := (congrArg Prod.snd heq).symm
      rw [hf', hh'']; exact hh'
    let s := (D.hedges[h]!).supp
    have hs : ValidSupport k s := ((hV.face_valid f hf_lt).supp_valid h hh).1
    (toSign f, ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨f₁, h₁⟩, hp₁⟩ ⟨⟨f₂, h₂⟩, hp₂⟩ heq
    apply Subtype.ext
    have get_f : ∀ f h, (f, h) ∈ pairs.toFinset → f ∈ fs ∧ h ∈ D.faces[f]! := by
      intro f h hp
      obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨h', hh', heq'⟩ := List.mem_map.1 hmap
      have h1 : f = f' := (congrArg Prod.fst heq').symm
      have h2 : h = h' := (congrArg Prod.snd heq').symm
      rw [h1, h2]; exact ⟨hf', hh'⟩
    obtain ⟨hf₁_fs, hh₁⟩ := get_f f₁ h₁ hp₁
    obtain ⟨hf₂_fs, hh₂⟩ := get_f f₂ h₂ hp₂
    have hf₁_lt := (hzone f₁ hf₁_fs).1
    have hf₂_lt := (hzone f₂ hf₂_fs).1
    have hf_eq : f₁ = f₂ := by
      by_contra hne_f
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f₁ f₂ hf₁_lt hf₂_lt hne_f
      have hsig := congrFun (congrArg Prod.fst heq)
        ⟨(EdgeSupport.arrLine i).toLine Ls D.xm D.ym, hmem_L (.arrLine i) hi⟩
      dsimp only [emb] at hsig
      rw [htoSign_eq f₁ (.arrLine i) hi, htoSign_eq f₂ (.arrLine i) hi] at hsig
      exact hdiff hsig
    subst hf_eq
    have hsupp_eq : (D.hedges[h₁]!).supp = (D.hedges[h₂]!).supp := by
      have hfv := hV.face_valid f₁ hf₁_lt
      have hl_eq : ((D.hedges[h₁]!).supp).toLine Ls D.xm D.ym =
          ((D.hedges[h₂]!).supp).toLine Ls D.xm D.ym := congrArg (fun z ↦ z.2.1) heq
      exact suppLine_inj hV.hk hV.hnodup hV.hbbox (hfv.supp_valid h₁ hh₁).1
        (hfv.supp_valid h₂ hh₂).1 (congrArg Line2D.toSet hl_eq)
    have hh_eq : h₁ = h₂ := by
      have hnd_s := (hV.face_valid f₁ hf₁_lt).supp_nodup
      rw [List.mem_iff_getElem] at hh₁ hh₂
      obtain ⟨i₁, hi₁, rfl⟩ := hh₁
      obtain ⟨i₂, hi₂, rfl⟩ := hh₂
      have hi_eq : i₁ = i₂ := by
        have h1 : ((D.faces[f₁]!).map fun h ↦ (D.hedges[h]!).supp)[i₁]'(by simpa using hi₁) =
            ((D.faces[f₁]!).map fun h ↦ (D.hedges[h]!).supp)[i₂]'(by simpa using hi₂) := by
          simpa using hsupp_eq
        exact (List.Nodup.getElem_inj_iff hnd_s).1 h1
      subst hi_eq; rfl
    exact Prod.ext rfl hh_eq
  have hemb_sub : pairs.toFinset.attach.image emb ⊆ S_zone := by
    intro y hy
    obtain ⟨⟨⟨f, h⟩, hp⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
    obtain ⟨h', hh', heq'⟩ := List.mem_map.1 hmap
    have hf_eq : f = f' := (congrArg Prod.fst heq').symm
    have hh_eq : h = h' := (congrArg Prod.snd heq').symm
    subst hf_eq; subst hh_eq
    obtain ⟨hf_lt, pz, hpz0, hpz_cl⟩ := hzone f hf'
    have hfv := hV.face_valid f hf_lt
    have hs : ValidSupport k (D.hedges[h]!).supp := (hfv.supp_valid h hh').1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · obtain ⟨q, hq⟩ := hfv.open_nonempty
      refine ⟨q, fun ℓ ↦ ?_⟩
      obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ.1 ℓ.2
      have hℓ_eq : ℓ = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
      rw [hℓ_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']
      exact hq s' hs'
    · refine ⟨pz, hpz0, fun ℓ ↦ ?_⟩
      obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ.1 ℓ.2
      have hℓ_eq : ℓ = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
      rw [hℓ_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']
      exact hpz_cl s' hs'
    · refine ⟨(D.hedges[h]!).midPt, ?_, fun ℓ' hℓ' ↦ ?_⟩
      · have hg := hfv.edge_geom h hh'
        dsimp only [emb]
        have hmid : (D.hedges[h]!).midPt =
            (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
          apply pt_ext <;> simp [HalfEdge.midPt, HalfEdge.origPt, HalfEdge.dstPt] <;> ring
        rw [hmid, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
      · obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ'.1 ℓ'.2
        have hℓ'_eq : ℓ' = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
        rw [hℓ'_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']
        have hs'_ne : s' ≠ (D.hedges[h]!).supp := by
          intro heq_s; apply hℓ'; rw [hℓ'_eq]; exact Subtype.ext (by dsimp [emb]; rw [heq_s])
        exact hfv.edge_facet h hh' s' hs' hs'_ne
  calc (fs.map fun f ↦ (D.faces[f]!).length).sum
      = pairs.length := hpairs_len.symm
    _ = pairs.toFinset.card := (List.toFinset_card_of_nodup hpairs_nodup).symm
    _ = pairs.toFinset.attach.card := Finset.card_attach.symm
    _ = (pairs.toFinset.attach.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ S_zone.card := Finset.card_le_card hemb_sub
    _ ≤ 10 * L.card + 2 := hzone_bound
    _ ≤ 10 * k + 42 := by omega

/-- **Global Degree Bound on `ValidDCEL`**: total sum of face degrees across ALL faces of `D` is
at most `2 * (k + 4) ^ 2`. -/
theorem sum_all_deg_le {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls k D faceSign) :
    ((List.range D.faces.size).map fun f ↦ (D.faces[f]!).length).sum ≤ 2 * (k + 4) ^ 2 := by
  classical
  set L : Finset Line2D := (activeLineList Ls k D.xm D.ym).toFinset
  have hL_card : L.card ≤ k + 4 := by
    calc L.card ≤ (activeLineList Ls k D.xm D.ym).length := List.toFinset_card_le _
      _ = k + 4 := activeLineList_length Ls k D.xm D.ym hV.hk
  have hmem_L : ∀ s : EdgeSupport, ValidSupport k s → s.toLine Ls D.xm D.ym ∈ L := by
    intro s hs
    refine List.mem_toFinset.2 ?_
    cases s with
    | boxLeft => simp [activeLineList, EdgeSupport.toLine]
    | boxRight => simp [activeLineList, EdgeSupport.toLine]
    | boxBottom => simp [activeLineList, EdgeSupport.toLine]
    | boxTop => simp [activeLineList, EdgeSupport.toLine]
    | arrLine i =>
      simp only [activeLineList, EdgeSupport.toLine, List.mem_append, List.mem_map]
      right
      have hi : i < Ls.length := hs.trans_le hV.hk
      refine ⟨Ls[i], ?_, by rw [getLine_eq_getElem hi]⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take, Nat.min_eq_left hV.hk]; exact hs, by simp⟩
  have hfrom_L : ∀ ℓ ∈ L, ∃ s : EdgeSupport, ValidSupport k s ∧ s.toLine Ls D.xm D.ym = ℓ := by
    intro ℓ hℓ
    have hmem := List.mem_toFinset.1 hℓ
    simp only [activeLineList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hmem
    rcases hmem with (rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩
    · exact ⟨.boxLeft, trivial, rfl⟩
    · exact ⟨.boxRight, trivial, rfl⟩
    · exact ⟨.boxBottom, trivial, rfl⟩
    · exact ⟨.boxTop, trivial, rfl⟩
    · rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hik : i < k := by rw [List.length_take, Nat.min_eq_left hV.hk] at hi; exact hi
      have hil : i < Ls.length := hik.trans_le hV.hk
      exact ⟨.arrLine i, hik, by simp [EdgeSupport.toLine, getLine_eq_getElem hil]⟩
  have hall_bound := arr_facet_sum_le L
  set fs := List.range D.faces.size
  set pairs : List (ℕ × ℕ) := fs.flatMap fun f ↦ (D.faces[f]!).map fun h ↦ (f, h)
  have hpairs_len : pairs.length = (fs.map fun f ↦ (D.faces[f]!).length).sum :=
    flatMap_pair_length fs fun f ↦ D.faces[f]!
  let toSign : ℕ → (L → Bool) := fun f ℓ ↦
    suppSign (faceSign f) (Classical.choose (hfrom_L ℓ.1 ℓ.2))
  have htoSign_eq : ∀ (f : ℕ) (s : EdgeSupport) (hs : ValidSupport k s),
      toSign f ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩ = suppSign (faceSign f) s := by
    intro f s hs
    dsimp only [toSign]
    set ℓ : L := ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩
    have hch_v := (Classical.choose_spec (hfrom_L ℓ.1 ℓ.2)).1
    have hch_e := (Classical.choose_spec (hfrom_L ℓ.1 ℓ.2)).2
    have heq : Classical.choose (hfrom_L ℓ.1 ℓ.2) = s :=
      suppLine_inj hV.hk hV.hnodup hV.hbbox hch_v hs (congrArg Line2D.toSet hch_e)
    rw [heq]
  set S_all := Finset.univ.filter fun p : (L → Bool) × L ↦
    ArrCellNonempty L p.1 ∧ ArrIsFacet L p.1 p.2
  have hpairs_nodup : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · have hf_lt : f < D.faces.size := List.mem_range.1 hf
      exact (List.Nodup.of_map _ (hV.face_valid f hf_lt).supp_nodup).map
        (fun _ _ h ↦ congrArg Prod.snd h)
    · exact List.nodup_range.imp fun hne x hx1 hx2 ↦ by
        simp only [List.mem_map] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne (congrArg Prod.fst h2).symm
  let emb : {p // p ∈ pairs.toFinset} → (L → Bool) × L := fun ⟨⟨f, h⟩, hp⟩ ↦
    let hf_lt : f < D.faces.size := by
      obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨_, _, heq⟩ := List.mem_map.1 hmap
      cases heq; exact List.mem_range.1 hf'
    let hh : h ∈ D.faces[f]! := by
      obtain ⟨f', _, hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨h', hh', heq⟩ := List.mem_map.1 hmap
      cases heq; exact hh'
    let s := (D.hedges[h]!).supp
    (toSign f, ⟨s.toLine Ls D.xm D.ym, hmem_L s ((hV.face_valid f hf_lt).supp_valid h hh).1⟩)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨f₁, h₁⟩, hp₁⟩ ⟨⟨f₂, h₂⟩, hp₂⟩ heq
    apply Subtype.ext
    have get_f : ∀ f h, (f, h) ∈ pairs.toFinset → f < D.faces.size ∧ h ∈ D.faces[f]! := by
      intro f h hp
      obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨h', hh', heq'⟩ := List.mem_map.1 hmap
      cases heq'
      exact ⟨List.mem_range.1 hf', hh'⟩
    obtain ⟨hf₁_lt, hh₁⟩ := get_f f₁ h₁ hp₁
    obtain ⟨hf₂_lt, hh₂⟩ := get_f f₂ h₂ hp₂
    have hf_eq : f₁ = f₂ := by
      by_contra hne_f
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f₁ f₂ hf₁_lt hf₂_lt hne_f
      have hsig := congrFun (congrArg Prod.fst heq)
        ⟨(EdgeSupport.arrLine i).toLine Ls D.xm D.ym, hmem_L (.arrLine i) hi⟩
      dsimp only [emb] at hsig
      rw [htoSign_eq f₁ (.arrLine i) hi, htoSign_eq f₂ (.arrLine i) hi] at hsig
      exact hdiff hsig
    subst hf_eq
    have hfv := hV.face_valid f₁ hf₁_lt
    have hsupp_eq : (D.hedges[h₁]!).supp = (D.hedges[h₂]!).supp :=
      suppLine_inj hV.hk hV.hnodup hV.hbbox (hfv.supp_valid h₁ hh₁).1 (hfv.supp_valid h₂ hh₂).1
        (congrArg Line2D.toSet (congrArg (fun z ↦ z.2.1) heq))
    have hh_eq : h₁ = h₂ := by
      rw [List.mem_iff_getElem] at hh₁ hh₂
      obtain ⟨i₁, hi₁, rfl⟩ := hh₁; obtain ⟨i₂, hi₂, rfl⟩ := hh₂
      have h1 : ((D.faces[f₁]!).map fun h ↦ (D.hedges[h]!).supp)[i₁]'(by simpa using hi₁) =
          ((D.faces[f₁]!).map fun h ↦ (D.hedges[h]!).supp)[i₂]'(by simpa using hi₂) := by
        simpa using hsupp_eq
      have hi_eq := (List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1
      subst hi_eq; rfl
    exact Prod.ext rfl hh_eq
  have hemb_sub : pairs.toFinset.attach.image emb ⊆ S_all := by
    intro y hy
    obtain ⟨⟨⟨f, h⟩, hp⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
    obtain ⟨h', hh', heq'⟩ := List.mem_map.1 hmap
    have hf_eq : f = f' := (congrArg Prod.fst heq').symm
    have hh_eq : h = h' := (congrArg Prod.snd heq').symm
    subst hf_eq; subst hh_eq
    have hf_lt : f < D.faces.size := List.mem_range.1 hf'
    have hfv := hV.face_valid f hf_lt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hfv.open_nonempty
      refine ⟨q, fun ℓ ↦ ?_⟩
      obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ.1 ℓ.2
      have hℓ_eq : ℓ = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
      rw [hℓ_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']
      exact hq s' hs'
    · refine ⟨(D.hedges[h]!).midPt, ?_, fun ℓ' hℓ' ↦ ?_⟩
      · have hg := hfv.edge_geom h hh'
        dsimp only [emb]
        have hmid : (D.hedges[h]!).midPt =
            (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
          apply pt_ext <;> simp [HalfEdge.midPt, HalfEdge.origPt, HalfEdge.dstPt] <;> ring
        rw [hmid, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
      · obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ'.1 ℓ'.2
        have hℓ'_eq : ℓ' = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
        rw [hℓ'_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']
        have hs'_ne : s' ≠ (D.hedges[h]!).supp := by
          intro heq_s; apply hℓ'; rw [hℓ'_eq]; exact Subtype.ext (by dsimp [emb]; rw [heq_s])
        exact hfv.edge_facet h hh' s' hs' hs'_ne
  calc (fs.map fun f ↦ (D.faces[f]!).length).sum
      = pairs.length := hpairs_len.symm
    _ = pairs.toFinset.card := (List.toFinset_card_of_nodup hpairs_nodup).symm
    _ = pairs.toFinset.attach.card := Finset.card_attach.symm
    _ = (pairs.toFinset.attach.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ S_all.card := Finset.card_le_card hemb_sub
    _ ≤ 2 * L.card ^ 2 := hall_bound
    _ ≤ 2 * (k + 4) ^ 2 := by nlinarith

/-- Total number of faces in a `ValidDCEL` is at most `2 * (k + 4) ^ 2`. -/
theorem faces_size_le {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls k D faceSign) :
    D.faces.size ≤ 2 * (k + 4) ^ 2 := by
  have hsum := sum_all_deg_le hV
  have haux : ∀ L : List ℕ, (∀ f ∈ L, 1 ≤ (D.faces[f]!).length) →
      L.length ≤ (L.map fun f ↦ (D.faces[f]!).length).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx := hall x List.mem_cons_self
      have hxs := ih fun y hy ↦ hall y (List.mem_cons_of_mem x hy)
      omega
  have hle := haux (List.range D.faces.size) fun f hf ↦
    List.length_pos_iff.2 (hV.face_valid f (List.mem_range.1 hf)).cyc_ne
  rw [List.length_range] at hle
  omega

/-! ### Part 4: Algebraic convex-polygon lemmas for face splitting and vertex rotation -/

/-- **Clockwise vertex-rotation cotangent monotonicity**:
if `e_in` enters vertex `v` from `u` (`s(u) < 0`) and `e_out` leaves `v` to `w` (`s(w) < 0`) in
CCW order around a convex face, then `det2 (w - v) (u - v) > 0` implies `cot(w - v) > cot(u - v)`
where `cot(z) = z_x / (z_y - a_k z_x)`. -/
theorem cw_vertex_cot_strictMono (ℓ : NonVerticalLine) (v u w : Pt)
    (hv : ℓ.toLine2D.eval v = 0)
    (hu : ℓ.toLine2D.eval u < 0) (hw : ℓ.toLine2D.eval w < 0)
    (hdet : 0 < det2 (w - v) (u - v)) :
    (u 0 - v 0) / (-ℓ.toLine2D.eval u) < (w 0 - v 0) / (-ℓ.toLine2D.eval w) := by
  have hdu : 0 < -ℓ.toLine2D.eval u := by linarith
  have hdw : 0 < -ℓ.toLine2D.eval w := by linarith
  rw [div_lt_div_iff₀ hdu hdw]
  simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
    Line2D.eval_coords, det2, PiLp.sub_apply] at hv hdet ⊢
  have hbi : ℓ.intercept = v 1 - ℓ.slope * v 0 := by linarith
  rw [hbi]
  have hid : (w 0 - v 0) * -(ℓ.slope * u 0 + -1 * u 1 - -(v 1 - ℓ.slope * v 0)) -
      (u 0 - v 0) * -(ℓ.slope * w 0 + -1 * w 1 - -(v 1 - ℓ.slope * v 0)) =
      (w 0 - v 0) * (u 1 - v 1) - (w 1 - v 1) * (u 0 - v 0) := by ring
  linarith

/-- **Clockwise vertex-rotation stopping criterion**:
at the first face around `v` where `e_in` enters `v` from `u` (`s(u) < 0`) and `e_out` leaves `v`
to `w` (`s(w) > 0`), with `det2 (w - v) (u - v) > 0`, the `+x` direction `(1, ℓ.slope)` along `ℓ`
is a strictly positive combination of `u - v` and `w - v`. -/
theorem cw_vertex_stop_enters (ℓ : NonVerticalLine) (v u w : Pt)
    (hv : ℓ.toLine2D.eval v = 0)
    (hu : ℓ.toLine2D.eval u < 0) (hw : 0 < ℓ.toLine2D.eval w)
    (hdet : 0 < det2 (w - v) (u - v)) :
    let α := (-ℓ.toLine2D.eval u) / det2 (w - v) (u - v)
    let β := (ℓ.toLine2D.eval w) / det2 (w - v) (u - v)
    0 < α ∧ 0 < β ∧ α • (w - v) + β • (u - v) = mkPt 1 ℓ.slope := by
  have hdu : 0 < -ℓ.toLine2D.eval u := by linarith
  refine ⟨div_pos hdu hdet, div_pos hw hdet, ?_⟩
  simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
    Line2D.eval_coords, det2, PiLp.sub_apply] at hv hdet ⊢
  have hbi : ℓ.intercept = v 1 - ℓ.slope * v 0 := by linarith
  apply pt_ext <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero,
      mkPt_one] <;>
    field_simp [hdet.ne'] <;> rw [hbi] <;> ring

/-- The centroid (average of half-edge midpoints) of a valid face lies strictly in `cellOpen`. -/
theorem face_avg_midPt_mem_open {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ) :
    let cyc := D.faces[f]!
    let n : ℝ := cyc.length
    let cx := (cyc.map fun h ↦ ((D.hedges[h]!).origX + (D.hedges[h]!).dstX) / 2).sum / n
    let cy := (cyc.map fun h ↦ ((D.hedges[h]!).origY + (D.hedges[h]!).dstY) / 2).sum / n
    cellOpen Ls k D.xm D.ym σ (mkPt cx cy) := by
  intro cyc n cx cy s hs
  have hnpos : (0 : ℝ) < n := by
    dsimp only [n]; exact_mod_cast (List.length_pos_iff.2 hfv.cyc_ne)
  have hex_other : ∃ h ∈ cyc, (D.hedges[h]!).supp ≠ s := by
    by_contra hall; push Not at hall
    cases hcyc : D.faces[f]! with
    | nil => exact hfv.cyc_ne hcyc
    | cons h0 rest =>
      cases rest with
      | nil =>
        have hch := hfv.cyc_chain 0 (by simp [hcyc])
        simp only [hcyc, List.length_cons, List.length_nil, Nat.mod_self,
          List.getElem_cons_zero] at hch
        have hget0 : ([h0] : List ℕ)[0]! = h0 := rfl
        rw [hget0] at hch
        exact (hfv.edge_geom h0 (by simp [hcyc])).1 hch.symm
      | cons h1 rest2 =>
        have h0s : (D.hedges[h0]!).supp = s := hall h0 (by simp [cyc, hcyc])
        have h1s : (D.hedges[h1]!).supp = s := hall h1 (by simp [cyc, hcyc])
        have hnd := hfv.supp_nodup
        rw [hcyc, List.map_cons, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp [h0s, h1s])
  have hev_avg : (s.toLine Ls D.xm D.ym).eval (mkPt cx cy) =
      (cyc.map fun h ↦ (s.toLine Ls D.xm D.ym).eval (D.hedges[h]!).midPt).sum / n := by
    set ℓ := s.toLine Ls D.xm D.ym
    have hsum_lin : ∀ (L : List ℕ),
        (L.map fun h ↦ ℓ.eval (D.hedges[h]!).midPt).sum =
        ℓ.a * (L.map fun h ↦ ((D.hedges[h]!).origX + (D.hedges[h]!).dstX) / 2).sum +
        ℓ.b * (L.map fun h ↦ ((D.hedges[h]!).origY + (D.hedges[h]!).dstY) / 2).sum -
        (L.length : ℝ) * ℓ.c := by
      intro L
      induction L with
      | nil => simp
      | cons h tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        simp only [Line2D.eval_coords, HalfEdge.midPt, mkPt_zero, mkPt_one]
        ring
    rw [hsum_lin cyc]
    have hne : (cyc.length : ℝ) ≠ 0 := by simpa [n] using hnpos.ne'
    simp only [Line2D.eval_coords, mkPt_zero, mkPt_one, cx, cy, n]
    field_simp [hne]
  have hall_cl : ∀ h ∈ cyc, lineSatClosed (suppSign σ s) (s.toLine Ls D.xm D.ym)
      (D.hedges[h]!).midPt := by
    intro h hh
    have hg := hfv.edge_geom h hh
    have hmid : (D.hedges[h]!).midPt =
        (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt, HalfEdge.origPt, HalfEdge.dstPt] <;> ring
    have h1 := hg.2.2.2.1 s hs
    have h2 := hg.2.2.2.2 s hs
    rw [lineSatClosed_iff_eval, hmid, Line2D.eval_affine_comb]
    rw [lineSatClosed_iff_eval] at h1 h2
    split_ifs at h1 h2 ⊢ <;> linarith
  obtain ⟨h0, hh0, hne0⟩ := hex_other
  have hstrict0 := hfv.edge_facet h0 hh0 s hs hne0.symm
  rw [lineSat_iff_eval, hev_avg]
  rw [lineSat_iff_eval] at hstrict0
  have hsum_pos : ∀ (L : List ℝ), (∀ x ∈ L, 0 ≤ x) → (∃ x ∈ L, 0 < x) → 0 < L.sum := by
    intro L
    induction L with
    | nil => rintro _ ⟨_, h, _⟩; cases h
    | cons a as ih =>
      intro hall ⟨x, hx, hxpos⟩
      simp only [List.sum_cons]
      have ha : 0 ≤ a := hall a List.mem_cons_self
      have has : 0 ≤ as.sum := List.sum_nonneg fun y hy ↦ hall y (List.mem_cons_of_mem a hy)
      rcases List.mem_cons.1 hx with rfl | hmem
      · linarith
      · have := ih (fun y hy ↦ hall y (List.mem_cons_of_mem a hy)) ⟨x, hmem, hxpos⟩
        linarith
  have hneg_sum : ∀ (L : List ℝ), (L.map Neg.neg).sum = -L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ihb]; ring
  have hsum_neg : ∀ (L : List ℝ), (∀ x ∈ L, x ≤ 0) → (∃ x ∈ L, x < 0) → L.sum < 0 := by
    intro L hall ⟨x, hx, hxneg⟩
    have hp := hsum_pos (L.map Neg.neg)
      (fun y hy ↦ by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; linarith [hall z hz])
      ⟨-x, List.mem_map.2 ⟨x, hx, rfl⟩, by linarith⟩
    rw [hneg_sum] at hp; linarith
  cases hb : suppSign σ s
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstrict0 ⊢
    exact div_neg_of_neg_of_pos
      (hsum_neg _ (fun y hy ↦ by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hy
        have h1 := hall_cl h hh
        simp only [hb, lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
        ⟨_, List.mem_map.2 ⟨h0, hh0, rfl⟩, hstrict0⟩) hnpos
  · simp only [hb, ↓reduceIte] at hstrict0 ⊢
    exact div_pos
      (hsum_pos _ (fun y hy ↦ by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hy
        have h1 := hall_cl h hh
        simp only [hb, lineSatClosed_iff_eval, ↓reduceIte] at h1; exact h1)
        ⟨_, List.mem_map.2 ⟨h0, hh0, rfl⟩, hstrict0⟩) hnpos

end Papers.arxiv_2604_23330

end
