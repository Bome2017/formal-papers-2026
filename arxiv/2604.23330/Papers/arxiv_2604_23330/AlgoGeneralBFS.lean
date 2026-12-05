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


public import Papers.arxiv_2604_23330.AlgoGeneralPrep

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Graph BFS Open-Cell Counting (`O(n²)`)

Computes exact open-cell bowtie and hourglass containment counts for every face of a `ValidDCEL`
via dual-graph BFS in `O(n²)` geometric operations (`computeFaceCountsM`,
`eval_computeFaceCountsM`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 3: Exact open-cell bowtie/hourglass counts via dual-graph BFS -/

private def sumMidPtsM {R : Type} [Inhabited R] (D : LineArrDCEL R) (sx sy : R) :
    List ℕ → GeomM R (R × R)
  | [] => pure (sx, sy)
  | h :: tl => do
    gTick
    let e := D.hedges[h]!
    let half ← gConst (1 / 2)
    let xSum ← gAdd e.origX e.dstX
    let mx ← gMul xSum half
    let ySum ← gAdd e.origY e.dstY
    let my ← gMul ySum half
    let sx' ← gAdd sx mx
    let sy' ← gAdd sy my
    sumMidPtsM D sx' sy' tl

/-- Compute the average of edge midpoints of face `f` in `O(deg(f))` geometric operations. -/
def faceAvgMidPtM {R : Type} [Inhabited R] (D : LineArrDCEL R) (f : ℕ) : GeomM R (R × R) := do
  let cyc := D.faces[f]!
  let z ← gConst 0
  let (sx, sy) ← sumMidPtsM D z z cyc
  let n ← gConst (cyc.length : ℚ)
  let ax ← gDiv sx n
  let ay ← gDiv sy n
  pure (ax, ay)

private theorem eval_sumMidPtsM (D : LineArrDCEL ℝ) (sx sy : ℝ) (cyc : List ℕ) :
    let res := (sumMidPtsM D sx sy cyc).eval realGeomOracle
    res.1 = sx + (cyc.map fun h ↦ (D.hedges[h]!).midPt 0).sum ∧
    res.2 = sy + (cyc.map fun h ↦ (D.hedges[h]!).midPt 1).sum := by
  induction cyc generalizing sx sy with
  | nil => simp [sumMidPtsM]
  | cons h tl ih =>
    simp only [sumMidPtsM, eval_bind, eval_gConst, eval_gAdd, eval_gMul,
      List.map_cons, List.sum_cons]
    have hmx : ((D.hedges[h]!).origX + (D.hedges[h]!).dstX) * ((1 / 2 : ℚ) : ℝ) =
        (D.hedges[h]!).midPt 0 := by simp [HalfEdge.midPt_eq]; ring
    have hmy : ((D.hedges[h]!).origY + (D.hedges[h]!).dstY) * ((1 / 2 : ℚ) : ℝ) =
        (D.hedges[h]!).midPt 1 := by simp [HalfEdge.midPt_eq]; ring
    rw [hmx, hmy]
    have h1 := ih (sx + (D.hedges[h]!).midPt 0) (sy + (D.hedges[h]!).midPt 1)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private theorem countQueries_sumMidPtsM_le (D : LineArrDCEL ℝ) (sx sy : ℝ) (cyc : List ℕ) :
    (sumMidPtsM D sx sy cyc).countQueries realGeomOracle ≤ 8 * cyc.length := by
  induction cyc generalizing sx sy with
  | nil => simp [sumMidPtsM]
  | cons h tl ih =>
    simp only [sumMidPtsM, countQueries_bind, countQueries_gTick, countQueries_gConst,
      countQueries_gAdd, countQueries_gMul, eval_gConst, eval_gAdd, eval_gMul, List.length_cons]
    have := ih (sx + ((D.hedges[h]!).origX + (D.hedges[h]!).dstX) * ((1 / 2 : ℚ) : ℝ))
      (sy + ((D.hedges[h]!).origY + (D.hedges[h]!).dstY) * ((1 / 2 : ℚ) : ℝ))
    omega

theorem eval_faceAvgMidPtM_mem_open {Ls : List NonVerticalLine} {m : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls m D f σ) :
    let q := (faceAvgMidPtM D f).eval realGeomOracle
    cellOpen Ls m D.xm D.ym σ (mkPt q.1 q.2) := by
  have hmem := face_avg_midPt_mem_open hfv
  have hsum := eval_sumMidPtsM D 0 0 (D.faces[f]!)
  have heq : mkPt ((faceAvgMidPtM D f).eval realGeomOracle).1
      ((faceAvgMidPtM D f).eval realGeomOracle).2 =
      mkPt (((D.faces[f]!).map fun h ↦ (D.hedges[h]!).midPt 0).sum / (D.faces[f]!).length)
        (((D.faces[f]!).map fun h ↦ (D.hedges[h]!).midPt 1).sum / (D.faces[f]!).length) := by
    simp only [faceAvgMidPtM, eval_bind, eval_gConst, Rat.cast_zero, Rat.cast_natCast,
      eval_gDiv, eval_pure, hsum.1, hsum.2, zero_add]
  dsimp only; rw [heq]; exact hmem

theorem countQueries_faceAvgMidPtM_le (D : LineArrDCEL ℝ) (f : ℕ) :
    (faceAvgMidPtM D f).countQueries realGeomOracle ≤ 8 * (D.faces[f]!).length + 4 := by
  simp only [faceAvgMidPtM, countQueries_bind, countQueries_gConst, countQueries_gDiv,
    countQueries_pure, eval_gConst, Rat.cast_zero]
  have := countQueries_sumMidPtsM_le D 0 0 (D.faces[f]!); omega

/-- Evaluate whether point `(px, py)` belongs to a double-wedge (closed `toSet` semantics) in
`O(1)` geometric operations (`≤ 13` queries). -/
def evalWedgeClosedM {R : Type} (d : DoubleWedgeData R) (px py : R) : GeomM R Bool := do
  let v1 ← evalLineM ⟨d.a₁, d.b₁⟩ px py
  let v2 ← evalLineM ⟨d.a₂, d.b₂⟩ px py
  let z ← gConst 0
  let ge1 ← gLe z v1
  let le1 ← gLe v1 z
  let ge2 ← gLe z v2
  let le2 ← gLe v2 z
  match d.kind with
  | .bowtie => pure ((ge1 && le2) || (le1 && ge2))
  | .hourglass => pure ((ge1 && ge2) || (le1 && le2))

theorem eval_evalWedgeClosedM (d : DoubleWedge) (px py : ℝ) :
    (evalWedgeClosedM d.toData px py).eval realGeomOracle = true ↔ mkPt px py ∈ d.toSet := by
  have he1 : (evalLineM ⟨d.line₁.slope, d.line₁.intercept⟩ px py).eval realGeomOracle =
      d.line₁.eval px - py := by
    have h := eval_evalLineM d.line₁ px py
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, mkPt_zero, mkPt_one] at h
    rw [NonVerticalLine.eval_coords]; change (evalLineM d.line₁.toData px py).eval realGeomOracle =
      _
    rw [h]; ring
  have he2 : (evalLineM ⟨d.line₂.slope, d.line₂.intercept⟩ px py).eval realGeomOracle =
      d.line₂.eval px - py := by
    have h := eval_evalLineM d.line₂ px py
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, mkPt_zero, mkPt_one] at h
    rw [NonVerticalLine.eval_coords]; change (evalLineM d.line₂.toData px py).eval realGeomOracle =
      _
    rw [h]; ring
  simp only [evalWedgeClosedM, DoubleWedge.toData_a₁, DoubleWedge.toData_b₁, DoubleWedge.toData_a₂,
    DoubleWedge.toData_b₂, DoubleWedge.toData_kind, eval_bind, he1, he2, eval_gConst,
    Rat.cast_zero]
  cases hk : d.kind with
  | bowtie =>
    rw [d.mem_toSet_bowtie_iff hk]
    simp only [eval_pure, Bool.or_eq_true, Bool.and_eq_true, eval_gLe_eq_true,
      DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max, mkPt_zero, mkPt_one]
    rcases le_total (d.line₁.eval px) (d.line₂.eval px) with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> intro h1
      · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rw [min_eq_right h, max_eq_left h]; constructor <;> intro h1
      · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  | hourglass =>
    rw [d.mem_toSet_hourglass_iff hk]
    simp only [eval_pure, Bool.or_eq_true, Bool.and_eq_true, eval_gLe_eq_true,
      DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max, mkPt_zero, mkPt_one]
    rcases le_total (d.line₁.eval px) (d.line₂.eval px) with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> intro h1
      · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rcases h1 with h1 | h1
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · rw [min_eq_right h, max_eq_left h]; constructor <;> intro h1
      · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rcases h1 with h1 | h1
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩

theorem countQueries_evalWedgeClosedM_le (d : DoubleWedgeData ℝ) (px py : ℝ) :
    (evalWedgeClosedM d px py).countQueries realGeomOracle ≤ 13 := by
  simp only [evalWedgeClosedM, countQueries_bind, countQueries_gConst, countQueries_gLe]
  have h1 := countQueries_evalLineM_le ⟨d.a₁, d.b₁⟩ px py
  have h2 := countQueries_evalLineM_le ⟨d.a₂, d.b₂⟩ px py
  cases d.kind <;> simp only [countQueries_pure] <;> omega

/-- Count how many bowties and hourglasses in `D` contain `(px, py)` (closed `toSet`). -/
def evalPointCountsM {R : Type} (px py : R) (bAcc hAcc : ℕ) :
    List (DoubleWedgeData R) → GeomM R (ℕ × ℕ)
  | [] => pure (bAcc, hAcc)
  | d :: rest => do
    let hit ← evalWedgeClosedM d px py
    let bAcc' := if hit && (d.kind == .bowtie) then bAcc + 1 else bAcc
    let hAcc' := if hit && (d.kind == .hourglass) then hAcc + 1 else hAcc
    evalPointCountsM px py bAcc' hAcc' rest

/-- Exact open-cell bowtie count for face `f` (`cellOpen f ⊆ d.toSet`). -/
noncomputable def exactBowCount (Dw : List DoubleWedge) (D : LineArrDCEL ℝ) (f : ℕ) : ℕ :=
  let q := (faceAvgMidPtM D f).eval realGeomOracle
  (Dw.filter fun d ↦
    @decide (d.kind = .bowtie ∧ mkPt q.1 q.2 ∈ d.toSet) (Classical.propDecidable _)).length

/-- Exact open-cell hourglass count for face `f` (`cellOpen f ⊆ d.toSet`). -/
noncomputable def exactHourCount (Dw : List DoubleWedge) (D : LineArrDCEL ℝ) (f : ℕ) : ℕ :=
  let q := (faceAvgMidPtM D f).eval realGeomOracle
  (Dw.filter fun d ↦
    @decide (d.kind = .hourglass ∧ mkPt q.1 q.2 ∈ d.toSet) (Classical.propDecidable _)).length

/-- Open-cell counts are independent of the chosen interior point `p ∈ cellOpen f`. -/
theorem exactCounts_eq_any_open {Dw : List DoubleWedge} {Ls : List NonVerticalLine} {m : ℕ}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls m D faceSign) (hm : m = Ls.length)
    (hmem : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls)
    {f : ℕ} (hf : f < D.faces.size) {p : Pt} (hp : cellOpen Ls m D.xm D.ym (faceSign f) p) :
    exactBowCount Dw D f =
      (Dw.filter fun d ↦
        @decide (d.kind = .bowtie ∧ p ∈ d.toSet) (Classical.propDecidable _)).length ∧
    exactHourCount Dw D f =
      (Dw.filter fun d ↦
        @decide (d.kind = .hourglass ∧ p ∈ d.toSet) (Classical.propDecidable _)).length := by
  classical
  have hq := eval_faceAvgMidPtM_mem_open (hV.face_valid f hf)
  have hiff : ∀ d ∈ Dw,
      (mkPt ((faceAvgMidPtM D f).eval realGeomOracle).1
        ((faceAvgMidPtM D f).eval realGeomOracle).2 ∈ d.toSet ↔ p ∈ d.toSet) := by
    intro d hd
    obtain ⟨hl1, hl2⟩ := hmem d hd
    obtain ⟨i₁, hi₁, he1⟩ := List.mem_iff_getElem.1 hl1
    obtain ⟨i₂, hi₂, he2⟩ := List.mem_iff_getElem.1 hl2
    have h1 := (faceOpen_mem_doubleWedge_iff hq (hm ▸ hi₁) (hm ▸ hi₂)
      (by rw [getLine_eq_getElem hi₁, he1]) (by rw [getLine_eq_getElem hi₂, he2])).1
    have h2 := (faceOpen_mem_doubleWedge_iff hp (hm ▸ hi₁) (hm ▸ hi₂)
      (by rw [getLine_eq_getElem hi₁, he1]) (by rw [getLine_eq_getElem hi₂, he2])).1
    exact h1.trans h2.symm
  constructor
  · dsimp only [exactBowCount]; congr 1
    exact List.filter_congr fun d hd ↦ by simp [hiff d hd]
  · dsimp only [exactHourCount]; congr 1
    exact List.filter_congr fun d hd ↦ by simp [hiff d hd]

theorem eval_evalPointCountsM (Dw : List DoubleWedge) (px py : ℝ) (b0 h0 : ℕ) :
    let res := (evalPointCountsM px py b0 h0 (Dw.map DoubleWedge.toData)).eval realGeomOracle
    res.1 = b0 + (Dw.filter fun d ↦
      @decide (d.kind = .bowtie ∧ mkPt px py ∈ d.toSet) (Classical.propDecidable _)).length ∧
    res.2 = h0 +
      (Dw.filter fun d ↦
        @decide (d.kind = .hourglass ∧
          mkPt px py ∈ d.toSet) (Classical.propDecidable _)).length := by
  classical
  induction Dw generalizing b0 h0 with
  | nil => simp [evalPointCountsM]
  | cons d ds ih =>
    simp only [List.map_cons, evalPointCountsM, eval_bind, List.filter_cons]
    rw [DoubleWedge.toData_kind]
    have hit_iff := eval_evalWedgeClosedM d px py
    have hrec := ih
      (if (evalWedgeClosedM d.toData px py).eval realGeomOracle && (d.kind == .bowtie)
        then b0 + 1 else b0)
      (if (evalWedgeClosedM d.toData px py).eval realGeomOracle && (d.kind == .hourglass)
        then h0 + 1 else h0)
    have hb_eq : ((evalWedgeClosedM d.toData px py).eval realGeomOracle && (d.kind == .bowtie)) =
        @decide (d.kind = .bowtie ∧ mkPt px py ∈ d.toSet) (Classical.propDecidable _) := by
      apply Bool.eq_iff_iff.2; simp [hit_iff, and_comm]
    have hh_eq : ((evalWedgeClosedM d.toData px py).eval realGeomOracle && (d.kind == .hourglass)) =
        @decide (d.kind = .hourglass ∧ mkPt px py ∈ d.toSet) (Classical.propDecidable _) := by
      apply Bool.eq_iff_iff.2; simp [hit_iff, and_comm]
    constructor
    · rw [hrec.1, hb_eq]; split_ifs <;> simp; omega
    · rw [hrec.2, hh_eq]; split_ifs <;> simp; omega

theorem countQueries_evalPointCountsM_le (px py : ℝ) (b0 h0 : ℕ)
    (xs : List (DoubleWedgeData ℝ)) :
    (evalPointCountsM px py b0 h0 xs).countQueries realGeomOracle ≤ 13 * xs.length := by
  induction xs generalizing b0 h0 with
  | nil => simp [evalPointCountsM]
  | cons d ds ih =>
    simp only [evalPointCountsM, countQueries_bind, List.length_cons]
    have h1 := countQueries_evalWedgeClosedM_le d px py
    have h2 := ih
      (if (evalWedgeClosedM d px py).eval realGeomOracle && (d.kind == .bowtie)
        then b0 + 1 else b0)
      (if (evalWedgeClosedM d px py).eval realGeomOracle && (d.kind == .hourglass)
        then h0 + 1 else h0)
    omega

/-- Compute `(bowAdd, bowSub, hourAdd, hourSub)` when crossing an arrangement half-edge with
sign `signF` and midpoint `(mx, my)` over its incident user list `us`. -/
def crossStepDeltaM {R : Type} (signF : Bool) (mx my : R) (bA bS hA hS : ℕ) :
    List (WedgeLineUser R) → GeomM R (ℕ × ℕ × ℕ × ℕ)
  | [] => pure (bA, bS, hA, hS)
  | u :: rest => do
    gTick
    let v ← evalLineM u.otherLine mx my
    let z ← gConst 0
    let bOther ← gLt z v
    let inF := wedgeSignSat u.kind signF bOther
    match u.kind with
    | .bowtie =>
      if inF then crossStepDeltaM signF mx my bA (bS + 1) hA hS rest
      else crossStepDeltaM signF mx my (bA + 1) bS hA hS rest
    | .hourglass =>
      if inF then crossStepDeltaM signF mx my bA bS hA (hS + 1) rest
      else crossStepDeltaM signF mx my bA bS (hA + 1) hS rest

theorem countQueries_crossStepDeltaM_le (signF : Bool) (mx my : ℝ) (bA bS hA hS : ℕ)
    (us : List (WedgeLineUser ℝ)) :
    (crossStepDeltaM signF mx my bA bS hA hS us).countQueries realGeomOracle ≤ 7 * us.length := by
  induction us generalizing bA bS hA hS with
  | nil => simp [crossStepDeltaM]
  | cons u rest ih =>
    simp only [crossStepDeltaM, countQueries_bind, countQueries_gTick, countQueries_gConst,
      countQueries_gLt, List.length_cons]
    have h1 := countQueries_evalLineM_le u.otherLine mx my
    cases u.kind <;> dsimp only <;> split_ifs
    · have := ih bA (bS + 1) hA hS; omega
    · have := ih (bA + 1) bS hA hS; omega
    · have := ih bA bS hA (hS + 1); omega
    · have := ih bA bS (hA + 1) hS; omega

theorem eval_crossStepDeltaM_acc (signF : Bool) (mx my : ℝ) (bA bS hA hS : ℕ)
    (us : List (WedgeLineUser ℝ)) :
    let res := (crossStepDeltaM signF mx my bA bS hA hS us).eval realGeomOracle
    let inFOf : WedgeLineUser ℝ → Bool := fun u ↦
      wedgeSignSat u.kind signF (decide (0 < (NonVerticalLine.mk u.otherLine.slope
        u.otherLine.intercept).toLine2D.eval (mkPt mx my)))
    res.1 = bA + (us.filter fun u ↦ u.kind == .bowtie && !inFOf u).length ∧
    res.2.1 = bS + (us.filter fun u ↦ u.kind == .bowtie && inFOf u).length ∧
    res.2.2.1 = hA + (us.filter fun u ↦ u.kind == .hourglass && !inFOf u).length ∧
    res.2.2.2 = hS + (us.filter fun u ↦ u.kind == .hourglass && inFOf u).length := by
  induction us generalizing bA bS hA hS with
  | nil => simp [crossStepDeltaM]
  | cons u rest ih =>
    have hv : (evalLineM u.otherLine mx my).eval realGeomOracle =
        (NonVerticalLine.mk u.otherLine.slope u.otherLine.intercept).toLine2D.eval (mkPt mx my) :=
      eval_evalLineM ⟨u.otherLine.slope, u.otherLine.intercept⟩ mx my
    have hlt : (gLt (0 : ℝ) ((evalLineM u.otherLine mx my).eval realGeomOracle)).eval
        realGeomOracle = decide (0 < (NonVerticalLine.mk u.otherLine.slope
          u.otherLine.intercept).toLine2D.eval (mkPt mx my)) := by
      rw [hv]; apply Bool.eq_iff_iff.2; simp [eval_gLt_eq_true]
    simp only [crossStepDeltaM, eval_bind, eval_gConst, Rat.cast_zero, hlt, List.filter_cons]
    cases hk : u.kind <;> dsimp only
    · by_cases hsat : wedgeSignSat .bowtie signF
          (decide (0 < (NonVerticalLine.mk u.otherLine.slope
            u.otherLine.intercept).toLine2D.eval (mkPt mx my))) = true
      · simp only [hsat, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih bA (bS + 1) hA hS
        dsimp only at h1 h2 h3 h4
        simp only [beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact ⟨h1, by omega, h3, h4⟩
      · have hsf : wedgeSignSat .bowtie signF
            (decide (0 < (NonVerticalLine.mk u.otherLine.slope
              u.otherLine.intercept).toLine2D.eval (mkPt mx my))) = false :=
          Bool.eq_false_iff.2 hsat
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih (bA + 1) bS hA hS
        dsimp only at h1 h2 h3 h4
        simp only [beq_self_eq_true, Bool.not_false, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact ⟨by omega, h2, h3, h4⟩
    · by_cases hsat : wedgeSignSat .hourglass signF
          (decide (0 < (NonVerticalLine.mk u.otherLine.slope
            u.otherLine.intercept).toLine2D.eval (mkPt mx my))) = true
      · simp only [hsat, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih bA bS hA (hS + 1)
        dsimp only at h1 h2 h3 h4
        simp only [beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact ⟨h1, h2, h3, by omega⟩
      · have hsf : wedgeSignSat .hourglass signF
            (decide (0 < (NonVerticalLine.mk u.otherLine.slope
              u.otherLine.intercept).toLine2D.eval (mkPt mx my))) = false :=
          Bool.eq_false_iff.2 hsat
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih bA bS (hA + 1) hS
        dsimp only at h1 h2 h3 h4
        simp only [beq_self_eq_true, Bool.not_false, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact ⟨h1, h2, by omega, h4⟩

/-- Crossing an arrangement edge `h ∈ D.faces[f]!` (`supp = .arrLine i`, `twin = some h'`) updates
`(exactBowCount f, exactHourCount f)` to `(exactBowCount f', exactHourCount f')` exactly. -/
private theorem crossStepDeltaM_exact_transition {Dw : List DoubleWedge}
    {Ls : List NonVerticalLine} {users : Array (List (WedgeLineUser ℝ))}
    (hD : DedupValid Dw Dw.length Ls users) {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) {f : ℕ} (hf : f < D.faces.size)
    {h : ℕ} (hh : h ∈ D.faces[f]!) {i : ℕ} (hi : i < Ls.length)
    (hsupp : (D.hedges[h]!).supp = .arrLine i) {h' : ℕ} (htw : (D.hedges[h]!).twin = some h') :
    let e := D.hedges[h]!
    let f' := (D.hedges[h']!).face
    let res := (crossStepDeltaM e.sign (e.midPt 0) (e.midPt 1) 0 0 0 0 users[i]!).eval
      realGeomOracle
    res.2.1 ≤ exactBowCount Dw D f ∧
    res.2.2.2 ≤ exactHourCount Dw D f ∧
    exactBowCount Dw D f' =
      exactBowCount Dw D f + res.1 - res.2.1 ∧
    exactHourCount Dw D f' =
      exactHourCount Dw D f + res.2.2.1 - res.2.2.2 := by
  classical
  intro e f' res
  have hts := hV.twin_symm f hf h hh
  rw [hsupp] at hts
  obtain ⟨h2, htw2, _, hf'_lt, hh'_mem, _, _, _, hsupp', hsign', _, hother⟩ := hts
  rw [htw] at htw2; cases htw2
  have hfv := hV.face_valid f hf
  have hfv' := hV.face_valid f' hf'_lt
  have hsignF : e.sign = faceSign f i := by
    have h1 := (hfv.supp_valid h hh).2; rw [hsupp] at h1; exact h1
  have hflip : faceSign f' i = !(faceSign f i) := by
    have h2 := (hfv'.supp_valid h' hh'_mem).2; rw [hsupp', hsign'] at h2
    simp only [suppSign_arrLine] at h2; rw [← h2, hsignF]
  obtain ⟨qF, hqF⟩ := hfv.open_nonempty
  obtain ⟨qF', hqF'⟩ := hfv'.open_nonempty
  have hmemL : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls := fun d hd ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_iff_getElem.1 hd
    exact hD.lines_mem w hw hw
  have hcntF := exactCounts_eq_any_open hV rfl hmemL hf hqF
  have hcntF' := exactCounts_eq_any_open hV rfl hmemL hf'_lt hqF'
  -- Express membership in `d_w` on `f` and `f'` for every `w < Dw.length`.
  have hmem_idx : ∀ (w : ℕ) (hw : w < Dw.length),
      ∃ i₁ i₂, i₁ < Ls.length ∧ i₂ < Ls.length ∧ i₁ ≠ i₂ ∧
        getLine Ls i₁ = (Dw[w]).line₁ ∧ getLine Ls i₂ = (Dw[w]).line₂ := by
    intro w hw
    obtain ⟨hl1, hl2⟩ := hD.lines_mem w hw hw
    obtain ⟨i₁, hi₁, he1⟩ := List.mem_iff_getElem.1 hl1
    obtain ⟨i₂, hi₂, he2⟩ := List.mem_iff_getElem.1 hl2
    have hne : i₁ ≠ i₂ := fun h ↦ by
      subst h; exact (Dw[w]).hslope (congrArg NonVerticalLine.slope (he1.symm.trans he2))
    exact ⟨i₁, i₂, hi₁, hi₂, hne, by rw [getLine_eq_getElem hi₁, he1],
      by rw [getLine_eq_getElem hi₂, he2]⟩
  -- For any `j < Ls.length` with `j ≠ i`, the sign at `e.midPt` matches `faceSign f j`.
  have hmid_sign : ∀ j, j < Ls.length → j ≠ i →
      decide (0 < (getLine Ls j).toLine2D.eval e.midPt) = faceSign f j := by
    intro j hj hjne
    have hsat := hfv.edge_facet h hh (.arrLine j) hj
      (by rw [hsupp]; intro h1; cases h1; exact hjne rfl)
    simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
          lineSat_iff_eval] at hsat
    cases hb : faceSign f j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hsat ⊢
    · exact decide_eq_false (not_lt.2 hsat.le)
    · exact decide_eq_true hsat
  -- Relate `users[i]!` filter counts to `Finset.range Dw.length` filter counts!
  have hacc := eval_crossStepDeltaM_acc e.sign (e.midPt 0) (e.midPt 1) 0 0 0 0 users[i]!
  have hmk : mkPt (e.midPt 0) (e.midPt 1) = e.midPt := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  -- Prove the identity uniformly for both `WedgeKind`s (`kd = .bowtie` and `kd = .hourglass`).
  have hkind : ∀ (kd : WedgeKind),
      let SF := (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ qF ∈ (Dw[w]).toSet
      let SF' := (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ qF' ∈ (Dw[w]).toSet
      let inFOf : WedgeLineUser ℝ → Bool := fun u ↦
        wedgeSignSat u.kind e.sign (decide (0 < (NonVerticalLine.mk u.otherLine.slope
          u.otherLine.intercept).toLine2D.eval (mkPt (e.midPt 0) (e.midPt 1))))
      let nAdd := (users[i]!.filter fun u ↦ u.kind == kd && !inFOf u).length
      let nSub := (users[i]!.filter fun u ↦ u.kind == kd && inFOf u).length
      nSub ≤ SF.card ∧ SF'.card = SF.card + nAdd - nSub := by
    intro kd SF SF' inFOf nAdd nSub
    have hnd_u := hD.users_nodup i hi
    -- Characterize `SF \ SF'` (left `SF`) and `SF' \ SF` (entered `SF'`).
    have himg : ∀ (want : Bool),
        ((users[i]!.filter fun u ↦ u.kind == kd && (inFOf u == want)).map
          WedgeLineUser.wedgeIdx).toFinset =
        (Finset.range Dw.length).filter fun w ↦
          ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧
            ((Dw[w]).line₁ = getLine Ls i ∨ (Dw[w]).line₂ = getLine Ls i) ∧
            (decide (qF ∈ (Dw[w]).toSet) = want) := by
      intro want
      ext w
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨u, ⟨hu_mem, huk, huw⟩, rfl⟩
        obtain ⟨hw, _, hk_eq, hor⟩ := (hD.users_iff i hi u).1 hu_mem
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx u.wedgeIdx hw
        have hopenF := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1 hl2).1
        refine ⟨hw, hw, hk_eq.symm.trans huk, ?_, ?_⟩
        · rcases hor with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
        · have hinF_eq : inFOf u = wedgeSignSat (Dw[u.wedgeIdx]).kind (faceSign f i₁)
              (faceSign f i₂) := by
            dsimp only [inFOf]; rw [hmk, hsignF, hk_eq]
            rcases hor with ⟨h1, ho⟩ | ⟨h2, ho⟩
            · have hi1_eq : i₁ = i := by
                have := hl1.trans h1
                rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi] at this
                exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
              subst hi1_eq
              have hln : NonVerticalLine.mk u.otherLine.slope u.otherLine.intercept =
                  getLine Ls i₂ := by rw [hl2, ho]; rfl
              rw [hln, hmid_sign i₂ hi₂ hne12.symm]
            · have hi2_eq : i₂ = i := by
                have := hl2.trans h2
                rw [getLine_eq_getElem hi₂, getLine_eq_getElem hi] at this
                exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
              subst hi2_eq
              have hln : NonVerticalLine.mk u.otherLine.slope u.otherLine.intercept =
                  getLine Ls i₁ := by rw [hl1, ho]; rfl
              rw [hln, hmid_sign i₁ hi₁ hne12]
              cases (Dw[u.wedgeIdx]).kind <;> cases faceSign f i₁ <;> cases faceSign f i₂ <;> rfl
          rw [← huw, hinF_eq]; apply Bool.eq_iff_iff.2; simpa using hopenF
      · rintro ⟨_, hw, hk_eq, hor, hdec⟩
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx w hw
        have hopenF := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1 hl2).1
        rcases hor with h1 | h2
        · let u : WedgeLineUser ℝ := ⟨w, kd, (Dw[w]).line₂.toData⟩
          have hu_mem : u ∈ users[i]! :=
            (hD.users_iff i hi u).2 ⟨hw, hw, hk_eq.symm, Or.inl ⟨h1, rfl⟩⟩
          refine ⟨u, ⟨hu_mem, rfl, ?_⟩, rfl⟩
          have hi1_eq : i₁ = i := by
            have := hl1.trans h1
            rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          subst hi1_eq
          have hln : NonVerticalLine.mk (Dw[w]).line₂.toData.slope
              (Dw[w]).line₂.toData.intercept = getLine Ls i₂ := by rw [hl2]; rfl
          dsimp only [inFOf, u]; rw [hmk, hsignF, hln, hmid_sign i₂ hi₂ hne12.symm, ← hk_eq]
          rw [← hdec]; apply Bool.eq_iff_iff.2; simpa using hopenF.symm
        · let u : WedgeLineUser ℝ := ⟨w, kd, (Dw[w]).line₁.toData⟩
          have hu_mem : u ∈ users[i]! :=
            (hD.users_iff i hi u).2 ⟨hw, hw, hk_eq.symm, Or.inr ⟨h2, rfl⟩⟩
          refine ⟨u, ⟨hu_mem, rfl, ?_⟩, rfl⟩
          have hi2_eq : i₂ = i := by
            have := hl2.trans h2
            rw [getLine_eq_getElem hi₂, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          subst hi2_eq
          have hln : NonVerticalLine.mk (Dw[w]).line₁.toData.slope
              (Dw[w]).line₁.toData.intercept = getLine Ls i₁ := by rw [hl1]; rfl
          dsimp only [inFOf, u]; rw [hmk, hsignF, hln, hmid_sign i₁ hi₁ hne12, ← hk_eq]
          have hcomm : wedgeSignSat (Dw[w]).kind (faceSign f i₂) (faceSign f i₁) =
              wedgeSignSat (Dw[w]).kind (faceSign f i₁) (faceSign f i₂) := by
            cases (Dw[w]).kind <;> cases faceSign f i₁ <;> cases faceSign f i₂ <;> rfl
          rw [hcomm, ← hdec]; apply Bool.eq_iff_iff.2; simpa using hopenF.symm
    -- Show `SF \ SF'` = `img true` and `SF' \ SF` = `img false`!
    have hdiff_sub : SF \ SF' =
        ((users[i]!.filter fun u ↦ u.kind == kd && inFOf u).map
          WedgeLineUser.wedgeIdx).toFinset := by
      have h1 := himg true
      simp only [beq_true] at h1; rw [h1]
      ext w
      simp only [SF, SF', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hw, _, hk_eq, hq1⟩, hnot⟩
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx w hw
        have ho1 := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1 hl2).1
        have ho2 := (faceOpen_mem_doubleWedge_iff hqF' hi₁ hi₂ hl1 hl2).1
        have hor : (Dw[w]).line₁ = getLine Ls i ∨ (Dw[w]).line₂ = getLine Ls i := by
          by_contra hneither; push Not at hneither
          have h1ne : i₁ ≠ i := fun h ↦ hneither.1 (hl1.symm.trans (by rw [h]))
          have h2ne : i₂ ≠ i := fun h ↦ hneither.2 (hl2.symm.trans (by rw [h]))
          apply hnot
          refine ⟨hw, hw, hk_eq, ho2.2 ?_⟩
          rw [hother i₁ hi₁ h1ne, hother i₂ hi₂ h2ne]; exact ho1.1 hq1
        exact ⟨hw, hw, hk_eq, hor, hq1⟩
      · rintro ⟨hw, _, hk_eq, hor, hq1⟩
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx w hw
        have ho1 := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1 hl2).1
        have ho2 := (faceOpen_mem_doubleWedge_iff hqF' hi₁ hi₂ hl1 hl2).1
        refine ⟨⟨hw, hw, hk_eq, hq1⟩, fun ⟨_, _, _, hq2⟩ ↦ ?_⟩
        have hs1 := ho1.1 hq1; have hs2 := ho2.1 hq2
        rcases hor with h1 | h2
        · have hi1_eq : i₁ = i := by
            have := hl1.trans h1
            rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          rcases hi1_eq with rfl
          rw [hflip, hother i₂ hi₂ hne12.symm] at hs2
          cases hk' : (Dw[w]).kind <;> cases hb1 : faceSign f i₁ <;> cases hb2 : faceSign f i₂ <;>
            simp [hk', hb1, hb2] at hs1 hs2
        · have hi2_eq : i₂ = i := by
            have := hl2.trans h2
            rw [getLine_eq_getElem hi₂, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          rcases hi2_eq with rfl
          rw [hflip, hother i₁ hi₁ hne12] at hs2
          cases hk' : (Dw[w]).kind <;> cases hb1 : faceSign f i₁ <;> cases hb2 : faceSign f i₂ <;>
            simp [hk', hb1, hb2] at hs1 hs2
    have hdiff_add : SF' \ SF =
        ((users[i]!.filter fun u ↦ u.kind == kd && !inFOf u).map
          WedgeLineUser.wedgeIdx).toFinset := by
      have h1 := himg false
      have heq_f : (fun u : WedgeLineUser ℝ ↦ u.kind == kd && (inFOf u == false)) =
          (fun u : WedgeLineUser ℝ ↦ u.kind == kd && !inFOf u) := by
        funext u; cases inFOf u <;> rfl
      rw [heq_f] at h1; rw [h1]
      ext w
      simp only [SF, SF', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hw, _, hk_eq, hq2⟩, hnot⟩
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx w hw
        have ho1 := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1 hl2).1
        have ho2 := (faceOpen_mem_doubleWedge_iff hqF' hi₁ hi₂ hl1 hl2).1
        have hnq1 : qF ∉ (Dw[w]).toSet := fun h ↦ hnot ⟨hw, hw, hk_eq, h⟩
        have hor : (Dw[w]).line₁ = getLine Ls i ∨ (Dw[w]).line₂ = getLine Ls i := by
          by_contra hneither; push Not at hneither
          have h1ne : i₁ ≠ i := fun h ↦ hneither.1 (hl1.symm.trans (by rw [h]))
          have h2ne : i₂ ≠ i := fun h ↦ hneither.2 (hl2.symm.trans (by rw [h]))
          apply hnq1; apply ho1.2
          have := ho2.1 hq2; rwa [hother i₁ hi₁ h1ne, hother i₂ hi₂ h2ne] at this
        exact ⟨hw, hw, hk_eq, hor, hnq1⟩
      · rintro ⟨hw, _, hk_eq, hor, hnq1⟩
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx w hw
        have ho1 := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1 hl2).1
        have ho2 := (faceOpen_mem_doubleWedge_iff hqF' hi₁ hi₂ hl1 hl2).1
        have hs1 : wedgeSignSat (Dw[w]).kind (faceSign f i₁) (faceSign f i₂) = false :=
          Bool.eq_false_iff.2 fun h ↦ hnq1 (ho1.2 h)
        refine ⟨⟨hw, hw, hk_eq, ho2.2 ?_⟩, fun ⟨_, _, _, h⟩ ↦ hnq1 h⟩
        rcases hor with h1 | h2
        · have hi1_eq : i₁ = i := by
            have := hl1.trans h1
            rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          rcases hi1_eq with rfl
          rw [hflip, hother i₂ hi₂ hne12.symm]
          cases hk' : (Dw[w]).kind <;> cases hb1 : faceSign f i₁ <;> cases hb2 : faceSign f i₂ <;>
            simp [hk', hb1, hb2] at hs1 ⊢
        · have hi2_eq : i₂ = i := by
            have := hl2.trans h2
            rw [getLine_eq_getElem hi₂, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          rcases hi2_eq with rfl
          rw [hflip, hother i₁ hi₁ hne12]
          cases hk' : (Dw[w]).kind <;> cases hb1 : faceSign f i₁ <;> cases hb2 : faceSign f i₂ <;>
            simp [hk', hb1, hb2] at hs1 ⊢
    have hnd_sub : ((users[i]!.filter fun u ↦ u.kind == kd && inFOf u).map
        WedgeLineUser.wedgeIdx).Nodup := hnd_u.sublist ((List.filter_sublist).map _)
    have hnd_add : ((users[i]!.filter fun u ↦ u.kind == kd && !inFOf u).map
        WedgeLineUser.wedgeIdx).Nodup := hnd_u.sublist ((List.filter_sublist).map _)
    have hc_sub : (SF \ SF').card = nSub := by
      rw [hdiff_sub, List.toFinset_card_of_nodup hnd_sub, List.length_map]
    have hc_add : (SF' \ SF).card = nAdd := by
      rw [hdiff_add, List.toFinset_card_of_nodup hnd_add, List.length_map]
    have hle1 : (SF \ SF').card ≤ SF.card := Finset.card_le_card Finset.sdiff_subset
    have hbal : SF'.card + (SF \ SF').card = SF.card + (SF' \ SF).card := by
      have h1 := Finset.card_sdiff_add_card_inter SF SF'
      have h2 := Finset.card_sdiff_add_card_inter SF' SF
      rw [Finset.inter_comm] at h2; omega
    omega
  -- Bridge `List.filter` length to `Finset.range Dw.length` card!
  have hfilter_card : ∀ (P : DoubleWedge → Prop) (hdec : ∀ d, Decidable (P d)),
      (Dw.filter fun d ↦ @decide (P d) (hdec d)).length =
        ((Finset.range Dw.length).filter fun w ↦ ∃ hw : w < Dw.length, P Dw[w]).card := by
    intro P hdec
    have hfin : (Finset.univ.filter fun w : Fin Dw.length ↦ P Dw[w.val]).card =
        ((Finset.range Dw.length).filter fun w ↦ ∃ hw : w < Dw.length, P Dw[w]).card := by
      refine Finset.card_bij (fun (w : Fin Dw.length) _ ↦ w.val)
        (fun w hw ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 w.isLt, w.isLt,
          (Finset.mem_filter.1 hw).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun w hw ↦ ?_)
      obtain ⟨_, hwlt, hp⟩ := Finset.mem_filter.1 hw
      exact ⟨⟨w, hwlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩
    rw [← hfin]
    clear hfin
    suffices hL : ∀ L : List DoubleWedge,
        (L.filter fun d ↦ @decide (P d) (hdec d)).length =
          (Finset.univ.filter fun w : Fin L.length ↦ P L[w.val]).card from hL Dw
    intro L
    induction L with
    | nil => simp
    | cons x xs ihL =>
      simp only [List.length_cons, List.filter_cons, Fin.card_filter_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      by_cases hx : P x <;> simp [hx, ihL]
  have hb := hkind .bowtie
  have hh_k := hkind .hourglass
  dsimp only at hb hh_k
  rw [hcntF.1, hcntF'.1, hcntF.2, hcntF'.2,
    hfilter_card (fun d ↦ d.kind = .bowtie ∧ qF ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .hourglass ∧ qF ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .bowtie ∧ qF' ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .hourglass ∧ qF' ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2]
  simp only [Nat.zero_add]
  refine ⟨by convert hb.1, by convert hh_k.1, by convert hb.2, by convert hh_k.2⟩

/-- Scan the boundary half-edges of visited face `f` in the dual BFS, updating unvisited twin
neighbors. -/
def bfsProcessEdgesM {R : Type} [Inhabited R] (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) (bF hF : ℕ) :
    List ℕ → Array Bool → Array ℕ → Array ℕ → List ℕ →
      GeomM R (Array Bool × Array ℕ × Array ℕ × List ℕ)
  | [], vis, bowArr, hourArr, q => pure (vis, bowArr, hourArr, q)
  | h :: rest, vis, bowArr, hourArr, q => do
    gTick
    let e := D.hedges[h]!
    match e.supp, e.twin with
    | .arrLine i, some h' =>
      let f' := (D.hedges[h']!).face
      if vis[f']! then
        bfsProcessEdgesM D users bF hF rest vis bowArr hourArr q
      else
        let half ← gConst (1 / 2)
        let sx ← gAdd e.origX e.dstX
        let mx ← gMul sx half
        let sy ← gAdd e.origY e.dstY
        let my ← gMul sy half
        let (bA, bS, hA, hS) ← crossStepDeltaM e.sign mx my 0 0 0 0 users[i]!
        let vis' := vis.set! f' true
        let bowArr' := bowArr.set! f' (bF + bA - bS)
        let hourArr' := hourArr.set! f' (hF + hA - hS)
        bfsProcessEdgesM D users bF hF rest vis' bowArr' hourArr' (f' :: q)
    | _, _ => bfsProcessEdgesM D users bF hF rest vis bowArr hourArr q

/-- Fuel-bounded dual-graph BFS worklist loop (`fuel = D.faces.size`). -/
def bfsLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) :
    ℕ → Array Bool → Array ℕ → Array ℕ → List ℕ → GeomM R (Array ℕ × Array ℕ)
  | 0, _, bowArr, hourArr, _ => pure (bowArr, hourArr)
  | _ + 1, _, bowArr, hourArr, [] => pure (bowArr, hourArr)
  | fuel + 1, vis, bowArr, hourArr, f :: q => do
    gTick
    let (vis', bowArr', hourArr', q') ←
      bfsProcessEdgesM D users bowArr[f]! hourArr[f]! D.faces[f]! vis bowArr hourArr q
    bfsLoopM D users fuel vis' bowArr' hourArr' q'

/-- Compute exact open-cell `(bowCnt, hourCnt)` arrays for all faces of `D` in `O(n²)`
geometric operations. -/
def computeFaceCountsM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R))
    (D : LineArrDCEL R) (users : Array (List (WedgeLineUser R))) :
    GeomM R (Array ℕ × Array ℕ) := do
  let (x0, y0) ← faceAvgMidPtM D 0
  let (b0, h0) ← evalPointCountsM x0 y0 0 0 Dw
  let nF := D.faces.size
  let vis0 := (Array.replicate nF false).set! 0 true
  let bow0 := (Array.replicate nF 0).set! 0 b0
  let hour0 := (Array.replicate nF 0).set! 0 h0
  bfsLoopM D users nF vis0 bow0 hour0 [0]

/-- Cost of scanning one half-edge `h` during `bfsProcessEdgesM`. -/
@[expose] def edgeScanCost (D : LineArrDCEL ℝ) (users : Array (List (WedgeLineUser ℝ))) (h : ℕ) :
    ℕ :=
  match (D.hedges[h]!).supp with
  | .arrLine i => 7 * (users[i]!).length + 6
  | _ => 1

theorem edgeScanCost_of_arrLine {D : LineArrDCEL ℝ} {users : Array (List (WedgeLineUser ℝ))}
    {h i : ℕ} (hs : (D.hedges[h]!).supp = .arrLine i) :
    edgeScanCost D users h = 7 * (users[i]!).length + 6 := by
  simp [edgeScanCost, hs]

theorem edgeScanCost_of_box {D : LineArrDCEL ℝ} {users : Array (List (WedgeLineUser ℝ))}
    {h : ℕ} (hs : (D.hedges[h]!).supp.isBox = true) :
    edgeScanCost D users h = 1 := by
  cases he : (D.hedges[h]!).supp <;> simp [he] at hs ⊢ <;>
    simp [edgeScanCost, he]

/-- BFS loop invariant at the start of each iteration. -/
private structure BFSInv (Dw : List DoubleWedge) (Ls : List NonVerticalLine)
    (D : LineArrDCEL ℝ) (faceSign : ℕ → ℕ → Bool)
    (vis : Array Bool) (bowArr hourArr : Array ℕ) (done q : List ℕ) : Prop where
  vis_sz : vis.size = D.faces.size
  bow_sz : bowArr.size = D.faces.size
  hour_sz : hourArr.size = D.faces.size
  done_nd : done.Nodup
  q_nd : q.Nodup
  disj : ∀ f ∈ done, f ∉ q
  vis_iff : ∀ f, f < D.faces.size → (vis[f]! = true ↔ f ∈ done ∨ f ∈ q)
  done_lt : ∀ f ∈ done, f < D.faces.size
  q_lt : ∀ f ∈ q, f < D.faces.size
  zero_vis : vis[0]! = true
  done_closed : ∀ f ∈ done, ∀ f', DualAdj Ls.length D f f' → vis[f']! = true
  counts_ok : ∀ f, f < D.faces.size → vis[f]! = true →
    bowArr[f]! = exactBowCount Dw D f ∧
    hourArr[f]! = exactHourCount Dw D f

private theorem eval_bfsProcessEdgesM {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f bF hF : ℕ} (hf : f < D.faces.size)
    (hbF : bF = exactBowCount Dw D f)
    (hhF : hF = exactHourCount Dw D f) :
    ∀ (hs : List ℕ), (∀ h ∈ hs, h ∈ D.faces[f]!) →
    ∀ (vis : Array Bool) (bowArr hourArr : Array ℕ) (done q : List ℕ),
      vis.size = D.faces.size → bowArr.size = D.faces.size → hourArr.size = D.faces.size →
      done.Nodup → q.Nodup → (∀ x ∈ done, x ∉ q) →
      (∀ x, x < D.faces.size → (vis[x]! = true ↔ x ∈ done ∨ x ∈ q)) →
      (∀ x ∈ done, x < D.faces.size) → (∀ x ∈ q, x < D.faces.size) →
      (∀ x, x < D.faces.size → vis[x]! = true →
        bowArr[x]! = exactBowCount Dw D x ∧
        hourArr[x]! = exactHourCount Dw D x) →
      let res := (bfsProcessEdgesM D users bF hF hs vis bowArr hourArr q).eval realGeomOracle
      res.1.size = D.faces.size ∧ res.2.1.size = D.faces.size ∧ res.2.2.1.size = D.faces.size ∧
      res.2.2.2.Nodup ∧ (∀ x ∈ done, x ∉ res.2.2.2) ∧
      (∀ x, x < D.faces.size → (res.1[x]! = true ↔ x ∈ done ∨ x ∈ res.2.2.2)) ∧
      (∀ x ∈ res.2.2.2, x < D.faces.size) ∧
      (∀ x, x < D.faces.size → vis[x]! = true → res.1[x]! = true) ∧
      (∀ h ∈ hs, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
        ∀ h', (D.hedges[h]!).twin = some h' → res.1[(D.hedges[h']!).face]! = true) ∧
      (∀ x, x < D.faces.size → res.1[x]! = true →
        res.2.1[x]! = exactBowCount Dw D x ∧
        res.2.2.1[x]! = exactHourCount Dw D x) ∧
      (bfsProcessEdgesM D users bF hF hs vis bowArr hourArr q).countQueries realGeomOracle ≤
        (hs.map (edgeScanCost D users)).sum := by
  intro hs
  induction hs with
  | nil =>
    intro _ vis bowArr hourArr done q hvs hbs hhs hdnd hqnd hdisj hvis hdlt hqlt hcnt
    simp only [bfsProcessEdgesM, eval_pure, countQueries_pure, List.map_nil, List.sum_nil]
    exact ⟨hvs, hbs, hhs, hqnd, hdisj, hvis, hqlt, fun _ _ h ↦ h, (fun _ h ↦ by cases h), hcnt,
      le_rfl⟩
  | cons h rest ih =>
    intro hsub vis bowArr hourArr done q hvs hbs hhs hdnd hqnd hdisj hvis hdlt hqlt hcnt
    have hh_mem : h ∈ D.faces[f]! := hsub h List.mem_cons_self
    have hrest_sub : ∀ x ∈ rest, x ∈ D.faces[f]! := fun x hx ↦ hsub x (List.mem_cons_of_mem h hx)
    simp only [bfsProcessEdgesM, eval_bind, countQueries_bind, countQueries_gTick,
      List.map_cons, List.sum_cons]
    cases hsu : (D.hedges[h]!).supp with
    | arrLine i =>
      have hi : i < Ls.length := by
        have hv := ((hV.face_valid f hf).supp_valid h hh_mem).1; rw [hsu] at hv; exact hv
      have hts := hV.twin_symm f hf h hh_mem
      rw [hsu] at hts
      obtain ⟨h', htw, _, hf'_lt, _, _, _, _, _, _, _, _⟩ := hts
      rw [htw]; dsimp only
      set f' := (D.hedges[h']!).face
      by_cases hvis' : vis[f']! = true
      · simp only [hvis', ↓reduceIte]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rq⟩ :=
          ih hrest_sub vis bowArr hourArr done q hvs hbs hhs hdnd hqnd hdisj hvis hdlt hqlt hcnt
        refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, fun x hx j hj hsx h2 htw2 ↦ ?_, r10, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hm
          · rw [htw] at htw2; cases htw2; exact r8 f' hf'_lt hvis'
          · exact r9 x hm j hj hsx h2 htw2
        · have hec : edgeScanCost D users h = 7 * (users[i]!).length + 6 := by
            simp [edgeScanCost, hsu]
          omega
      · have hvf : vis[f']! = false := Bool.eq_false_iff.2 hvis'
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind,
          eval_gConst, eval_gAdd, eval_gMul, countQueries_gConst, countQueries_gAdd,
          countQueries_gMul]
        have hmx : ((D.hedges[h]!).origX + (D.hedges[h]!).dstX) * ((1 / 2 : ℚ) : ℝ) =
            (D.hedges[h]!).midPt 0 := by simp [HalfEdge.midPt_eq]; ring
        have hmy : ((D.hedges[h]!).origY + (D.hedges[h]!).dstY) * ((1 / 2 : ℚ) : ℝ) =
            (D.hedges[h]!).midPt 1 := by simp [HalfEdge.midPt_eq]; ring
        rw [hmx, hmy]
        have htr := crossStepDeltaM_exact_transition hD hV hf hh_mem hi hsu htw
        set cRes := (crossStepDeltaM (D.hedges[h]!).sign ((D.hedges[h]!).midPt 0)
          ((D.hedges[h]!).midPt 1) 0 0 0 0 users[i]!).eval realGeomOracle
        have hf'_not : f' ∉ done ∧ f' ∉ q := by
          have h1 := (hvis f' hf'_lt).not; rw [hvf] at h1; simpa using h1
        have hvs' : (vis.set! f' true).size = D.faces.size := by simp [hvs]
        have hbs' : (bowArr.set! f' (bF + cRes.1 - cRes.2.1)).size = D.faces.size := by simp [hbs]
        have hhs' : (hourArr.set! f' (hF + cRes.2.2.1 - cRes.2.2.2)).size = D.faces.size := by
          simp [hhs]
        have hvis' : ∀ x, x < D.faces.size →
            ((vis.set! f' true)[x]! = true ↔ x ∈ done ∨ x ∈ f' :: q) := by
          intro x hx
          by_cases hxf : x = f'
          · subst hxf; rw [array_getElem!_set!_self vis (by omega) true]; simp
          · rw [array_getElem!_set!_ne vis hxf true, hvis x hx, List.mem_cons]
            exact ⟨fun h ↦ h.elim Or.inl (fun hm ↦ Or.inr (Or.inr hm)),
              fun h ↦ by
                rcases h with h | (rfl | h)
                · exact Or.inl h
                · exact absurd rfl hxf
                · exact Or.inr h⟩
        have hcnt' : ∀ x, x < D.faces.size → (vis.set! f' true)[x]! = true →
            (bowArr.set! f' (bF + cRes.1 - cRes.2.1))[x]! =
              exactBowCount Dw D x ∧
            (hourArr.set! f' (hF + cRes.2.2.1 - cRes.2.2.2))[x]! =
              exactHourCount Dw D x := by
          intro x hx hxv
          by_cases hxf : x = f'
          · subst hxf
            rw [array_getElem!_set!_self bowArr (by omega) _,
              array_getElem!_set!_self hourArr (by omega) _]
            exact ⟨by rw [hbF, ← htr.2.2.1], by rw [hhF, ← htr.2.2.2]⟩
          · rw [array_getElem!_set!_ne vis hxf true] at hxv
            rw [array_getElem!_set!_ne bowArr hxf _,
              array_getElem!_set!_ne hourArr hxf _]
            exact hcnt x hx hxv
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rq⟩ :=
          ih hrest_sub (vis.set! f' true) (bowArr.set! f' (bF + cRes.1 - cRes.2.1))
            (hourArr.set! f' (hF + cRes.2.2.1 - cRes.2.2.2)) done (f' :: q)
            hvs' hbs' hhs' hdnd (List.nodup_cons.2 ⟨hf'_not.2, hqnd⟩)
            (fun x hx hm ↦ by
              rcases List.mem_cons.1 hm with rfl | hm'
              · exact hf'_not.1 hx
              · exact hdisj x hx hm')
            hvis' hdlt (fun x hx ↦ by
              rcases List.mem_cons.1 hx with rfl | hm
              · exact hf'_lt
              · exact hqlt x hm)
            hcnt'
        refine ⟨r1, r2, r3, r4, r5, r6, r7, fun x hx hxv ↦ r8 x hx ?_,
          fun x hx j hj hsx h2 htw2 ↦ ?_, r10, ?_⟩
        · by_cases hxf : x = f'
          · subst hxf; exact array_getElem!_set!_self vis (by omega) true
          · rw [array_getElem!_set!_ne vis hxf true]; exact hxv
        · rcases List.mem_cons.1 hx with rfl | hm
          · rw [htw] at htw2; cases htw2
            exact r8 f' hf'_lt (array_getElem!_set!_self vis (by omega) true)
          · exact r9 x hm j hj hsx h2 htw2
        · have hqc := countQueries_crossStepDeltaM_le (D.hedges[h]!).sign
            ((D.hedges[h]!).midPt 0) ((D.hedges[h]!).midPt 1) 0 0 0 0 users[i]!
          have hec : edgeScanCost D users h = 7 * (users[i]!).length + 6 := by
            simp [edgeScanCost, hsu]
          change 1 + (1 + (1 + (1 + (1 + (1 +
            ((crossStepDeltaM (D.hedges[h]!).sign ((D.hedges[h]!).midPt 0)
                ((D.hedges[h]!).midPt 1) 0 0 0 0 users[i]!).countQueries realGeomOracle +
              (bfsProcessEdgesM D users bF hF rest (vis.set! f' true)
                (bowArr.set! f' (bF + cRes.1 - cRes.2.1))
                (hourArr.set! f' (hF + cRes.2.2.1 - cRes.2.2.2)) (f' :: q)).countQueries
                realGeomOracle)))))) ≤ _
          omega
    | boxLeft | boxRight | boxBottom | boxTop =>
      dsimp only
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rq⟩ :=
        ih hrest_sub vis bowArr hourArr done q hvs hbs hhs hdnd hqnd hdisj hvis hdlt hqlt hcnt
      refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, fun x hx j hj hsx h2 htw2 ↦ ?_, r10, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hm
        · rw [hsu] at hsx; cases hsx
        · exact r9 x hm j hj hsx h2 htw2
      · have hec : edgeScanCost D users h = 1 := by simp [edgeScanCost, hsu]
        omega

private theorem eval_bfsLoopM {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    ∀ (fuel : ℕ) (vis : Array Bool) (bowArr hourArr : Array ℕ) (done q : List ℕ),
      BFSInv Dw Ls D faceSign vis bowArr hourArr done q →
      D.faces.size - done.length ≤ fuel →
      let res := (bfsLoopM D users fuel vis bowArr hourArr q).eval realGeomOracle
      res.1.size = D.faces.size ∧ res.2.size = D.faces.size ∧
      (∀ f, f < D.faces.size →
        res.1[f]! = exactBowCount Dw D f ∧
        res.2[f]! = exactHourCount Dw D f) ∧
      ∃ processed : List ℕ, processed.Nodup ∧ (∀ f ∈ processed, f < D.faces.size ∧ f ∉ done) ∧
        (bfsLoopM D users fuel vis bowArr hourArr q).countQueries realGeomOracle ≤
          (processed.map fun f ↦ 1 + ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis bowArr hourArr done q hI hfuel
    -- Since `done.length ≥ D.faces.size`, `done` contains every `f < D.faces.size`, so `q = []`!
    have hdone_all : ∀ f, f < D.faces.size → f ∈ done := by
      have hsub : done.toFinset ⊆ Finset.range D.faces.size := fun x hx ↦
        Finset.mem_range.2 (hI.done_lt x (List.mem_toFinset.1 hx))
      have heq : done.toFinset = Finset.range D.faces.size := Finset.eq_of_subset_of_card_le hsub
        (by rw [List.toFinset_card_of_nodup hI.done_nd, Finset.card_range]; omega)
      intro f hf; exact List.mem_toFinset.1 (heq.symm ▸ Finset.mem_range.2 hf)
    refine ⟨hI.bow_sz, hI.hour_sz, fun f hf ↦ ?_, [], List.nodup_nil, (fun _ h ↦ by cases h),
      by simp [bfsLoopM]⟩
    exact hI.counts_ok f hf ((hI.vis_iff f hf).2 (Or.inl (hdone_all f hf)))
  | succ fuel ih =>
    intro vis bowArr hourArr done q hI hfuel
    cases q with
    | nil =>
      -- Every visited face is in `done`, closed under `DualAdj`, hence all faces are visited.
      have hall_vis : ∀ f, f < D.faces.size → vis[f]! = true := by
        intro f hf
        have hreach := validDCEL_dual_connected hV hf
        have h0_lt : 0 < D.faces.size := by omega
        have hstep : ∀ a b, Relation.ReflTransGen (DualAdj Ls.length D) a b →
            a < D.faces.size → vis[a]! = true → vis[b]! = true := by
          intro a b hr
          induction hr with
          | refl => intro _ h; exact h
          | @tail c _ _ hadj ihR =>
            intro ha hva
            have hvb := ihR ha hva
            have hb_done : c ∈ done := by
              rcases (hI.vis_iff c hadj.1).1 hvb with hm | hm
              · exact hm
              · cases hm
            exact hI.done_closed c hb_done _ hadj
        exact hstep 0 f hreach h0_lt hI.zero_vis
      refine ⟨hI.bow_sz, hI.hour_sz, fun f hf ↦ hI.counts_ok f hf (hall_vis f hf),
        [], List.nodup_nil, (fun _ h ↦ by cases h), by simp [bfsLoopM]⟩
    | cons f qTail =>
      have hf_lt : f < D.faces.size := hI.q_lt f List.mem_cons_self
      have hf_vis : vis[f]! = true := (hI.vis_iff f hf_lt).2 (Or.inr List.mem_cons_self)
      have hf_not_done : f ∉ done := fun hm ↦ hI.disj f hm List.mem_cons_self
      have ⟨hf_not_tail, htail_nd⟩ := List.nodup_cons.1 hI.q_nd
      have ⟨hbF, hhF⟩ := hI.counts_ok f hf_lt hf_vis
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rq⟩ :=
        eval_bfsProcessEdgesM hD hV hf_lt hbF hhF D.faces[f]! (fun _ h ↦ h) vis bowArr hourArr
          (f :: done) qTail hI.vis_sz hI.bow_sz hI.hour_sz
          (List.nodup_cons.2 ⟨hf_not_done, hI.done_nd⟩) htail_nd
          (fun x hx hm ↦ by
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact hf_not_tail hm
            · exact hI.disj x hx' (List.mem_cons_of_mem f hm))
          (fun x hx ↦ by
            rw [hI.vis_iff x hx, List.mem_cons, List.mem_cons]
            tauto)
          (fun x hx ↦ by
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact hf_lt
            · exact hI.done_lt x hx')
          (fun x hx ↦ hI.q_lt x (List.mem_cons_of_mem f hx))
          hI.counts_ok
      set pRes := (bfsProcessEdgesM D users bowArr[f]! hourArr[f]! D.faces[f]!
        vis bowArr hourArr qTail).eval realGeomOracle
      have hI' : BFSInv Dw Ls D faceSign pRes.1 pRes.2.1 pRes.2.2.1 (f :: done) pRes.2.2.2 := by
        refine ⟨r1, r2, r3, List.nodup_cons.2 ⟨hf_not_done, hI.done_nd⟩, r4, r5, r6,
          fun x hx ↦ by
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact hf_lt
            · exact hI.done_lt x hx',
          r7, r8 0 (by omega) hI.zero_vis, fun x hx y hadj ↦ ?_, r10⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · obtain ⟨_, _, h, hh, i, hi, hsu, h', htw, rfl⟩ := hadj
          exact r9 h hh i hi hsu h' htw
        · exact r8 y hadj.2.1 (hI.done_closed x hx' y hadj)
      have hfuel' : D.faces.size - (f :: done).length ≤ fuel := by simp; omega
      obtain ⟨h1, h2, h3, proc, hpnd, hpspec, hqRec⟩ :=
        ih pRes.1 pRes.2.1 pRes.2.2.1 (f :: done) pRes.2.2.2 hI' hfuel'
      simp only [bfsLoopM, eval_bind, countQueries_bind, countQueries_gTick]
      refine ⟨h1, h2, h3, f :: proc,
        List.nodup_cons.2 ⟨fun hm ↦ (hpspec f hm).2 List.mem_cons_self, hpnd⟩,
        fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hm
        · exact ⟨hf_lt, hf_not_done⟩
        · exact ⟨(hpspec x hm).1, fun h ↦ (hpspec x hm).2 (List.mem_cons_of_mem f h)⟩
      · simp only [List.map_cons, List.sum_cons]
        have hqRec' : (bfsLoopM D users fuel pRes.1 pRes.2.1 pRes.2.2.1 pRes.2.2.2).countQueries
            realGeomOracle ≤
            (proc.map fun f ↦ 1 + ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := hqRec
        change 1 + ((bfsProcessEdgesM D users bowArr[f]! hourArr[f]! D.faces[f]!
            vis bowArr hourArr qTail).countQueries realGeomOracle +
          (bfsLoopM D users fuel pRes.1 pRes.2.1 pRes.2.2.1 pRes.2.2.2).countQueries
            realGeomOracle) ≤ _
        omega

/-- Sum of `edgeScanCost` across all half-edges of all faces is `O(n²)`. -/
theorem sum_all_edgeScanCost_le {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    (fs : List ℕ) (hnd : fs.Nodup) (hsub : ∀ f ∈ fs, f < D.faces.size) :
    (fs.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum ≤
      12 * (Ls.length + 4) ^ 2 + 28 * (Ls.length + 3) * Dw.length := by
  classical
  -- Split `edgeScanCost`: `6` plus `7 * |users[i]|` on arrangement half-edges.
  have hpt : ∀ f, f < D.faces.size →
      ((D.faces[f]!).map (edgeScanCost D users)).sum ≤
        6 * (D.faces[f]!).length +
        ∑ i ∈ Finset.range Ls.length,
          if (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i) then
            7 * (users[i]!).length
          else 0 := by
    intro f hf
    have hfv := hV.face_valid f hf
    have haux : ∀ L : List ℕ, (∀ h ∈ L, h ∈ D.faces[f]!) →
        (L.map fun h ↦ (D.hedges[h]!).supp).Nodup →
        (L.map (edgeScanCost D users)).sum ≤
          6 * L.length +
          ∑ i ∈ Finset.range Ls.length,
            if (∃ h ∈ L, (D.hedges[h]!).supp = .arrLine i) then
              7 * (users[i]!).length
            else 0 := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons h tl ih =>
        intro hL hndS
        have ⟨hnot, htl_nd⟩ := List.nodup_cons.1 hndS
        have htl := ih (fun x hx ↦ hL x (List.mem_cons_of_mem h hx)) htl_nd
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        cases hsu : (D.hedges[h]!).supp with
        | arrLine i =>
          have hi : i < Ls.length := by
            have := (hfv.supp_valid h (hL h List.mem_cons_self)).1; rw [hsu] at this; exact this
          have hno_i : ¬∃ x ∈ tl, (D.hedges[x]!).supp = .arrLine i := by
            rintro ⟨x, hx, hsx⟩; apply hnot
            exact List.mem_map.2 ⟨x, hx, hsx.trans hsu.symm⟩
          have hsum_step : ∑ j ∈ Finset.range Ls.length,
                (if (∃ x ∈ h :: tl, (D.hedges[x]!).supp = .arrLine j) then
                  7 * (users[j]!).length else 0) =
              7 * (users[i]!).length +
              ∑ j ∈ Finset.range Ls.length,
                (if (∃ x ∈ tl, (D.hedges[x]!).supp = .arrLine j) then
                  7 * (users[j]!).length else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
            have h1 : (if (∃ x ∈ h :: tl, (D.hedges[x]!).supp = .arrLine i) then
                7 * (users[i]!).length else 0) = 7 * (users[i]!).length :=
              by simp [hsu]
            rw [h1]; congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
            simp only [hno_i, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjne : j ≠ i := (Finset.mem_erase.1 hj).1
            congr 1; exact propext ⟨fun ⟨x, hx, hsx⟩ ↦ by
              rcases List.mem_cons.1 hx with rfl | hm
              · rw [hsu] at hsx; cases hsx; exact absurd rfl hjne
              · exact ⟨x, hm, hsx⟩,
              fun ⟨x, hx, hsx⟩ ↦ ⟨x, List.mem_cons_of_mem h hx, hsx⟩⟩
          have hec : edgeScanCost D users h = 7 * (users[i]!).length + 6 := by
            simp [edgeScanCost, hsu]
          omega
        | boxLeft | boxRight | boxBottom | boxTop =>
          have hsum_eq : ∑ j ∈ Finset.range Ls.length,
                (if (∃ x ∈ h :: tl, (D.hedges[x]!).supp = .arrLine j) then
                  7 * (users[j]!).length else 0) =
              ∑ j ∈ Finset.range Ls.length,
                (if (∃ x ∈ tl, (D.hedges[x]!).supp = .arrLine j) then
                  7 * (users[j]!).length else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1; exact propext ⟨fun ⟨x, hx, hsx⟩ ↦ by
              rcases List.mem_cons.1 hx with rfl | hm
              · rw [hsu] at hsx; cases hsx
              · exact ⟨x, hm, hsx⟩,
              fun ⟨x, hx, hsx⟩ ↦ ⟨x, List.mem_cons_of_mem h hx, hsx⟩⟩
          have hec : edgeScanCost D users h = 1 := by simp [edgeScanCost, hsu]
          omega
    exact haux (D.faces[f]!) (fun _ h ↦ h) hfv.supp_nodup
  have hsum_deg : (fs.map fun f ↦ (D.faces[f]!).length).sum ≤ 2 * (Ls.length + 4) ^ 2 := by
    have h1 : (fs.map fun f ↦ (D.faces[f]!).length).sum =
        ∑ f ∈ fs.toFinset, (D.faces[f]!).length := by
      rw [← List.sum_toFinset _ hnd]
    have h2 : ∑ f ∈ fs.toFinset, (D.faces[f]!).length ≤
        ∑ f ∈ Finset.range D.faces.size, (D.faces[f]!).length :=
      Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.2 (hsub x (List.mem_toFinset.1 hx))
    have h3 : ∑ f ∈ Finset.range D.faces.size, (D.faces[f]!).length =
        ((List.range D.faces.size).map fun f ↦ (D.faces[f]!).length).sum := by
      have hndR : (List.range D.faces.size).Nodup := List.nodup_range
      rw [← List.sum_toFinset _ hndR, List.toFinset_range]
    linarith [sum_all_deg_le hV]
  have hsum_split : (fs.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum ≤
      6 * (fs.map fun f ↦ (D.faces[f]!).length).sum +
      ∑ f ∈ fs.toFinset, ∑ i ∈ Finset.range Ls.length,
        if (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i) then
          7 * (users[i]!).length
        else 0 := by
    rw [← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun f hf ↦ hpt f (hsub f (List.mem_toFinset.1 hf))
  have hswap : ∑ f ∈ fs.toFinset, ∑ i ∈ Finset.range Ls.length,
        (if (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i) then
          7 * (users[i]!).length else 0) ≤
      28 * (Ls.length + 3) * Dw.length := by
    rw [Finset.sum_comm]
    have husers_sum : ∑ i ∈ Finset.range Ls.length, (users[i]!).length = 2 * Dw.length := by
      have h1 : (users.toList.map List.length).sum =
          ∑ i ∈ Finset.range users.size, (users[i]!).length := by
        have haux : ∀ L : List (List (WedgeLineUser ℝ)),
            (L.map List.length).sum = ∑ i ∈ Finset.range L.length, (L[i]!).length := by
          intro L
          induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
            have h0 : (a :: as)[0]! = a := by simp
            rw [h0, ih, add_comm]; congr 1
        have h2 := haux users.toList
        rw [Array.length_toList] at h2
        rw [h2]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < users.size := Finset.mem_range.1 hk
        rw [getElem!_pos users.toList k (by simpa using hlt), getElem!_pos users k hlt]
        simp
      rw [← hD.users_sz, ← h1, hD.sum_len]
    calc ∑ i ∈ Finset.range Ls.length, ∑ f ∈ fs.toFinset,
            (if (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i) then
              7 * (users[i]!).length else 0)
        ≤ ∑ i ∈ Finset.range Ls.length, ∑ f ∈ Finset.range D.faces.size,
            (if (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i) then
              7 * (users[i]!).length else 0) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum_of_subset fun x hx ↦
            Finset.mem_range.2 (hsub x (List.mem_toFinset.1 hx))
      _ = ∑ i ∈ Finset.range Ls.length,
            ((Finset.range D.faces.size).filter fun f ↦
              ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i).card *
            (7 * (users[i]!).length) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite, Finset.sum_const,
            Finset.sum_const_zero, add_zero, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range Ls.length, (2 * (Ls.length + 3)) * (7 * (users[i]!).length) :=
          Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _
            (count_faces_on_arrLine_le hV (Finset.mem_range.1 hi))
      _ = 14 * (Ls.length + 3) * ∑ i ∈ Finset.range Ls.length, (users[i]!).length := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 28 * (Ls.length + 3) * Dw.length := by rw [husers_sum]; ring
  omega

/-- **Complete specification of `computeFaceCountsM`**: computes exact open-cell bowtie and
hourglass containment counts for every face of `D` in `O(n²)` geometric operations. -/
theorem eval_computeFaceCountsM {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    let res := (computeFaceCountsM (Dw.map DoubleWedge.toData) D users).eval realGeomOracle
    res.1.size = D.faces.size ∧ res.2.size = D.faces.size ∧
    (∀ f, f < D.faces.size →
      res.1[f]! = exactBowCount Dw D f ∧
      res.2[f]! = exactHourCount Dw D f) ∧
    (computeFaceCountsM (Dw.map DoubleWedge.toData) D users).countQueries realGeomOracle ≤
      30 * (Ls.length + 4) ^ 2 + 28 * (Ls.length + 3) * Dw.length + 13 * Dw.length + 4 := by
  have h0_lt : 0 < D.faces.size := by
    have hcov := hV.faces_cover
    -- Every valid DCEL has at least one face (pick a point in `(-xm, xm) × (-ym, ym)` off lines).
    by_contra h0; push Not at h0
    have hsz0 : D.faces.size = 0 := by omega
    -- Use `bbox_open_cell_witness_in_box` or `ArrBBox`: pick a point `(0, y)` off all lines!
    have hex_y : ∃ y : ℝ, -D.ym < y ∧ y < D.ym ∧ ∀ i, i < Ls.length →
        (getLine Ls i).toLine2D.eval (mkPt 0 y) ≠ 0 := by
      let bad : List ℝ := Ls.map fun ℓ ↦ ℓ.intercept
      let g : Fin (bad.length + 1) → ℝ := fun k ↦ D.ym / ((k.val : ℝ) + 2)
      have hg_inj : Function.Injective g := by
        intro a b hab
        have ha : (0 : ℝ) < (a.val : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (b.val : ℝ) + 2 := by positivity
        have h1 : (a.val : ℝ) = (b.val : ℝ) := by
          have := (div_eq_div_iff ha.ne' hb.ne').1 hab; nlinarith [hV.hbbox.2.1]
        exact Fin.ext (by exact_mod_cast h1)
      have hex_k : ∃ k : Fin (bad.length + 1), g k ∉ bad := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ.image g) ⊆ bad.toFinset := by
          intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
          exact List.mem_toFinset.2 (hall k)
        have hc1 : (Finset.univ.image g).card = bad.length + 1 := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
        have hc2 : bad.toFinset.card ≤ bad.length := List.toFinset_card_le bad
        have hc3 := Finset.card_le_card hsub; omega
      obtain ⟨k, hk⟩ := hex_k
      have hkpos : (0 : ℝ) < (k.val : ℝ) + 2 := by positivity
      have hym := hV.hbbox.2.1
      have hpos : 0 < g k := div_pos hym hkpos
      have hlt : g k < D.ym := (div_lt_iff₀ hkpos).2 (by nlinarith)
      refine ⟨g k, by linarith, hlt, fun i hi hev ↦ hk ?_⟩
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords, mkPt_zero, mkPt_one, mul_zero, zero_add] at hev
      exact List.mem_map.2 ⟨Ls[i], List.getElem_mem hi, by
        rw [getLine_eq_getElem hi] at hev; linarith⟩
    obtain ⟨y, hy1, hy2, hno⟩ := hex_y
    obtain ⟨f, hf, _⟩ := hcov (mkPt 0 y) (by simp; linarith [hV.hbbox.1])
      (by simp; linarith [hV.hbbox.1]) (by simpa using hy1) (by simpa using hy2) hno
    omega
  set p0 := (faceAvgMidPtM D 0).eval realGeomOracle
  have hp0_cnt := eval_evalPointCountsM Dw p0.1 p0.2 0 0
  set cnt0 := (evalPointCountsM p0.1 p0.2 0 0 (Dw.map DoubleWedge.toData)).eval realGeomOracle
  have hI0 : BFSInv Dw Ls D faceSign
      ((Array.replicate D.faces.size false).set! 0 true)
      ((Array.replicate D.faces.size 0).set! 0 cnt0.1)
      ((Array.replicate D.faces.size 0).set! 0 cnt0.2) [] [0] := by
    refine ⟨by simp, by simp, by simp, List.nodup_nil, List.nodup_singleton _,
      (fun _ h ↦ by cases h), fun f hf ↦ ?_, (fun _ h ↦ by cases h),
      (fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; exact h0_lt),
      by simp [Array.set!, h0_lt], (fun _ h ↦ by cases h), fun f hf hv ↦ ?_⟩
    · by_cases hf0 : f = 0
      · subst hf0; simp [Array.set!, h0_lt]
      · simp only [List.not_mem_nil, false_or, List.mem_singleton, hf0, iff_false]
        rw [array_getElem!_set!_ne (Array.replicate D.faces.size false) hf0 true,
          getElem!_pos _ f (by simp [hf])]
        simp
    · by_cases hf0 : f = 0
      · subst hf0
        rw [array_getElem!_set!_self (Array.replicate D.faces.size 0) (by simp [h0_lt]) cnt0.1,
          array_getElem!_set!_self (Array.replicate D.faces.size 0) (by simp [h0_lt]) cnt0.2]
        exact ⟨by simpa [exactBowCount] using hp0_cnt.1,
          by simpa [exactHourCount] using hp0_cnt.2⟩
      · exfalso
        rw [array_getElem!_set!_ne (Array.replicate D.faces.size false) hf0 true,
          getElem!_pos _ f (by simp [hf])] at hv
        simp at hv
  obtain ⟨h1, h2, h3, proc, hpnd, hpspec, hqLoop⟩ := eval_bfsLoopM hD hV D.faces.size _ _ _ [] [0]
    hI0 (by simp)
  have hq0 := countQueries_faceAvgMidPtM_le D 0
  have hq1 := countQueries_evalPointCountsM_le p0.1 p0.2 0 0 (Dw.map DoubleWedge.toData)
  rw [List.length_map] at hq1
  have hdeg0 : (D.faces[0]!).length ≤ 2 * (Ls.length + 4) ^ 2 := by
    have hsum := sum_all_deg_le hV
    have h0_mem : (D.faces[0]!).length ∈
        ((List.range D.faces.size).map fun f ↦ (D.faces[f]!).length) :=
      List.mem_map.2 ⟨0, List.mem_range.2 h0_lt, rfl⟩
    have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ h0_mem
    omega
  have hproc_len : proc.length ≤ 2 * (Ls.length + 4) ^ 2 := by
    have hsub : proc.toFinset ⊆ Finset.range D.faces.size := fun x hx ↦
      Finset.mem_range.2 (hpspec x (List.mem_toFinset.1 hx)).1
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hpnd, Finset.card_range] at hc
    exact hc.trans (faces_size_le hV)
  have hproc_sum : (proc.map fun f ↦ 1 + ((D.faces[f]!).map (edgeScanCost D users)).sum).sum ≤
      proc.length + (proc.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := by
    suffices ∀ L : List ℕ,
        (L.map fun f ↦ 1 + ((D.faces[f]!).map (edgeScanCost D users)).sum).sum ≤
          L.length + (L.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum from
      this proc
    intro L
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hscan := sum_all_edgeScanCost_le hD hV proc hpnd fun x hx ↦ (hpspec x hx).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [computeFaceCountsM, eval_bind] using h1
  · simpa [computeFaceCountsM, eval_bind] using h2
  · simpa [computeFaceCountsM, eval_bind] using h3
  · simp only [computeFaceCountsM, countQueries_bind]
    dsimp only [p0, cnt0] at hqLoop hq1
    omega

end Papers.arxiv_2604_23330

end
