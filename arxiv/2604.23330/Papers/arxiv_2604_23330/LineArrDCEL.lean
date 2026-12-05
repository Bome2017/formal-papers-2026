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

public import Papers.arxiv_2604_23330.DCELInsertStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incremental `O(m²)` Planar Line-Arrangement DCEL Construction

This module completes the incremental planar line-arrangement DCEL engine for Sections 4.2 and 4.3
of `arXiv:2604.23330`:

* `walkLineM`: walks line `k` across crossed faces of a valid DCEL from left to right, splitting
  each crossed face via `splitFaceM` and rotating around vertices via `rotateAroundVertexM`.
* `insertLineM`: inserts one line `Ls[k]` into a valid `ValidDCEL Ls k D faceSign` in `O(k)`
  geometric operations (`≤ 403 * k + 1651`), using the 2D Zone Theorem (`sum_zone_deg_le`).
* `buildLineArrDCELWithBBoxM` & `buildLineArrDCELM`: builds a `ValidDCEL Ls Ls.length` for any
  duplicate-free list `Ls` of `m` non-vertical lines in `O(m²)` operations
  (`≤ 412 * m ^ 2 + 1662 * m + 6`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Incremental DCEL construction algorithms in `GeomM R` -/

/-- Walk line `k` (`ld`) across `D` from left to right starting at crossed face `f`, stopping when
exiting through the right bounding-box wall `.boxRight`. -/
def walkLineM {R : Type} [Inhabited R] (k : ℕ) (ld : LineData R) :
    ℕ → LineArrDCEL R → ℕ → Option (ℕ × ℕ) → GeomM R (LineArrDCEL R)
  | 0, D, _, _ => pure D
  | fuel + 1, D, f, prevTwinPair => do
    gTick
    let res ← splitFaceM D k ld f prevTwinPair
    let D1 := res.dcel
    match res.outTwinOrig with
    | none => pure D1
    | some hNextTwin =>
      match res.outSplit with
      | some (hOutHi, hOutLo) =>
        let fNext := (D1.hedges[hNextTwin]!).face
        walkLineM k ld fuel D1 fNext (some (hOutHi, hOutLo))
      | none =>
        let fNext ← rotateAroundVertexM D1 ld res.outHedgeOrig D1.faces.size
        walkLineM k ld fuel D1 fNext none

/-- Insert line `k` (`ld`) into a valid DCEL `D` of the first `k` lines in `O(k)` queries. -/
def insertLineM {R : Type} [Inhabited R] (D : LineArrDCEL R) (k : ℕ) (ld : LineData R) :
    GeomM R (LineArrDCEL R) := do
  match ← findLeftEdgeLoopM D ld D.leftEdges with
  | none => pure D
  | some hStart =>
    let f₀ := (D.hedges[hStart]!).face
    let res₀ ← splitFaceM D k ld f₀ none
    let D1 := res₀.dcel
    let left' ← match res₀.inSplit with
      | some (hInHi, hInLo) => replaceInListM hStart [hInHi, hInLo] D1.leftEdges
      | none => pure D1.leftEdges
    let D1' : LineArrDCEL R := { D1 with leftEdges := left' }
    match res₀.outTwinOrig with
    | none => pure D1'
    | some hNextTwin =>
      match res₀.outSplit with
      | some (hOutHi, hOutLo) =>
        let fNext := (D1'.hedges[hNextTwin]!).face
        walkLineM k ld D.faces.size D1' fNext (some (hOutHi, hOutLo))
      | none =>
        let fNext ← rotateAroundVertexM D1' ld res₀.outHedgeOrig D1'.faces.size
        walkLineM k ld D.faces.size D1' fNext none

/-- Insert a remaining list of lines starting at index `k`. -/
def insertAllLinesM {R : Type} [Inhabited R] (D : LineArrDCEL R) (k : ℕ) :
    List (LineData R) → GeomM R (LineArrDCEL R)
  | [] => pure D
  | ld :: rest => do
    let D' ← insertLineM D k ld
    insertAllLinesM D' (k + 1) rest

/-- Build the planar line-arrangement DCEL inside a precomputed bounding box `[-xm, xm] × [-ym, ym]`
in `O(m²)` queries. -/
def buildLineArrDCELWithBBoxM {R : Type} [Inhabited R] (xm ym : R) (lines : List (LineData R)) :
    GeomM R (LineArrDCEL R) := do
  let D0 ← initBoxDCELM xm ym
  insertAllLinesM D0 0 lines

/-- Compute a valid bounding box and build the planar line-arrangement DCEL of `lines` in `O(m²)`
geometric operations. -/
def buildLineArrDCELM {R : Type} [Inhabited R] (lines : List (LineData R)) :
    GeomM R (LineArrDCEL R) := do
  let (xm, ym) ← computeBBoxM lines
  buildLineArrDCELWithBBoxM xm ym lines

/-! ### Part 2: Unified single-step advancement (`split_branch_outcome`) -/

private theorem with_leftEdges_agrees (D₀ D : LineArrDCEL ℝ) (L : List ℕ) (g : ℕ) :
    AgreesOnFace D₀ { D with leftEdges := L } g ↔ AgreesOnFace D₀ D g := Iff.rfl

private theorem with_leftEdges_twin (D : LineArrDCEL ℝ) (L : List ℕ) (h : ℕ) :
    TwinSymmAt { D with leftEdges := L } h ↔ TwinSymmAt D h := Iff.rfl

private theorem entry_edge_uniq {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ) (hk : k < Ls.length)
    (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ D.faces[f]!) (hh₂ : h₂ ∈ D.faces[f]!)
    (he₁ : isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h₁]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[h₁]!).dstPt))
    (he₂ : isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h₂]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[h₂]!).dstPt)) : h₁ = h₂ := by
  obtain ⟨i₁, hi₁, h1e⟩ := List.mem_iff_getElem.1 hh₁
  obtain ⟨i₂, hi₂, h2e⟩ := List.mem_iff_getElem.1 hh₂
  obtain ⟨iIn', _, _, _, _, _, _, hIn_uniq, _⟩ :=
    crossedFace_unique_entry_exit hfv hk hnodup hB hq₀ hq₀_on
  have h1 := hIn_uniq i₁ hi₁ (by rwa [getElem!_pos _ i₁ hi₁, h1e])
  have h2 := hIn_uniq i₂ hi₂ (by rwa [getElem!_pos _ i₂ hi₂, h2e])
  subst h1; subst h2; rw [← h1e, ← h2e]

private noncomputable def rotOfFace (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (f : ℕ) : List ℕ :=
  let cyc := D.faces[f]!
  let ann := cyc.map (classifyEdgePure D ℓ)
  let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  cyc.drop iIn ++ cyc.take iIn

private noncomputable def jOutOfFace (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (f : ℕ) : ℕ :=
  let ann := (D.faces[f]!).map (classifyEdgePure D ℓ)
  let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
    (ann.drop iIn ++ ann.take iIn)

private theorem hedge_supp_ne_boxLeft_of_x_gt {Ls : List NonVerticalLine} {xm ym : ℝ}
    {e : HalfEdge ℝ} {q : Pt}
    (hon : (e.supp.toLine Ls xm ym).eval q = 0) (hx : -xm < q 0) :
    e.supp ≠ .boxLeft := by
  intro hsupp
  rw [hsupp, EdgeSupport.toLine_boxLeft, Line2D.eval_vertical] at hon
  linarith

/-- Unified transition lemma for one `splitFaceM` call (shared by `insertLineM` on `f₀` and
`walkLineM` on subsequent crossed faces `fCur`). -/
private theorem split_branch_outcome {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ D : LineArrDCEL ℝ} {faceSign₀ : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D₀ faceSign₀) (hk : k < Ls.length)
    {splitFs uppers : List ℕ} {xCur : ℝ} {fCur : ℕ} {qCur : Pt}
    {prevTwinPair : Option (ℕ × ℕ)} {leftEdges' : List ℕ}
    (hxm : D.xm = D₀.xm) (hym : D.ym = D₀.ym)
    (hfsz : D.faces.size = D₀.faces.size + splitFs.length)
    (hhsz : D₀.hedges.size ≤ D.hedges.size)
    (hsp_nd : splitFs.Nodup) (hsp_lt : ∀ f ∈ splitFs, f < D₀.faces.size)
    (hsp_cr : ∀ f ∈ splitFs, ∃ q : Pt,
      cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) q ∧ (Ls[k]).toLine2D.eval q = 0)
    (hsp_x : ∀ f ∈ splitFs, ∀ p : Pt,
      cellClosed Ls k D₀.xm D₀.ym (faceSign₀ f) p → (Ls[k]).toLine2D.eval p = 0 → p 0 ≤ xCur)
    (hup_nd : uppers.Nodup)
    (hup_sp : ∀ g ∈ uppers, g < D₀.faces.size ∧
      (∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ g) q → (Ls[k]).toLine2D.eval q < 0) ∧
      ∃ p : Pt, (Ls[k]).toLine2D.eval p = 0 ∧ cellClosed Ls k D₀.xm D₀.ym (faceSign₀ g) p ∧
        p 0 ≤ xCur)
    (hfv_sp : ∀ f ∈ splitFs, FaceValid Ls (k + 1) D f (updateSign (faceSign₀ f) k true))
    (hfv_new : ∀ j, j < splitFs.length →
      FaceValid Ls (k + 1) D (D₀.faces.size + j) (updateSign (faceSign₀ splitFs[j]!) k false))
    (hag_un : ∀ g, g < D₀.faces.size → g ∉ splitFs → AgreesOnFace D₀ D g)
    (hcov_left : ∀ p : Pt, -D₀.xm < p 0 → p 0 < xCur → (Ls[k]).toLine2D.eval p = 0 →
      (∀ i, i < k → (getLine Ls i).toLine2D.eval p ≠ 0) →
      ∃ f ∈ splitFs, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) p)
    (hfCur_lt : fCur < D₀.faces.size) (hfCur_not : fCur ∉ splitFs)
    (hqCur_open : cellOpen Ls k D₀.xm D₀.ym (faceSign₀ fCur) qCur)
    (hqCur_s0 : (Ls[k]).toLine2D.eval qCur = 0)
    (hxCur_ge : -D₀.xm ≤ xCur) (hxCur_lt : xCur < qCur 0)
    (hprev_ok : ∀ th tl, prevTwinPair = some (th, tl) →
      th < D.hedges.size ∧ tl < D.hedges.size ∧ th ≠ tl ∧
      th ∉ D.faces[fCur]! ∧ tl ∉ D.faces[fCur]!)
    (hprev_spec : ∀ th tl, prevTwinPair = some (th, tl) →
      (D.hedges[th]!).face < D.faces.size ∧ th ∈ D.faces[(D.hedges[th]!).face]! ∧
      (D.hedges[tl]!).face < D.faces.size ∧ tl ∈ D.faces[(D.hedges[tl]!).face]! ∧
      (D.hedges[th]!).twin = none ∧ (D.hedges[tl]!).twin = none ∧
      ∃ hIn ∈ D₀.faces[fCur]!,
        (∃ i, i < k ∧ (D₀.hedges[hIn]!).supp = .arrLine i) ∧
        (∀ g, g < D.faces.size → ∀ e ∈ D.faces[g]!, (D.hedges[e]!).twin ≠ some hIn) ∧
        (Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).origPt < 0 ∧
        0 < (Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).dstPt ∧
        let eIn := D₀.hedges[hIn]!
        let qIn := edgeCrossPt eIn ((Ls[k]).toLine2D.eval eIn.origPt)
          ((Ls[k]).toLine2D.eval eIn.dstPt)
        qIn 0 = xCur ∧
        (D.hedges[th]!).origPt = qIn ∧ (D.hedges[th]!).dstPt = eIn.origPt ∧
        (D.hedges[th]!).supp = eIn.supp ∧ (D.hedges[th]!).sign = !eIn.sign ∧
        (D.hedges[tl]!).origPt = eIn.dstPt ∧ (D.hedges[tl]!).dstPt = qIn ∧
        (D.hedges[tl]!).supp = eIn.supp ∧ (D.hedges[tl]!).sign = !eIn.sign)
    (hnone_spec : prevTwinPair = none →
      ∀ hIn ∈ D₀.faces[fCur]!,
        isEntrySign ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).origPt)
          ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).dstPt) →
        ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).origPt = 0 ∨
          (D₀.hedges[hIn]!).supp = .boxLeft) ∧
        (edgeCrossPt (D₀.hedges[hIn]!) ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).origPt)
          ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).dstPt)) 0 = xCur)
    (htwin_old : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
      (∀ th tl, prevTwinPair = some (th, tl) → h ≠ th ∧ h ≠ tl ∧
        ¬(f = fCur ∧ isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h]!).origPt)
          ((Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt))) →
      TwinSymmAt D h)
    (hleft_nd : leftEdges'.Nodup)
    (hleft_len : leftEdges'.length = D₀.leftEdges.length + 1)
    (hleft_iff : ∀ h, h ∈ leftEdges' ↔
      let Dsp := ((splitFaceM D k (Ls[k]).toData fCur prevTwinPair).eval realGeomOracle).dcel
      ∃ f, f < Dsp.faces.size ∧ h ∈ Dsp.faces[f]! ∧ (Dsp.hedges[h]!).supp = .boxLeft) :
    let res := (splitFaceM D k (Ls[k]).toData fCur prevTwinPair).eval realGeomOracle
    let D1' : LineArrDCEL ℝ := { res.dcel with leftEdges := leftEdges' }
    (res.outTwinOrig = none ∧ WalkDone Ls k D₀ faceSign₀ D1' (splitFs ++ [fCur]) uppers) ∨
    (∃ hNextTwin hOutHi hOutLo xNext qNext,
      res.outTwinOrig = some hNextTwin ∧ res.outSplit = some (hOutHi, hOutLo) ∧
      WalkInv Ls k D₀ faceSign₀ D1' (splitFs ++ [fCur]) uppers xNext
        ((D1'.hedges[hNextTwin]!).face) qNext (some (hOutHi, hOutLo))) ∨
    (∃ hNextTwin upperNew fNext xNext qNext,
      res.outTwinOrig = some hNextTwin ∧ res.outSplit = none ∧
      (rotateAroundVertexM D1' (Ls[k]).toData res.outHedgeOrig D1'.faces.size).eval realGeomOracle =
        fNext ∧
      (rotateAroundVertexM D1' (Ls[k]).toData res.outHedgeOrig D1'.faces.size).countQueries
        realGeomOracle ≤ ((upperNew ++ [fNext]).map fun g ↦ (D₀.faces[g]!).length + 7).sum ∧
      upperNew.Nodup ∧ (∀ g ∈ upperNew, g ∉ uppers) ∧
      WalkInv Ls k D₀ faceSign₀ D1' (splitFs ++ [fCur]) (uppers ++ upperNew) xNext
        fNext qNext none) := by
  intro res D1'
  have hLk_eq : getLine Ls k = Ls[k] := getLine_eq_getElem hk
  have hagCur : AgreesOnFace D₀ D fCur := hag_un fCur hfCur_lt hfCur_not
  have hfvCur_D : FaceValid Ls k D fCur (faceSign₀ fCur) :=
    faceValid_of_agrees (hV.face_valid fCur hfCur_lt) hagCur hxm hym (by omega) hhsz
  have hB_D : BBoxValid Ls D.xm D.ym := by rw [hxm, hym]; exact hV.hbbox
  obtain ⟨inLo, inHi, outLo, outHi, hCLo, hCHi, F, hfv_lo, hfv_hi⟩ :=
    eval_splitFaceM hfvCur_D hk hV.hnodup hB_D (by rw [hxm, hym]; exact hqCur_open) hqCur_s0
      prevTwinPair hprev_ok
  set D1 := res.dcel
  set cyc := D.faces[fCur]!
  set s := (Ls[k]).toLine2D.eval
  set cycRot := rotOfFace D Ls[k] fCur
  set jOut := jOutOfFace D Ls[k] fCur
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set eIn := D.hedges[hIn]!
  set eOut := D.hedges[hOut]!
  set qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
  set qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
  set fNew := D.faces.size
  have hxm1 : D1'.xm = D₀.xm := F.xm_eq.trans hxm
  have hym1 : D1'.ym = D₀.ym := F.ym_eq.trans hym
  have hfsz1 : D1'.faces.size = D₀.faces.size + (splitFs ++ [fCur]).length := by
    have h1 : D1'.faces.size = D.faces.size + 1 := F.faces_sz
    simp only [List.length_append, List.length_singleton]; omega
  have hhsz1 : D₀.hedges.size ≤ D1'.hedges.size := by
    have h1 : D.hedges.size + 2 ≤ D1'.hedges.size := F.hedges_sz
    omega
  have hdecomp : cycRot = [hIn] ++ (cycRot.take jOut).drop 1 ++ [hOut] ++ cycRot.drop (jOut + 1) :=
    F.cycRot_decomp
  have hperm : cycRot.Perm cyc := F.cycRot_perm
  have hIn_mem : hIn ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hOut_mem : hOut ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hIn_mem0 : hIn ∈ D₀.faces[fCur]! := by rw [← hagCur.1]; exact hIn_mem
  have hOut_mem0 : hOut ∈ D₀.faces[fCur]! := by rw [← hagCur.1]; exact hOut_mem
  have heIn_eq0 : D₀.hedges[hIn]! = eIn := (hagCur.2 hIn hIn_mem0).symm
  have heOut_eq0 : D₀.hedges[hOut]! = eOut := (hagCur.2 hOut hOut_mem0).symm
  have hIn_ent : isEntrySign (s eIn.origPt) (s eIn.dstPt) := F.hIn_ent
  have hOut_ex : isExitSign (s eOut.origPt) (s eOut.dstPt) := F.hOut_ex
  have hqIn_lt : qIn 0 < qCur 0 := F.qIn_lt
  have hqOut_gt : qCur 0 < qOut 0 := F.qOut_gt
  have hqIn_spec := F.qIn_spec
  have hqOut_spec := F.qOut_spec
  have hqIn_s0 : s qIn = 0 := hqIn_spec.1
  have hqIn_cl : cellClosed Ls k D₀.xm D₀.ym (faceSign₀ fCur) qIn := by
    rw [← hxm, ← hym]; exact hqIn_spec.2.1
  have hqIn_on : (eIn.supp.toLine Ls D₀.xm D₀.ym).eval qIn = 0 := by
    rw [← hxm, ← hym]; exact hqIn_spec.2.2.1
  have hqOut_s0 : s qOut = 0 := hqOut_spec.1
  have hqOut_cl : cellClosed Ls k D₀.xm D₀.ym (faceSign₀ fCur) qOut := by
    rw [← hxm, ← hym]; exact hqOut_spec.2.1
  have hqOut_on : (eOut.supp.toLine Ls D₀.xm D₀.ym).eval qOut = 0 := by
    rw [← hxm, ← hym]; exact hqOut_spec.2.2.1
  have hprev_in_neg : ∀ th tl, prevTwinPair = some (th, tl) → s eIn.origPt < 0 := by
    intro th tl hpt
    obtain ⟨_, _, _, _, _, _, hIn0, hhIn0_mem, _, _, ho0, hd0, _⟩ := hprev_spec th tl hpt
    have hIn_eq : hIn0 = hIn := entry_edge_uniq hfvCur_D hk hV.hnodup hB_D
      (by rw [hxm, hym]; exact hqCur_open) hqCur_s0
      (by rw [← hagCur.1] at hhIn0_mem; exact hhIn0_mem)
      hIn_mem (by rw [hagCur.2 hIn0 hhIn0_mem]; exact Or.inl ⟨ho0, hd0⟩) hIn_ent
    subst hIn_eq; rwa [← heIn_eq0]
  -- Show `qIn 0 = xCur`.
  have hqIn_x : qIn 0 = xCur := by
    cases hpt : prevTwinPair with
    | none =>
      have hns := hnone_spec hpt hIn hIn_mem0 (by rw [heIn_eq0]; exact hIn_ent)
      rw [heIn_eq0] at hns; exact hns.2
    | some p =>
      rcases p with ⟨th, tl⟩
      obtain ⟨_, _, _, _, _, _, hIn0, hhIn0_mem, _, _, ho0, hd0, hspec0⟩ := hprev_spec th tl hpt
      have hIn_eq : hIn0 = hIn := entry_edge_uniq hfvCur_D hk hV.hnodup hB_D
        (by rw [hxm, hym]; exact hqCur_open) hqCur_s0
        (by rw [← hagCur.1] at hhIn0_mem; exact hhIn0_mem) hIn_mem
        (by rw [hagCur.2 hIn0 hhIn0_mem]; exact Or.inl ⟨ho0, hd0⟩) hIn_ent
      subst hIn_eq; rw [heIn_eq0] at hspec0; exact hspec0.1
  -- `hface_eq` on `D` (from `hfv_sp`, `hfv_new`, `hag_un`).
  have hface_eq : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
      h < D.hedges.size ∧ (D.hedges[h]!).face = f := by
    intro f hf h hh
    by_cases hlt : f < D₀.faces.size
    · by_cases hm : f ∈ splitFs
      · exact (hfv_sp f hm).hedges_valid h hh
      · have hag := hag_un f hlt hm
        rw [hag.1] at hh; rw [hag.2 h hh]
        have hv := (hV.face_valid f hlt).hedges_valid h hh
        exact ⟨by omega, hv.2⟩
    · have hj : f - D₀.faces.size < splitFs.length := by omega
      have hfeq : D₀.faces.size + (f - D₀.faces.size) = f := by omega
      have hvn := hfv_new (f - D₀.faces.size) hj
      rw [hfeq] at hvn; exact hvn.hedges_valid h hh
  -- `SplitFrame` preserves `FaceValid` on all previously split faces `f ∈ splitFs` and new faces.
  have hgeom_other : ∀ g, g < D.faces.size → g ≠ fCur →
      D1'.faces[g]! = D.faces[g]! ∧
      ∀ h ∈ D.faces[g]!, HalfEdgeGeomEq (D1'.hedges[h]!) (D.hedges[h]!) := by
    intro g hg hgne
    refine ⟨F.faces_other g hg hgne, fun h hh ↦ ?_⟩
    have hv := hface_eq g hg h hh
    have hh_not_cyc : h ∉ cyc := fun hm ↦ hgne (hv.2.symm.trans (hface_eq fCur (by omega) h hm).2)
    by_cases hth : ∃ th tl, prevTwinPair = some (th, tl) ∧ h = th
    · obtain ⟨th, tl, hpt, heq⟩ := hth
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpatch⟩ := F.in_neg (hprev_in_neg th tl hpt)
      change HalfEdgeGeomEq (D1.hedges[h]!) (D.hedges[h]!)
      rw [heq, (hpatch th tl hpt).1]; exact halfEdgeGeomEq_with_twin _ _
    · by_cases htl : ∃ th tl, prevTwinPair = some (th, tl) ∧ h = tl
      · obtain ⟨th, tl, hpt, heq⟩ := htl
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpatch⟩ := F.in_neg (hprev_in_neg th tl hpt)
        change HalfEdgeGeomEq (D1.hedges[h]!) (D.hedges[h]!)
        rw [heq, (hpatch th tl hpt).2]; exact halfEdgeGeomEq_with_twin _ _
      · change HalfEdgeGeomEq (D1.hedges[h]!) (D.hedges[h]!)
        rw [F.frame_old h hv.1 hh_not_cyc fun th tl hpt ↦
          ⟨fun heq ↦ hth ⟨th, tl, hpt, heq⟩, fun heq ↦ htl ⟨th, tl, hpt, heq⟩⟩]
        exact halfEdgeGeomEq_refl _
  -- Common post-split properties of `D1'` on `splitFs ++ [fCur]`:
  have hsp1_nd : (splitFs ++ [fCur]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hsp_nd, List.nodup_singleton _, fun a ha b hb hab ↦ by
      simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hfCur_not ha⟩
  have hsp1_lt : ∀ f ∈ splitFs ++ [fCur], f < D₀.faces.size := by
    intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hfe
    · exact hsp_lt f hf
    · rw [hfe]; exact hfCur_lt
  have hsp1_cr : ∀ f ∈ splitFs ++ [fCur], ∃ q : Pt,
      cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) q ∧ (getLine Ls k).toLine2D.eval q = 0 := by
    intro f hf; rw [hLk_eq]; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hfe
    · exact hsp_cr f hf
    · rw [hfe]; exact ⟨qCur, hqCur_open, hqCur_s0⟩
  have hsp1_x : ∀ f ∈ splitFs ++ [fCur], ∀ p : Pt,
      cellClosed Ls k D₀.xm D₀.ym (faceSign₀ f) p → (getLine Ls k).toLine2D.eval p = 0 →
      p 0 ≤ qOut 0 := by
    intro f hf p hp hp0; rw [hLk_eq] at hp0
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hfe
    · linarith [hsp_x f hf p hp hp0]
    · rw [hfe] at hp
      have hbd := crossedFace_line_x_bounds (hV.face_valid fCur hfCur_lt) hk hqCur_open hqCur_s0
        hIn_mem0 hOut_mem0 (by rw [heIn_eq0]; exact hqIn_lt) (by rw [heOut_eq0]; exact hqOut_gt)
        (by rw [heIn_eq0]; exact hqIn_on) (by rw [heOut_eq0]; exact hqOut_on)
        (by rw [heIn_eq0]; exact hqIn_s0) (by rw [heOut_eq0]; exact hqOut_s0) hp hp0
      rw [heOut_eq0] at hbd; exact hbd.2
  have hfv1_sp : ∀ f ∈ splitFs ++ [fCur],
      FaceValid Ls (k + 1) D1' f (updateSign (faceSign₀ f) k true) := by
    intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hfe
    · have hne : f ≠ fCur := fun h ↦ hfCur_not (h ▸ hf)
      have hflt : f < D.faces.size := by have := hsp_lt f hf; omega
      obtain ⟨hcyc_eq, hgeom⟩ := hgeom_other f hflt hne
      have hhs1 : D.hedges.size ≤ D1'.hedges.size := by
        have h1 : D.hedges.size + 2 ≤ D1'.hedges.size := F.hedges_sz; omega
      exact faceValid_of_geom_eq (hfv_sp f hf) F.xm_eq F.ym_eq (by rw [hfsz1]; simp; omega)
        hcyc_eq hhs1 hgeom
    · rw [hfe]
      exact faceValid_of_geom_eq hfv_lo rfl rfl (by rw [hfsz1]; simp; omega) rfl le_rfl
        fun _ _ ↦ halfEdgeGeomEq_refl _
  have hfv1_new : ∀ j, j < (splitFs ++ [fCur]).length →
      FaceValid Ls (k + 1) D1' (D₀.faces.size + j)
        (updateSign (faceSign₀ (splitFs ++ [fCur])[j]!) k false) := by
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < splitFs.length
    · have hget : (splitFs ++ [fCur])[j]! = splitFs[j]! := by
        rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left hlt,
          getElem!_pos _ j hlt]
      rw [hget]
      have hne : D₀.faces.size + j ≠ fCur := by omega
      obtain ⟨hcyc_eq, hgeom⟩ := hgeom_other (D₀.faces.size + j) (by omega) hne
      have hhs1 : D.hedges.size ≤ D1'.hedges.size := by
        have h1 : D.hedges.size + 2 ≤ D1'.hedges.size := F.hedges_sz; omega
      exact faceValid_of_geom_eq (hfv_new j hlt) F.xm_eq F.ym_eq (by rw [hfsz1]; simp; omega)
        hcyc_eq hhs1 hgeom
    · have hjeq : j = splitFs.length := by omega
      subst hjeq
      have hget : (splitFs ++ [fCur])[splitFs.length]! = fCur := by
        rw [getElem!_pos _ splitFs.length (by simp), List.getElem_append_right le_rfl]; simp
      rw [hget, ← hfsz]
      exact faceValid_of_geom_eq hfv_hi rfl rfl (by rw [hfsz1]; simp; omega) rfl le_rfl
        fun _ _ ↦ halfEdgeGeomEq_refl _
  have hag1_un : ∀ g, g < D₀.faces.size → g ∉ splitFs ++ [fCur] → AgreesOnFace D₀ D1' g := by
    intro g hg hgn
    have hgn1 : g ∉ splitFs := fun hm ↦ hgn (List.mem_append_left _ hm)
    have hgne : g ≠ fCur := fun heq ↦ hgn (List.mem_append_right _ (by simp [heq]))
    have hag0 := hag_un g hg hgn1
    refine ⟨(F.faces_other g (by omega) hgne).trans hag0.1, fun h hh ↦ ?_⟩
    have hv := (hV.face_valid g hg).hedges_valid h hh
    have hh_not_cyc : h ∉ cyc := fun hm ↦ by
      change h ∈ D.faces[fCur]! at hm; rw [hagCur.1] at hm
      exact hgne (hv.2.symm.trans ((hV.face_valid fCur hfCur_lt).hedges_valid h hm).2)
    have hnot_th_tl : ∀ th tl, prevTwinPair = some (th, tl) → h ≠ th ∧ h ≠ tl := by
      intro th tl hpt
      constructor
      · intro heq; subst heq
        obtain ⟨_, _, _, _, hth_n, _, hIn0, _, ⟨i, _, hs_in0⟩, _, _, _, _, _, _, hth_su, _⟩ :=
          hprev_spec h tl hpt
        have hts0 := hV.twin_symm g hg h hh
        rw [hag0.2 h hh] at hth_n hth_su
        rw [hth_su, hs_in0] at hts0
        obtain ⟨h', htw', _⟩ := hts0; rw [hth_n] at htw'; cases htw'
      · intro heq; subst heq
        obtain ⟨_, _, _, _, _, htl_n, hIn0, _, ⟨i, _, hs_in0⟩, _, _, _, _, _, _, _, _, _, _,
          htl_su, _⟩ := hprev_spec th h hpt
        have hts0 := hV.twin_symm g hg h hh
        rw [hag0.2 h hh] at htl_n htl_su
        rw [htl_su, hs_in0] at hts0
        obtain ⟨h', htw', _⟩ := hts0; rw [htl_n] at htw'; cases htw'
    change D1.hedges[h]! = D₀.hedges[h]!
    rw [F.frame_old h (by omega) hh_not_cyc hnot_th_tl, hag0.2 h hh]
  have hcov1 : ∀ p : Pt, -D₀.xm < p 0 → p 0 < qOut 0 → (getLine Ls k).toLine2D.eval p = 0 →
      (∀ i, i < k → (getLine Ls i).toLine2D.eval p ≠ 0) →
      ∃ f ∈ splitFs ++ [fCur], cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) p := by
    intro p hpx1 hpx2 hp0 hp_ne
    rw [hLk_eq] at hp0
    rcases lt_trichotomy (p 0) xCur with hlt | heq | hgt
    · obtain ⟨f, hf, hopen⟩ := hcov_left p hpx1 hlt hp0 hp_ne
      exact ⟨f, List.mem_append_left _ hf, hopen⟩
    · exfalso
      have hgt_left : -D₀.xm < xCur := by linarith
      have hqIn_x1 : -D₀.xm < qIn 0 := by linarith
      have hqIn_x2 : qIn 0 < D₀.xm := by
        have := ((cellOpen_iff Ls k D₀.xm D₀.ym (faceSign₀ fCur) qCur).1 hqCur_open).1.2.1
        linarith
      have hqIn_y : |qIn 1| < D₀.ym := by
        have hy : qIn 1 = (Ls[k]).eval (qIn 0) := by
          have h1 := hqIn_s0; simp only [s, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at h1
          simp only [NonVerticalLine.eval_coords]; linarith
        rw [hy]
        exact bbox_abs_eval_lt hV.hbbox (List.getElem_mem hk) (abs_le.2 ⟨hqIn_x1.le, hqIn_x2.le⟩)
      have ⟨hqIn_y1, hqIn_y2⟩ := abs_lt.1 hqIn_y
      obtain ⟨i, hi, hs_i⟩ := edge_through_interior_pt_arrLine (hV.face_valid fCur hfCur_lt)
        hIn_mem0 (by rw [heIn_eq0]; exact hqIn_on) hqIn_x1 hqIn_x2 hqIn_y1 hqIn_y2
      have hp_eq_qIn : p = qIn := by
        have hy : ∀ r : Pt, s r = 0 → r 1 = (Ls[k]).slope * r 0 + (Ls[k]).intercept := by
          intro r hr; simp only [s, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr; linarith
        exact pt_ext (by linarith) (by rw [hy p hp0, hy qIn hqIn_s0, heq, hqIn_x])
      apply hp_ne i hi
      rw [hp_eq_qIn]; rw [heIn_eq0] at hs_i; rw [hs_i] at hqIn_on; exact hqIn_on
    · exact ⟨fCur, List.mem_append_right _ (by simp),
        cellOpen_of_between_on_line hk hqCur_open hqCur_s0 hqIn_cl hqIn_s0 hqOut_cl hqOut_s0 hp0
          (by linarith) hpx2 hqIn_lt hqOut_gt⟩
  have htwin1 := split_twin_step hV hk hfCur_lt hxm hym (by omega) hhsz hagCur hqCur_open hqCur_s0
    hprev_ok
    (fun th tl hpt ↦ by
      obtain ⟨a, b, c, d, e, f, hIn0, hm, harr, hnt, ho, hd, _, rest⟩ := hprev_spec th tl hpt
      exact ⟨a, b, c, d, e, f, hIn0, hm, harr, hnt, ho, hd, rest⟩)
    hface_eq (fun hpt hIn0 hm hent ↦ (hnone_spec hpt hIn0 hm hent).1) htwin_old F
  -- Now branch on `hOut_ex` (`0 < s eOut.origPt` vs `s eOut.origPt = 0`)!
  rcases hOut_ex with ⟨ho_pos, hd_neg⟩ | ⟨ho_zero, hd_neg⟩
  · -- Interior exit crossing: either `.boxRight` (stop!) or `.arrLine i` (edge transition!)
    obtain ⟨hOutHi, hOutLo, houtSp, hloL_out, hhiL_out, hhOutHi_ge, hhOutLo_ge, hhOutHi_lt,
      hhOutLo_lt, hhOut_ne, hOutLo_read, hOutHi_read⟩ := F.out_pos ho_pos
    have hOutLo_r' : D1'.hedges[hOutLo]! =
        HalfEdge.mk eOut.origX eOut.origY (qOut 0) (qOut 1) eOut.supp eOut.sign none fCur :=
      hOutLo_read
    have hOutHi_r' : D1'.hedges[hOutHi]! =
        HalfEdge.mk (qOut 0) (qOut 1) eOut.dstX eOut.dstY eOut.supp eOut.sign none fNew :=
      hOutHi_read
    have htrans := nextCrossedFace_of_edge_exit hV hk hfCur_lt hqCur_open hqCur_s0 hOut_mem0
      (by rw [heOut_eq0]; exact ho_pos) (by rw [heOut_eq0]; exact hd_neg)
      (by rw [heOut_eq0]; exact hqOut_gt)
    dsimp only at htrans; rw [heOut_eq0] at htrans
    rcases htrans with ⟨hbr_supp, hbr_tw, hqOut_xm⟩ |
      ⟨i, hNextTwin, hi_lt, harr_supp, htw_eq, hfNext_lt, hfNext_ne, htw_mem0,
        qNext, hqNext_open, hqNext_s0, hqNext_gt⟩
    · -- Case 1: `.boxRight` termination → `WalkDone`!
      left
      have houtTw_none : res.outTwinOrig = none := F.outTwin_eq.trans hbr_tw
      refine ⟨houtTw_none, hxm1, hym1, hfsz1, hhsz1, hsp1_nd, hsp1_lt, hsp1_cr, hup_nd,
        fun g hg ↦ by
          obtain ⟨h1, h2, p, hp0, hpcl, _⟩ := hup_sp g hg
          exact ⟨h1, by rwa [hLk_eq], p, by rwa [hLk_eq], hpcl⟩,
        hfv1_sp, hfv1_new, hag1_un, fun p h1 h2 h3 h4 ↦ hcov1 p h1 (by linarith) h3 h4,
        hleft_nd, hleft_len, hleft_iff, fun f hf h hh ↦
          htwin1 f hf h hh fun _ _ _ _ htw' ↦ by rw [houtTw_none] at htw'; cases htw'⟩
    · -- Case 2: interior `.arrLine i` exit → `WalkInv` with `some (hOutHi, hOutLo)`!
      right; left
      have houtTw_some : res.outTwinOrig = some hNextTwin := F.outTwin_eq.trans htw_eq
      set fNext := (D₀.hedges[hNextTwin]!).face
      have hfNext_not_sp : fNext ∉ splitFs ++ [fCur] := fun hm ↦ by
        have hle := hsp1_x fNext hm qNext (cellOpen_subset_cellClosed hqNext_open)
          (by rw [hLk_eq]; exact hqNext_s0)
        linarith
      have hagNext : AgreesOnFace D₀ D1' fNext := hag1_un fNext hfNext_lt hfNext_not_sp
      have heNext_eq : D1'.hedges[hNextTwin]! = D₀.hedges[hNextTwin]! :=
        hagNext.2 hNextTwin htw_mem0
      have hts0 := hV.twin_symm fCur hfCur_lt hOut hOut_mem0
      rw [heOut_eq0, harr_supp] at hts0
      obtain ⟨hNT', htw_eq', hNT_lt0, _, _, hNT_tw, hNT_orig, hNT_dst, hNT_supp, hNT_sign, _, _⟩ :=
        hts0
      rw [htw_eq] at htw_eq'; cases htw_eq'
      have hNT_so : s (D₀.hedges[hNextTwin]!).origPt < 0 := by rw [hNT_orig]; exact hd_neg
      have hNT_sd : 0 < s (D₀.hedges[hNextTwin]!).dstPt := by rw [hNT_dst]; exact ho_pos
      -- `edgeCrossPt` of `hNextTwin` equals `qOut`!
      have hqInNext_eq : edgeCrossPt (D₀.hedges[hNextTwin]!)
          (s (D₀.hedges[hNextTwin]!).origPt) (s (D₀.hedges[hNextTwin]!).dstPt) = qOut := by
        have hsp1 := edgeCrossPt_spec (hV.face_valid fNext hfNext_lt) hk htw_mem0
          (Or.inl (Or.inl ⟨hNT_so, hNT_sd⟩))
        obtain ⟨_, _, hq1⟩ := hsp1.2.2.2 hNT_so.ne
        obtain ⟨_, _, hq2⟩ := hqOut_spec.2.2.2 ho_pos.ne'
        have hden : (Ls[k]).toLine2D.eval eOut.origPt - (Ls[k]).toLine2D.eval eOut.dstPt ≠ 0 := by
          linarith
        have hden2 : (Ls[k]).toLine2D.eval eOut.dstPt - (Ls[k]).toLine2D.eval eOut.origPt ≠ 0 := by
          linarith
        have hq2' : qOut = (1 - s eOut.origPt / (s eOut.origPt - s eOut.dstPt)) • eOut.origPt +
            (s eOut.origPt / (s eOut.origPt - s eOut.dstPt)) • eOut.dstPt := hq2
        rw [hq1, hq2', hNT_orig, hNT_dst]
        dsimp only [s]
        apply pt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          field_simp [hden, hden2] <;> ring
      -- No half-edge in `D1'` has `.twin = some hNextTwin`!
      have hno_twin_next : ∀ g, g < D1'.faces.size → ∀ e ∈ D1'.faces[g]!,
          (D1'.hedges[e]!).twin ≠ some hNextTwin := by
        intro g hg e he htw_e
        have hNT_lt_D : hNextTwin < D.hedges.size := by omega
        have he_old_twin : g < D.faces.size ∧ g ≠ fCur ∧ e ∈ D.faces[g]! ∧
            (D.hedges[e]!).twin = some hNextTwin ∧
            (∀ th tl, prevTwinPair = some (th, tl) → e ≠ th ∧ e ≠ tl) := by
          by_cases hg_cur : g = fCur
          · exfalso
            rw [hg_cur, show D1'.faces[fCur]! = inLo ++ (cycRot.take jOut).drop 1 ++ outLo ++ [hCLo]
              from F.faces_f] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with ((h1 | h2) | h3) | he_cl
            · rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
              · obtain ⟨_, hInLo, _, hloL, _, _, _, _, _, _, _, hloE, _⟩ := F.in_neg ho
                rw [hloL, List.mem_singleton] at h1; subst h1
                change (D1.hedges[e]!).twin = some hNextTwin at htw_e
                rw [hloE] at htw_e
                cases hpt : prevTwinPair with
                | none => simp [hpt] at htw_e
                | some p =>
                  rcases p with ⟨th, tl⟩
                  simp only [hpt, Option.map_some, Option.some.injEq] at htw_e
                  have htl_eq : tl = hNextTwin := htw_e
                  obtain ⟨_, _, _, _, _, htl_n, _⟩ := hprev_spec th tl hpt
                  have htw_d : (D.hedges[hNextTwin]!).twin = (D₀.hedges[hNextTwin]!).twin := by
                    have hagN0 := hag_un fNext hfNext_lt fun hm ↦
                      hfNext_not_sp (List.mem_append_left _ hm)
                    rw [hagN0.2 hNextTwin htw_mem0]
                  rw [htl_eq] at htl_n; rw [htl_n, hNT_tw] at htw_d; cases htw_d
              · obtain ⟨_, hloL, _, hEq⟩ := F.in_zero ho
                have hloL' : inLo = [hIn] := hloL
                rw [hloL', List.mem_singleton] at h1; subst h1
                change (D1.hedges[hIn]!).twin = some hNextTwin at htw_e
                have hEq' : D1.hedges[hIn]! = D.hedges[hIn]! := hEq
                rw [hEq'] at htw_e
                have htw_in0 : (D₀.hedges[hIn]!).twin = some hNextTwin := by
                  rw [heIn_eq0]; exact htw_e
                have hts_in := hV.twin_symm fCur hfCur_lt hIn hIn_mem0
                cases hs_in : (D₀.hedges[hIn]!).supp with
                | arrLine i' =>
                  rw [hs_in] at hts_in; obtain ⟨h2, htw2, _, _, _, htw2', _⟩ := hts_in
                  rw [htw_in0] at htw2; cases htw2
                  have hio : hOut = hIn := Option.some.inj (hNT_tw.symm.trans htw2')
                  have he_eq : eOut = eIn := by rw [← heOut_eq0, ← heIn_eq0, hio]
                  rw [he_eq] at ho_pos; linarith
                | _ => rw [hs_in] at hts_in; rw [hts_in] at htw_in0; cases htw_in0
            · have h2' : e ∈ (cycRot.take jOut).drop 1 := h2
              have h2_cyc : e ∈ cyc := hperm.subset (hdecomp ▸ by
                simp only [List.mem_append]; left; left; right; exact h2')
              have h2_mem0 : e ∈ D₀.faces[fCur]! := by rw [← hagCur.1]; exact h2_cyc
              change (D1.hedges[e]!).twin = some hNextTwin at htw_e
              rw [F.loMid_read e h2, hagCur.2 e h2_mem0] at htw_e
              have hts_e := hV.twin_symm fCur hfCur_lt e h2_mem0
              cases hs_e : (D₀.hedges[e]!).supp with
              | arrLine i' =>
                rw [hs_e] at hts_e; obtain ⟨h2', htw2, _, _, _, htw2', _⟩ := hts_e
                rw [htw_e] at htw2; cases htw2
                have heo : hOut = e := Option.some.inj (hNT_tw.symm.trans htw2')
                have hnd := hperm.nodup_iff.2 (List.Nodup.of_map _ hfvCur_D.supp_nodup)
                rw [hdecomp] at hnd
                have hnd1 := (List.nodup_append.1 hnd).1
                have he_in : e ∈ [hIn] ++ (cycRot.take jOut).drop 1 :=
                  List.mem_append_right _ h2'
                exact (List.nodup_append.1 hnd1).2.2 e he_in hOut (by simp) heo.symm
              | _ => rw [hs_e] at hts_e; rw [hts_e] at htw_e; cases htw_e
            · rw [hloL_out, List.mem_singleton] at h3
              rw [h3, hOutLo_r'] at htw_e; cases htw_e
            · rw [he_cl] at htw_e
              change (D1.hedges[hCLo]!).twin = some hNextTwin at htw_e
              rw [F.chordLo_read] at htw_e; cases htw_e
              have := F.chord_bounds.2.1; omega
          · by_cases hg_new : g = fNew
            · exfalso
              rw [hg_new, show D1'.faces[fNew]! = [hCHi] ++ outHi ++ cycRot.drop (jOut + 1) ++ inHi
                from F.faces_new] at he
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with ((he_ch | h1) | h2) | h3
              · rw [he_ch] at htw_e
                change (D1.hedges[hCHi]!).twin = some hNextTwin at htw_e
                rw [F.chordHi_read] at htw_e; cases htw_e
                have := F.chord_bounds.1; omega
              · rw [hhiL_out, List.mem_singleton] at h1
                rw [h1, hOutHi_r'] at htw_e; cases htw_e
              · have h2_cyc : e ∈ cyc := hperm.subset (hdecomp ▸ by simp [h2])
                have h2_mem0 : e ∈ D₀.faces[fCur]! := by rw [← hagCur.1]; exact h2_cyc
                change (D1.hedges[e]!).twin = some hNextTwin at htw_e
                rw [F.hiMid_read e h2] at htw_e; dsimp only at htw_e
                rw [hagCur.2 e h2_mem0] at htw_e
                have hts_e := hV.twin_symm fCur hfCur_lt e h2_mem0
                cases hs_e : (D₀.hedges[e]!).supp with
                | arrLine i' =>
                  rw [hs_e] at hts_e; obtain ⟨h2', htw2, _, _, _, htw2', _⟩ := hts_e
                  rw [htw_e] at htw2; cases htw2
                  have heo : hOut = e := Option.some.inj (hNT_tw.symm.trans htw2')
                  have hnd := hperm.nodup_iff.2 (List.Nodup.of_map _ hfvCur_D.supp_nodup)
                  rw [hdecomp] at hnd
                  exact (List.nodup_append.1 hnd).2.2 hOut (by simp) e h2 heo
                | _ => rw [hs_e] at hts_e; rw [hts_e] at htw_e; cases htw_e
              · rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
                · obtain ⟨hInHi, _, _, _, hhiL, _, _, _, _, _, hhiE, _, _⟩ := F.in_neg ho
                  rw [hhiL, List.mem_singleton] at h3; subst h3
                  change (D1.hedges[e]!).twin = some hNextTwin at htw_e
                  rw [hhiE] at htw_e
                  cases hpt : prevTwinPair with
                  | none => simp [hpt] at htw_e
                  | some p =>
                    rcases p with ⟨th, tl⟩
                    simp only [hpt, Option.map_some, Option.some.injEq] at htw_e
                    have hth_eq : th = hNextTwin := htw_e
                    obtain ⟨_, _, _, _, hth_n, _, _⟩ := hprev_spec th tl hpt
                    have htw_d : (D.hedges[hNextTwin]!).twin = (D₀.hedges[hNextTwin]!).twin := by
                      have hagN0 := hag_un fNext hfNext_lt fun hm ↦
                        hfNext_not_sp (List.mem_append_left _ hm)
                      rw [hagN0.2 hNextTwin htw_mem0]
                    rw [hth_eq] at hth_n; rw [hth_n, hNT_tw] at htw_d; cases htw_d
                · obtain ⟨_, _, hhiL, _⟩ := F.in_zero ho; rw [hhiL] at h3; cases h3
            · have hg_old : g < D.faces.size := by
                have h1 : D1'.faces.size = D.faces.size + 1 := F.faces_sz; omega
              rw [show D1'.faces[g]! = D.faces[g]! from F.faces_other g hg_old hg_cur] at he
              have hv := hface_eq g hg_old e he
              have he_not_cyc : e ∉ cyc := fun hm ↦
                hg_cur (hv.2.symm.trans (hface_eq fCur (by omega) e hm).2)
              have hnot_th_tl : ∀ th tl, prevTwinPair = some (th, tl) → e ≠ th ∧ e ≠ tl := by
                intro th tl hpt
                obtain ⟨hInHi, hInLo, _, _, _, hhi_ge, hlo_ge, _, _, _, _, _, hpatch⟩ :=
                  F.in_neg (hprev_in_neg th tl hpt)
                constructor
                · intro heq; rw [heq] at htw_e
                  change (D1.hedges[th]!).twin = some hNextTwin at htw_e
                  rw [(hpatch th tl hpt).1] at htw_e; cases htw_e; omega
                · intro heq; rw [heq] at htw_e
                  change (D1.hedges[tl]!).twin = some hNextTwin at htw_e
                  rw [(hpatch th tl hpt).2] at htw_e; cases htw_e; omega
              have hread_e : D1'.hedges[e]! = D.hedges[e]! :=
                F.frame_old e hv.1 he_not_cyc hnot_th_tl
              exact ⟨hg_old, hg_cur, he, by rwa [← hread_e], hnot_th_tl⟩
        obtain ⟨hg_old, hg_cur, he_old, htw_old_e, hnot_th_tl⟩ := he_old_twin
        have ht_e := htwin_old g hg_old e he_old fun th tl hpt ↦
          ⟨(hnot_th_tl th tl hpt).1, (hnot_th_tl th tl hpt).2, fun ⟨h1, _⟩ ↦ hg_cur h1⟩
        cases hs_e : (D.hedges[e]!).supp with
        | arrLine i' =>
          rw [twinSymmAt_iff_of_arrLine hs_e] at ht_e
          obtain ⟨h', htw', _, _, _, htw'', _⟩ := ht_e
          rw [htw_old_e] at htw'; cases htw'
          have hagN0 := hag_un fNext hfNext_lt fun hm ↦ hfNext_not_sp (List.mem_append_left _ hm)
          rw [hagN0.2 hNextTwin htw_mem0, hNT_tw] at htw''
          have heo : e = hOut := Option.some.inj htw''.symm
          rw [heo] at he_old
          exact hg_cur ((hface_eq g hg_old hOut he_old).2.symm.trans
            (hface_eq fCur (by omega) hOut hOut_mem).2)
        | _ =>
          rw [twinSymmAt_iff_of_box (by rw [hs_e]; rfl)] at ht_e
          rw [ht_e] at htw_old_e; cases htw_old_e
      have hqOut_mk : mkPt (qOut 0) (qOut 1) = qOut := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
      have hOutHi_mem : hOutHi ∈ D1'.faces[fNew]! := by
        change hOutHi ∈ D1.faces[fNew]!; rw [F.faces_new]; simp [hhiL_out]
      have hOutLo_mem : hOutLo ∈ D1'.faces[fCur]! := by
        change hOutLo ∈ D1.faces[fCur]!; rw [F.faces_f]; simp [hloL_out]
      refine ⟨hNextTwin, hOutHi, hOutLo, qOut 0, qNext, houtTw_some, houtSp, ?_⟩
      rw [heNext_eq]
      refine ⟨hxm1, hym1, hfsz1, hhsz1, hsp1_nd, hsp1_lt, hsp1_cr, hsp1_x, hup_nd,
        fun g hg ↦ by
          obtain ⟨h1, h2, p, hp0, hpcl, hple⟩ := hup_sp g hg
          exact ⟨h1, by rwa [hLk_eq], p, by rwa [hLk_eq], hpcl, by linarith⟩,
        hfv1_sp, hfv1_new, hag1_un, hcov1, hleft_nd, hleft_len, hleft_iff,
        hfNext_lt, hqNext_open, by rw [hLk_eq]; exact hqNext_s0, by linarith, hqNext_gt, ?_, ?_⟩
      · refine ⟨(fun h ↦ by cases h), fun th tl hpt ↦ ?_⟩
        cases hpt
        refine ⟨by omega, by omega, hhOutHi_lt, hhOutLo_lt, hhOut_ne,
          by rw [hOutHi_r']; dsimp only; rw [hfsz1]; simp; omega,
          by rw [hOutHi_r']; exact hOutHi_mem,
          by rw [hOutLo_r']; dsimp only; rw [hfsz1]; simp; omega,
          by rw [hOutLo_r']; exact hOutLo_mem,
          by rw [hOutHi_r'], by rw [hOutLo_r'],
          hNextTwin, htw_mem0, ⟨i, hi_lt, hNT_supp⟩, hno_twin_next,
          by rw [hLk_eq]; exact hNT_so, by rw [hLk_eq]; exact hNT_sd, ?_⟩
        dsimp only; rw [hLk_eq, hqInNext_eq, hOutHi_r', hOutLo_r']
        refine ⟨rfl, hqOut_mk, by rw [hNT_orig]; rfl,
          by rw [harr_supp, hNT_supp], by rw [hNT_sign]; simp,
          by rw [hNT_dst]; rfl, hqOut_mk,
          by rw [harr_supp, hNT_supp], by rw [hNT_sign]; simp⟩
      · intro f hf h hh hnot_d
        refine htwin1 f hf h hh fun hOH hOL hNT houtSp' houtTw' ↦ ?_
        rw [houtSp] at houtSp'; cases houtSp'
        rw [houtTw_some] at houtTw'; cases houtTw'
        have hnd := hnot_d hOutHi hOutLo rfl
        refine ⟨hnd.1, hnd.2.1, fun heq ↦ ?_⟩
        rw [heq] at hh
        apply hnd.2.2
        have hf_eq_next : f = fNext := by
          have hv := (faceValid_of_agrees (hV.face_valid fNext hfNext_lt) hagNext hxm1 hym1
            (by rw [hfsz1]; simp; omega) hhsz1).hedges_valid hNextTwin (hagNext.1.symm ▸ htw_mem0)
          have hf1 : (D1'.hedges[hNextTwin]!).face = f := by
            by_cases hlt : f < D₀.faces.size
            · by_cases hm : f ∈ splitFs ++ [fCur]
              · exact (hfv1_sp f hm).hedges_valid hNextTwin hh |>.2
              · have hag := hag1_un f hlt hm
                rw [hag.1] at hh; rw [hag.2 hNextTwin hh]
                exact ((hV.face_valid f hlt).hedges_valid hNextTwin hh).2
            · have hj : f - D₀.faces.size < (splitFs ++ [fCur]).length := by rw [hfsz1] at hf; omega
              have hfeq : D₀.faces.size + (f - D₀.faces.size) = f := by omega
              have hvn := hfv1_new (f - D₀.faces.size) hj
              rw [hfeq] at hvn; exact (hvn.hedges_valid hNextTwin hh).2
          exact hf1.symm.trans hv.2
        rw [heq, hf_eq_next, hLk_eq, heNext_eq]
        exact ⟨rfl, Or.inl ⟨hNT_so, hNT_sd⟩⟩
  · -- Case 3: Vertex exit crossing (`s eOut.origPt = 0`) → `rotateAroundVertexM`!
    right; right
    obtain ⟨houtSp_none, _, hhiL_out, hOut_eq⟩ := F.out_zero ho_zero
    have hv_box := vertex_on_line_strict_inside_box (hV.face_valid fCur hfCur_lt) hk hV.hnodup
      hV.hbbox hOut_mem0 (by rw [heOut_eq0]; exact ho_zero)
    obtain ⟨i_out, hi_out, hs_out⟩ := edge_through_interior_pt_arrLine (hV.face_valid fCur hfCur_lt)
      hOut_mem0 ((hV.face_valid fCur hfCur_lt).edge_geom hOut hOut_mem0).2.1
      hv_box.1 hv_box.2.1 hv_box.2.2.1 hv_box.2.2.2
    have hts_out := hV.twin_symm fCur hfCur_lt hOut hOut_mem0
    rw [hs_out] at hts_out
    obtain ⟨hNextTwin, htw_eq0, _⟩ := hts_out
    have houtTw_some : res.outTwinOrig = some hNextTwin := by
      have h1 : res.outTwinOrig = eOut.twin := F.outTwin_eq
      rw [h1, ← heOut_eq0, htw_eq0]
    have houtH_eq : res.outHedgeOrig = hOut := F.outHedge_eq
    have hqOut_eq_v : qOut = eOut.origPt := by simp only [qOut, ho_zero, edgeCrossPt_zero]
    have hqOut_x : qOut 0 = eOut.origPt 0 := congrArg (fun p : Pt ↦ p 0) hqOut_eq_v
    have hfuel : D₀.faces.size ≤ D1'.faces.size := by rw [hfsz1]; omega
    obtain ⟨upperNew, fNext, hrot_ev0, hrot_q0, hupN_nd, hupN_sp, hfNext_lt,
      ⟨qNext, hqNext_open, hqNext_s0, hqNext_gt⟩,
      ⟨hInN, hInN_mem, hInN_orig, hInN_dst⟩, hrot_cong⟩ :=
      eval_rotateAroundVertexM hV hk hfCur_lt hOut_mem0 (by rw [heOut_eq0]; exact ho_zero)
        (by rw [heOut_eq0]; exact hd_neg) hfuel
    rw [heOut_eq0] at hupN_sp hqNext_gt hInN_orig
    -- Every face in `upperNew ++ [fNext]` is unsplit, so `AgreesOnFace D₀ D1' g`.
    have hag_rot : ∀ g ∈ upperNew ++ [fNext], AgreesOnFace D₀ D1' g := by
      intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | hge
      · obtain ⟨hg_lt, hg_neg, _⟩ := hupN_sp g hg
        apply hag1_un g hg_lt fun hm ↦ ?_
        obtain ⟨q, hq_o, hq_0⟩ := hsp1_cr g hm
        rw [hLk_eq] at hq_0; linarith [hg_neg q hq_o]
      · rw [hge]
        apply hag1_un fNext hfNext_lt fun hm ↦ ?_
        have hle := hsp1_x fNext hm qNext (cellOpen_subset_cellClosed hqNext_open)
          (by rw [hLk_eq]; exact hqNext_s0)
        linarith
    have htw_hOut_D1' : (D1'.hedges[hOut]!).twin = (D₀.hedges[hOut]!).twin := by
      have h := congrArg HalfEdge.twin hOut_eq
      change (D1.hedges[hOut]!).twin = (D.hedges[hOut]!).twin at h
      change (D1.hedges[hOut]!).twin = (D₀.hedges[hOut]!).twin
      rw [h, heOut_eq0]
    have ⟨hrot_ev, hrot_q_eq⟩ := hrot_cong D1' htw_hOut_D1' hag_rot
    -- Disjointness `upperNew` vs `uppers` via `unsplitFace_atMost_one_pt_on_line`!
    have hupN_disj : ∀ g ∈ upperNew, g ∉ uppers := by
      intro g hg hm
      obtain ⟨hg_lt, hg_neg, hg_cl_v⟩ := hupN_sp g hg
      obtain ⟨_, _, p, hp0, hp_cl, hple⟩ := hup_sp g hm
      have hp_eq_v : p = eOut.origPt := unsplitFace_atMost_one_pt_on_line
        (hV.face_valid g hg_lt) hk hV.hnodup hV.hbbox (fun q hq ↦ (hg_neg q hq).ne)
        hp_cl hg_cl_v hp0 ho_zero
      rw [hp_eq_v] at hple; linarith
    have hfNext_entry : ∃ hInN ∈ D₀.faces[fNext]!,
        (getLine Ls k).toLine2D.eval (D₀.hedges[hInN]!).origPt = 0 ∧
        0 < (getLine Ls k).toLine2D.eval (D₀.hedges[hInN]!).dstPt ∧
        (D₀.hedges[hInN]!).origPt 0 = qOut 0 :=
      ⟨hInN, hInN_mem, by rw [hLk_eq, hInN_orig]; exact ho_zero,
        by rw [hLk_eq]; exact hInN_dst, by rw [hInN_orig, hqOut_x]⟩
    refine ⟨hNextTwin, upperNew, fNext, qOut 0, qNext, houtTw_some, houtSp_none,
      by rw [houtH_eq]; exact hrot_ev,
      by rw [houtH_eq, hrot_q_eq]; exact hrot_q0, hupN_nd, hupN_disj, ?_⟩
    refine ⟨hxm1, hym1, hfsz1, hhsz1, hsp1_nd, hsp1_lt, hsp1_cr, hsp1_x,
      List.nodup_append.2 ⟨hup_nd, hupN_nd, fun a ha b hb hab ↦ hupN_disj b hb (hab ▸ ha)⟩,
      fun g hg ↦ by
        simp only [List.mem_append] at hg
        rcases hg with hg | hg
        · obtain ⟨h1, h2, p, hp0, hpcl, hple⟩ := hup_sp g hg
          exact ⟨h1, by rwa [hLk_eq], p, by rwa [hLk_eq], hpcl, by linarith⟩
        · obtain ⟨h1, h2, hvcl⟩ := hupN_sp g hg
          exact ⟨h1, by rwa [hLk_eq], eOut.origPt, by rw [hLk_eq]; exact ho_zero, hvcl,
            by rw [hqOut_x]⟩,
      hfv1_sp, hfv1_new, hag1_un, hcov1, hleft_nd, hleft_len, hleft_iff,
      hfNext_lt, hqNext_open, by rw [hLk_eq]; exact hqNext_s0, by linarith,
      by rw [hqOut_x]; exact hqNext_gt,
      ⟨fun _ ↦ hfNext_entry, fun _ _ h ↦ by cases h⟩,
      fun f hf h hh _ ↦ htwin1 f hf h hh fun _ _ _ houtSp' _ ↦ by
        rw [houtSp_none] at houtSp'; cases houtSp'⟩

/-! ### Part 3: `walkLineM`, `insertLineM`, and `buildLineArrDCELM` specifications -/

private theorem splitFaceM_leftEdges (D : LineArrDCEL ℝ) (k : ℕ) (ℓ : NonVerticalLine) (f : ℕ)
    (prevTwinPair : Option (ℕ × ℕ)) :
    ((splitFaceM D k ℓ.toData f prevTwinPair).eval realGeomOracle).dcel.leftEdges =
      D.leftEdges := by
  rw [eval_splitFaceM_eq_core]; rfl

/-- When `WalkInv` holds (`-D₀.xm < xCur`), `splitFaceM` never splits a `.boxLeft` edge, so
`D.leftEdges` remains the exact list of `.boxLeft` edges in `res.dcel`. -/
private theorem leftEdges_preserved_step {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ D : LineArrDCEL ℝ} {faceSign₀ : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D₀ faceSign₀) (hk : k < Ls.length)
    {splitFs uppers : List ℕ} {xCur : ℝ} {fCur : ℕ} {qCur : Pt}
    {prevTwinPair : Option (ℕ × ℕ)}
    (hI : WalkInv Ls k D₀ faceSign₀ D splitFs uppers xCur fCur qCur prevTwinPair) :
    let res := (splitFaceM D k (Ls[k]).toData fCur prevTwinPair).eval realGeomOracle
    ∀ h, h ∈ D.leftEdges ↔
      ∃ f, f < res.dcel.faces.size ∧ h ∈ res.dcel.faces[f]! ∧
        (res.dcel.hedges[h]!).supp = .boxLeft := by
  intro res
  have hLk_eq : getLine Ls k = Ls[k] := getLine_eq_getElem hk
  have hfCur_not : fCur ∉ splitFs := walkInv_fCur_not_mem hI
  have hagCur : AgreesOnFace D₀ D fCur := hI.agrees_unsplit fCur hI.fCur_lt hfCur_not
  have hfCur_lt_D : fCur < D.faces.size := by have := hI.fCur_lt; have := hI.faces_sz; omega
  have hfvCur_D : FaceValid Ls k D fCur (faceSign₀ fCur) :=
    faceValid_of_agrees (hV.face_valid fCur hI.fCur_lt) hagCur hI.xm_eq hI.ym_eq
      (by have := hI.faces_sz; omega) hI.hedges_sz
  have hB_D : BBoxValid Ls D.xm D.ym := by rw [hI.xm_eq, hI.ym_eq]; exact hV.hbbox
  obtain ⟨inLo, inHi, outLo, outHi, hCLo, hCHi, F, _, _⟩ :=
    eval_splitFaceM hfvCur_D hk hV.hnodup hB_D
      (by rw [hI.xm_eq, hI.ym_eq]; exact hI.qCur_open) (by rw [← hLk_eq]; exact hI.qCur_s0)
      prevTwinPair (walkInv_prev_ok hV hI)
  set D1 := res.dcel
  set cyc := D.faces[fCur]!
  set s := (Ls[k]).toLine2D.eval
  set cycRot := rotOfFace D Ls[k] fCur
  set jOut := jOutOfFace D Ls[k] fCur
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set loMid := (cycRot.take jOut).drop 1
  set hiMid := cycRot.drop (jOut + 1)
  set eIn := D.hedges[hIn]!
  set eOut := D.hedges[hOut]!
  set qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
  set qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
  have hdecomp : cycRot = [hIn] ++ loMid ++ [hOut] ++ hiMid := F.cycRot_decomp
  have hperm : cycRot.Perm cyc := F.cycRot_perm
  have hIn_mem : hIn ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hOut_mem : hOut ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hIn_mem0 : hIn ∈ D₀.faces[fCur]! := by rw [← hagCur.1]; exact hIn_mem
  have heIn_eq0 : D₀.hedges[hIn]! = eIn := (hagCur.2 hIn hIn_mem0).symm
  have hprev_in_neg : ∀ th tl, prevTwinPair = some (th, tl) → s eIn.origPt < 0 := by
    intro th tl hpt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hIn0, hh0_mem, _, _, ho0, hd0, _⟩ :=
      hI.prev_spec.some_spec th tl hpt
    rw [hLk_eq] at ho0 hd0
    have heq : hIn0 = hIn := entry_edge_uniq hfvCur_D hk hV.hnodup hB_D
      (by rw [hI.xm_eq, hI.ym_eq]; exact hI.qCur_open) (by rw [← hLk_eq]; exact hI.qCur_s0)
      (by rw [← hagCur.1] at hh0_mem; exact hh0_mem) hIn_mem
      (by rw [hagCur.2 hIn0 hh0_mem]; exact Or.inl ⟨ho0, hd0⟩) F.hIn_ent
    subst heq; rwa [← heIn_eq0]
  -- Show `qIn 0 = xCur`.
  have hqIn_x : qIn 0 = xCur := by
    cases hpt : prevTwinPair with
    | none =>
      obtain ⟨hIn0, hh0_mem, ho0, hd0, hx0⟩ := hI.prev_spec.none_spec hpt
      rw [hLk_eq] at ho0 hd0
      have heq : hIn0 = hIn := entry_edge_uniq hfvCur_D hk hV.hnodup hB_D
        (by rw [hI.xm_eq, hI.ym_eq]; exact hI.qCur_open) (by rw [← hLk_eq]; exact hI.qCur_s0)
        (by rw [← hagCur.1] at hh0_mem; exact hh0_mem) hIn_mem
        (by rw [hagCur.2 hIn0 hh0_mem]; exact Or.inr ⟨ho0, hd0⟩) F.hIn_ent
      subst heq; rw [heIn_eq0] at ho0 hx0
      have hq : qIn = eIn.origPt := by
        change edgeCrossPt eIn ((Ls[k]).toLine2D.eval eIn.origPt) _ = _
        rw [ho0, edgeCrossPt_zero]
      rw [hq]; exact hx0
    | some p =>
      rcases p with ⟨th, tl⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hIn0, hh0_mem, _, _, ho0, hd0, hx0, _⟩ :=
        hI.prev_spec.some_spec th tl hpt
      rw [hLk_eq] at ho0 hd0 hx0
      have heq : hIn0 = hIn := entry_edge_uniq hfvCur_D hk hV.hnodup hB_D
        (by rw [hI.xm_eq, hI.ym_eq]; exact hI.qCur_open) (by rw [← hLk_eq]; exact hI.qCur_s0)
        (by rw [← hagCur.1] at hh0_mem; exact hh0_mem) hIn_mem
        (by rw [hagCur.2 hIn0 hh0_mem]; exact Or.inl ⟨ho0, hd0⟩) F.hIn_ent
      subst heq; rw [heIn_eq0] at hx0; exact hx0
  have heIn_not_left : eIn.supp ≠ .boxLeft := by
    intro hsupp
    have hon : (eIn.supp.toLine Ls D.xm D.ym).eval qIn = 0 := F.qIn_spec.2.2.1
    rw [hsupp] at hon
    simp only [EdgeSupport.toLine_boxLeft, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
      Line2D.eval_coords, hI.xm_eq, hqIn_x, one_mul, zero_mul, add_zero] at hon
    linarith [hI.xCur_gt_left]
  have heOut_not_left : eOut.supp ≠ .boxLeft := by
    intro hsupp
    have hon : (eOut.supp.toLine Ls D.xm D.ym).eval qOut = 0 := F.qOut_spec.2.2.1
    rw [hsupp] at hon
    simp only [EdgeSupport.toLine_boxLeft, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
      Line2D.eval_coords, hI.xm_eq, one_mul, zero_mul, add_zero] at hon
    have hgt : qCur 0 < qOut 0 := F.qOut_gt
    linarith [hI.xCur_gt_left, hI.xCur_lt_qCur, hgt]
  have hfsz_D1 : D1.faces.size = D.faces.size + 1 := F.faces_sz
  have hfaces_f1 : D1.faces[fCur]! = inLo ++ loMid ++ outLo ++ [hCLo] := F.faces_f
  have hfaces_new1 : D1.faces[D.faces.size]! = [hCHi] ++ outHi ++ hiMid ++ inHi := F.faces_new
  have hface_eq : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
      h < D.hedges.size ∧ (D.hedges[h]!).face = f := by
    intro f hf h hh
    by_cases hlt : f < D₀.faces.size
    · by_cases hm : f ∈ splitFs
      · exact (hI.face_valid_split f hm).hedges_valid h hh
      · have hag := hI.agrees_unsplit f hlt hm
        rw [hag.1] at hh; rw [hag.2 h hh]
        have hv := (hV.face_valid f hlt).hedges_valid h hh
        exact ⟨hv.1.trans_le hI.hedges_sz, hv.2⟩
    · have hj : f - D₀.faces.size < splitFs.length := by have := hI.faces_sz; omega
      have hfeq : D₀.faces.size + (f - D₀.faces.size) = f := by omega
      have hvn := hI.face_valid_new (f - D₀.faces.size) hj
      rw [hfeq] at hvn; exact hvn.hedges_valid h hh
  have hsupp_other : ∀ g, g < D.faces.size → g ≠ fCur → ∀ h ∈ D.faces[g]!,
      (D1.hedges[h]!).supp = (D.hedges[h]!).supp := by
    intro g hg hgne h hh
    have hv := hface_eq g hg h hh
    have hh_not_cyc : h ∉ cyc := fun hm ↦ hgne (hv.2.symm.trans (hface_eq fCur hfCur_lt_D h hm).2)
    by_cases hth : ∃ th tl, prevTwinPair = some (th, tl) ∧ h = th
    · obtain ⟨th, tl, hpt, heq⟩ := hth
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpatch⟩ := F.in_neg (hprev_in_neg th tl hpt)
      rw [heq, (hpatch th tl hpt).1]
    · by_cases htl : ∃ th tl, prevTwinPair = some (th, tl) ∧ h = tl
      · obtain ⟨th, tl, hpt, heq⟩ := htl
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpatch⟩ := F.in_neg (hprev_in_neg th tl hpt)
        rw [heq, (hpatch th tl hpt).2]
      · rw [F.frame_old h hv.1 hh_not_cyc fun th tl hpt ↦
          ⟨fun heq ↦ hth ⟨th, tl, hpt, heq⟩, fun heq ↦ htl ⟨th, tl, hpt, heq⟩⟩]
  intro h
  rw [hI.left_mem_iff]
  constructor
  · rintro ⟨f, hf, hh, hsupp⟩
    by_cases hfe : f = fCur
    · rw [hfe] at hh
      have hh_rot : h ∈ cycRot := hperm.symm.subset hh
      rw [hdecomp] at hh_rot
      simp only [List.mem_append, List.mem_singleton] at hh_rot
      rcases hh_rot with ((he1 | hlo) | he2) | hhi
      · rw [he1] at hsupp; exact absurd hsupp heIn_not_left
      · refine ⟨fCur, by omega, ?_, ?_⟩
        · rw [hfaces_f1]; simp [hlo]
        · rw [F.loMid_read h hlo]; exact hsupp
      · rw [he2] at hsupp; exact absurd hsupp heOut_not_left
      · refine ⟨D.faces.size, by omega, ?_, ?_⟩
        · rw [hfaces_new1]; simp [hhi]
        · rw [F.hiMid_read h hhi]; exact hsupp
    · refine ⟨f, by omega, ?_, ?_⟩
      · rw [F.faces_other f hf hfe]; exact hh
      · rw [hsupp_other f hf hfe h hh]; exact hsupp
  · rintro ⟨f, hf, hh, hsupp⟩
    by_cases hfe : f = fCur
    · rw [hfe, hfaces_f1] at hh
      simp only [List.mem_append, List.mem_singleton] at hh
      rcases hh with ((h1 | h2) | h3) | he_cl
      · rcases F.hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
        · obtain ⟨_, hInLo, _, hloL, _, _, _, _, _, _, _, hloE, _⟩ := F.in_neg ho
          rw [hloL, List.mem_singleton] at h1; subst h1
          rw [hloE] at hsupp; exact absurd hsupp heIn_not_left
        · obtain ⟨_, hloL, _, hEq⟩ := F.in_zero ho
          rw [hloL, List.mem_singleton] at h1; subst h1
          rw [hEq] at hsupp; exact absurd hsupp heIn_not_left
      · refine ⟨fCur, hfCur_lt_D, hperm.subset (hdecomp ▸ by simp [h2]), ?_⟩
        rw [F.loMid_read h h2] at hsupp; exact hsupp
      · rcases F.hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
        · obtain ⟨_, hOutLo, _, hloL, _, _, _, _, _, _, hloE, _⟩ := F.out_pos ho
          rw [hloL, List.mem_singleton] at h3; subst h3
          rw [hloE] at hsupp; exact absurd hsupp heOut_not_left
        · obtain ⟨_, hloL, _, _⟩ := F.out_zero ho; rw [hloL] at h3; cases h3
      · rw [he_cl, F.chordLo_read] at hsupp; cases hsupp
    · by_cases hfnew : f = D.faces.size
      · rw [hfnew, hfaces_new1] at hh
        simp only [List.mem_append, List.mem_singleton] at hh
        rcases hh with ((he_ch | h1) | h2) | h3
        · rw [he_ch, F.chordHi_read] at hsupp; cases hsupp
        · rcases F.hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
          · obtain ⟨hOutHi, _, _, _, hhiL, _, _, _, _, _, _, hhiE⟩ := F.out_pos ho
            rw [hhiL, List.mem_singleton] at h1; subst h1
            rw [hhiE] at hsupp; exact absurd hsupp heOut_not_left
          · obtain ⟨_, _, hhiL, hEq⟩ := F.out_zero ho
            rw [hhiL, List.mem_singleton] at h1; subst h1
            rw [hEq] at hsupp; exact absurd hsupp heOut_not_left
        · refine ⟨fCur, hfCur_lt_D, hperm.subset (hdecomp ▸ by simp [h2]), ?_⟩
          rw [F.hiMid_read h h2] at hsupp; exact hsupp
        · rcases F.hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
          · obtain ⟨hInHi, _, _, _, hhiL, _, _, _, _, _, hhiE, _, _⟩ := F.in_neg ho
            rw [hhiL, List.mem_singleton] at h3; subst h3
            rw [hhiE] at hsupp; exact absurd hsupp heIn_not_left
          · obtain ⟨_, _, hhiL, _⟩ := F.in_zero ho; rw [hhiL] at h3; cases h3
      · have hfold : f < D.faces.size := by omega
        rw [F.faces_other f hfold hfe] at hh
        refine ⟨f, hfold, hh, ?_⟩
        rwa [hsupp_other f hfold hfe h hh] at hsupp

/-- Induction proof of `walkLineM`: completes the remaining crossed faces from `fCur` to `.boxRight`
within fuel `≥ D₀.faces.size - splitFs.length`, with the potential-method zone query bound. -/
private theorem eval_walkLineM {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ : LineArrDCEL ℝ} {faceSign₀ : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D₀ faceSign₀) (hk : k < Ls.length) :
    ∀ (fuel : ℕ) (D : LineArrDCEL ℝ) (splitFs uppers : List ℕ) (xCur : ℝ)
      (fCur : ℕ) (qCur : Pt) (prevTwinPair : Option (ℕ × ℕ)),
      WalkInv Ls k D₀ faceSign₀ D splitFs uppers xCur fCur qCur prevTwinPair →
      D₀.faces.size - splitFs.length ≤ fuel →
      ∃ splitAdd uppersAdd : List ℕ,
        WalkDone Ls k D₀ faceSign₀
          ((walkLineM k (Ls[k]).toData fuel D fCur prevTwinPair).eval realGeomOracle)
          (splitFs ++ splitAdd) (uppers ++ uppersAdd) ∧
        (walkLineM k (Ls[k]).toData fuel D fCur prevTwinPair).countQueries realGeomOracle +
          ((D₀.faces[fCur]!).length + 7) ≤
          (splitAdd.map fun f ↦ 17 * (D₀.faces[f]!).length + 33).sum +
          (uppersAdd.map fun g ↦ (D₀.faces[g]!).length + 7).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro D splitFs uppers xCur fCur qCur prevTwinPair hI hfuel
    have hlt := walkInv_split_len_lt hI; omega
  | succ fuel ih =>
    intro D splitFs uppers xCur fCur qCur prevTwinPair hI hfuel
    have hLk_eq : getLine Ls k = Ls[k] := getLine_eq_getElem hk
    have hfCur_not : fCur ∉ splitFs := walkInv_fCur_not_mem hI
    have hagCur : AgreesOnFace D₀ D fCur := hI.agrees_unsplit fCur hI.fCur_lt hfCur_not
    set res := (splitFaceM D k (Ls[k]).toData fCur prevTwinPair).eval realGeomOracle
    have hle_eq : res.dcel.leftEdges = D.leftEdges :=
      splitFaceM_leftEdges D k Ls[k] fCur prevTwinPair
    have hD1_eq : ({ res.dcel with leftEdges := D.leftEdges } : LineArrDCEL ℝ) = res.dcel := by
      cases hd : res.dcel; simp only [hd] at hle_eq; simp [hle_eq]
    have hq_sp : (splitFaceM D k (Ls[k]).toData fCur prevTwinPair).countQueries realGeomOracle ≤
        16 * (D₀.faces[fCur]!).length + 25 := by
      have h1 := countQueries_splitFaceM_le D k (Ls[k]).toData fCur prevTwinPair
      rwa [hagCur.1] at h1
    have hleft_iff := leftEdges_preserved_step hV hk hI
    have hbr := split_branch_outcome hV hk hI.xm_eq hI.ym_eq hI.faces_sz hI.hedges_sz
      hI.split_nodup hI.split_lt
      (fun f hf ↦ by simpa [hLk_eq] using hI.split_crossed f hf)
      (fun f hf p hp hp0 ↦ hI.split_x_le f hf p hp (by rwa [hLk_eq]))
      hI.uppers_nodup
      (fun g hg ↦ by simpa [hLk_eq] using hI.uppers_spec g hg)
      hI.face_valid_split hI.face_valid_new hI.agrees_unsplit
      (fun p h1 h2 h3 h4 ↦ hI.covered_left p h1 h2 (by rwa [hLk_eq]) h4)
      hI.fCur_lt hfCur_not hI.qCur_open (by rw [← hLk_eq]; exact hI.qCur_s0)
      hI.xCur_gt_left.le hI.xCur_lt_qCur
      (walkInv_prev_ok hV hI)
      (fun th tl hpt ↦ by
        obtain ⟨_, _, _, _, _, a, b, c, d, e, f, hIn0, hm, harr, hnt, ho, hd, rest⟩ :=
          hI.prev_spec.some_spec th tl hpt
        rw [hLk_eq] at ho hd rest
        exact ⟨a, b, c, d, e, f, hIn0, hm, harr, hnt, ho, hd, rest⟩)
      (fun hpt hIn0 hm hent ↦ by
        obtain ⟨hIn1, hh1_mem, ho1, hd1, hx1⟩ := hI.prev_spec.none_spec hpt
        rw [hLk_eq] at ho1 hd1
        have heq : hIn0 = hIn1 := entry_edge_uniq (hV.face_valid fCur hI.fCur_lt) hk hV.hnodup
          hV.hbbox hI.qCur_open (by rw [← hLk_eq]; exact hI.qCur_s0) hm hh1_mem hent
          (Or.inr ⟨ho1, hd1⟩)
        subst heq
        exact ⟨Or.inl ho1, by simp only [ho1, edgeCrossPt_zero]; exact hx1⟩)
      (fun f hf h hh hnd ↦ hI.twin_partial f hf h hh fun th tl hpt ↦ by
        simpa [hLk_eq] using hnd th tl hpt)
      hI.left_nodup hI.left_len hleft_iff
    dsimp only at hbr
    rw [hD1_eq] at hbr
    rcases hbr with ⟨htw_none, hdone⟩ |
      ⟨hNextTwin, hOutHi, hOutLo, xNext, qNext, htw_some, hsp_some, hI_next⟩ |
      ⟨hNextTwin, upperNew, fNext, xNext, qNext, htw_some, hsp_none, hrot_ev, hrot_q, _, _,
        hI_next⟩
    · -- Case 1: `.boxRight` stop
      refine ⟨[fCur], [], ?_, ?_⟩
      · simp only [walkLineM, eval_bind, htw_none, eval_pure]
        simpa using hdone
      · simp only [walkLineM, countQueries_bind, countQueries_gTick, htw_none,
          countQueries_pure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    · -- Case 2: interior edge transition
      set fNext := (res.dcel.hedges[hNextTwin]!).face
      have hfuel' : D₀.faces.size - (splitFs ++ [fCur]).length ≤ fuel := by simp; omega
      obtain ⟨spAdd, upAdd, hdone, hq_rec⟩ :=
        ih res.dcel (splitFs ++ [fCur]) uppers xNext fNext qNext (some (hOutHi, hOutLo))
          hI_next hfuel'
      refine ⟨fCur :: spAdd, upAdd, ?_, ?_⟩
      · simp only [walkLineM, eval_bind, htw_some, hsp_some]
        simpa [List.append_assoc] using hdone
      · simp only [walkLineM, countQueries_bind, countQueries_gTick, htw_some, hsp_some,
          List.map_cons, List.sum_cons]
        dsimp only [fNext, res] at hq_rec; omega
    · -- Case 3: vertex rotation transition
      have hfuel' : D₀.faces.size - (splitFs ++ [fCur]).length ≤ fuel := by simp; omega
      obtain ⟨spAdd, upAdd, hdone, hq_rec⟩ :=
        ih res.dcel (splitFs ++ [fCur]) (uppers ++ upperNew) xNext fNext qNext none hI_next hfuel'
      dsimp only [res] at hrot_ev hrot_q hq_rec
      refine ⟨fCur :: spAdd, upperNew ++ upAdd, ?_, ?_⟩
      · simp only [walkLineM, eval_bind, htw_some, hsp_none, hrot_ev]
        simpa [List.append_assoc] using hdone
      · simp only [walkLineM, countQueries_bind, countQueries_gTick, htw_some, hsp_none,
          hrot_ev, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil] at hrot_q
        omega

private theorem sum_weighted_le {α : Type*} (L : List α) (deg : α → ℕ) (a b c : ℕ)
    (h2 : ∀ x ∈ L, 2 ≤ deg x) (hcoeff : 2 * a + b ≤ 2 * c) :
    (L.map fun x ↦ a * deg x + b).sum ≤ c * (L.map deg).sum := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hx := h2 x List.mem_cons_self
    have htl := ih fun y hy ↦ h2 y (List.mem_cons_of_mem x hy)
    have hpt : a * deg x + b ≤ c * deg x := by nlinarith
    omega

/-- **Complete specification of `insertLineM`**: inserting line `Ls[k]` into a valid DCEL
`ValidDCEL Ls k D faceSign` produces a valid DCEL `ValidDCEL Ls (k + 1) D' faceSign'` with the
same bounding box, `D'.leftEdges.length = D.leftEdges.length + 1`, and at most
`403 * k + 1651` geometric operations (when `D.leftEdges.length = k + 1`). -/
theorem eval_insertLineM {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D faceSign) (hk : k < Ls.length) :
    let D' := (insertLineM D k (Ls[k]).toData).eval realGeomOracle
    (∃ faceSign', ValidDCEL Ls (k + 1) D' faceSign') ∧
    D'.xm = D.xm ∧ D'.ym = D.ym ∧
    D'.leftEdges.length = D.leftEdges.length + 1 ∧
    (insertLineM D k (Ls[k]).toData).countQueries realGeomOracle ≤
      13 * D.leftEdges.length + 390 * k + 1638 := by
  intro D'
  have hLk_eq : getLine Ls k = Ls[k] := getLine_eq_getElem hk
  obtain ⟨hStart, hfind_ev, hStart_mem, hf0_lt, hStart_f0, hStart_supp, ho0, hd0,
    q₀, hq0_open, hq0_s0⟩ := eval_findLeftEdgeLoopM_valid hV hk
  set f₀ := (D.hedges[hStart]!).face
  have hfv0 := hV.face_valid f₀ hf0_lt
  obtain ⟨inLo, inHi, outLo, outHi, hCLo, hCHi, F, _, _⟩ :=
    eval_splitFaceM hfv0 hk hV.hnodup hV.hbbox hq0_open hq0_s0 none (fun _ _ h ↦ by cases h)
  set res₀ := (splitFaceM D k (Ls[k]).toData f₀ none).eval realGeomOracle
  set D1 := res₀.dcel
  set cyc := D.faces[f₀]!
  set s := (Ls[k]).toLine2D.eval
  set cycRot := rotOfFace D Ls[k] f₀
  set jOut := jOutOfFace D Ls[k] f₀
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set loMid := (cycRot.take jOut).drop 1
  set hiMid := cycRot.drop (jOut + 1)
  have hdecomp : cycRot = [hIn] ++ loMid ++ [hOut] ++ hiMid := F.cycRot_decomp
  have hperm : cycRot.Perm cyc := F.cycRot_perm
  have hIn_mem : hIn ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hIn_eq : hIn = hStart := entry_edge_uniq hfv0 hk hV.hnodup hV.hbbox hq0_open hq0_s0
    hIn_mem hStart_f0 F.hIn_ent (Or.inl ⟨ho0, hd0⟩)
  have ho_in : s (D.hedges[hIn]!).origPt < 0 := by rw [hIn_eq]; exact ho0
  obtain ⟨hInHi, hInLo, hinSp, hloL_in, hhiL_in, hhInHi_ge, hhInLo_ge, _, _, hhIn_ne,
    hInHi_r, hInLo_r, _⟩ := F.in_neg ho_in
  have hle_eq1 : D1.leftEdges = D.leftEdges := splitFaceM_leftEdges D k Ls[k] f₀ none
  set left' := replaceInListPure hStart [hInHi, hInLo] D.leftEdges
  have hrep_ev : (replaceInListM (R := ℝ) hStart [hInHi, hInLo] D1.leftEdges).eval realGeomOracle =
      left' := by rw [hle_eq1]; exact eval_replaceInListM hStart [hInHi, hInLo] D.leftEdges
  have hrep_q : (replaceInListM (R := ℝ) hStart [hInHi, hInLo] D1.leftEdges).countQueries
      realGeomOracle ≤ D.leftEdges.length := by
    rw [hle_eq1]; exact countQueries_replaceInListM_le hStart [hInHi, hInLo] D.leftEdges
  have hleft_nd : left'.Nodup := by
    apply nodup_replaceInListPure hV.left_nodup (by simp [hhIn_ne])
    intro x hx hxm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨f, hf, hhf, _⟩ := (hV.left_mem_iff x).1 hxm
    have hlt := ((hV.face_valid f hf).hedges_valid x hhf).1
    rcases hx with rfl | rfl <;> omega
  have hleft_len : left'.length = D.leftEdges.length + 1 := by
    have h1 := length_replaceInListPure (repl := [hInHi, hInLo]) hV.left_nodup hStart_mem
    simp only [List.length_cons, List.length_nil] at h1; dsimp only [left']; omega
  have hfsz_D1 : D1.faces.size = D.faces.size + 1 := F.faces_sz
  have hfaces_f1 : D1.faces[f₀]! = inLo ++ loMid ++ outLo ++ [hCLo] := F.faces_f
  have hfaces_new1 : D1.faces[D.faces.size]! = [hCHi] ++ outHi ++ hiMid ++ inHi := F.faces_new
  have hsu_hi : (D1.hedges[hInHi]!).supp = (D.hedges[hIn]!).supp := by
    have h := congrArg HalfEdge.supp hInHi_r; exact h
  have hsu_lo : (D1.hedges[hInLo]!).supp = (D.hedges[hIn]!).supp := by
    have h := congrArg HalfEdge.supp hInLo_r; exact h
  -- `eOut.supp ≠ .boxLeft` because `qOut 0 > q₀ 0 > -D.xm`.
  have hq0_gt : -D.xm < q₀ 0 := ((cellOpen_iff Ls k D.xm D.ym (faceSign f₀) q₀).1 hq0_open).1.1
  have heOut_not_left : (D.hedges[hOut]!).supp ≠ .boxLeft := by
    intro hsupp
    have hon : ((D.hedges[hOut]!).supp.toLine Ls D.xm D.ym).eval
        (edgeCrossPt (D.hedges[hOut]!) (s (D.hedges[hOut]!).origPt) (s (D.hedges[hOut]!).dstPt)) =
        0 := F.qOut_spec.2.2.1
    rw [hsupp] at hon
    simp only [EdgeSupport.toLine_boxLeft, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
      Line2D.eval_coords, one_mul, zero_mul, add_zero] at hon
    have hgt : q₀ 0 < (edgeCrossPt (D.hedges[hOut]!)
        (s (D.hedges[hOut]!).origPt) (s (D.hedges[hOut]!).dstPt)) 0 := F.qOut_gt
    linarith
  have hleft_iff : ∀ h, h ∈ left' ↔
      ∃ f, f < D1.faces.size ∧ h ∈ D1.faces[f]! ∧ (D1.hedges[h]!).supp = .boxLeft := by
    intro h
    rw [mem_replaceInListPure hStart_mem, hV.left_mem_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((rfl | rfl) | ⟨⟨f, hf, hhf, hsupp⟩, hne⟩)
      · exact ⟨D.faces.size, by omega,
          by rw [hfaces_new1]; simp [hhiL_in],
          by rw [hsu_hi, hIn_eq]; exact hStart_supp⟩
      · exact ⟨f₀, by omega,
          by rw [hfaces_f1]; simp [hloL_in],
          by rw [hsu_lo, hIn_eq]; exact hStart_supp⟩
      · by_cases hfe : f = f₀
        · rw [hfe] at hhf
          have hh_rot : h ∈ cycRot := hperm.symm.subset hhf
          rw [hdecomp] at hh_rot
          simp only [List.mem_append, List.mem_singleton] at hh_rot
          rcases hh_rot with ((he1 | hlo) | he2) | hhi
          · rw [he1] at hne; exact absurd hIn_eq hne
          · exact ⟨f₀, by omega, by rw [hfaces_f1]; simp [hlo],
              by rw [F.loMid_read h hlo]; exact hsupp⟩
          · rw [he2] at hsupp; exact absurd hsupp heOut_not_left
          · exact ⟨D.faces.size, by omega, by rw [hfaces_new1]; simp [hhi],
              by rw [F.hiMid_read h hhi]; exact hsupp⟩
        · have hv := (hV.face_valid f hf).hedges_valid h hhf
          have hh_nc : h ∉ cyc := fun hm ↦ hfe (hv.2.symm.trans (hfv0.hedges_valid h hm).2)
          exact ⟨f, by omega, by rw [F.faces_other f hf hfe]; exact hhf,
            by rw [F.frame_old h hv.1 hh_nc (fun _ _ hp ↦ by cases hp)]; exact hsupp⟩
    · rintro ⟨f, hf, hhf, hsupp⟩
      by_cases hfe : f = f₀
      · rw [hfe, hfaces_f1] at hhf
        simp only [List.mem_append, List.mem_singleton] at hhf
        rcases hhf with ((h1 | h2) | h3) | he_cl
        · rw [hloL_in, List.mem_singleton] at h1; exact Or.inl (Or.inr h1)
        · right
          have hh_cyc : h ∈ cyc := hperm.subset (hdecomp ▸ by simp [h2])
          have hnd := hperm.nodup_iff.2 (List.Nodup.of_map _ hfv0.supp_nodup)
          rw [hdecomp] at hnd
          have hne_in : h ≠ hIn := fun heq ↦ by
            have h1 := ((List.nodup_append.1 ((List.nodup_append.1 hnd).1)).1)
            exact (List.nodup_append.1 h1).2.2 hIn (by simp) h h2 heq.symm
          exact ⟨⟨f₀, hf0_lt, hh_cyc, by rw [F.loMid_read h h2] at hsupp; exact hsupp⟩,
            by rwa [← hIn_eq]⟩
        · rcases F.hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
          · obtain ⟨_, hOutLo, _, hloL, _, _, _, _, _, _, hloE, _⟩ := F.out_pos ho
            rw [hloL, List.mem_singleton] at h3; subst h3
            rw [hloE] at hsupp; exact absurd hsupp heOut_not_left
          · obtain ⟨_, hloL, _, _⟩ := F.out_zero ho; rw [hloL] at h3; cases h3
        · rw [he_cl, F.chordLo_read] at hsupp; cases hsupp
      · by_cases hfnew : f = D.faces.size
        · rw [hfnew, hfaces_new1] at hhf
          simp only [List.mem_append, List.mem_singleton] at hhf
          rcases hhf with ((he_ch | h1) | h2) | h3
          · rw [he_ch, F.chordHi_read] at hsupp; cases hsupp
          · rcases F.hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
            · obtain ⟨hOutHi, _, _, _, hhiL, _, _, _, _, _, _, hhiE⟩ := F.out_pos ho
              rw [hhiL, List.mem_singleton] at h1; subst h1
              rw [hhiE] at hsupp; exact absurd hsupp heOut_not_left
            · obtain ⟨_, _, hhiL, hEq⟩ := F.out_zero ho
              rw [hhiL, List.mem_singleton] at h1; subst h1
              rw [hEq] at hsupp; exact absurd hsupp heOut_not_left
          · right
            have hh_cyc : h ∈ cyc := hperm.subset (hdecomp ▸ by simp [h2])
            have hnd := hperm.nodup_iff.2 (List.Nodup.of_map _ hfv0.supp_nodup)
            rw [hdecomp] at hnd
            have hne_in : h ≠ hIn := fun heq ↦ by
              exact (List.nodup_append.1 hnd).2.2 hIn (by simp) h h2 heq.symm
            exact ⟨⟨f₀, hf0_lt, hh_cyc, by rw [F.hiMid_read h h2] at hsupp; exact hsupp⟩,
              by rwa [← hIn_eq]⟩
          · rw [hhiL_in, List.mem_singleton] at h3; exact Or.inl (Or.inl h3)
        · have hfold : f < D.faces.size := by omega
          rw [F.faces_other f hfold hfe] at hhf
          have hv := (hV.face_valid f hfold).hedges_valid h hhf
          have hh_nc : h ∉ cyc := fun hm ↦ hfe (hv.2.symm.trans (hfv0.hedges_valid h hm).2)
          rw [F.frame_old h hv.1 hh_nc (fun _ _ hp ↦ by cases hp)] at hsupp
          right
          refine ⟨⟨f, hfold, hhf, hsupp⟩, fun heq ↦ hfe ?_⟩
          rw [← hv.2, heq]
  -- Apply `split_branch_outcome` on `f₀` (`splitFs = []`, `uppers = []`, `xCur = -D.xm`).
  have hbr := split_branch_outcome hV hk rfl rfl (by simp) le_rfl
    List.nodup_nil (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    List.nodup_nil (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ _ _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩) (fun _ h1 h2 _ _ ↦ by linarith)
    hf0_lt (by simp) hq0_open hq0_s0 le_rfl hq0_gt
    (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
    (fun _ hIn' hm hent ↦ by
      have heq : hIn' = hStart := entry_edge_uniq hfv0 hk hV.hnodup hV.hbbox hq0_open hq0_s0
        hm hStart_f0 hent (Or.inl ⟨ho0, hd0⟩)
      rw [heq]
      have hsp := edgeCrossPt_spec hfv0 hk hStart_f0 (Or.inl (Or.inl ⟨ho0, hd0⟩))
      have hon : ((D.hedges[hStart]!).supp.toLine Ls D.xm D.ym).eval
          (edgeCrossPt (D.hedges[hStart]!) (s (D.hedges[hStart]!).origPt)
            (s (D.hedges[hStart]!).dstPt)) = 0 := hsp.2.2.1
      rw [hStart_supp] at hon
      simp only [EdgeSupport.toLine_boxLeft, Line2D.vertical_a, Line2D.vertical_b,
        Line2D.vertical_c, Line2D.eval_coords, one_mul, zero_mul, add_zero] at hon
      exact ⟨Or.inr hStart_supp, by linarith⟩)
    (fun f hf h hh _ ↦ by
      have hts := hV.twin_symm f hf h hh
      cases hs : (D.hedges[h]!).supp with
      | arrLine i =>
        rw [twinSymmAt_iff_of_arrLine hs]
        rw [hs] at hts
        obtain ⟨h', h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ := hts
        exact ⟨h', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      | _ =>
        rw [twinSymmAt_iff_of_box (by rw [hs]; rfl)]
        rw [hs] at hts; exact hts)
    hleft_nd hleft_len hleft_iff
  dsimp only at hbr
  have hf0_def : (D.hedges[hStart]!).face = f₀ := rfl
  have hfind_q := countQueries_findLeftEdgeLoopM_le D (Ls[k]).toData D.leftEdges
  have hsp_q := countQueries_splitFaceM_le D k (Ls[k]).toData f₀ none
  -- Common finalizer from `WalkDone` + zone query bound!
  have hfinish : ∀ (splitAll upAll : List ℕ),
      WalkDone Ls k D faceSign D' splitAll upAll →
      (insertLineM D k (Ls[k]).toData).countQueries realGeomOracle ≤
        13 * D.leftEdges.length +
        (splitAll.map fun f ↦ 17 * (D.faces[f]!).length + 33).sum +
        (upAll.map fun g ↦ (D.faces[g]!).length + 7).sum →
      (∃ faceSign', ValidDCEL Ls (k + 1) D' faceSign') ∧
      D'.xm = D.xm ∧ D'.ym = D.ym ∧
      D'.leftEdges.length = D.leftEdges.length + 1 ∧
      (insertLineM D k (Ls[k]).toData).countQueries realGeomOracle ≤
        13 * D.leftEdges.length + 390 * k + 1638 := by
    intro splitAll upAll hdone hq_tot
    have hsp_zone : (splitAll.map fun f ↦ (D.faces[f]!).length).sum ≤ 10 * k + 42 :=
      sum_zone_deg_le hV hk splitAll hdone.split_nodup fun f hf ↦ by
        obtain ⟨q, hqo, hq0⟩ := hdone.split_crossed f hf
        exact ⟨hdone.split_lt f hf, q, by rwa [← hLk_eq], cellOpen_subset_cellClosed hqo⟩
    have hup_zone : (upAll.map fun g ↦ (D.faces[g]!).length).sum ≤ 10 * k + 42 :=
      sum_zone_deg_le hV hk upAll hdone.uppers_nodup fun g hg ↦ by
        obtain ⟨h1, _, p, hp0, hpcl⟩ := hdone.uppers_spec g hg
        exact ⟨h1, p, by rwa [← hLk_eq], hpcl⟩
    have hsp_w : (splitAll.map fun f ↦ 17 * (D.faces[f]!).length + 33).sum ≤
        34 * (splitAll.map fun f ↦ (D.faces[f]!).length).sum :=
      sum_weighted_le splitAll (fun f ↦ (D.faces[f]!).length) 17 33 34
        (fun f hf ↦ face_cyc_length_ge_two (hV.face_valid f (hdone.split_lt f hf))) (by omega)
    have hup_w : (upAll.map fun g ↦ (D.faces[g]!).length + 7).sum ≤
        5 * (upAll.map fun g ↦ (D.faces[g]!).length).sum := by
      simpa using sum_weighted_le upAll (fun g ↦ (D.faces[g]!).length) 1 7 5
        (fun g hg ↦ face_cyc_length_ge_two (hV.face_valid g (hdone.uppers_spec g hg).1)) (by omega)
    exact ⟨validDCEL_of_walkDone hV hk hdone, hdone.xm_eq, hdone.ym_eq, hdone.left_len, by omega⟩
  -- Unfold `insertLineM` on the 3 outcomes of `hbr`!
  have hrep_ev' : (replaceInListM (R := ℝ) hStart [hInHi, hInLo]
      ((splitFaceM D k (Ls[k]).toData f₀ none).eval realGeomOracle).dcel.leftEdges).eval
      realGeomOracle = left' := hrep_ev
  have hrep_q' : (replaceInListM (R := ℝ) hStart [hInHi, hInLo]
      ((splitFaceM D k (Ls[k]).toData f₀ none).eval realGeomOracle).dcel.leftEdges).countQueries
      realGeomOracle ≤ D.leftEdges.length := hrep_q
  rcases hbr with ⟨htw_none, hdone⟩ |
    ⟨hNextTwin, hOutHi, hOutLo, xNext, qNext, htw_some, hsp_some, hI_next⟩ |
    ⟨hNextTwin, upperNew, fNext, xNext, qNext, htw_some, hsp_none, hrot_ev, hrot_q, _, _, hI_next⟩
  · apply hfinish [f₀] []
    · simp only [D', insertLineM, eval_bind, hfind_ev, hf0_def, hinSp, hrep_ev', htw_none,
        eval_pure]
      simpa using hdone
    · simp only [insertLineM, countQueries_bind, hfind_ev, hf0_def, hinSp, hrep_ev', htw_none,
        countQueries_pure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  · set D1' : LineArrDCEL ℝ := { D1 with leftEdges := left' }
    set fNext := (D1'.hedges[hNextTwin]!).face
    obtain ⟨spAdd, upAdd, hdone, hq_walk⟩ :=
      eval_walkLineM hV hk D.faces.size D1' [f₀] [] xNext fNext qNext (some (hOutHi, hOutLo))
        hI_next (by simp)
    apply hfinish (f₀ :: spAdd) upAdd
    · simp only [D', insertLineM, eval_bind, hfind_ev, hf0_def, hinSp, hrep_ev', htw_some,
        hsp_some]
      simpa using hdone
    · simp only [insertLineM, countQueries_bind, hfind_ev, hf0_def, hinSp, hrep_ev', htw_some,
        hsp_some, List.map_cons, List.sum_cons]
      dsimp only [fNext, D1', D1, res₀] at hq_walk; omega
  · set D1' : LineArrDCEL ℝ := { D1 with leftEdges := left' }
    obtain ⟨spAdd, upAdd, hdone, hq_walk⟩ :=
      eval_walkLineM hV hk D.faces.size D1' [f₀] upperNew xNext fNext qNext none
        hI_next (by simp)
    dsimp only [D1', D1, res₀] at hrot_ev hrot_q hq_walk
    apply hfinish (f₀ :: spAdd) (upperNew ++ upAdd)
    · simp only [D', insertLineM, eval_bind, hfind_ev, hf0_def, hinSp, hrep_ev', htw_some,
        hsp_none, hrot_ev]
      simpa using hdone
    · simp only [insertLineM, countQueries_bind, hfind_ev, hf0_def, hinSp, hrep_ev', htw_some,
        hsp_none, hrot_ev, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil] at hrot_q
      omega

private theorem eval_insertAllLinesM {Ls : List NonVerticalLine} :
    ∀ (k : ℕ), k ≤ Ls.length → ∀ (D : LineArrDCEL ℝ) (faceSign : ℕ → ℕ → Bool),
      ValidDCEL Ls k D faceSign →
      D.leftEdges.length = k + 1 →
      let tail := (Ls.drop k).map NonVerticalLine.toData
      let D' := (insertAllLinesM D k tail).eval realGeomOracle
      (∃ faceSign', ValidDCEL Ls Ls.length D' faceSign') ∧
      D'.xm = D.xm ∧ D'.ym = D.ym ∧
      (insertAllLinesM D k tail).countQueries realGeomOracle ≤
        (Ls.length - k) * (403 * Ls.length + 1651) := by
  intro k _
  generalize hn : Ls.length - k = n
  induction n generalizing k with
  | zero =>
    intro D faceSign hV _
    have hkeq : k = Ls.length := by omega
    subst hkeq
    exact ⟨⟨faceSign, by simpa [insertAllLinesM] using hV⟩,
      by simp [insertAllLinesM], by simp [insertAllLinesM], by simp [insertAllLinesM]⟩
  | succ n ih =>
    intro D faceSign hV hlen
    have hk_lt : k < Ls.length := by omega
    have hdrop : Ls.drop k = Ls[k] :: Ls.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    obtain ⟨⟨fs1, hV1⟩, hxm1, hym1, hlen1, hq1⟩ := eval_insertLineM hV hk_lt
    set D1 := (insertLineM D k (Ls[k]).toData).eval realGeomOracle
    obtain ⟨hV2, hxm2, hym2, hq2⟩ := ih (k + 1) (by omega) (by omega) D1 fs1 hV1 (by omega)
    have hstep_ev : (insertAllLinesM D k ((Ls.drop k).map NonVerticalLine.toData)).eval
        realGeomOracle =
        (insertAllLinesM D1 (k + 1) ((Ls.drop (k + 1)).map NonVerticalLine.toData)).eval
        realGeomOracle := by
      rw [hdrop, List.map_cons, insertAllLinesM, eval_bind]
    refine ⟨by rw [hstep_ev]; exact hV2,
      by rw [hstep_ev, hxm2, hxm1], by rw [hstep_ev, hym2, hym1], ?_⟩
    rw [hdrop, List.map_cons, insertAllLinesM, countQueries_bind]
    dsimp only [D1] at hq2
    have hprod : (n + 1) * (403 * Ls.length + 1651) =
        (403 * Ls.length + 1651) + n * (403 * Ls.length + 1651) := by ring
    nlinarith

/-- **Complete specification of `buildLineArrDCELWithBBoxM`**: given any duplicate-free list `Ls` of
`m` non-vertical lines and any valid bounding box `(xm, ym)` satisfying `BBoxValid Ls xm ym`, builds
a complete `ValidDCEL Ls Ls.length` with box `(xm, ym)` in `≤ 403 * m ^ 2 + 1651 * m + 2`
geometric operations. -/
theorem eval_buildLineArrDCELWithBBoxM {Ls : List NonVerticalLine} (hnodup : Ls.Nodup)
    {xm ym : ℝ} (hB : BBoxValid Ls xm ym) :
    let D := (buildLineArrDCELWithBBoxM xm ym (Ls.map NonVerticalLine.toData)).eval realGeomOracle
    (∃ faceSign, ValidDCEL Ls Ls.length D faceSign) ∧
    D.xm = xm ∧ D.ym = ym ∧
    (buildLineArrDCELWithBBoxM xm ym (Ls.map NonVerticalLine.toData)).countQueries realGeomOracle ≤
      403 * Ls.length ^ 2 + 1651 * Ls.length + 2 := by
  have hV0 := validDCEL_init hnodup hB
  set D0 := (initBoxDCELM xm ym).eval realGeomOracle
  obtain ⟨hxm0, hym0, hlen0⟩ := eval_initBoxDCELM_fields xm ym
  obtain ⟨hV, hxm, hym, hq⟩ := eval_insertAllLinesM 0 (Nat.zero_le _) D0 (fun _ _ ↦ true) hV0 hlen0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [buildLineArrDCELWithBBoxM, eval_bind] using hV
  · simpa [buildLineArrDCELWithBBoxM, eval_bind] using hxm.trans hxm0
  · simpa [buildLineArrDCELWithBBoxM, eval_bind] using hym.trans hym0
  · simp only [buildLineArrDCELWithBBoxM, countQueries_bind, countQueries_initBoxDCELM]
    simp only [List.drop_zero, Nat.sub_zero] at hq
    nlinarith

/-- **Complete specification of `buildLineArrDCELM`**: given any duplicate-free list `Ls` of `m`
non-vertical lines, computes a valid bounding box and constructs a complete `ValidDCEL Ls Ls.length`
in `≤ 412 * m ^ 2 + 1662 * m + 6` geometric operations (`O(m²)`). -/
theorem eval_buildLineArrDCELM {Ls : List NonVerticalLine} (hnodup : Ls.Nodup) :
    let D := (buildLineArrDCELM (Ls.map NonVerticalLine.toData)).eval realGeomOracle
    (∃ faceSign, ValidDCEL Ls Ls.length D faceSign) ∧
    (buildLineArrDCELM (Ls.map NonVerticalLine.toData)).countQueries realGeomOracle ≤
      412 * Ls.length ^ 2 + 1662 * Ls.length + 6 := by
  have hB := eval_computeBBoxM Ls
  set res := (computeBBoxM (Ls.map NonVerticalLine.toData)).eval realGeomOracle
  obtain ⟨hV, _, _, hq2⟩ := eval_buildLineArrDCELWithBBoxM hnodup hB
  have hq1 := countQueries_computeBBoxM_le (Ls.map NonVerticalLine.toData)
  rw [List.length_map] at hq1
  dsimp only [res] at hq2
  refine ⟨?_, ?_⟩
  · simpa [buildLineArrDCELM, eval_bind] using hV
  · simp only [buildLineArrDCELM, countQueries_bind]
    omega

end Papers.arxiv_2604_23330

end
