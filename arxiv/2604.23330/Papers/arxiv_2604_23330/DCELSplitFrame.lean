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

public import Papers.arxiv_2604_23330.DCELSplitBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DCEL Face-Splitting Frame and Half-Edge Readout Specification

This module packages the exact array-size, half-edge readout, cycle-decomposition, and frame
properties of `splitFaceM` (`DCELSplitBase.lean`) into `SplitFrame` and proves `exists_splitFrame`,
so that `DCELSplit.lean` can prove `FaceValid` for both child faces cleanly without duplicating
array-indexing boilerplate.

## Main definitions

* `SplitFrame`: exact half-edge/face readout, decomposition, and frame invariants after one call to
  `splitFaceM`.

## Main results

* `exists_splitFrame`: establishes `SplitFrame` for any valid crossed face `f`.
* `split_cellClosed_upgrade`, `split_cellOpen_downgrade`, `split_suppSign_old`,
  `split_interior_facet`, `split_chord_mid_facet`: geometric helper lemmas shared by both child
  faces in `DCELSplit.lean`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Shared geometric helpers for child faces -/

theorem split_suppSign_old (σ : ℕ → Bool) (k : ℕ) (b : Bool) {s' : EdgeSupport}
    (hs' : ValidSupport k s') :
    suppSign (updateSign σ k b) s' = suppSign σ s' := by
  cases s' with
  | arrLine i =>
    simp only [validSupport_arrLine] at hs'
    simp [updateSign_of_ne _ b (ne_of_lt hs')]
  | _ => rfl

theorem split_cellClosed_upgrade {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} (hk : k < Ls.length) (b : Bool) {p : Pt}
    (hcl : cellClosed Ls k xm ym σ p) (hbk : lineSatClosed b (Ls[k]).toLine2D p) :
    cellClosed Ls (k + 1) xm ym (updateSign σ k b) p := by
  intro s' hs'
  cases s' with
  | arrLine i =>
    simp only [validSupport_arrLine] at hs'
    by_cases hik : i = k
    · subst hik
      simpa [getLine_eq_getElem hk] using hbk
    · have hik' : ValidSupport k (.arrLine i) := by simp only [validSupport_arrLine]; omega
      rw [split_suppSign_old σ k b hik']; exact hcl (.arrLine i) hik'
  | boxLeft => exact hcl .boxLeft trivial
  | boxRight => exact hcl .boxRight trivial
  | boxBottom => exact hcl .boxBottom trivial
  | boxTop => exact hcl .boxTop trivial

theorem split_cellOpen_downgrade {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} (hk : k < Ls.length) (b : Bool) {p : Pt}
    (hop : cellOpen Ls (k + 1) xm ym (updateSign σ k b) p) :
    cellOpen Ls k xm ym σ p ∧ lineSat b (Ls[k]).toLine2D p := by
  refine ⟨fun s' hs' ↦ ?_, ?_⟩
  · cases s' with
    | arrLine i =>
      simp only [validSupport_arrLine] at hs'
      have hsi : ValidSupport k (.arrLine i) := hs'
      rw [← split_suppSign_old σ k b hsi]
      exact hop (.arrLine i) (Nat.lt_succ_of_lt hs')
    | boxLeft => exact hop .boxLeft trivial
    | boxRight => exact hop .boxRight trivial
    | boxBottom => exact hop .boxBottom trivial
    | boxTop => exact hop .boxTop trivial
  · have := hop (.arrLine k) (Nat.lt_succ_self k)
    simpa [getLine_eq_getElem hk] using this

theorem split_interior_facet {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ) {h : ℕ} (hh : h ∈ D.faces[f]!)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {s' : EdgeSupport} (hs' : ValidSupport k s') (hsne : s' ≠ (D.hedges[h]!).supp) :
    lineSat (suppSign σ s') (s'.toLine Ls D.xm D.ym)
      ((1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt) := by
  have hg := hfv.edge_geom h hh
  have h1 := hg.2.2.2.1 s' hs'; have h2 := hg.2.2.2.2 s' hs'
  have hm := hfv.edge_facet h hh s' hs' hsne
  have hmid_eq : (D.hedges[h]!).midPt =
      (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
    apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
  rw [hmid_eq, lineSat_iff_eval, Line2D.eval_affine_comb] at hm
  rw [lineSat_iff_eval, Line2D.eval_affine_comb]
  rw [lineSatClosed_iff_eval] at h1 h2
  split_ifs at h1 h2 hm ⊢
  · by_cases h1p : 0 < (s'.toLine Ls D.xm D.ym).eval (D.hedges[h]!).origPt
    · nlinarith
    · have h2p : 0 < (s'.toLine Ls D.xm D.ym).eval (D.hedges[h]!).dstPt := by linarith
      nlinarith
  · by_cases h1n : (s'.toLine Ls D.xm D.ym).eval (D.hedges[h]!).origPt < 0
    · nlinarith
    · have h2n : (s'.toLine Ls D.xm D.ym).eval (D.hedges[h]!).dstPt < 0 := by linarith
      nlinarith

theorem split_chord_mid_facet {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} (hk : k < Ls.length) {q₀ qIn qOut : Pt}
    (hq₀ : cellOpen Ls k xm ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    (hqIn_s0 : (Ls[k]).toLine2D.eval qIn = 0) (hqOut_s0 : (Ls[k]).toLine2D.eval qOut = 0)
    (hqIn_cl : cellClosed Ls k xm ym σ qIn) (hqOut_cl : cellClosed Ls k xm ym σ qOut)
    (hqIn_lt : qIn 0 < q₀ 0) (hqOut_gt : q₀ 0 < qOut 0)
    {s' : EdgeSupport} (hs' : ValidSupport k s') :
    lineSat (suppSign σ s') (s'.toLine Ls xm ym)
      (mkPt ((qOut 0 + qIn 0) / 2) ((qOut 1 + qIn 1) / 2)) := by
  have h1 := hqIn_cl s' hs'; have h2 := hqOut_cl s' hs'
  have hq0_s := hq₀ s' hs'
  set lam := (q₀ 0 - qIn 0) / (qOut 0 - qIn 0)
  have hdx : 0 < qOut 0 - qIn 0 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hdx
  have hlam1 : lam < 1 := (div_lt_one hdx).2 (by linarith)
  have hq0_eq : q₀ = (1 - lam) • qIn + lam • qOut := by
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
      field_simp [hdx.ne']; ring
    · have hy : ∀ p : Pt, (Ls[k]).toLine2D.eval p = 0 →
          p 1 = (Ls[k]).slope * p 0 + (Ls[k]).intercept := by
        intro p hp; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hp; linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy q₀ hq₀_on, hy qIn hqIn_s0,
        hy qOut hqOut_s0, lam]
      field_simp [hdx.ne']; ring
  have hmid_eq : mkPt ((qOut 0 + qIn 0) / 2) ((qOut 1 + qIn 1) / 2) =
      (1 - (1 / 2 : ℝ)) • qIn + (1 / 2 : ℝ) • qOut := by
    apply pt_ext <;> simp <;> ring
  rw [hq0_eq, lineSat_iff_eval, Line2D.eval_affine_comb] at hq0_s
  rw [hmid_eq, lineSat_iff_eval, Line2D.eval_affine_comb]
  rw [lineSatClosed_iff_eval] at h1 h2
  split_ifs at h1 h2 hq0_s ⊢
  · by_cases h1p : 0 < (s'.toLine Ls xm ym).eval qIn
    · linarith
    · have h2p : 0 < (s'.toLine Ls xm ym).eval qOut := by nlinarith
      linarith
  · by_cases h1n : (s'.toLine Ls xm ym).eval qIn < 0
    · linarith
    · have h2n : (s'.toLine Ls xm ym).eval qOut < 0 := by nlinarith
      linarith

/-! ### Part 2: `SplitFrame` structure and proof `exists_splitFrame` -/

/-- Exact structural, readout, and frame properties of one call to `splitFaceM`. -/
structure SplitFrame (Ls : List NonVerticalLine) (k : ℕ) (hk : k < Ls.length)
    (D : LineArrDCEL ℝ) (f : ℕ) (σ : ℕ → Bool) (q₀ : Pt)
    (prevTwinPair : Option (ℕ × ℕ))
    (inLoList inHiList outLoList outHiList : List ℕ) (hCLo hCHi : ℕ) : Prop where
  res_fNew : ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).fNew =
    D.faces.size
  xm_eq : ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.xm = D.xm
  ym_eq : ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.ym = D.ym
  left_eq :
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.leftEdges =
      D.leftEdges
  faces_sz :
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.faces.size =
      D.faces.size + 1
  hedges_sz :
    D.hedges.size + 2 ≤
      ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges.size
  iIn_lt :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann < (D.faces[f]!).length
  jOut_pos :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    0 < findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
          (ann.drop iIn ++ ann.take iIn)
  jOut_lt :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn) < (D.faces[f]!).length
  outHedge_eq :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).outHedgeOrig =
      cycRot[jOut]!
  outTwin_eq :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).outTwinOrig =
      (D.hedges[cycRot[jOut]!]!).twin
  cycRot_decomp :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    cycRot = [cycRot[0]!] ++ (cycRot.take jOut).drop 1 ++ [cycRot[jOut]!] ++ cycRot.drop (jOut + 1)
  cycRot_perm :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    ((D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn).Perm (D.faces[f]!)
  cycRot_chain :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    ∀ j, j < (D.faces[f]!).length →
      (D.hedges[cycRot[j]!]!).dstPt =
        (D.hedges[cycRot[(j + 1) % (D.faces[f]!).length]!]!).origPt
  hIn_ent :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let s := (Ls[k]).toLine2D.eval
    isEntrySign (s (D.hedges[cycRot[0]!]!).origPt) (s (D.hedges[cycRot[0]!]!).dstPt)
  hOut_ex :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let s := (Ls[k]).toLine2D.eval
    isExitSign (s (D.hedges[cycRot[jOut]!]!).origPt) (s (D.hedges[cycRot[jOut]!]!).dstPt)
  qIn_lt :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let s := (Ls[k]).toLine2D.eval
    (edgeCrossPt (D.hedges[cycRot[0]!]!) (s (D.hedges[cycRot[0]!]!).origPt)
      (s (D.hedges[cycRot[0]!]!).dstPt)) 0 < q₀ 0
  qOut_gt :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let s := (Ls[k]).toLine2D.eval
    q₀ 0 < (edgeCrossPt (D.hedges[cycRot[jOut]!]!) (s (D.hedges[cycRot[jOut]!]!).origPt)
      (s (D.hedges[cycRot[jOut]!]!).dstPt)) 0
  qIn_spec :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let e := D.hedges[cycRot[0]!]!
    let s := (Ls[k]).toLine2D.eval
    let q := edgeCrossPt e (s e.origPt) (s e.dstPt)
    s q = 0 ∧ cellClosed Ls k D.xm D.ym σ q ∧ (e.supp.toLine Ls D.xm D.ym).eval q = 0 ∧
    (s e.origPt ≠ 0 →
      let t := s e.origPt / (s e.origPt - s e.dstPt)
      0 < t ∧ t < 1 ∧ q = (1 - t) • e.origPt + t • e.dstPt)
  qOut_spec :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let e := D.hedges[cycRot[jOut]!]!
    let s := (Ls[k]).toLine2D.eval
    let q := edgeCrossPt e (s e.origPt) (s e.dstPt)
    s q = 0 ∧ cellClosed Ls k D.xm D.ym σ q ∧ (e.supp.toLine Ls D.xm D.ym).eval q = 0 ∧
    (s e.origPt ≠ 0 →
      let t := s e.origPt / (s e.origPt - s e.dstPt)
      0 < t ∧ t < 1 ∧ q = (1 - t) • e.origPt + t • e.dstPt)
  faces_f :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.faces[f]! =
      inLoList ++ (cycRot.take jOut).drop 1 ++ outLoList ++ [hCLo]
  faces_new :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.faces[D.faces.size]! =
      [hCHi] ++ outHiList ++ cycRot.drop (jOut + 1) ++ inHiList
  faces_other : ∀ g, g < D.faces.size → g ≠ f →
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.faces[g]! =
      D.faces[g]!
  frame_old : ∀ h, h < D.hedges.size → h ∉ D.faces[f]! →
    (∀ th tl, prevTwinPair = some (th, tl) → h ≠ th ∧ h ≠ tl) →
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges[h]! =
      D.hedges[h]!
  loMid_read :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ∀ h ∈ (cycRot.take jOut).drop 1,
      ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges[h]! =
        D.hedges[h]!
  hiMid_read :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ∀ h ∈ cycRot.drop (jOut + 1),
      ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges[h]! =
        { D.hedges[h]! with face := D.faces.size }
  loMid_signs :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ∀ h ∈ (cycRot.take jOut).drop 1,
      0 < (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt ∧
      0 ≤ (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt
  hiMid_signs :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    ∀ h ∈ cycRot.drop (jOut + 1),
      (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt < 0 ∧
      (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt ≤ 0
  chord_bounds :
    D.hedges.size ≤ hCLo ∧ D.hedges.size ≤ hCHi ∧
    hCLo < ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges.size ∧
    hCHi < ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges.size ∧
    hCLo ≠ hCHi
  chordLo_read :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let s := (Ls[k]).toLine2D.eval
    let qIn := edgeCrossPt (D.hedges[cycRot[0]!]!) (s (D.hedges[cycRot[0]!]!).origPt)
      (s (D.hedges[cycRot[0]!]!).dstPt)
    let qOut := edgeCrossPt (D.hedges[cycRot[jOut]!]!) (s (D.hedges[cycRot[jOut]!]!).origPt)
      (s (D.hedges[cycRot[jOut]!]!).dstPt)
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges[hCLo]! =
      HalfEdge.mk (qOut 0) (qOut 1) (qIn 0) (qIn 1) (.arrLine k) true (some hCHi) f
  chordHi_read :
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let s := (Ls[k]).toLine2D.eval
    let qIn := edgeCrossPt (D.hedges[cycRot[0]!]!) (s (D.hedges[cycRot[0]!]!).origPt)
      (s (D.hedges[cycRot[0]!]!).dstPt)
    let qOut := edgeCrossPt (D.hedges[cycRot[jOut]!]!) (s (D.hedges[cycRot[jOut]!]!).origPt)
      (s (D.hedges[cycRot[jOut]!]!).dstPt)
    ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel.hedges[hCHi]! =
      HalfEdge.mk (qIn 0) (qIn 1) (qOut 0) (qOut 1) (.arrLine k) false (some hCLo) D.faces.size
  in_neg :
    let res := (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let eIn := D.hedges[cycRot[0]!]!
    let s := (Ls[k]).toLine2D.eval
    let qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
    s eIn.origPt < 0 →
      ∃ hInHi hInLo, res.inSplit = some (hInHi, hInLo) ∧
        inLoList = [hInLo] ∧ inHiList = [hInHi] ∧
        D.hedges.size ≤ hInHi ∧ D.hedges.size ≤ hInLo ∧
        hInHi < res.dcel.hedges.size ∧ hInLo < res.dcel.hedges.size ∧ hInHi ≠ hInLo ∧
        res.dcel.hedges[hInHi]! =
          HalfEdge.mk eIn.origX eIn.origY (qIn 0) (qIn 1) eIn.supp eIn.sign
            (prevTwinPair.map Prod.fst) D.faces.size ∧
        res.dcel.hedges[hInLo]! =
          HalfEdge.mk (qIn 0) (qIn 1) eIn.dstX eIn.dstY eIn.supp eIn.sign
            (prevTwinPair.map Prod.snd) f ∧
        (∀ th tl, prevTwinPair = some (th, tl) →
          res.dcel.hedges[th]! = { D.hedges[th]! with twin := some hInHi } ∧
          res.dcel.hedges[tl]! = { D.hedges[tl]! with twin := some hInLo })
  in_zero :
    let res := (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let hIn := cycRot[0]!
    (Ls[k]).toLine2D.eval (D.hedges[hIn]!).origPt = 0 →
      res.inSplit = none ∧ inLoList = [hIn] ∧ inHiList = [] ∧
      res.dcel.hedges[hIn]! = D.hedges[hIn]!
  out_pos :
    let res := (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let eOut := D.hedges[cycRot[jOut]!]!
    let s := (Ls[k]).toLine2D.eval
    let qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
    0 < s eOut.origPt →
      ∃ hOutHi hOutLo, res.outSplit = some (hOutHi, hOutLo) ∧
        outLoList = [hOutLo] ∧ outHiList = [hOutHi] ∧
        D.hedges.size ≤ hOutHi ∧ D.hedges.size ≤ hOutLo ∧
        hOutHi < res.dcel.hedges.size ∧ hOutLo < res.dcel.hedges.size ∧ hOutHi ≠ hOutLo ∧
        res.dcel.hedges[hOutLo]! =
          HalfEdge.mk eOut.origX eOut.origY (qOut 0) (qOut 1) eOut.supp eOut.sign none f ∧
        res.dcel.hedges[hOutHi]! =
          HalfEdge.mk (qOut 0) (qOut 1) eOut.dstX eOut.dstY eOut.supp eOut.sign none D.faces.size
  out_zero :
    let res := (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle
    let ann := (D.faces[f]!).map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let cycRot := (D.faces[f]!).drop iIn ++ (D.faces[f]!).take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
      (ann.drop iIn ++ ann.take iIn)
    let hOut := cycRot[jOut]!
    (Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt = 0 →
      res.outSplit = none ∧ outLoList = [] ∧ outHiList = [hOut] ∧
      res.dcel.hedges[hOut]! = { D.hedges[hOut]! with face := D.faces.size }

/-- Establish `SplitFrame` for any valid crossed face `f`. -/
theorem exists_splitFrame {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    (prevTwinPair : Option (ℕ × ℕ))
    (hprev_ok : ∀ th tl, prevTwinPair = some (th, tl) →
      th < D.hedges.size ∧ tl < D.hedges.size ∧ th ≠ tl ∧
      th ∉ D.faces[f]! ∧ tl ∉ D.faces[f]!) :
    ∃ inLo inHi outLo outHi hCLo hCHi,
      SplitFrame Ls k hk D f σ q₀ prevTwinPair inLo inHi outLo outHi hCLo hCHi := by
  set cyc := D.faces[f]!
  set s : Pt → ℝ := (Ls[k]).toLine2D.eval
  set ann := cyc.map (classifyEdgePure D Ls[k])
  set iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  set rot := ann.drop iIn ++ ann.take iIn
  set jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2) rot
  set cycRot := cyc.drop iIn ++ cyc.take iIn
  obtain ⟨hiIn_lt, hjOut_pos, hjOut_lt, hrot_eq, hcycRot_chain, hIn_ent, hOut_ex,
    hqIn_lt, hqOut_gt, hlo_signs, hhi_signs⟩ :=
    rotated_cycle_signs hfv hk hnodup hB hq₀ hq₀_on
  have hiIn_lt' : iIn < cyc.length := hiIn_lt
  have hjOut_pos' : 0 < jOut := hjOut_pos
  have hjOut_lt' : jOut < cyc.length := hjOut_lt
  have hrot_eq' : rot = cycRot.map (classifyEdgePure D Ls[k]) := hrot_eq
  have hres_eq := eval_splitFaceM_eq_core D k Ls[k] f prevTwinPair
  have hcycRot_len : cycRot.length = cyc.length := by
    simp only [cycRot, List.length_append, List.length_drop, List.length_take]; omega
  have hrot_len : rot.length = cyc.length := by rw [hrot_eq', List.length_map, hcycRot_len]
  have hrot_get : ∀ j, j < cyc.length → rot[j]! = classifyEdgePure D Ls[k] cycRot[j]! := by
    intro j hj
    have hj_r : j < cycRot.length := hcycRot_len ▸ hj
    rw [getElem!_pos cycRot j hj_r]
    rw [hrot_eq', getElem!_pos _ j (by rw [List.length_map]; exact hj_r), List.getElem_map]
  have hrot0 := hrot_get 0 (by omega)
  have hrotOut := hrot_get jOut hjOut_lt'
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set eIn := D.hedges[hIn]!
  set eOut := D.hedges[hOut]!
  set qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
  set qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
  set qInRaw := (intersectEdgeM (D.hedges[rot[0]!.1]!) rot[0]!.2.1 rot[0]!.2.2.1).eval
    realGeomOracle
  set qOutRaw := (intersectEdgeM (D.hedges[rot[jOut]!.1]!) rot[jOut]!.2.1 rot[jOut]!.2.2.1).eval
    realGeomOracle
  have hqIn_pt : mkPt qInRaw.1 qInRaw.2 = qIn := by
    have h1 := eval_intersectEdgeM (D.hedges[rot[0]!.1]!) rot[0]!.2.1 rot[0]!.2.2.1
    simpa [qInRaw, hrot0, hIn, eIn, qIn, s] using h1
  have hqOut_pt : mkPt qOutRaw.1 qOutRaw.2 = qOut := by
    have h1 := eval_intersectEdgeM (D.hedges[rot[jOut]!.1]!) rot[jOut]!.2.1 rot[jOut]!.2.2.1
    simpa [qOutRaw, hrotOut, hOut, eOut, qOut, s] using h1
  have hqIn0 : qInRaw.1 = qIn 0 := by rw [← hqIn_pt, mkPt_zero]
  have hqIn1 : qInRaw.2 = qIn 1 := by rw [← hqIn_pt, mkPt_one]
  have hqOut0 : qOutRaw.1 = qOut 0 := by rw [← hqOut_pt, mkPt_zero]
  have hqOut1 : qOutRaw.2 = qOut 1 := by rw [← hqOut_pt, mkPt_one]
  set loMid := (cycRot.take jOut).drop 1
  set hiMid := cycRot.drop (jOut + 1)
  have hrot_fst : rot.map Prod.fst = cycRot := by
    rw [hrot_eq', List.map_map]; exact List.map_id'' (fun _ ↦ rfl) _
  have hloMid_rot : ((rot.take jOut).drop 1).map Prod.fst = loMid := by
    rw [List.map_drop, List.map_take, hrot_fst]
  have hhiMid_rot : (rot.drop (jOut + 1)).map Prod.fst = hiMid := by
    rw [List.map_drop, hrot_fst]
  have hcycRot_decomp : cycRot = [hIn] ++ loMid ++ [hOut] ++ hiMid := by
    dsimp only [loMid, hiMid]
    have h1 : cycRot = cycRot.take jOut ++ cycRot.drop jOut := (List.take_append_drop jOut _).symm
    have h2 : cycRot.take jOut = [hIn] ++ (cycRot.take jOut).drop 1 := by
      have hne : cycRot.take jOut ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, hcycRot_len, List.length_nil] at this; omega
      cases htk : cycRot.take jOut with
      | nil => exact absurd htk hne
      | cons a tl =>
        have ha : a = hIn := by
          have := congrArg (fun L ↦ L[0]!) htk
          have h0 : (cycRot.take jOut)[0]! = cycRot[0]! := by
            rw [getElem!_pos _ 0 (by rw [List.length_take, hcycRot_len]; omega),
              getElem!_pos cycRot 0 (by omega), List.getElem_take]
          simpa [h0, hIn] using this.symm
        simp [ha]
    have h3 : cycRot.drop jOut = [hOut] ++ cycRot.drop (jOut + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : jOut < cycRot.length)]
      have hg : cycRot[jOut]'(by omega) = hOut := (getElem!_pos cycRot jOut (by omega)).symm
      simp [hg]
    conv_lhs => rw [h1, h2, h3]
    simp [List.append_assoc]
  have hcycRot_perm : cycRot.Perm cyc := by
    simpa [cycRot] using (List.perm_append_comm.trans (by rw [List.take_append_drop]))
  have hcycRot_nodup : cycRot.Nodup :=
    hcycRot_perm.nodup_iff.2 (List.Nodup.of_map _ hfv.supp_nodup)
  have hnd_decomp : ([hIn] ++ loMid ++ [hOut] ++ hiMid).Nodup := hcycRot_decomp ▸ hcycRot_nodup
  have hnd_cons : (hIn :: (loMid ++ hOut :: hiMid)).Nodup := by
    simpa [List.append_assoc] using hnd_decomp
  have hIn_mem : hIn ∈ cyc := hcycRot_perm.subset (by rw [hcycRot_decomp]; simp)
  have hOut_mem : hOut ∈ cyc := hcycRot_perm.subset (by rw [hcycRot_decomp]; simp)
  have hloMid_mem : ∀ h ∈ loMid, h ∈ cyc := fun h hh ↦
    hcycRot_perm.subset (by rw [hcycRot_decomp]; simp [hh])
  have hhiMid_mem : ∀ h ∈ hiMid, h ∈ cyc := fun h hh ↦
    hcycRot_perm.subset (by rw [hcycRot_decomp]; simp [hh])
  have hIn_not_hi : hIn ∉ hiMid := fun hm ↦
    (List.nodup_cons.1 hnd_cons).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have hIn_ne_Out : hIn ≠ hOut := fun heq ↦
    (List.nodup_cons.1 hnd_cons).1 (List.mem_append_right _ (heq ▸ List.mem_cons_self))
  have hloMid_disj_hi : ∀ h ∈ loMid, h ∉ hiMid := fun h hlo hhi ↦
    (List.nodup_append.1 (List.nodup_cons.1 hnd_cons).2).2.2 h hlo h
      (List.mem_cons_of_mem _ hhi) rfl
  have hloMid_not_Out : hOut ∉ loMid := fun hlo ↦
    (List.nodup_append.1 (List.nodup_cons.1 hnd_cons).2).2.2 hOut hlo hOut List.mem_cons_self rfl
  set coIn := rot[0]!.2.2.2.1
  set coOut := rot[jOut]!.2.2.2.1
  have hcoIn_neg : (coIn == .neg) = true ↔ s eIn.origPt < 0 := by
    simp only [coIn, hrot0, classifyEdgePure_signOrig, beq_iff_eq, eval_signCodeM_neg, hIn, eIn, s]
  have hcoOut_pos : (coOut == .pos) = true ↔ 0 < s eOut.origPt := by
    simp only [coOut, hrotOut, classifyEdgePure_signOrig, beq_iff_eq, eval_signCodeM_pos, hOut,
      eOut,
      s]
  set fNew := D.faces.size
  set hs0 := D.hedges
  set step1 :=
    if coIn == .neg then
      let (twHi, twLo) := match prevTwinPair with
        | some (th, tl) => (some th, some tl)
        | none => (none, none)
      let hInHi := hs0.size
      let hs_a := hs0.push
        { eIn with dstX := qInRaw.1, dstY := qInRaw.2, twin := twHi, face := fNew }
      let hInLo := hs_a.size
      let hs_b := hs_a.push
        { eIn with origX := qInRaw.1, origY := qInRaw.2, twin := twLo, face := f }
      let hs_c := match prevTwinPair with
        | some (th, tl) =>
          let hs_t := hs_b.set! th { hs_b[th]! with twin := some hInHi }
          hs_t.set! tl { hs_t[tl]! with twin := some hInLo }
        | none => hs_b
      (hs_c, [hInLo], [hInHi], some (hInHi, hInLo))
    else
      (hs0, [hIn], [], none)
  set hs1 := step1.1
  set inLoList := step1.2.1
  set inHiList := step1.2.2.1
  set inSplit := step1.2.2.2
  set step2 :=
    if coOut == .pos then
      let hOutLo := hs1.size
      let hs_a := hs1.push
        { eOut with dstX := qOutRaw.1, dstY := qOutRaw.2, twin := none, face := f }
      let hOutHi := hs_a.size
      let hs_b := hs_a.push
        { eOut with origX := qOutRaw.1, origY := qOutRaw.2, twin := none, face := fNew }
      (hs_b, [hOutLo], [hOutHi], some (hOutHi, hOutLo))
    else
      (hs1, [], [hOut], none)
  set hs2 := step2.1
  set outLoList := step2.2.1
  set outHiList := step2.2.2.1
  set outSplit := step2.2.2.2
  set hChordLo := hs2.size
  set hChordHi := hs2.size + 1
  set hs3 := (hs2.push
    { origX := qOutRaw.1, origY := qOutRaw.2, dstX := qInRaw.1, dstY := qInRaw.2,
      supp := .arrLine k, sign := true, twin := some hChordHi, face := f }).push
    { origX := qInRaw.1, origY := qInRaw.2, dstX := qOutRaw.1, dstY := qOutRaw.2,
      supp := .arrLine k, sign := false, twin := some hChordLo, face := fNew }
  set cycLo := inLoList ++ loMid ++ outLoList ++ [hChordLo]
  set cycHi := [hChordHi] ++ outHiList ++ hiMid ++ inHiList
  set hs4 := setFacePure hs3 (outHiList ++ hiMid) fNew
  set faces' := (D.faces.set! f cycLo).push cycHi
  have hr1 : rot[0]!.1 = hIn := by simp [hrot0, hIn]
  have hr2 : rot[jOut]!.1 = hOut := by simp [hrotOut, hOut]
  have hbld : splitFaceBuild D k f prevTwinPair rot jOut qInRaw qOutRaw =
      (hs3, cycLo, cycHi, outHiList ++ hiMid, inSplit, outSplit, eOut.twin) := by
    rw [splitFaceBuild_eq D k f prevTwinPair rot jOut qInRaw qOutRaw hr1 hr2 hloMid_rot hhiMid_rot]
    dsimp only; rfl
  have hres_unfold : (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle =
      { dcel := { D with hedges := hs4, faces := faces' }
        fNew := fNew, inSplit := inSplit, outHedgeOrig := hOut,
        outSplit := outSplit, outTwinOrig := eOut.twin } := by
    rw [hres_eq, splitFaceCore_eq D k f prevTwinPair rot jOut qInRaw qOutRaw hbld hr2]
  have hhs0 : hs0.size = D.hedges.size := rfl
  have hsz1 : hs0.size ≤ hs1.size := by
    dsimp only [hs1, step1]; split_ifs
    · cases prevTwinPair with
      | none => simp only [Array.size_push]; omega
      | some p => simp only [Array.size_push, array_size_set!]; omega
    · exact le_rfl
  have hsz2 : hs1.size ≤ hs2.size := by
    dsimp only [hs2, step2]; split_ifs
    · simp only [Array.size_push]; omega
    · exact le_rfl
  have hsz3 : hs3.size = hs2.size + 2 := by simp [hs3]
  have hsz4 : hs4.size = hs3.size := size_setFacePure hs3 _ fNew
  have hs1_old : ∀ h, h < hs0.size →
      (∀ th tl, prevTwinPair = some (th, tl) → h ≠ th ∧ h ≠ tl) → hs1[h]! = hs0[h]! := by
    intro h hh hnot; dsimp only [hs1, step1]; split_ifs
    · cases hp : prevTwinPair with
      | none => rw [array_getElem!_push_lt _ _ (by simp; omega), array_getElem!_push_lt _ _ hh]
      | some p =>
        obtain ⟨hne1, hne2⟩ := hnot p.1 p.2 hp
        rw [array_getElem!_set!_ne _ hne2, array_getElem!_set!_ne _ hne1,
          array_getElem!_push_lt _ _ (by simp; omega), array_getElem!_push_lt _ _ hh]
    · rfl
  have hs2_old : ∀ h, h < hs1.size → hs2[h]! = hs1[h]! := by
    intro h hh; dsimp only [hs2, step2]; split_ifs
    · rw [array_getElem!_push_lt _ _ (by simp; omega), array_getElem!_push_lt _ _ hh]
    · rfl
  have hs3_old : ∀ h, h < hs2.size → hs3[h]! = hs2[h]! := fun h hh ↦ by
    rw [array_getElem!_push_lt _ _ (by simp; omega), array_getElem!_push_lt _ _ hh]
  have hs3_cLo : hs3[hChordLo]! =
      HalfEdge.mk (qOut 0) (qOut 1) (qIn 0) (qIn 1) (.arrLine k) true (some hChordHi) f := by
    dsimp only [hs3]
    rw [array_getElem!_push_lt _ _ (by simp [hChordLo]), array_getElem!_push_eq, hqIn0, hqIn1,
      hqOut0, hqOut1]
  have hs3_cHi : hs3[hChordHi]! =
      HalfEdge.mk (qIn 0) (qIn 1) (qOut 0) (qOut 1) (.arrLine k) false (some hChordLo) fNew := by
    dsimp only [hs3]
    set a1 := hs2.push
      { origX := qOutRaw.1, origY := qOutRaw.2, dstX := qInRaw.1, dstY := qInRaw.2,
        supp := .arrLine k, sign := true, twin := some hChordHi, face := f }
    have hsz : hChordHi = a1.size := by simp [hChordHi, a1]
    rw [hsz, array_getElem!_push_eq, hqIn0, hqIn1, hqOut0, hqOut1]
  have houtHi_sub : ∀ h ∈ outHiList,
      (h < hs0.size ∧ h = hOut) ∨ (hs1.size ≤ h ∧ h < hs2.size) := by
    intro h hh; dsimp only [outHiList, step2] at hh; split_ifs at hh with hco
    · simp only [List.mem_singleton, Array.size_push] at hh; right
      have hsz2' : hs2.size = hs1.size + 2 := by
        dsimp only [hs2, step2]; simp [hco]
      omega
    · simp only [List.mem_singleton] at hh; left
      exact ⟨hh ▸ (hfv.hedges_valid hOut hOut_mem).1, hh⟩
  have hhiMid_lt : ∀ h ∈ hiMid, h < hs0.size := fun h hh ↦ (hfv.hedges_valid h (hhiMid_mem h hh)).1
  have hhi_lt_hs2 : ∀ h ∈ outHiList ++ hiMid, h < hs2.size := by
    intro h hh; rcases List.mem_append.1 hh with h1 | h2
    · rcases houtHi_sub h h1 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
    · have := hhiMid_lt h h2; omega
  have hs4_not_hi : ∀ h, h ∉ outHiList ++ hiMid → hs4[h]! = hs3[h]! := fun h hh ↦
    getElem!_setFacePure_not_mem hs3 _ fNew h hh
  have hs4_hi : ∀ h ∈ outHiList ++ hiMid, hs4[h]! = { hs3[h]! with face := fNew } := fun h hh ↦
    getElem!_setFacePure_mem hs3 _ fNew h hh (by have := hhi_lt_hs2 h hh; omega)
  have hprev_not_hi : ∀ th tl, prevTwinPair = some (th, tl) →
      th ∉ outHiList ++ hiMid ∧ tl ∉ outHiList ++ hiMid := by
    intro th tl hp
    obtain ⟨_, _, _, hth_nf, htl_nf⟩ := hprev_ok th tl hp
    constructor <;> intro hm <;> rcases List.mem_append.1 hm with h1 | h2
    · rcases houtHi_sub _ h1 with ⟨_, rfl⟩ | ⟨hle, _⟩
      · exact hth_nf hOut_mem
      · omega
    · exact hth_nf (hhiMid_mem _ h2)
    · rcases houtHi_sub _ h1 with ⟨_, rfl⟩ | ⟨hle, _⟩
      · exact htl_nf hOut_mem
      · omega
    · exact htl_nf (hhiMid_mem _ h2)
  refine ⟨inLoList, inHiList, outLoList, outHiList, hChordLo, hChordHi, ?_⟩
  refine
    { res_fNew := by rw [hres_unfold]
      xm_eq := by rw [hres_unfold]
      ym_eq := by rw [hres_unfold]
      left_eq := by rw [hres_unfold]
      faces_sz := by rw [hres_unfold]; simp [faces']
      hedges_sz := by rw [hres_unfold]; dsimp only; omega
      iIn_lt := hiIn_lt
      jOut_pos := hjOut_pos
      jOut_lt := hjOut_lt
      outHedge_eq := by rw [hres_unfold]
      outTwin_eq := by rw [hres_unfold]
      cycRot_decomp := hcycRot_decomp
      cycRot_perm := hcycRot_perm
      cycRot_chain := hcycRot_chain
      hIn_ent := hIn_ent
      hOut_ex := hOut_ex
      qIn_lt := hqIn_lt
      qOut_gt := hqOut_gt
      qIn_spec := edgeCrossPt_spec hfv hk hIn_mem (Or.inl hIn_ent)
      qOut_spec := edgeCrossPt_spec hfv hk hOut_mem (Or.inr hOut_ex)
      faces_f := by
        rw [hres_unfold]; dsimp only [faces']
        rw [array_getElem!_push_lt _ _ (by simp [hfv.f_lt]),
          array_getElem!_set!_self _ hfv.f_lt]
      faces_new := by
        rw [hres_unfold]; dsimp only [faces']
        have hsz : D.faces.size = (D.faces.set! f cycLo).size := (array_size_set! _ _ _).symm
        rw [hsz, array_getElem!_push_eq]
      faces_other := fun g hg hne ↦ by
        rw [hres_unfold]; dsimp only [faces']
        rw [array_getElem!_push_lt _ _ (by simp [hg]),
          array_getElem!_set!_ne _ hne]
      frame_old := fun h hh hnc hnp ↦ by
        rw [hres_unfold]; dsimp only
        have hnh : h ∉ outHiList ++ hiMid := by
          intro hm; rcases List.mem_append.1 hm with h1 | h2
          · rcases houtHi_sub h h1 with ⟨_, rfl⟩ | ⟨hle, _⟩
            · exact hnc hOut_mem
            · omega
          · exact hnc (hhiMid_mem h h2)
        rw [hs4_not_hi h hnh, hs3_old h (by omega), hs2_old h (by omega), hs1_old h hh hnp]
      loMid_read := fun h hh ↦ by
        rw [hres_unfold]; dsimp only
        have hlt := (hfv.hedges_valid h (hloMid_mem h hh)).1
        have hnhi : h ∉ outHiList ++ hiMid := by
          intro hm; rcases List.mem_append.1 hm with h1 | h2
          · rcases houtHi_sub h h1 with ⟨_, rfl⟩ | ⟨hle, _⟩
            · exact hloMid_not_Out hh
            · omega
          · exact hloMid_disj_hi h hh h2
        rw [hs4_not_hi h hnhi, hs3_old h (by omega), hs2_old h (by omega),
          hs1_old h hlt (fun th tl hp ↦ by
            obtain ⟨_, _, _, hth, htl⟩ := hprev_ok th tl hp
            exact ⟨fun he ↦ hth (he ▸ hloMid_mem h hh), fun he ↦ htl (he ▸ hloMid_mem h hh)⟩)]
      hiMid_read := fun h hh ↦ by
        rw [hres_unfold]; dsimp only
        have hlt := (hfv.hedges_valid h (hhiMid_mem h hh)).1
        rw [hs4_hi h (List.mem_append_right _ hh), hs3_old h (by omega), hs2_old h (by omega),
          hs1_old h hlt (fun th tl hp ↦ by
            obtain ⟨_, _, _, hth, htl⟩ := hprev_ok th tl hp
            exact ⟨fun he ↦ hth (he ▸ hhiMid_mem h hh), fun he ↦ htl (he ▸ hhiMid_mem h hh)⟩)]
      loMid_signs := fun h hh ↦ by
        rw [List.mem_iff_getElem] at hh; obtain ⟨idx, hidx, rfl⟩ := hh
        have hidx_lt : idx + 1 < jOut := by
          have h1 : idx < ((cycRot.take jOut).drop 1).length := hidx
          rw [List.length_drop, List.length_take, hcycRot_len] at h1; omega
        have hget : ((cycRot.take jOut).drop 1)[idx] = cycRot[idx + 1]! := by
          rw [List.getElem_drop, List.getElem_take, getElem!_pos cycRot (idx + 1) (by omega)]
          congr 1; omega
        rw [hget]; exact hlo_signs (idx + 1) (by omega) hidx_lt
      hiMid_signs := fun h hh ↦ by
        rw [List.mem_iff_getElem] at hh; obtain ⟨idx, hidx, rfl⟩ := hh
        have hidx_lt : jOut + 1 + idx < cyc.length := by
          have h1 : idx < (cycRot.drop (jOut + 1)).length := hidx
          rw [List.length_drop, hcycRot_len] at h1; omega
        have hget : (cycRot.drop (jOut + 1))[idx] = cycRot[jOut + 1 + idx]! := by
          rw [List.getElem_drop, getElem!_pos cycRot (jOut + 1 + idx) (by omega)]
        rw [hget]; exact hhi_signs (jOut + 1 + idx)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) hidx_lt
      chord_bounds := by rw [hres_unfold]; dsimp only; exact ⟨by omega, by omega, by omega,
        by omega, by omega⟩
      chordLo_read := by
        rw [hres_unfold]; dsimp only
        rw [hs4_not_hi hChordLo (fun hm ↦ by have := hhi_lt_hs2 hChordLo hm; omega), hs3_cLo]
      chordHi_read := by
        rw [hres_unfold]; dsimp only
        rw [hs4_not_hi hChordHi (fun hm ↦ by have := hhi_lt_hs2 hChordHi hm; omega), hs3_cHi]
      in_neg := fun hneg ↦ by
        rw [hres_unfold]; dsimp only
        have hbc : (coIn == .neg) = true := hcoIn_neg.2 hneg
        have hs1_sz : hs1.size = hs0.size + 2 := by
          dsimp only [hs1, step1]; simp only [hbc, ↓reduceIte]
          cases prevTwinPair <;> simp
        have hhi_nhi : hs0.size ∉ outHiList ++ hiMid := by
          intro hm; rcases List.mem_append.1 hm with h1 | h2
          · rcases houtHi_sub _ h1 with ⟨hlt, _⟩ | ⟨hle, _⟩ <;> omega
          · have := hhiMid_lt _ h2; omega
        have hlo_nhi : hs0.size + 1 ∉ outHiList ++ hiMid := by
          intro hm; rcases List.mem_append.1 hm with h1 | h2
          · rcases houtHi_sub _ h1 with ⟨hlt, _⟩ | ⟨hle, _⟩ <;> omega
          · have := hhiMid_lt _ h2; omega
        have hst : inSplit = some (hs0.size, hs0.size + 1) ∧
            inLoList = [hs0.size + 1] ∧ inHiList = [hs0.size] := by
          dsimp only [inSplit, inLoList, inHiList, step1]; simp [hbc]
        refine ⟨hs0.size, hs0.size + 1, hst.1, hst.2.1, hst.2.2, le_rfl, by omega, by omega,
          by omega, by omega, ?_, ?_, ?_⟩
        · rw [hs4_not_hi _ hhi_nhi, hs3_old _ (by omega), hs2_old _ (by omega)]
          dsimp only [hs1, step1]; simp only [hbc, ↓reduceIte]
          cases hp : prevTwinPair with
          | none =>
            rw [array_getElem!_push_lt _ _ (by simp), array_getElem!_push_eq, hqIn0, hqIn1]; rfl
          | some p =>
            obtain ⟨hth_lt, htl_lt, _, _, _⟩ := hprev_ok p.1 p.2 hp
            rw [array_getElem!_set!_ne _ (by omega), array_getElem!_set!_ne _ (by omega),
              array_getElem!_push_lt _ _ (by simp), array_getElem!_push_eq, hqIn0, hqIn1]; rfl
        · rw [hs4_not_hi _ hlo_nhi, hs3_old _ (by omega), hs2_old _ (by omega)]
          dsimp only [hs1, step1]; simp only [hbc, ↓reduceIte]
          cases hp : prevTwinPair with
          | none =>
            have hsz : ∀ v : HalfEdge ℝ, hs0.size + 1 = (hs0.push v).size := fun _ ↦ by simp
            rw [hsz _, array_getElem!_push_eq, hqIn0, hqIn1]; rfl
          | some p =>
            obtain ⟨hth_lt, htl_lt, _, _, _⟩ := hprev_ok p.1 p.2 hp
            rw [array_getElem!_set!_ne _ (by omega), array_getElem!_set!_ne _ (by omega)]
            have hsz : ∀ v : HalfEdge ℝ, hs0.size + 1 = (hs0.push v).size := fun _ ↦ by simp
            rw [hsz _, array_getElem!_push_eq, hqIn0, hqIn1]; rfl
        · intro th tl hp
          obtain ⟨hth_lt, htl_lt, hne_tt, _, _⟩ := hprev_ok th tl hp
          obtain ⟨hth_nh, htl_nh⟩ := hprev_not_hi th tl hp
          constructor
          · rw [hs4_not_hi th hth_nh, hs3_old th (by omega), hs2_old th (by omega)]
            dsimp only [hs1, step1]; simp only [hbc, ↓reduceIte, hp]
            rw [array_getElem!_set!_ne _ hne_tt, array_getElem!_set!_self _ (by simp; omega),
              array_getElem!_push_lt _ _ (by simp; omega), array_getElem!_push_lt _ _ hth_lt]
          · rw [hs4_not_hi tl htl_nh, hs3_old tl (by omega), hs2_old tl (by omega)]
            dsimp only [hs1, step1]; simp only [hbc, ↓reduceIte, hp]
            rw [array_getElem!_set!_self _ (by simp; omega),
              array_getElem!_set!_ne _ hne_tt.symm,
              array_getElem!_push_lt _ _ (by simp; omega), array_getElem!_push_lt _ _ htl_lt]
            simp only [Array.size_push]; rfl
      in_zero := fun hz ↦ by
        rw [hres_unfold]; dsimp only
        have hbc : (coIn == .neg) = false :=
          Bool.eq_false_iff.2 fun h ↦ by linarith [hcoIn_neg.1 h]
        have hIn_nhi : hIn ∉ outHiList ++ hiMid := by
          intro hm; rcases List.mem_append.1 hm with h1 | h2
          · rcases houtHi_sub hIn h1 with ⟨_, heq⟩ | ⟨hle, _⟩
            · exact hIn_ne_Out heq
            · have := (hfv.hedges_valid hIn hIn_mem).1; omega
          · exact hIn_not_hi h2
        refine ⟨by dsimp only [inSplit, step1]; simp only [hbc, Bool.false_eq_true, ↓reduceIte],
          by dsimp only [inLoList, step1]; simp only [hbc, Bool.false_eq_true, ↓reduceIte]; rfl,
          by dsimp only [inHiList, step1]; simp only [hbc, Bool.false_eq_true, ↓reduceIte],
          ?_⟩
        rw [hs4_not_hi hIn hIn_nhi,
          hs3_old hIn (by have := (hfv.hedges_valid hIn hIn_mem).1; omega),
          hs2_old hIn (by have := (hfv.hedges_valid hIn hIn_mem).1; omega)]
        dsimp only [hs1, step1]; simp only [hbc, Bool.false_eq_true, ↓reduceIte]; rfl
      out_pos := fun hpos ↦ by
        rw [hres_unfold]; dsimp only
        have hbc : (coOut == .pos) = true := hcoOut_pos.2 hpos
        have hs2_sz : hs2.size = hs1.size + 2 := by dsimp only [hs2, step2]; simp [hbc]
        have hst : outSplit = some (hs1.size + 1, hs1.size) ∧
            outLoList = [hs1.size] ∧ outHiList = [hs1.size + 1] := by
          dsimp only [outSplit, outLoList, outHiList, step2]; simp [hbc]
        have hlo_nhi : hs1.size ∉ outHiList ++ hiMid := by
          rw [hst.2.2]; intro hm; rcases List.mem_append.1 hm with h1 | h2
          · simp only [List.mem_singleton] at h1; omega
          · have := hhiMid_lt _ h2; omega
        refine ⟨hs1.size + 1, hs1.size, hst.1, hst.2.1, hst.2.2, by omega, by omega, by omega,
          by omega, by omega, ?_, ?_⟩
        · rw [hs4_not_hi _ hlo_nhi, hs3_old _ (by omega)]
          dsimp only [hs2, step2]; simp only [hbc, ↓reduceIte]
          rw [array_getElem!_push_lt _ _ (by simp), array_getElem!_push_eq, hqOut0, hqOut1]
        · rw [hs4_hi _ (List.mem_append_left _ (by rw [hst.2.2]; simp)), hs3_old _ (by omega)]
          dsimp only [hs2, step2]; simp only [hbc, ↓reduceIte]
          have hsz : ∀ v : HalfEdge ℝ, hs1.size + 1 = (hs1.push v).size := fun _ ↦ by simp
          rw [hsz _, array_getElem!_push_eq, hqOut0, hqOut1]
      out_zero := fun hz ↦ by
        rw [hres_unfold]; dsimp only
        have hbc : (coOut == .pos) = false :=
          Bool.eq_false_iff.2 fun h ↦ by linarith [hcoOut_pos.1 h]
        have hst : outSplit = none ∧ outLoList = [] ∧ outHiList = [hOut] := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [outSplit, step2]; simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          · dsimp only [outLoList, step2]; simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          · dsimp only [outHiList, step2]; simp only [hbc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
        rw [hs4_hi hOut (List.mem_append_left _ (by rw [hst.2.2]; simp)),
          hs3_old hOut (by have := (hfv.hedges_valid hOut hOut_mem).1; omega),
          hs2_old hOut (by have := (hfv.hedges_valid hOut hOut_mem).1; omega)]
        rw [hs1_old hOut (hfv.hedges_valid hOut hOut_mem).1 (fun th tl hp ↦ by
          obtain ⟨_, _, _, hth, htl⟩ := hprev_ok th tl hp
          exact ⟨fun h ↦ hth (h ▸ hOut_mem), fun h ↦ htl (h ▸ hOut_mem)⟩)] }

end Papers.arxiv_2604_23330

end
