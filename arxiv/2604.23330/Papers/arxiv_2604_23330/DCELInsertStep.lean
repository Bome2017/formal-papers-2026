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

public import Papers.arxiv_2604_23330.DCELWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DCEL Line-Insertion Walk Invariant, Single-Step Preservation, and Finalization

This module encapsulates the walk invariant `WalkInv` and termination bundle `WalkDone` for
inserting line `Ls[k]` into a valid DCEL `D₀` of `Ls.take k`, proving:

* `faceValid_of_geom_eq`: `FaceValid` is preserved whenever half-edge geometry/support/face fields
  are unchanged (even if `.twin` pointers are updated).
* `cellOpen_of_between_on_line`: any point on `Ls[k]` strictly between `qIn` and `qOut` of a
  crossed face lies in `cellOpen`.
* `validDCEL_of_walkDone`: a completed walk reaching `x = D₀.xm` with no dangling twins yields a
  full `ValidDCEL Ls (k + 1)` with `leftEdges.length = D₀.leftEdges.length + 1`.
* `walkInv_init`: splitting the leftmost face `f₀` and updating `D.leftEdges` once either finishes
  immediately (`WalkDone`) or establishes `WalkInv` for `walkLineM`.
* `walkInv_step`: one step of `walkLineM` (`splitFaceM` + either `.boxRight` stop, interior edge
  advance, or `rotateAroundVertexM`) either yields `WalkDone` or advances `WalkInv`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Twin symmetry, geometry-preserving `FaceValid`, and line-segment openness -/

/-- Local half-edge twin symmetry at `(f, h)` (without sign-vector agreement, which is recovered
at finalization directly from `FaceValid.edge_facet` and `midPt` equality). -/
@[expose] def TwinSymmAt (D : LineArrDCEL ℝ) (h : ℕ) : Prop :=
  match (D.hedges[h]!).supp with
  | .arrLine i =>
    ∃ h', (D.hedges[h]!).twin = some h' ∧ h' < D.hedges.size ∧
      (D.hedges[h']!).face < D.faces.size ∧ h' ∈ D.faces[(D.hedges[h']!).face]! ∧
      (D.hedges[h']!).twin = some h ∧
      (D.hedges[h']!).origPt = (D.hedges[h]!).dstPt ∧
      (D.hedges[h']!).dstPt = (D.hedges[h]!).origPt ∧
      (D.hedges[h']!).supp = .arrLine i ∧ (D.hedges[h']!).sign = !(D.hedges[h]!).sign
  | _ => (D.hedges[h]!).twin = none

theorem twinSymmAt_iff_of_arrLine {D : LineArrDCEL ℝ} {h i : ℕ}
    (hs : (D.hedges[h]!).supp = .arrLine i) :
    TwinSymmAt D h ↔
      ∃ h', (D.hedges[h]!).twin = some h' ∧ h' < D.hedges.size ∧
        (D.hedges[h']!).face < D.faces.size ∧ h' ∈ D.faces[(D.hedges[h']!).face]! ∧
        (D.hedges[h']!).twin = some h ∧
        (D.hedges[h']!).origPt = (D.hedges[h]!).dstPt ∧
        (D.hedges[h']!).dstPt = (D.hedges[h]!).origPt ∧
        (D.hedges[h']!).supp = .arrLine i ∧ (D.hedges[h']!).sign = !(D.hedges[h]!).sign := by
  simp [TwinSymmAt, hs]

theorem twinSymmAt_iff_of_box {D : LineArrDCEL ℝ} {h : ℕ}
    (hs : (D.hedges[h]!).supp.isBox = true) :
    TwinSymmAt D h ↔ (D.hedges[h]!).twin = none := by
  cases he : (D.hedges[h]!).supp <;> simp [TwinSymmAt, he] at hs ⊢

/-- Equality of all non-twin fields of two half-edges. -/
@[expose] def HalfEdgeGeomEq (e₁ e₂ : HalfEdge ℝ) : Prop :=
  e₁.origX = e₂.origX ∧ e₁.origY = e₂.origY ∧ e₁.dstX = e₂.dstX ∧ e₁.dstY = e₂.dstY ∧
  e₁.supp = e₂.supp ∧ e₁.sign = e₂.sign ∧ e₁.face = e₂.face

theorem halfEdgeGeomEq_refl (e : HalfEdge ℝ) : HalfEdgeGeomEq e e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem halfEdgeGeomEq_with_twin (e : HalfEdge ℝ) (tw : Option ℕ) :
    HalfEdgeGeomEq { e with twin := tw } e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `FaceValid` is completely invariant under DCEL updates that preserve `xm`, `ym`, `D.faces[f]!`,
and all non-twin fields of the half-edges in `D.faces[f]!`. -/
theorem faceValid_of_geom_eq {Ls : List NonVerticalLine} {m : ℕ} {D D' : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls m D f σ)
    (hxm : D'.xm = D.xm) (hym : D'.ym = D.ym)
    (hf : f < D'.faces.size) (hcyc : D'.faces[f]! = D.faces[f]!)
    (hhsz : D.hedges.size ≤ D'.hedges.size)
    (hgeom : ∀ h ∈ D.faces[f]!, HalfEdgeGeomEq (D'.hedges[h]!) (D.hedges[h]!)) :
    FaceValid Ls m D' f σ := by
  have horig : ∀ h ∈ D.faces[f]!, (D'.hedges[h]!).origPt = (D.hedges[h]!).origPt := by
    intro h hh; obtain ⟨h1, h2, _⟩ := hgeom h hh; simp [HalfEdge.origPt_eq, h1, h2]
  have hdst : ∀ h ∈ D.faces[f]!, (D'.hedges[h]!).dstPt = (D.hedges[h]!).dstPt := by
    intro h hh; obtain ⟨_, _, h3, h4, _⟩ := hgeom h hh; simp [HalfEdge.dstPt_eq, h3, h4]
  have hmid : ∀ h ∈ D.faces[f]!, (D'.hedges[h]!).midPt = (D.hedges[h]!).midPt := by
    intro h hh; obtain ⟨h1, h2, h3, h4, _⟩ := hgeom h hh; simp [HalfEdge.midPt_eq, h1, h2, h3, h4]
  refine ⟨hf, by rw [hxm, hym]; exact hfv.open_nonempty, by rw [hcyc]; exact hfv.cyc_ne,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh; rw [hcyc] at hh
    have hv := hfv.hedges_valid h hh
    exact ⟨by omega, (hgeom h hh).2.2.2.2.2.2.trans hv.2⟩
  · intro h hh; rw [hcyc] at hh
    have hv := hfv.supp_valid h hh
    rw [(hgeom h hh).2.2.2.2.1, (hgeom h hh).2.2.2.2.2.1]; exact hv
  · rw [hcyc]
    have hmap : (D.faces[f]!).map (fun h ↦ (D'.hedges[h]!).supp) =
        (D.faces[f]!).map (fun h ↦ (D.hedges[h]!).supp) :=
      List.map_congr_left fun h hh ↦ (hgeom h hh).2.2.2.2.1
    rw [hmap]; exact hfv.supp_nodup
  · intro h hh; rw [hcyc] at hh
    rw [hxm, hym, horig h hh, hdst h hh, (hgeom h hh).2.2.2.2.1]
    exact hfv.edge_geom h hh
  · intro h hh s hs hsne; rw [hcyc] at hh
    rw [hxm, hym, hmid h hh]
    exact hfv.edge_facet h hh s hs (by rw [← (hgeom h hh).2.2.2.2.1]; exact hsne)
  · intro h hh q hq; rw [hcyc] at hh; rw [hxm, hym] at hq
    rw [horig h hh, hdst h hh]; exact hfv.edge_ccw h hh q hq
  · intro idx hidx
    have hidx' : idx < (D.faces[f]!).length := by rwa [hcyc] at hidx
    have hget1 : (D'.faces[f]!)[idx] = (D.faces[f]!)[idx] := by
      rw [← getElem!_pos _ idx hidx, ← getElem!_pos _ idx hidx', hcyc]
    set nxt := (idx + 1) % (D.faces[f]!).length
    have hnxt_lt : nxt < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
    have hget2 : (D'.faces[f]!)[(idx + 1) % (D'.faces[f]!).length]! = (D.faces[f]!)[nxt]! := by
      simp only [hcyc, nxt]
    rw [hget1, hget2, hdst _ (List.getElem_mem hidx'),
      horig _ (by rw [getElem!_pos _ nxt hnxt_lt]; exact List.getElem_mem hnxt_lt)]
    exact hfv.cyc_chain idx hidx'
  · intro s hs hfac; rw [hxm, hym] at hfac; rw [hcyc]
    obtain ⟨h, hh, hsupp⟩ := hfv.facet_covered s hs hfac
    exact ⟨h, hh, (hgeom h hh).2.2.2.2.1.trans hsupp⟩

theorem faceValid_of_agrees {Ls : List NonVerticalLine} {m : ℕ} {D₀ D : LineArrDCEL ℝ}
    {g : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls m D₀ g σ)
    (hag : AgreesOnFace D₀ D g) (hxm : D.xm = D₀.xm) (hym : D.ym = D₀.ym)
    (hg : g < D.faces.size) (hhsz : D₀.hedges.size ≤ D.hedges.size) :
    FaceValid Ls m D g σ :=
  faceValid_of_geom_eq hfv hxm hym hg hag.1 hhsz fun h hh ↦ by
    rw [hag.2 h hh]; exact halfEdgeGeomEq_refl _

/-- Any point `p` on `Ls[k]` strictly between `qIn` and `qOut` of a crossed face `f` lies in
`cellOpen Ls k D₀.xm D₀.ym σ`. -/
theorem cellOpen_of_between_on_line {Ls : List NonVerticalLine} {k : ℕ}
    {xm ym : ℝ} {σ : ℕ → Bool} (hk : k < Ls.length) {q₀ qIn qOut p : Pt}
    (hq₀ : cellOpen Ls k xm ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    (hqIn_cl : cellClosed Ls k xm ym σ qIn) (hqIn_on : (Ls[k]).toLine2D.eval qIn = 0)
    (hqOut_cl : cellClosed Ls k xm ym σ qOut) (hqOut_on : (Ls[k]).toLine2D.eval qOut = 0)
    (hp_on : (Ls[k]).toLine2D.eval p = 0)
    (hlt1 : qIn 0 < p 0) (hlt2 : p 0 < qOut 0)
    (hq1 : qIn 0 < q₀ 0) (hq2 : q₀ 0 < qOut 0) :
    cellOpen Ls k xm ym σ p := by
  have hy : ∀ r : Pt, (Ls[k]).toLine2D.eval r = 0 →
      r 1 = (Ls[k]).slope * r 0 + (Ls[k]).intercept := by
    intro r hr; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr; linarith
  rcases lt_trichotomy (p 0) (q₀ 0) with hp_lt | hp_eq | hp_gt
  · set t := (q₀ 0 - p 0) / (q₀ 0 - qIn 0)
    have hden : 0 < q₀ 0 - qIn 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    have hp_comb : p = (1 - t) • q₀ + t • qIn := by
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hy p hp_on, hy q₀ hq₀_on, hy qIn hqIn_on, t]
        field_simp [hden.ne']; ring
    rw [hp_comb]
    intro s hs
    have h1 := hq₀ s hs; have h2 := hqIn_cl s hs
    rw [lineSat_iff_eval,
      Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval] at h2
    split_ifs at h1 h2 ⊢ <;> nlinarith
  · have hp_eq_pt : p = q₀ := pt_ext hp_eq (by rw [hy p hp_on, hy q₀ hq₀_on, hp_eq])
    rwa [hp_eq_pt]
  · set t := (p 0 - q₀ 0) / (qOut 0 - q₀ 0)
    have hden : 0 < qOut 0 - q₀ 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    have hp_comb : p = (1 - t) • q₀ + t • qOut := by
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hy p hp_on, hy q₀ hq₀_on, hy qOut hqOut_on, t]
        field_simp [hden.ne']; ring
    rw [hp_comb]
    intro s hs
    have h1 := hq₀ s hs; have h2 := hqOut_cl s hs
    rw [lineSat_iff_eval,
      Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval] at h2
    split_ifs at h1 h2 ⊢ <;> nlinarith

/-! ### Part 2: `WalkDone` and finalization to `ValidDCEL Ls (k + 1)` -/

/-- Completed walk state after line `Ls[k]` exits `.boxRight`: all crossed faces are split,
all unsplit faces agree with `D₀`, and every half-edge satisfies `TwinSymmAt`. -/
structure WalkDone (Ls : List NonVerticalLine) (k : ℕ) (D₀ : LineArrDCEL ℝ)
    (faceSign₀ : ℕ → ℕ → Bool) (D : LineArrDCEL ℝ)
    (splitFs uppers : List ℕ) : Prop where
  xm_eq : D.xm = D₀.xm
  ym_eq : D.ym = D₀.ym
  faces_sz : D.faces.size = D₀.faces.size + splitFs.length
  hedges_sz : D₀.hedges.size ≤ D.hedges.size
  split_nodup : splitFs.Nodup
  split_lt : ∀ f ∈ splitFs, f < D₀.faces.size
  split_crossed : ∀ f ∈ splitFs, ∃ q : Pt,
    cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) q ∧ (getLine Ls k).toLine2D.eval q = 0
  uppers_nodup : uppers.Nodup
  uppers_spec : ∀ g ∈ uppers, g < D₀.faces.size ∧
    (∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ g) q → (getLine Ls k).toLine2D.eval q < 0) ∧
    ∃ p : Pt, (getLine Ls k).toLine2D.eval p = 0 ∧ cellClosed Ls k D₀.xm D₀.ym (faceSign₀ g) p
  face_valid_split : ∀ f ∈ splitFs, FaceValid Ls (k + 1) D f (updateSign (faceSign₀ f) k true)
  face_valid_new : ∀ j, j < splitFs.length →
    FaceValid Ls (k + 1) D (D₀.faces.size + j) (updateSign (faceSign₀ splitFs[j]!) k false)
  agrees_unsplit : ∀ g, g < D₀.faces.size → g ∉ splitFs → AgreesOnFace D₀ D g
  covered_all : ∀ p : Pt, -D₀.xm < p 0 → p 0 < D₀.xm → (getLine Ls k).toLine2D.eval p = 0 →
    (∀ i, i < k → (getLine Ls i).toLine2D.eval p ≠ 0) →
    ∃ f ∈ splitFs, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) p
  left_nodup : D.leftEdges.Nodup
  left_len : D.leftEdges.length = D₀.leftEdges.length + 1
  left_mem_iff : ∀ h, h ∈ D.leftEdges ↔
    ∃ f, f < D.faces.size ∧ h ∈ D.faces[f]! ∧ (D.hedges[h]!).supp = .boxLeft
  twin_all : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!, TwinSymmAt D h

/-- **Finalization theorem**: any `WalkDone` yields a full `ValidDCEL Ls (k + 1) D faceSign'`! -/
theorem validDCEL_of_walkDone {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ D : LineArrDCEL ℝ} {faceSign₀ : ℕ → ℕ → Bool} {splitFs uppers : List ℕ}
    (hV : ValidDCEL Ls k D₀ faceSign₀) (hk : k < Ls.length)
    (hW : WalkDone Ls k D₀ faceSign₀ D splitFs uppers) :
    ∃ faceSign' : ℕ → ℕ → Bool, ValidDCEL Ls (k + 1) D faceSign' := by
  classical
  have hLk_bang : getLine Ls k = Ls[k] := getLine_eq_getElem hk
  -- Every unsplit face `< D₀.faces.size` avoids `Ls[k]` on its open cell.
  have hunsplit_disj : ∀ g, g < D₀.faces.size → g ∉ splitFs →
      ∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ g) q → (Ls[k]).toLine2D.eval q ≠ 0 := by
    intro g hg hgn q hq hq0
    have hqb := (cellOpen_iff Ls k D₀.xm D₀.ym (faceSign₀ g) q).1 hq
    have hq_ne : ∀ i, i < k → (getLine Ls i).toLine2D.eval q ≠ 0 := by
      intro i hi h0
      have hs := hqb.2 i hi; rw [lineSat_iff_eval, h0] at hs; split_ifs at hs <;> linarith
    obtain ⟨f, hf_mem, hf_open⟩ := hW.covered_all q hqb.1.1 hqb.1.2.1 (by rwa [hLk_bang]) hq_ne
    have hfg : f = g := by
      by_contra hne
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f g (hW.split_lt f hf_mem) hg hne
      have h1 := hf_open (.arrLine i) hi; have h2 := hq (.arrLine i) hi
      simp only [suppSign_arrLine, lineSat_iff_eval] at h1 h2
      cases hbi : faceSign₀ f i
      · cases hbj : faceSign₀ g i
        · exact hdiff (hbi.trans hbj.symm)
        · simp only [hbi, hbj, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
      · cases hbj : faceSign₀ g i
        · simp only [hbi, hbj, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
        · exact hdiff (hbi.trans hbj.symm)
    subst hfg; exact hgn hf_mem
  let unsplitSign (g : ℕ) : Bool :=
    if hg : g < D₀.faces.size then
      decide (0 < (Ls[k]).toLine2D.eval (Classical.choose (hV.face_valid g hg).open_nonempty))
    else true
  have hunsplit_const : ∀ g, (hg : g < D₀.faces.size) → g ∉ splitFs →
      ∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ g) q →
        lineSat (unsplitSign g) (Ls[k]).toLine2D q := by
    intro g hg hgn q hq
    obtain ⟨b, hb⟩ := unsplitFace_constant_sign (hV.face_valid g hg) hk (hunsplit_disj g hg hgn)
    have hch := Classical.choose_spec (hV.face_valid g hg).open_nonempty
    have hch_sat := hb _ hch
    have hbeq : unsplitSign g = b := by
      simp only [unsplitSign, hg, ↓reduceDIte]
      rw [lineSat_iff_eval] at hch_sat
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hch_sat
        exact decide_eq_false (by linarith)
      · simp only [↓reduceIte] at hch_sat
        exact decide_eq_true hch_sat
    rw [hbeq]; exact hb q hq
  let faceSign' (f : ℕ) : ℕ → Bool :=
    if f < D₀.faces.size then
      if f ∈ splitFs then updateSign (faceSign₀ f) k true
      else updateSign (faceSign₀ f) k (unsplitSign f)
    else
      updateSign (faceSign₀ splitFs[f - D₀.faces.size]!) k false
  have hface_valid : ∀ f, f < D.faces.size → FaceValid Ls (k + 1) D f (faceSign' f) := by
    intro f hf
    by_cases hlt : f < D₀.faces.size
    · by_cases hmem : f ∈ splitFs
      · simp only [faceSign', hlt, hmem, ↓reduceIte]
        exact hW.face_valid_split f hmem
      · simp only [faceSign', hlt, hmem, ↓reduceIte]
        have hup := unsplitFace_upgrade (hV.face_valid f hlt) hk hV.hnodup hV.hbbox
          (hunsplit_const f hlt hmem)
        exact faceValid_of_agrees hup (hW.agrees_unsplit f hlt hmem) hW.xm_eq hW.ym_eq hf
          hW.hedges_sz
    · simp only [faceSign', hlt, ↓reduceIte]
      have hj : f - D₀.faces.size < splitFs.length := by rw [hW.faces_sz] at hf; omega
      have hfeq : D₀.faces.size + (f - D₀.faces.size) = f := by omega
      have hvn := hW.face_valid_new (f - D₀.faces.size) hj
      rwa [hfeq] at hvn
  -- Helper: `faceSign' f i` for `i < k` equals `faceSign₀ (origFace f) i`.
  have hsign_old : ∀ f, f < D.faces.size → ∀ i, i < k →
      faceSign' f i = if f < D₀.faces.size then faceSign₀ f i
        else faceSign₀ splitFs[f - D₀.faces.size]! i := by
    intro f _ i hi
    have hne : i ≠ k := by omega
    by_cases hlt : f < D₀.faces.size
    · by_cases hmem : f ∈ splitFs <;> simp [faceSign', hlt, hmem, updateSign_of_ne _ _ hne]
    · simp [faceSign', hlt, updateSign_of_ne _ _ hne]
  refine ⟨faceSign', Nat.succ_le_of_lt hk, hV.hnodup, by rw [hW.xm_eq, hW.ym_eq]; exact hV.hbbox,
    hface_valid, ?_, ?_, ?_, hW.left_nodup, hW.left_mem_iff⟩
  · -- `faces_disjoint`
    intro f₁ f₂ hf₁ hf₂ hne
    by_cases h1 : f₁ < D₀.faces.size <;> by_cases h2 : f₂ < D₀.faces.size
    · obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f₁ f₂ h1 h2 hne
      exact ⟨i, Nat.lt_succ_of_lt hi, by
        rw [hsign_old f₁ hf₁ i hi, hsign_old f₂ hf₂ i hi]; simpa [h1, h2] using hdiff⟩
    · set j₂ := f₂ - D₀.faces.size
      have hj₂ : j₂ < splitFs.length := by rw [hW.faces_sz] at hf₂; omega
      have hsp₂_mem : splitFs[j₂]! ∈ splitFs := by
        rw [getElem!_pos _ j₂ hj₂]; exact List.getElem_mem hj₂
      by_cases heq : f₁ = splitFs[j₂]!
      · refine ⟨k, Nat.lt_succ_self k, ?_⟩
        have hf₁_mem : f₁ ∈ splitFs := heq ▸ hsp₂_mem
        simp [faceSign', h1, h2, hf₁_mem]
      · obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f₁ splitFs[j₂]! h1 (hW.split_lt _ hsp₂_mem) heq
        exact ⟨i, Nat.lt_succ_of_lt hi, by
          rw [hsign_old f₁ hf₁ i hi, hsign_old f₂ hf₂ i hi]; simpa [h1, h2, j₂] using hdiff⟩
    · set j₁ := f₁ - D₀.faces.size
      have hj₁ : j₁ < splitFs.length := by rw [hW.faces_sz] at hf₁; omega
      have hsp₁_mem : splitFs[j₁]! ∈ splitFs := by
        rw [getElem!_pos _ j₁ hj₁]; exact List.getElem_mem hj₁
      by_cases heq : splitFs[j₁]! = f₂
      · refine ⟨k, Nat.lt_succ_self k, ?_⟩
        have hf₂_mem : f₂ ∈ splitFs := heq ▸ hsp₁_mem
        simp [faceSign', h1, h2, hf₂_mem]
      · obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint splitFs[j₁]! f₂ (hW.split_lt _ hsp₁_mem) h2 heq
        exact ⟨i, Nat.lt_succ_of_lt hi, by
          rw [hsign_old f₁ hf₁ i hi, hsign_old f₂ hf₂ i hi]; simpa [h1, h2, j₁] using hdiff⟩
    · set j₁ := f₁ - D₀.faces.size
      set j₂ := f₂ - D₀.faces.size
      have hj₁ : j₁ < splitFs.length := by rw [hW.faces_sz] at hf₁; omega
      have hj₂ : j₂ < splitFs.length := by rw [hW.faces_sz] at hf₂; omega
      have hne_j : j₁ ≠ j₂ := by omega
      have hne_sp : splitFs[j₁]! ≠ splitFs[j₂]! := by
        rw [getElem!_pos _ j₁ hj₁, getElem!_pos _ j₂ hj₂]
        exact fun h ↦ hne_j ((List.Nodup.getElem_inj_iff hW.split_nodup).1 h)
      have hsp₁_mem : splitFs[j₁]! ∈ splitFs := by
        rw [getElem!_pos _ j₁ hj₁]; exact List.getElem_mem hj₁
      have hsp₂_mem : splitFs[j₂]! ∈ splitFs := by
        rw [getElem!_pos _ j₂ hj₂]; exact List.getElem_mem hj₂
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint _ _ (hW.split_lt _ hsp₁_mem)
        (hW.split_lt _ hsp₂_mem) hne_sp
      exact ⟨i, Nat.lt_succ_of_lt hi, by
        rw [hsign_old f₁ hf₁ i hi, hsign_old f₂ hf₂ i hi]; simpa [h1, h2, j₁, j₂] using hdiff⟩
  · -- `faces_cover`
    intro p hx1 hx2 hy1 hy2 hne
    rw [hW.xm_eq] at hx1 hx2; rw [hW.ym_eq] at hy1 hy2
    obtain ⟨f, hf_lt, hp_open⟩ := hV.faces_cover p hx1 hx2 hy1 hy2
      fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
    have hpk_ne : (Ls[k]).toLine2D.eval p ≠ 0 := by
      have := hne k (Nat.lt_succ_self k); rwa [getLine_eq_getElem hk] at this
    by_cases hmem : f ∈ splitFs
    · by_cases hpos : 0 < (Ls[k]).toLine2D.eval p
      · refine ⟨f, by rw [hW.faces_sz]; omega, ?_⟩
        rw [hW.xm_eq, hW.ym_eq]
        simp only [faceSign', hf_lt, hmem, ↓reduceIte]
        exact (cellOpen_iff _ _ _ _ _ _).2 ⟨⟨hx1, hx2, hy1, hy2⟩, fun i hi ↦ by
          by_cases hik : i = k
          · subst hik
            simp only [updateSign_self, getLine_eq_getElem hk, lineSat_iff_eval, ↓reduceIte]
            exact hpos
          · have hik' : i < k := by omega
            simp only [updateSign_of_ne _ _ hik]
            exact hp_open (.arrLine i) hik'⟩
      · have hneg : (Ls[k]).toLine2D.eval p < 0 := lt_of_le_of_ne (not_lt.1 hpos) hpk_ne
        obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.1 hmem
        refine ⟨D₀.faces.size + j, by rw [hW.faces_sz]; omega, ?_⟩
        rw [hW.xm_eq, hW.ym_eq]
        have hnotlt : ¬ D₀.faces.size + j < D₀.faces.size := by omega
        have hsub : D₀.faces.size + j - D₀.faces.size = j := by omega
        simp only [faceSign', hnotlt, ↓reduceIte, hsub, getElem!_pos splitFs j hj, hget_j]
        exact (cellOpen_iff _ _ _ _ _ _).2 ⟨⟨hx1, hx2, hy1, hy2⟩, fun i hi ↦ by
          by_cases hik : i = k
          · subst hik
            simp only [updateSign_self, getLine_eq_getElem hk, lineSat_iff_eval, Bool.false_eq_true,
              ↓reduceIte]
            exact hneg
          · have hik' : i < k := by omega
            simp only [updateSign_of_ne _ _ hik]
            exact hp_open (.arrLine i) hik'⟩
    · refine ⟨f, by rw [hW.faces_sz]; omega, ?_⟩
      rw [hW.xm_eq, hW.ym_eq]
      simp only [faceSign', hf_lt, hmem, ↓reduceIte]
      have hsat_k := hunsplit_const f hf_lt hmem p hp_open
      exact (cellOpen_iff _ _ _ _ _ _).2 ⟨⟨hx1, hx2, hy1, hy2⟩, fun i hi ↦ by
        by_cases hik : i = k
        · subst hik; simp only [updateSign_self, getLine_eq_getElem hk]; exact hsat_k
        · have hik' : i < k := by omega
          simp only [updateSign_of_ne _ _ hik]
          exact hp_open (.arrLine i) hik'⟩
  · -- `twin_symm`: upgrade `twin_all` using `FaceValid.supp_valid` and `FaceValid.edge_facet`!
    intro f hf h hh
    have ht := hW.twin_all f hf h hh
    simp only [TwinSymmAt] at ht
    cases hsupp : (D.hedges[h]!).supp with
    | boxLeft => rw [hsupp] at ht; exact ht
    | boxRight => rw [hsupp] at ht; exact ht
    | boxBottom => rw [hsupp] at ht; exact ht
    | boxTop => rw [hsupp] at ht; exact ht
    | arrLine i =>
      rw [hsupp] at ht
      obtain ⟨h', htw, hh'_lt, hf'_lt, hh'_mem, htw', hor', hds', hsupp', hsign'⟩ := ht
      refine ⟨h', htw, hh'_lt, hf'_lt, hh'_mem, htw', hor', hds', hsupp', hsign', ?_, ?_⟩
      · intro hf_eq
        have hfv := hface_valid f hf
        have hs1 := (hfv.supp_valid h hh).2
        have hs2 := (hfv.supp_valid h' (hf_eq ▸ hh'_mem)).2
        rw [hsupp] at hs1; rw [hsupp', hsign'] at hs2
        have : (!(D.hedges[h]!).sign) = (D.hedges[h]!).sign := hs2.trans hs1.symm
        cases hb : (D.hedges[h]!).sign <;> simp [hb] at this
      · intro j hj hjne
        have hfv1 := hface_valid f hf
        have hfv2 := hface_valid _ hf'_lt
        have hmid_eq : (D.hedges[h']!).midPt = (D.hedges[h]!).midPt := by
          have ho0 := congrArg (fun p : Pt ↦ p 0) hor'
          have ho1 := congrArg (fun p : Pt ↦ p 1) hor'
          have hd0 := congrArg (fun p : Pt ↦ p 0) hds'
          have hd1 := congrArg (fun p : Pt ↦ p 1) hds'
          simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, mkPt_one] at ho0 ho1 hd0 hd1
          apply pt_ext <;> simp only [HalfEdge.midPt_eq, mkPt_zero, mkPt_one, ho0, ho1, hd0,
            hd1] <;>
            ring
        have h1 := hfv1.edge_facet h hh (.arrLine j) hj
          (by rw [hsupp]; intro heq; cases heq; exact hjne rfl)
        have h2 := hfv2.edge_facet h' hh'_mem (.arrLine j) hj
          (by rw [hsupp']; intro heq; cases heq; exact hjne rfl)
        rw [hmid_eq] at h2
        simp only [suppSign_arrLine, lineSat_iff_eval] at h1 h2
        cases hb1 : faceSign' (D.hedges[h']!).face j
        · cases hb2 : faceSign' f j
          · rfl
          · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
        · cases hb2 : faceSign' f j
          · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
          · rfl

/-! ### Part 3: `WalkInv`, initialization (`walkInv_init`), and single step (`walkInv_step`) -/

/-- Specification of the incoming twin interface at the entry edge of `fCur`. -/
structure PrevTwinSpec (Ls : List NonVerticalLine) (k : ℕ) (D₀ D : LineArrDCEL ℝ)
    (fCur : ℕ) (xCur : ℝ) (prevTwinPair : Option (ℕ × ℕ)) : Prop where
  none_spec : prevTwinPair = none →
    ∃ hIn ∈ D₀.faces[fCur]!,
      (getLine Ls k).toLine2D.eval (D₀.hedges[hIn]!).origPt = 0 ∧
      0 < (getLine Ls k).toLine2D.eval (D₀.hedges[hIn]!).dstPt ∧
      (D₀.hedges[hIn]!).origPt 0 = xCur
  some_spec : ∀ th tl, prevTwinPair = some (th, tl) →
    D₀.hedges.size ≤ th ∧ D₀.hedges.size ≤ tl ∧
    th < D.hedges.size ∧ tl < D.hedges.size ∧ th ≠ tl ∧
    (D.hedges[th]!).face < D.faces.size ∧ th ∈ D.faces[(D.hedges[th]!).face]! ∧
    (D.hedges[tl]!).face < D.faces.size ∧ tl ∈ D.faces[(D.hedges[tl]!).face]! ∧
    (D.hedges[th]!).twin = none ∧ (D.hedges[tl]!).twin = none ∧
    ∃ hIn ∈ D₀.faces[fCur]!,
      (∃ i, i < k ∧ (D₀.hedges[hIn]!).supp = .arrLine i) ∧
      (∀ g, g < D.faces.size → ∀ e ∈ D.faces[g]!, (D.hedges[e]!).twin ≠ some hIn) ∧
      (getLine Ls k).toLine2D.eval (D₀.hedges[hIn]!).origPt < 0 ∧
      0 < (getLine Ls k).toLine2D.eval (D₀.hedges[hIn]!).dstPt ∧
      let eIn := D₀.hedges[hIn]!
      let qIn := edgeCrossPt eIn ((getLine Ls k).toLine2D.eval eIn.origPt)
        ((getLine Ls k).toLine2D.eval eIn.dstPt)
      qIn 0 = xCur ∧
      (D.hedges[th]!).origPt = qIn ∧ (D.hedges[th]!).dstPt = eIn.origPt ∧
      (D.hedges[th]!).supp = eIn.supp ∧ (D.hedges[th]!).sign = !eIn.sign ∧
      (D.hedges[tl]!).origPt = eIn.dstPt ∧ (D.hedges[tl]!).dstPt = qIn ∧
      (D.hedges[tl]!).supp = eIn.supp ∧ (D.hedges[tl]!).sign = !eIn.sign

/-- Full loop invariant maintained by `walkLineM` right before splitting `fCur`. -/
structure WalkInv (Ls : List NonVerticalLine) (k : ℕ) (D₀ : LineArrDCEL ℝ)
    (faceSign₀ : ℕ → ℕ → Bool) (D : LineArrDCEL ℝ)
    (splitFs uppers : List ℕ) (xCur : ℝ) (fCur : ℕ) (qCur : Pt)
    (prevTwinPair : Option (ℕ × ℕ)) : Prop where
  xm_eq : D.xm = D₀.xm
  ym_eq : D.ym = D₀.ym
  faces_sz : D.faces.size = D₀.faces.size + splitFs.length
  hedges_sz : D₀.hedges.size ≤ D.hedges.size
  split_nodup : splitFs.Nodup
  split_lt : ∀ f ∈ splitFs, f < D₀.faces.size
  split_crossed : ∀ f ∈ splitFs, ∃ q : Pt,
    cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) q ∧ (getLine Ls k).toLine2D.eval q = 0
  split_x_le : ∀ f ∈ splitFs, ∀ p : Pt,
    cellClosed Ls k D₀.xm D₀.ym (faceSign₀ f) p → (getLine Ls k).toLine2D.eval p = 0 → p 0 ≤ xCur
  uppers_nodup : uppers.Nodup
  uppers_spec : ∀ g ∈ uppers, g < D₀.faces.size ∧
    (∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ g) q → (getLine Ls k).toLine2D.eval q < 0) ∧
    ∃ p : Pt, (getLine Ls k).toLine2D.eval p = 0 ∧ cellClosed Ls k D₀.xm D₀.ym (faceSign₀ g) p ∧
      p 0 ≤ xCur
  face_valid_split : ∀ f ∈ splitFs, FaceValid Ls (k + 1) D f (updateSign (faceSign₀ f) k true)
  face_valid_new : ∀ j, j < splitFs.length →
    FaceValid Ls (k + 1) D (D₀.faces.size + j) (updateSign (faceSign₀ splitFs[j]!) k false)
  agrees_unsplit : ∀ g, g < D₀.faces.size → g ∉ splitFs → AgreesOnFace D₀ D g
  covered_left : ∀ p : Pt, -D₀.xm < p 0 → p 0 < xCur → (getLine Ls k).toLine2D.eval p = 0 →
    (∀ i, i < k → (getLine Ls i).toLine2D.eval p ≠ 0) →
    ∃ f ∈ splitFs, cellOpen Ls k D₀.xm D₀.ym (faceSign₀ f) p
  left_nodup : D.leftEdges.Nodup
  left_len : D.leftEdges.length = D₀.leftEdges.length + 1
  left_mem_iff : ∀ h, h ∈ D.leftEdges ↔
    ∃ f, f < D.faces.size ∧ h ∈ D.faces[f]! ∧ (D.hedges[h]!).supp = .boxLeft
  fCur_lt : fCur < D₀.faces.size
  qCur_open : cellOpen Ls k D₀.xm D₀.ym (faceSign₀ fCur) qCur
  qCur_s0 : (getLine Ls k).toLine2D.eval qCur = 0
  xCur_gt_left : -D₀.xm < xCur
  xCur_lt_qCur : xCur < qCur 0
  prev_spec : PrevTwinSpec Ls k D₀ D fCur xCur prevTwinPair
  twin_partial : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
    (∀ th tl, prevTwinPair = some (th, tl) → h ≠ th ∧ h ≠ tl ∧
      ¬(f = fCur ∧ isEntrySign ((getLine Ls k).toLine2D.eval (D.hedges[h]!).origPt)
        ((getLine Ls k).toLine2D.eval (D.hedges[h]!).dstPt))) →
    TwinSymmAt D h

/-- Helper: in any `WalkInv`, `fCur ∉ splitFs` (since `qCur 0 > xCur`). -/
theorem walkInv_fCur_not_mem {Ls : List NonVerticalLine} {k : ℕ} {D₀ D : LineArrDCEL ℝ}
    {faceSign₀ : ℕ → ℕ → Bool} {splitFs uppers : List ℕ} {xCur : ℝ} {fCur : ℕ} {qCur : Pt}
    {prevTwinPair : Option (ℕ × ℕ)}
    (hI : WalkInv Ls k D₀ faceSign₀ D splitFs uppers xCur fCur qCur prevTwinPair) :
    fCur ∉ splitFs := fun hm ↦ by
  have hle := hI.split_x_le fCur hm qCur (cellOpen_subset_cellClosed hI.qCur_open) hI.qCur_s0
  linarith [hI.xCur_lt_qCur]

/-- Helper: in any `WalkInv`, `splitFs.length < D₀.faces.size`. -/
theorem walkInv_split_len_lt {Ls : List NonVerticalLine} {k : ℕ} {D₀ D : LineArrDCEL ℝ}
    {faceSign₀ : ℕ → ℕ → Bool} {splitFs uppers : List ℕ} {xCur : ℝ} {fCur : ℕ} {qCur : Pt}
    {prevTwinPair : Option (ℕ × ℕ)}
    (hI : WalkInv Ls k D₀ faceSign₀ D splitFs uppers xCur fCur qCur prevTwinPair) :
    splitFs.length < D₀.faces.size := by
  have hnd : (fCur :: splitFs).Nodup := List.nodup_cons.2 ⟨walkInv_fCur_not_mem hI, hI.split_nodup⟩
  have hsub : (fCur :: splitFs).toFinset ⊆ Finset.range D₀.faces.size := by
    intro x hx
    rcases List.mem_cons.1 (List.mem_toFinset.1 hx) with rfl | hm
    · exact Finset.mem_range.2 hI.fCur_lt
    · exact Finset.mem_range.2 (hI.split_lt x hm)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, List.length_cons] at hc
  omega

/-- Helper: `SplitFrame` on `fCur` satisfies `prev_ok` when `prevTwinPair` comes from `WalkInv`. -/
theorem walkInv_prev_ok {Ls : List NonVerticalLine} {k : ℕ} {D₀ D : LineArrDCEL ℝ}
    {faceSign₀ : ℕ → ℕ → Bool} {splitFs uppers : List ℕ} {xCur : ℝ} {fCur : ℕ} {qCur : Pt}
    {prevTwinPair : Option (ℕ × ℕ)}
    (hV : ValidDCEL Ls k D₀ faceSign₀)
    (hI : WalkInv Ls k D₀ faceSign₀ D splitFs uppers xCur fCur qCur prevTwinPair) :
    ∀ th tl, prevTwinPair = some (th, tl) →
      th < D.hedges.size ∧ tl < D.hedges.size ∧ th ≠ tl ∧
      th ∉ D.faces[fCur]! ∧ tl ∉ D.faces[fCur]! := by
  intro th tl hpt
  obtain ⟨hth_ge, htl_ge, hth_lt, htl_lt, hne, _⟩ := hI.prev_spec.some_spec th tl hpt
  have hag := hI.agrees_unsplit fCur hI.fCur_lt (walkInv_fCur_not_mem hI)
  refine ⟨hth_lt, htl_lt, hne, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [hag.1] at hm
    have hlt := ((hV.face_valid fCur hI.fCur_lt).hedges_valid th hm).1; omega
  · rw [hag.1] at hm
    have hlt := ((hV.face_valid fCur hI.fCur_lt).hedges_valid tl hm).1; omega

/-- Helper: any two edges in `D₀.faces[f]!` cannot share `isEntrySign` (uniqueness of `hIn`). -/
private theorem entry_edge_eq_of_splitFrame {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ D.faces[f]!) (hh₂ : h₂ ∈ D.faces[f]!)
    (he₁ : isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h₁]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[h₁]!).dstPt))
    (he₂ : isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h₂]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[h₂]!).dstPt)) :
    h₁ = h₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hh₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hh₂
  obtain ⟨iIn, _, _, _, _, _, _, hIn_uniq, _⟩ :=
    crossedFace_unique_entry_exit hfv hk hnodup hB hq₀ hq₀_on
  have h1 := hIn_uniq i₁ hi₁ (by rwa [getElem!_pos _ i₁ hi₁])
  have h2 := hIn_uniq i₂ hi₂ (by rwa [getElem!_pos _ i₂ hi₂])
  subst h1; subst h2; rfl

/-- Helper: `TwinSymmAt` update across ONE `splitFaceM` call on an unsplit face `fCur`!
Works uniformly for BOTH `walkInv_init` and `walkInv_step`. -/
theorem split_twin_step {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ D : LineArrDCEL ℝ} {faceSign₀ : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D₀ faceSign₀) (hk : k < Ls.length)
    {fCur : ℕ} (hfCur : fCur < D₀.faces.size)
    (hxm : D.xm = D₀.xm) (hym : D.ym = D₀.ym)
    (hfsz : D₀.faces.size ≤ D.faces.size) (hhsz : D₀.hedges.size ≤ D.hedges.size)
    (hagCur : AgreesOnFace D₀ D fCur)
    {qCur : Pt} (hqCur : cellOpen Ls k D₀.xm D₀.ym (faceSign₀ fCur) qCur)
    (hqCur_on : (Ls[k]).toLine2D.eval qCur = 0)
    {prevTwinPair : Option (ℕ × ℕ)} {inLo inHi outLo outHi : List ℕ} {hCLo hCHi : ℕ}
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
        (D.hedges[th]!).origPt = qIn ∧ (D.hedges[th]!).dstPt = eIn.origPt ∧
        (D.hedges[th]!).supp = eIn.supp ∧ (D.hedges[th]!).sign = !eIn.sign ∧
        (D.hedges[tl]!).origPt = eIn.dstPt ∧ (D.hedges[tl]!).dstPt = qIn ∧
        (D.hedges[tl]!).supp = eIn.supp ∧ (D.hedges[tl]!).sign = !eIn.sign)
    (hface_eq : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
      h < D.hedges.size ∧ (D.hedges[h]!).face = f)
    (hnone_box_or_zero : prevTwinPair = none →
      ∀ hIn ∈ D₀.faces[fCur]!,
        isEntrySign ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).origPt)
          ((Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).dstPt) →
        (Ls[k]).toLine2D.eval (D₀.hedges[hIn]!).origPt = 0 ∨ (D₀.hedges[hIn]!).supp = .boxLeft)
    (htwin_old : ∀ f, f < D.faces.size → ∀ h ∈ D.faces[f]!,
      (∀ th tl, prevTwinPair = some (th, tl) → h ≠ th ∧ h ≠ tl ∧
        ¬(f = fCur ∧ isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h]!).origPt)
          ((Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt))) →
      TwinSymmAt D h)
    (F : SplitFrame Ls k hk D fCur (faceSign₀ fCur) qCur prevTwinPair
      inLo inHi outLo outHi hCLo hCHi) :
    let res := (splitFaceM D k (Ls[k]).toData fCur prevTwinPair).eval realGeomOracle
    let D1 := res.dcel
    ∀ f, f < D1.faces.size → ∀ h ∈ D1.faces[f]!,
      (∀ hOutHi hOutLo hNextTwin,
        res.outSplit = some (hOutHi, hOutLo) → res.outTwinOrig = some hNextTwin →
        h ≠ hOutHi ∧ h ≠ hOutLo ∧ h ≠ hNextTwin) →
      TwinSymmAt D1 h := by
  intro res D1
  have hfvCur_D : FaceValid Ls k D fCur (faceSign₀ fCur) :=
    faceValid_of_agrees (hV.face_valid fCur hfCur) hagCur hxm hym (by omega) hhsz
  have hB_D : BBoxValid Ls D.xm D.ym := by rw [hxm, hym]; exact hV.hbbox
  set cyc := D.faces[fCur]!
  set s := (Ls[k]).toLine2D.eval
  set ann := cyc.map (classifyEdgePure D Ls[k])
  set iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  set cycRot := cyc.drop iIn ++ cyc.take iIn
  set jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
    (ann.drop iIn ++ ann.take iIn)
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set loMid := (cycRot.take jOut).drop 1
  set hiMid := cycRot.drop (jOut + 1)
  set eIn := D.hedges[hIn]!
  set eOut := D.hedges[hOut]!
  set qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
  set qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
  set fNew := D.faces.size
  have hfsz1 : D1.faces.size = fNew + 1 := F.faces_sz
  have hhsz1 : D.hedges.size + 2 ≤ D1.hedges.size := F.hedges_sz
  have hdecomp : cycRot = [hIn] ++ loMid ++ [hOut] ++ hiMid := F.cycRot_decomp
  have hperm : cycRot.Perm cyc := F.cycRot_perm
  have hIn_mem : hIn ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hOut_mem : hOut ∈ cyc := hperm.subset (hdecomp ▸ by simp)
  have hloMid_mem : ∀ h ∈ loMid, h ∈ cyc := fun h hh ↦ hperm.subset (hdecomp ▸ by simp [hh])
  have hhiMid_mem : ∀ h ∈ hiMid, h ∈ cyc := fun h hh ↦ hperm.subset (hdecomp ▸ by simp [hh])
  have hIn_ent : isEntrySign (s eIn.origPt) (s eIn.dstPt) := F.hIn_ent
  have hOut_ex : isExitSign (s eOut.origPt) (s eOut.dstPt) := F.hOut_ex
  have hfaces_f : D1.faces[fCur]! = inLo ++ loMid ++ outLo ++ [hCLo] := F.faces_f
  have hfaces_new : D1.faces[fNew]! = [hCHi] ++ outHi ++ hiMid ++ inHi := F.faces_new
  have hcLo_r : D1.hedges[hCLo]! =
      HalfEdge.mk (qOut 0) (qOut 1) (qIn 0) (qIn 1) (.arrLine k) true (some hCHi) fCur :=
    F.chordLo_read
  have hcHi_r : D1.hedges[hCHi]! =
      HalfEdge.mk (qIn 0) (qIn 1) (qOut 0) (qOut 1) (.arrLine k) false (some hCLo) fNew :=
    F.chordHi_read
  have hqIn_mk : mkPt (qIn 0) (qIn 1) = qIn := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  have hqOut_mk : mkPt (qOut 0) (qOut 1) = qOut := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  have houtTw_eq : res.outTwinOrig = eOut.twin := F.outTwin_eq
  -- Helper: any edge `h'` with `h'.twin = some h` outside `cyc` and `{th, tl}` is preserved.
  have hnot_th_tl_of_twin : ∀ h' h, h' < D.hedges.size → (D.hedges[h']!).twin = some h →
      ∀ th tl, prevTwinPair = some (th, tl) → h' ≠ th ∧ h' ≠ tl := by
    intro h' h _ htw th tl hpt
    obtain ⟨_, _, _, _, hth_n, htl_n, _⟩ := hprev_spec th tl hpt
    exact ⟨(fun heq ↦ by rw [heq, hth_n] at htw; cases htw),
           (fun heq ↦ by rw [heq, htl_n] at htw; cases htw)⟩
  have htwin_outside_cyc : ∀ h ∈ cyc, ∀ h', (D.hedges[h]!).twin = some h' →
      TwinSymmAt D h → h' ∉ cyc := by
    intro h hh h' htw ht hm
    have hfv := hfvCur_D
    simp only [TwinSymmAt] at ht
    cases hs : (D.hedges[h]!).supp with
    | arrLine i =>
      rw [hs] at ht
      obtain ⟨h2, htw2, _, _, _, _, _, _, hsupp2, hsign2⟩ := ht
      rw [htw] at htw2; cases htw2
      have hv1 := (hfv.supp_valid h hh).2; have hv2 := (hfv.supp_valid h' hm).2
      rw [hs] at hv1; rw [hsupp2, hsign2] at hv2
      have : (!(D.hedges[h]!).sign) = (D.hedges[h]!).sign := hv2.trans hv1.symm
      cases hb : (D.hedges[h]!).sign <;> simp [hb] at this
    | _ => rw [hs] at ht; rw [ht] at htw; cases htw
  -- Helper for an unsplit original edge `h ∈ cyc` whose geometry/twin is unchanged in `D1`.
  have hpres_cyc_edge : ∀ h ∈ cyc, ∀ fNewH, fNewH < D1.faces.size →
      h ∈ D1.faces[fNewH]! →
      D1.hedges[h]! = { D.hedges[h]! with face := fNewH } →
      TwinSymmAt D h → TwinSymmAt D1 h := by
    intro h hh fNewH hfNewH hh1 hread ht
    simp only [TwinSymmAt, hread]
    simp only [TwinSymmAt] at ht
    cases hs : (D.hedges[h]!).supp with
    | boxLeft => rw [hs] at ht; exact ht
    | boxRight => rw [hs] at ht; exact ht
    | boxBottom => rw [hs] at ht; exact ht
    | boxTop => rw [hs] at ht; exact ht
    | arrLine i =>
      rw [hs] at ht
      obtain ⟨h', htw, hh'_lt, hf'_lt, hh'_mem, htw', hor', hds', hsupp', hsign'⟩ := ht
      have hh'_not_cyc : h' ∉ cyc := htwin_outside_cyc h hh h' htw (by
        simp only [TwinSymmAt, hs]
        exact ⟨h', htw, hh'_lt, hf'_lt, hh'_mem, htw', hor', hds', hsupp', hsign'⟩)
      have hf'_ne : (D.hedges[h']!).face ≠ fCur := fun heq ↦ by
        rw [heq] at hh'_mem; exact hh'_not_cyc hh'_mem
      have hread' : D1.hedges[h']! = D.hedges[h']! :=
        F.frame_old h' hh'_lt hh'_not_cyc (hnot_th_tl_of_twin h' h hh'_lt htw')
      have hmem' : h' ∈ D1.faces[(D.hedges[h']!).face]! := by
        rw [F.faces_other _ hf'_lt hf'_ne]; exact hh'_mem
      refine ⟨h', htw, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals rw [hread']
      · omega
      · exact hmem'
      · exact htw'
      · exact hor'
      · exact hds'
      · exact hsupp'
      · exact hsign'
  -- Helper: if `prevTwinPair = some (th, tl)`, `hIn` matches `hprev_spec` with `.arrLine i`!
  have hprev_eq_hIn : ∀ th tl, prevTwinPair = some (th, tl) →
      (∃ i, i < k ∧ eIn.supp = .arrLine i) ∧
      (∀ g, g < D.faces.size → ∀ e ∈ D.faces[g]!, (D.hedges[e]!).twin ≠ some hIn) ∧
      s eIn.origPt < 0 ∧
      (D.hedges[th]!).origPt = qIn ∧ (D.hedges[th]!).dstPt = eIn.origPt ∧
      (D.hedges[th]!).supp = eIn.supp ∧ (D.hedges[th]!).sign = !eIn.sign ∧
      (D.hedges[tl]!).origPt = eIn.dstPt ∧ (D.hedges[tl]!).dstPt = qIn ∧
      (D.hedges[tl]!).supp = eIn.supp ∧ (D.hedges[tl]!).sign = !eIn.sign ∧
      (D.hedges[th]!).face < D.faces.size ∧ th ∈ D.faces[(D.hedges[th]!).face]! ∧
      (D.hedges[tl]!).face < D.faces.size ∧ tl ∈ D.faces[(D.hedges[tl]!).face]! ∧
      (D.hedges[th]!).face ≠ fCur ∧ (D.hedges[tl]!).face ≠ fCur := by
    intro th tl hpt
    obtain ⟨hth_f, hth_m, htl_f, htl_m, _, _, hIn0, hhIn0_mem, harr0, hnotw0, ho0, hd0, hspec0⟩ :=
      hprev_spec th tl hpt
    have hIn0_D : hIn0 ∈ cyc := by rw [← hagCur.1] at hhIn0_mem; exact hhIn0_mem
    have hIn_eq : hIn0 = hIn := by
      have he0 : isEntrySign (s (D.hedges[hIn0]!).origPt) (s (D.hedges[hIn0]!).dstPt) := by
        rw [hagCur.2 hIn0 hhIn0_mem]; exact Or.inl ⟨ho0, hd0⟩
      exact entry_edge_eq_of_splitFrame hfvCur_D hk hV.hnodup hB_D
        (by rw [hxm, hym]; exact hqCur) hqCur_on hIn0_D hIn_mem he0 hIn_ent
    subst hIn_eq
    have heq_e : D₀.hedges[hIn]! = eIn := (hagCur.2 hIn hhIn0_mem).symm
    rw [heq_e] at harr0 ho0 hspec0
    have hpok := hprev_ok th tl hpt
    refine ⟨harr0, hnotw0, ho0, hspec0.1, hspec0.2.1, hspec0.2.2.1, hspec0.2.2.2.1,
      hspec0.2.2.2.2.1, hspec0.2.2.2.2.2.1, hspec0.2.2.2.2.2.2.1, hspec0.2.2.2.2.2.2.2,
      hth_f, hth_m, htl_f, htl_m,
      (fun h ↦ by rw [h] at hth_m; exact hpok.2.2.2.1 hth_m),
      (fun h ↦ by rw [h] at htl_m; exact hpok.2.2.2.2 htl_m)⟩
  have hIn_mem0 : hIn ∈ D₀.faces[fCur]! := by rw [← hagCur.1]; exact hIn_mem
  have heIn_eq0 : D₀.hedges[hIn]! = eIn := (hagCur.2 hIn hIn_mem0).symm
  -- Now prove `TwinSymmAt D1 h` for every `f < D1.faces.size` and `h ∈ D1.faces[f]!`!
  intro f hf h hh hnot_dang
  by_cases hf_cur : f = fCur
  · rw [hf_cur, hfaces_f] at hh
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((h1 | h2) | h3) | rfl
    · -- `h ∈ inLo`
      rcases hIn_ent with ⟨ho, hd⟩ | ⟨ho, hd⟩
      · obtain ⟨hInHi, hInLo, _, hloL, hhiL, _, _, hhi_lt, hlo_lt, _, hhiE, hloE, hpatch⟩ :=
          F.in_neg ho
        rw [hloL, List.mem_singleton] at h1; subst h1
        have hloE' : D1.hedges[h]! = HalfEdge.mk (qIn 0) (qIn 1) eIn.dstX eIn.dstY
            eIn.supp eIn.sign (prevTwinPair.map Prod.snd) fCur := hloE
        cases hpt : prevTwinPair with
        | none =>
          have hbox := hnone_box_or_zero hpt hIn hIn_mem0
            (by rw [heIn_eq0]; exact Or.inl ⟨ho, hd⟩)
          rcases hbox with hz | hbl
          · rw [heIn_eq0] at hz; linarith
          · rw [heIn_eq0] at hbl
            rw [TwinSymmAt, hloE']; simp only [hpt, Option.map_none, hbl]
        | some p =>
          rcases p with ⟨th, tl⟩
          obtain ⟨⟨i, _, hs_in⟩, _, _, _, _, _, _, htl_o, htl_d, htl_su, htl_si,
            _, _, htl_f, htl_m, _, htl_ne⟩ := hprev_eq_hIn th tl hpt
          have htl_read : D1.hedges[tl]! = { D.hedges[tl]! with twin := some h } :=
            (hpatch th tl hpt).2
          have htl_mem1 : tl ∈ D1.faces[(D.hedges[tl]!).face]! := by
            rw [F.faces_other _ htl_f htl_ne]; exact htl_m
          have htl_lt : tl < D1.hedges.size := by
            have := (hprev_ok th tl hpt).2.1; omega
          rw [TwinSymmAt, hloE']
          simp only [hpt, Option.map_some, hs_in]
          refine ⟨tl, rfl, htl_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htl_read]; dsimp only; omega
          · rw [htl_read]; exact htl_mem1
          · rw [htl_read]
          · rw [htl_read]; exact htl_o
          · rw [htl_read]; exact htl_d.trans hqIn_mk.symm
          · rw [htl_read]; dsimp only; rw [htl_su, hs_in]
          · rw [htl_read]; exact htl_si
      · obtain ⟨_, hloL, _, hEq⟩ := F.in_zero ho
        have hloL' : inLo = [hIn] := hloL
        rw [hloL', List.mem_singleton] at h1; subst h1
        have ht_in : TwinSymmAt D hIn := htwin_old fCur (by omega) hIn hIn_mem fun th tl hpt ↦ by
          obtain ⟨_, _, ho_neg, _⟩ := hprev_eq_hIn th tl hpt; linarith
        exact hpres_cyc_edge hIn hIn_mem fCur (by omega)
          (by rw [hfaces_f]; simp [hloL'])
          (by
            rw [hEq]
            have hfe := (hfvCur_D.hedges_valid hIn hIn_mem).2
            cases he : D.hedges[hIn]!; simp only [he] at hfe; simp [hfe])
          ht_in
    · -- `h ∈ loMid`
      have hh_cyc := hloMid_mem h h2
      have hne_in : h ≠ hIn := fun heq ↦ by
        subst heq
        have hnd := hperm.nodup_iff.2 (List.Nodup.of_map _ hfvCur_D.supp_nodup)
        rw [hdecomp] at hnd
        have := List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hnd).1).1
        exact this.2.2 hIn (by simp) hIn h2 rfl
      have ht_h : TwinSymmAt D h := htwin_old fCur (by omega) h hh_cyc fun th tl hpt ↦
        ⟨fun heq ↦ (hprev_ok th tl hpt).2.2.2.1 (heq ▸ hh_cyc),
         fun heq ↦ (hprev_ok th tl hpt).2.2.2.2 (heq ▸ hh_cyc),
         fun ⟨_, hent⟩ ↦ hne_in (entry_edge_eq_of_splitFrame hfvCur_D hk hV.hnodup hB_D
           (by rw [hxm, hym]; exact hqCur) hqCur_on hh_cyc hIn_mem hent hIn_ent)⟩
      exact hpres_cyc_edge h hh_cyc fCur (by omega) (by rw [hfaces_f]; simp [h2])
        (by
          rw [F.loMid_read h h2]
          have hfe := (hfvCur_D.hedges_valid h hh_cyc).2
          cases he : D.hedges[h]!; simp only [he] at hfe; simp [hfe])
        ht_h
    · -- `h ∈ outLo`
      rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨hOutHi, hOutLo, houtSp, hloL, _, _, _, _, _, _, hloE, _⟩ := F.out_pos ho
        rw [hloL, List.mem_singleton] at h3
        cases htw : eOut.twin with
        | some hNextTwin =>
          exact absurd h3 (hnot_dang hOutHi hOutLo hNextTwin houtSp (houtTw_eq.trans htw)).2.1
        | none =>
          subst h3
          have hne_in : hOut ≠ hIn := fun heq ↦ by
            have := congrArg (fun x ↦ s (D.hedges[x]!).origPt) heq
            rcases hIn_ent with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          have ht_out : TwinSymmAt D hOut :=
            htwin_old fCur (by omega) hOut hOut_mem fun th tl hpt ↦
              ⟨fun heq ↦ (hprev_ok th tl hpt).2.2.2.1 (heq ▸ hOut_mem),
               fun heq ↦ (hprev_ok th tl hpt).2.2.2.2 (heq ▸ hOut_mem),
               fun ⟨_, hent⟩ ↦ hne_in (entry_edge_eq_of_splitFrame hfvCur_D hk hV.hnodup hB_D
                 (by rw [hxm, hym]; exact hqCur) hqCur_on hOut_mem hIn_mem hent hIn_ent)⟩
          simp only [TwinSymmAt] at ht_out ⊢
          rw [hloE]
          cases hs_out : eOut.supp with
          | arrLine i =>
            rw [hs_out] at ht_out; obtain ⟨h', htw', _⟩ := ht_out
            rw [htw] at htw'; cases htw'
          | _ => rfl
      · obtain ⟨_, hloL, _, _⟩ := F.out_zero ho; rw [hloL] at h3; cases h3
    · -- `h = hCLo`
      rw [TwinSymmAt, hcLo_r]
      refine ⟨hCHi, rfl, F.chord_bounds.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcHi_r]; dsimp only; omega
      · rw [hcHi_r]; dsimp only; rw [hfaces_new]; simp
      · rw [hcHi_r]
      · rw [hcHi_r]; rfl
      · rw [hcHi_r]; rfl
      · rw [hcHi_r]
      · rw [hcHi_r]; rfl
  · by_cases hf_new : f = fNew
    · rw [hf_new, hfaces_new] at hh
      simp only [List.mem_append, List.mem_singleton] at hh
      rcases hh with ((rfl | h1) | h2) | h3
      · -- `h = hCHi`
        rw [TwinSymmAt, hcHi_r]
        refine ⟨hCLo, rfl, F.chord_bounds.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcLo_r]; dsimp only; omega
        · rw [hcLo_r]; dsimp only; rw [hfaces_f]; simp
        · rw [hcLo_r]
        · rw [hcLo_r]; rfl
        · rw [hcLo_r]; rfl
        · rw [hcLo_r]
        · rw [hcLo_r]; rfl
      · -- `h ∈ outHi`
        rcases hOut_ex with ⟨ho, hd_out⟩ | ⟨ho, hd_out⟩
        · obtain ⟨hOutHi, hOutLo, houtSp, _, hhiL, _, _, _, _, _, _, hhiE⟩ := F.out_pos ho
          rw [hhiL, List.mem_singleton] at h1
          cases htw : eOut.twin with
          | some hNextTwin =>
            exact absurd h1 (hnot_dang hOutHi hOutLo hNextTwin houtSp (houtTw_eq.trans htw)).1
          | none =>
            subst h1
            have hne_in : hOut ≠ hIn := fun heq ↦ by
              have := congrArg (fun x ↦ s (D.hedges[x]!).origPt) heq
              rcases hIn_ent with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
            have ht_out : TwinSymmAt D hOut :=
              htwin_old fCur (by omega) hOut hOut_mem fun th tl hpt ↦
                ⟨fun heq ↦ (hprev_ok th tl hpt).2.2.2.1 (heq ▸ hOut_mem),
                 fun heq ↦ (hprev_ok th tl hpt).2.2.2.2 (heq ▸ hOut_mem),
                 fun ⟨_, hent⟩ ↦ hne_in (entry_edge_eq_of_splitFrame hfvCur_D hk hV.hnodup hB_D
                   (by rw [hxm, hym]; exact hqCur) hqCur_on hOut_mem hIn_mem hent hIn_ent)⟩
            simp only [TwinSymmAt] at ht_out ⊢
            rw [hhiE]
            cases hs_out : eOut.supp with
            | arrLine i =>
              rw [hs_out] at ht_out; obtain ⟨h', htw', _⟩ := ht_out
              rw [htw] at htw'; cases htw'
            | _ => rfl
        · obtain ⟨_, _, hhiL, hEq⟩ := F.out_zero ho
          have hhiL' : outHi = [hOut] := hhiL
          rw [hhiL', List.mem_singleton] at h1; subst h1
          have hne_in : hOut ≠ hIn := fun heq ↦ by
            have := congrArg (fun x ↦ s (D.hedges[x]!).dstPt) heq
            rcases hIn_ent with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
          have ht_out : TwinSymmAt D hOut :=
            htwin_old fCur (by omega) hOut hOut_mem fun th tl hpt ↦
              ⟨fun heq ↦ (hprev_ok th tl hpt).2.2.2.1 (heq ▸ hOut_mem),
               fun heq ↦ (hprev_ok th tl hpt).2.2.2.2 (heq ▸ hOut_mem),
               fun ⟨_, hent⟩ ↦ hne_in (entry_edge_eq_of_splitFrame hfvCur_D hk hV.hnodup hB_D
                 (by rw [hxm, hym]; exact hqCur) hqCur_on hOut_mem hIn_mem hent hIn_ent)⟩
          exact hpres_cyc_edge hOut hOut_mem fNew (by omega) (by rw [hfaces_new]; simp [hhiL'])
            hEq ht_out
      · -- `h ∈ hiMid`
        have hh_cyc := hhiMid_mem h h2
        have hne_in : h ≠ hIn := fun heq ↦ by
          subst heq
          have hnd := hperm.nodup_iff.2 (List.Nodup.of_map _ hfvCur_D.supp_nodup)
          rw [hdecomp] at hnd
          exact (List.nodup_append.1 hnd).2.2 hIn (by simp) hIn h2 rfl
        have ht_h : TwinSymmAt D h := htwin_old fCur (by omega) h hh_cyc fun th tl hpt ↦
          ⟨fun heq ↦ (hprev_ok th tl hpt).2.2.2.1 (heq ▸ hh_cyc),
           fun heq ↦ (hprev_ok th tl hpt).2.2.2.2 (heq ▸ hh_cyc),
           fun ⟨_, hent⟩ ↦ hne_in (entry_edge_eq_of_splitFrame hfvCur_D hk hV.hnodup hB_D
             (by rw [hxm, hym]; exact hqCur) hqCur_on hh_cyc hIn_mem hent hIn_ent)⟩
        exact hpres_cyc_edge h hh_cyc fNew (by omega) (by rw [hfaces_new]; simp [h2])
          (F.hiMid_read h h2) ht_h
      · -- `h ∈ inHi`
        rcases hIn_ent with ⟨ho, hd⟩ | ⟨ho, hd⟩
        · obtain ⟨hInHi, hInLo, _, _, hhiL, _, _, hhi_lt, hlo_lt, _, hhiE, _, hpatch⟩ := F.in_neg ho
          rw [hhiL, List.mem_singleton] at h3; subst h3
          have hhiE' : D1.hedges[h]! = HalfEdge.mk eIn.origX eIn.origY (qIn 0) (qIn 1)
              eIn.supp eIn.sign (prevTwinPair.map Prod.fst) fNew := hhiE
          cases hpt : prevTwinPair with
          | none =>
            have hbox := hnone_box_or_zero hpt hIn hIn_mem0
              (by rw [heIn_eq0]; exact Or.inl ⟨ho, hd⟩)
            rcases hbox with hz | hbl
            · rw [heIn_eq0] at hz; linarith
            · rw [heIn_eq0] at hbl
              rw [TwinSymmAt, hhiE']; simp only [hpt, Option.map_none, hbl]
          | some p =>
            rcases p with ⟨th, tl⟩
            obtain ⟨⟨i, _, hs_in⟩, _, _, hth_o, hth_d, hth_su, hth_si, _, _, _, _,
              hth_f, hth_m, _, _, hth_ne, _⟩ := hprev_eq_hIn th tl hpt
            have hth_read : D1.hedges[th]! = { D.hedges[th]! with twin := some h } :=
              (hpatch th tl hpt).1
            have hth_mem1 : th ∈ D1.faces[(D.hedges[th]!).face]! := by
              rw [F.faces_other _ hth_f hth_ne]; exact hth_m
            have hth_lt : th < D1.hedges.size := by
              have := (hprev_ok th tl hpt).1; omega
            rw [TwinSymmAt, hhiE']
            simp only [hpt, Option.map_some, hs_in]
            refine ⟨th, rfl, hth_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hth_read]; dsimp only; omega
            · rw [hth_read]; exact hth_mem1
            · rw [hth_read]
            · rw [hth_read]; exact hth_o.trans hqIn_mk.symm
            · rw [hth_read]; exact hth_d
            · rw [hth_read]; dsimp only; rw [hth_su, hs_in]
            · rw [hth_read]; exact hth_si
        · obtain ⟨_, _, hhiL, _⟩ := F.in_zero ho; rw [hhiL] at h3; cases h3
    · -- Other face `f < D.faces.size`, `f ≠ fCur`
      have hf_old : f < D.faces.size := by omega
      rw [F.faces_other f hf_old hf_cur] at hh
      by_cases hth_eq : ∃ th tl, prevTwinPair = some (th, tl) ∧ h = th
      · obtain ⟨th, tl, hpt, heq_h⟩ := hth_eq
        obtain ⟨⟨i, _, hs_in⟩, _, ho, hth_o, hth_d, hth_su, hth_si, _, _, _, _,
          hth_f, hth_m, _, _, hth_ne, _⟩ := hprev_eq_hIn th tl hpt
        obtain ⟨hInHi, _, _, _, hhiL, _, _, hhi_lt, _, _, hhiE, _, hpatch⟩ := F.in_neg ho
        have hhiE' : D1.hedges[hInHi]! = HalfEdge.mk eIn.origX eIn.origY (qIn 0) (qIn 1)
            eIn.supp eIn.sign (prevTwinPair.map Prod.fst) fNew := hhiE
        have hth_read : D1.hedges[th]! = { D.hedges[th]! with twin := some hInHi } :=
          (hpatch th tl hpt).1
        have hhInHi_mem : hInHi ∈ D1.faces[fNew]! := by rw [hfaces_new]; simp [hhiL]
        rw [heq_h, TwinSymmAt, hth_read]
        simp only [hth_su, hs_in]
        refine ⟨hInHi, rfl, hhi_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals rw [hhiE']
        · dsimp only; omega
        · dsimp only; exact hhInHi_mem
        · simp [hpt]
        · exact hth_d.symm
        · exact hqIn_mk.trans hth_o.symm
        · exact hs_in
        · simp [hth_si]
      · by_cases htl_eq : ∃ th tl, prevTwinPair = some (th, tl) ∧ h = tl
        · obtain ⟨th, tl, hpt, heq_h⟩ := htl_eq
          obtain ⟨⟨i, _, hs_in⟩, _, ho, _, _, _, _, htl_o, htl_d, htl_su, htl_si,
            _, _, htl_f, htl_m, _, htl_ne⟩ := hprev_eq_hIn th tl hpt
          obtain ⟨_, hInLo, _, hloL, _, _, _, _, hlo_lt, _, _, hloE, hpatch⟩ := F.in_neg ho
          have hloE' : D1.hedges[hInLo]! = HalfEdge.mk (qIn 0) (qIn 1) eIn.dstX eIn.dstY
              eIn.supp eIn.sign (prevTwinPair.map Prod.snd) fCur := hloE
          have htl_read : D1.hedges[tl]! = { D.hedges[tl]! with twin := some hInLo } :=
            (hpatch th tl hpt).2
          have hhInLo_mem : hInLo ∈ D1.faces[fCur]! := by rw [hfaces_f]; simp [hloL]
          rw [heq_h, TwinSymmAt, htl_read]
          simp only [htl_su, hs_in]
          refine ⟨hInLo, rfl, hlo_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals rw [hloE']
          · dsimp only; omega
          · dsimp only; exact hhInLo_mem
          · simp [hpt]
          · exact hqIn_mk.trans htl_d.symm
          · exact htl_o.symm
          · exact hs_in
          · simp [htl_si]
        · -- Unmodified edge `h` in another face `f ≠ fCur`!
          have hh_valid := hface_eq f hf_old h hh
          have hh_not_cyc : h ∉ cyc := fun hm ↦
            hf_cur (hh_valid.2.symm.trans (hface_eq fCur (by omega) h hm).2)
          have hh_read : D1.hedges[h]! = D.hedges[h]! := F.frame_old h hh_valid.1 hh_not_cyc
            fun th tl hpt ↦ ⟨fun heq ↦ hth_eq ⟨th, tl, hpt, heq⟩,
              fun heq ↦ htl_eq ⟨th, tl, hpt, heq⟩⟩
          have ht_old : TwinSymmAt D h := htwin_old f hf_old h hh fun th tl hpt ↦
            ⟨fun heq ↦ hth_eq ⟨th, tl, hpt, heq⟩, fun heq ↦ htl_eq ⟨th, tl, hpt, heq⟩,
             fun ⟨heq, _⟩ ↦ hf_cur heq⟩
          rw [TwinSymmAt, hh_read]
          simp only [TwinSymmAt] at ht_old
          cases hs_h : (D.hedges[h]!).supp with
          | boxLeft => rw [hs_h] at ht_old; exact ht_old
          | boxRight => rw [hs_h] at ht_old; exact ht_old
          | boxBottom => rw [hs_h] at ht_old; exact ht_old
          | boxTop => rw [hs_h] at ht_old; exact ht_old
          | arrLine i =>
            rw [hs_h] at ht_old
            obtain ⟨h', htw, hh'_lt, hf'_lt, hh'_mem, htw', hor', hds', hsupp', hsign'⟩ := ht_old
            by_cases hf'_cur : (D.hedges[h']!).face = fCur
            · have hh'_cyc : h' ∈ cyc := by rw [hf'_cur] at hh'_mem; exact hh'_mem
              have hh'_rot : h' ∈ [hIn] ++ loMid ++ [hOut] ++ hiMid :=
                hdecomp ▸ hperm.symm.subset hh'_cyc
              simp only [List.mem_append, List.mem_singleton] at hh'_rot
              rcases hh'_rot with ((rfl | hlo) | rfl) | hhi
              · -- `h' = hIn`
                rcases hIn_ent with ⟨ho, hd⟩ | ⟨ho, hd⟩
                · cases hpt : prevTwinPair with
                  | none =>
                    have hbox := hnone_box_or_zero hpt hIn hIn_mem0
                      (by rw [heIn_eq0]; exact Or.inl ⟨ho, hd⟩)
                    rcases hbox with hz | hbl
                    · rw [heIn_eq0] at hz; linarith
                    · rw [heIn_eq0] at hbl; rw [hbl] at hsupp'; cases hsupp'
                  | some p =>
                    rcases p with ⟨th, tl⟩
                    obtain ⟨_, hnotw, _⟩ := hprev_eq_hIn th tl hpt
                    exact absurd htw (hnotw f hf_old h hh)
                · obtain ⟨_, hloL, _, hEq⟩ := F.in_zero ho
                  have hloL' : inLo = [hIn] := hloL
                  have hread' : D1.hedges[hIn]! = D.hedges[hIn]! := hEq
                  refine ⟨hIn, htw, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals rw [hread']
                  · omega
                  · rw [hf'_cur, hfaces_f]; simp [hloL']
                  · exact htw'
                  · exact hor'
                  · exact hds'
                  · exact hsupp'
                  · exact hsign'
              · -- `h' ∈ loMid`
                have hread' : D1.hedges[h']! = D.hedges[h']! := F.loMid_read h' hlo
                refine ⟨h', htw, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                all_goals rw [hread']
                · omega
                · rw [hf'_cur, hfaces_f]; simp [hlo]
                · exact htw'
                · exact hor'
                · exact hds'
                · exact hsupp'
                · exact hsign'
              · -- `h' = hOut`
                rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
                · obtain ⟨hOutHi, hOutLo, houtSp, _⟩ := F.out_pos ho
                  exact absurd rfl (hnot_dang hOutHi hOutLo h houtSp (houtTw_eq.trans htw')).2.2
                · obtain ⟨_, _, hhiL, hEq⟩ := F.out_zero ho
                  have hhiL' : outHi = [hOut] := hhiL
                  refine ⟨hOut, htw, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals rw [hEq]
                  · dsimp only; omega
                  · dsimp only; rw [hfaces_new]; simp [hhiL']
                  · exact htw'
                  · exact hor'
                  · exact hds'
                  · exact hsupp'
                  · exact hsign'
              · -- `h' ∈ hiMid`
                have hread' : D1.hedges[h']! = { D.hedges[h']! with face := fNew } :=
                  F.hiMid_read h' hhi
                refine ⟨h', htw, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                all_goals rw [hread']
                · dsimp only; omega
                · dsimp only; rw [hfaces_new]; simp [hhi]
                · exact htw'
                · exact hor'
                · exact hds'
                · exact hsupp'
                · exact hsign'
            · -- `h'` is in another face `f' ≠ fCur`
              have hh'_not_cyc : h' ∉ cyc := fun hm ↦
                hf'_cur (hface_eq fCur (by omega) h' hm).2
              have hread' : D1.hedges[h']! = D.hedges[h']! :=
                F.frame_old h' hh'_lt hh'_not_cyc (hnot_th_tl_of_twin h' h hh'_lt htw')
              have hmem' : h' ∈ D1.faces[(D.hedges[h']!).face]! := by
                rw [F.faces_other _ hf'_lt hf'_cur]; exact hh'_mem
              refine ⟨h', htw, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              all_goals rw [hread']
              · omega
              · exact hmem'
              · exact htw'
              · exact hor'
              · exact hds'
              · exact hsupp'
              · exact hsign'

end Papers.arxiv_2604_23330

end
