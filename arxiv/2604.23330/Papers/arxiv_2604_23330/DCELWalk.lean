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

public import Papers.arxiv_2604_23330.DCELWalkBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DCEL Clockwise Vertex Rotation

This module implements and verifies `findNextInCycleM` and `rotateAroundVertexM`, which rotate
clockwise around a vertex `v` lying on the newly inserted line `Ls[k]` through upper-tangent
faces (`s < 0`) until locating the next crossed face `fNext` (`s(dst) > 0`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 5: Clockwise vertex rotation (`findNextInCycleM` and `rotateAroundVertexM`) -/

/-- Find the half-edge immediately following `h` in cyclic order of `cyc`, charging `≤ cyc.length`
ticks. -/
def findNextInCycleM {R : Type} (cyc : List ℕ) (h : ℕ) : GeomM R ℕ := do
  let idx ← findIdxM (fun x ↦ x == h) cyc
  pure (cyc[(idx + 1) % cyc.length]!)

theorem countQueries_findNextInCycleM_le (cyc : List ℕ) (h : ℕ) :
    (findNextInCycleM (R := ℝ) cyc h).countQueries realGeomOracle ≤ cyc.length := by
  simp only [findNextInCycleM, countQueries_bind, countQueries_pure, add_zero]
  exact countQueries_findIdxM_le _ cyc

theorem eval_findNextInCycleM_spec {cyc : List ℕ} {h : ℕ} (hnd : cyc.Nodup) (hh : h ∈ cyc) :
    ∃ idx, idx < cyc.length ∧ cyc[idx]! = h ∧
      (findNextInCycleM (R := ℝ) cyc h).eval realGeomOracle =
        cyc[(idx + 1) % cyc.length]! := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hh
  have hfi : findIdxPure (fun x ↦ x == h) cyc = idx := by
    refine findIdxPure_eq_of_unique hidx (by simp [hget]) fun j hj hpj ↦ ?_
    simp only [beq_iff_eq] at hpj
    exact (List.Nodup.getElem_inj_iff hnd).1 (hpj.trans hget.symm)
  refine ⟨idx, hidx, by rw [getElem!_pos cyc idx hidx, hget], ?_⟩
  simp only [findNextInCycleM, eval_bind, eval_findIdxM, eval_pure, hfi]

/-- Rotate clockwise around vertex `v = (D.hedges[hCur]!).origPt` through upper-tangent faces
(`s < 0`) until entering the next face crossed by `ld` (`s(dst) > 0`). -/
def rotateAroundVertexM {R : Type} [Inhabited R] (D : LineArrDCEL R) (ld : LineData R)
    (hCur : ℕ) : ℕ → GeomM R ℕ
  | 0 => pure 0
  | fuel + 1 => do
    gTick
    match (D.hedges[hCur]!).twin with
    | none => pure 0
    | some hTwin =>
      let g := (D.hedges[hTwin]!).face
      let cyc := D.faces[g]!
      let hNext ← findNextInCycleM cyc hTwin
      let eNext := D.hedges[hNext]!
      let sd ← evalLineM ld eNext.dstX eNext.dstY
      let cd ← signCodeM sd
      if cd == .pos then pure g
      else rotateAroundVertexM D ld hNext fuel

/-- Predicate stating that `D` agrees byte-for-byte with `D₀` on face `g` and all its half-edges. -/
@[expose] def AgreesOnFace (D₀ D : LineArrDCEL ℝ) (g : ℕ) : Prop :=
  D.faces[g]! = D₀.faces[g]! ∧ ∀ h ∈ D₀.faces[g]!, D.hedges[h]! = D₀.hedges[h]!

/-- Cotangent coordinate `cot(p - v)` in the `{s < 0}` half-plane above `ℓ` at `v ∈ ℓ`. -/
@[expose] noncomputable def cotVal (ℓ : NonVerticalLine) (v p : Pt) : ℝ :=
  (p 0 - v 0) / (-ℓ.toLine2D.eval p)

private theorem corner_upper_tangent_neg {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {g : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D g σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {idx : ℕ} (hidx : idx < (D.faces[g]!).length)
    (hv : (Ls[k]).toLine2D.eval (D.hedges[(D.faces[g]!)[idx]]!).dstPt = 0)
    (hu : (Ls[k]).toLine2D.eval (D.hedges[(D.faces[g]!)[idx]]!).origPt < 0)
    (hw : (Ls[k]).toLine2D.eval
      (D.hedges[(D.faces[g]!)[(idx + 1) % (D.faces[g]!).length]!]!).dstPt < 0) :
    ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → (Ls[k]).toLine2D.eval q < 0 := by
  set cyc := D.faces[g]!
  set hIn := cyc[idx]
  set nxt := (idx + 1) % cyc.length
  have hnxt_lt : nxt < cyc.length := Nat.mod_lt _ (by omega)
  set hOut := cyc[nxt]!
  have hOut_mem : hOut ∈ cyc := by
    dsimp only [hOut]; rw [getElem!_pos cyc nxt hnxt_lt]; exact List.getElem_mem hnxt_lt
  set u := (D.hedges[hIn]!).origPt
  set v := (D.hedges[hIn]!).dstPt
  set w := (D.hedges[hOut]!).dstPt
  have hv_eq : (D.hedges[hOut]!).origPt = v := (hfv.cyc_chain idx hidx).symm
  have hdet_pos : 0 < det2 (w - v) (u - v) :=
    face_corner_det_pos hfv (Nat.le_of_lt hk) hnodup hB hidx
  intro q hq
  have hccw1 : 0 < det2 (q - v) (u - v) := by
    have h1 := hfv.edge_ccw hIn (List.getElem_mem hidx) q hq
    have hid : det2 (v - u) (q - u) = det2 (q - v) (u - v) := by
      simp only [det2_coords, PiLp.sub_apply]; ring
    linarith
  have hccw2 : 0 < det2 (w - v) (q - v) := by
    have h1 := hfv.edge_ccw hOut hOut_mem q hq
    rwa [hv_eq] at h1
  have hcramer : det2 (w - v) (u - v) * (Ls[k]).toLine2D.eval q =
      det2 (q - v) (u - v) * (Ls[k]).toLine2D.eval w +
      det2 (w - v) (q - v) * (Ls[k]).toLine2D.eval u := by
    have hv_b : (Ls[k]).intercept = v 1 - (Ls[k]).slope * v 0 := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hv; linarith
    simp only [det2_coords, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      NonVerticalLine.toLine2D_c, Line2D.eval_coords, PiLp.sub_apply, hv_b]; ring
  nlinarith

private theorem corner_stop_enters_open {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {g : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D g σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {idx : ℕ} (hidx : idx < (D.faces[g]!).length)
    (hv : (Ls[k]).toLine2D.eval (D.hedges[(D.faces[g]!)[idx]]!).dstPt = 0)
    (hu : (Ls[k]).toLine2D.eval (D.hedges[(D.faces[g]!)[idx]]!).origPt < 0)
    (hw : 0 < (Ls[k]).toLine2D.eval
      (D.hedges[(D.faces[g]!)[(idx + 1) % (D.faces[g]!).length]!]!).dstPt) :
    let v := (D.hedges[(D.faces[g]!)[idx]]!).dstPt
    ∃ qNext : Pt, cellOpen Ls k D.xm D.ym σ qNext ∧
      (Ls[k]).toLine2D.eval qNext = 0 ∧ v 0 < qNext 0 := by
  intro v
  set cyc := D.faces[g]!
  set hIn := cyc[idx]
  set nxt := (idx + 1) % cyc.length
  have hnxt_lt : nxt < cyc.length := Nat.mod_lt _ (by omega)
  set hOut := cyc[nxt]!
  have hOut_mem : hOut ∈ cyc := by
    dsimp only [hOut]; rw [getElem!_pos cyc nxt hnxt_lt]; exact List.getElem_mem hnxt_lt
  set u := (D.hedges[hIn]!).origPt
  set w := (D.hedges[hOut]!).dstPt
  have hv_eq : (D.hedges[hOut]!).origPt = v := (hfv.cyc_chain idx hidx).symm
  have hdet_pos : 0 < det2 (w - v) (u - v) :=
    face_corner_det_pos hfv (Nat.le_of_lt hk) hnodup hB hidx
  obtain ⟨hα, hβ, hcomb⟩ := cw_vertex_stop_enters Ls[k] v u w hv hu hw hdet_pos
  set α := (-(Ls[k]).toLine2D.eval u) / det2 (w - v) (u - v)
  set β := ((Ls[k]).toLine2D.eval w) / det2 (w - v) (u - v)
  set dir : Pt := mkPt 1 (Ls[k]).slope
  have hdir_eval : ∀ ℓ : Line2D, ∀ δ : ℝ, ℓ.eval (v + δ • dir) =
      ℓ.eval v + δ * (α * (ℓ.eval w - ℓ.eval v) + β * (ℓ.eval u - ℓ.eval v)) := by
    intro ℓ δ
    have h0 := congrArg (fun p : Pt ↦ p 0) hcomb
    have h1 := congrArg (fun p : Pt ↦ p 1) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir, ← h0,
      ← h1]; ring
  have hv_cl : cellClosed Ls k D.xm D.ym σ v := (hfv.edge_geom hIn (List.getElem_mem hidx)).2.2.2.2
  have hu_cl : cellClosed Ls k D.xm D.ym σ u := (hfv.edge_geom hIn (List.getElem_mem hidx)).2.2.2.1
  have hw_cl : cellClosed Ls k D.xm D.ym σ w := (hfv.edge_geom hOut hOut_mem).2.2.2.2
  have hzero_strict : ∀ s' : EdgeSupport, ValidSupport k s' →
      (s'.toLine Ls D.xm D.ym).eval v = 0 →
      (suppSign σ s' = true → 0 < α * (s'.toLine Ls D.xm D.ym).eval w +
        β * (s'.toLine Ls D.xm D.ym).eval u) ∧
      (suppSign σ s' = false → α * (s'.toLine Ls D.xm D.ym).eval w +
        β * (s'.toLine Ls D.xm D.ym).eval u < 0) := by
    intro s' hs' hv0
    have hu_s := hu_cl s' hs'
    have hw_s := hw_cl s' hs'
    have hnot_both :
        ¬((s'.toLine Ls D.xm D.ym).eval u = 0 ∧ (s'.toLine Ls D.xm D.ym).eval w = 0) := by
      rintro ⟨hu0, hw0⟩
      set ℓ := s'.toLine Ls D.xm D.ym
      have hne0 : ℓ.a ≠ 0 ∨ ℓ.b ≠ 0 := by
        cases s' with
        | boxLeft => left; simp [ℓ]
        | boxRight => left; simp [ℓ]
        | boxBottom => right; simp [ℓ]
        | boxTop => right; simp [ℓ]
        | arrLine i => right; simp [ℓ]
      simp only [Line2D.eval_coords] at hv0 hu0 hw0
      have h1 : ℓ.a * (w 0 - v 0) + ℓ.b * (w 1 - v 1) = 0 := by linarith
      have h2 : ℓ.a * (u 0 - v 0) + ℓ.b * (u 1 - v 1) = 0 := by linarith
      rcases hne0 with ha | hb
      · have : ℓ.a * det2 (w - v) (u - v) = 0 := by
          simp only [det2_coords, PiLp.sub_apply]
          calc ℓ.a * ((w 0 - v 0) * (u 1 - v 1) - (w 1 - v 1) * (u 0 - v 0))
              = (ℓ.a * (w 0 - v 0) + ℓ.b * (w 1 - v 1)) * (u 1 - v 1) -
                (ℓ.a * (u 0 - v 0) + ℓ.b * (u 1 - v 1)) * (w 1 - v 1) := by ring
            _ = 0 := by rw [h1, h2]; ring
        have := (mul_eq_zero.1 this).resolve_left ha; linarith
      · have : ℓ.b * det2 (w - v) (u - v) = 0 := by
          simp only [det2_coords, PiLp.sub_apply]
          calc ℓ.b * ((w 0 - v 0) * (u 1 - v 1) - (w 1 - v 1) * (u 0 - v 0))
              = (w 0 - v 0) * (ℓ.a * (u 0 - v 0) + ℓ.b * (u 1 - v 1)) -
                (u 0 - v 0) * (ℓ.a * (w 0 - v 0) + ℓ.b * (w 1 - v 1)) := by ring
            _ = 0 := by rw [h1, h2]; ring
        have := (mul_eq_zero.1 this).resolve_left hb; linarith
    constructor <;> intro hb
    · simp only [lineSatClosed_iff_eval, hb, ↓reduceIte] at hu_s hw_s
      by_contra hle
      have hu0 : (s'.toLine Ls D.xm D.ym).eval u = 0 := by nlinarith
      have hw0 : (s'.toLine Ls D.xm D.ym).eval w = 0 := by nlinarith
      exact hnot_both ⟨hu0, hw0⟩
    · simp only [lineSatClosed_iff_eval, hb, Bool.false_eq_true, ↓reduceIte] at hu_s hw_s
      by_contra hge
      have hu0 : (s'.toLine Ls D.xm D.ym).eval u = 0 := by nlinarith
      have hw0 : (s'.toLine Ls D.xm D.ym).eval w = 0 := by nlinarith
      exact hnot_both ⟨hu0, hw0⟩
  -- Pick `δ > 0` small enough for all `ValidSupport k s'`.
  let allS : List EdgeSupport :=
    [.boxLeft, .boxRight, .boxBottom, .boxTop] ++ (List.range k).map EdgeSupport.arrLine
  have hallS_cov : ∀ s' : EdgeSupport, ValidSupport k s' → s' ∈ allS := by
    intro s' hs'
    cases s' with
    | boxLeft => simp [allS]
    | boxRight => simp [allS]
    | boxBottom => simp [allS]
    | boxTop => simp [allS]
    | arrLine j =>
      simp only [allS, List.mem_append, List.mem_map, List.mem_range]; right; exact ⟨j, hs', rfl⟩
  have haux : ∀ L : List EdgeSupport, (∀ s' ∈ L, ValidSupport k s') →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ L, ∀ t : ℝ, 0 < t → t ≤ δ →
        lineSat (suppSign σ s') (s'.toLine Ls D.xm D.ym) (v + t • dir) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨1, one_pos, fun _ h ↦ by cases h⟩
    | cons s' tl ih =>
      intro hvalid
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih fun x hx ↦ hvalid x (List.mem_cons_of_mem s' hx)
      have hs'_v := hvalid s' List.mem_cons_self
      set ℓ := s'.toLine Ls D.xm D.ym
      by_cases hv0 : ℓ.eval v = 0
      · refine ⟨δ₁, hδ₁_pos, fun x hx t ht0 htδ ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hmem
        · rw [lineSat_iff_eval, hdir_eval, hv0, zero_add, sub_zero, sub_zero]
          cases hb : suppSign σ x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact mul_neg_of_pos_of_neg ht0 ((hzero_strict x hs'_v hv0).2 hb)
          · simp only [↓reduceIte]
            exact mul_pos ht0 ((hzero_strict x hs'_v hv0).1 hb)
        · exact hδ₁ x hmem t ht0 htδ
      · set sl := α * (ℓ.eval w - ℓ.eval v) + β * (ℓ.eval u - ℓ.eval v)
        set δ₂ := |ℓ.eval v| / (2 * (|sl| + 1))
        have hδ₂_pos : 0 < δ₂ := div_pos (abs_pos.2 hv0) (by positivity)
        set δ := min δ₁ δ₂
        have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
        refine ⟨δ, hδ_pos, fun x hx t ht0 htδ ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hmem
        · have hv_cl_s := hv_cl x hs'_v
          have hstep : |t * sl| < |ℓ.eval v| := by
            have h1 : t ≤ δ₂ := htδ.trans (min_le_right _ _)
            have hd : 0 < 2 * (|sl| + 1) := by positivity
            calc |t * sl| = t * |sl| := by rw [abs_mul, abs_of_pos ht0]
              _ ≤ δ₂ * |sl| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ < δ₂ * (2 * (|sl| + 1)) :=
                mul_lt_mul_of_pos_left (by linarith [abs_nonneg sl]) hδ₂_pos
              _ = |ℓ.eval v| := div_mul_cancel₀ _ hd.ne'
          have ⟨hl1, hl2⟩ := abs_lt.1 hstep
          rw [lineSat_iff_eval, hdir_eval]; rw [lineSatClosed_iff_eval] at hv_cl_s
          split_ifs at hv_cl_s ⊢
          · have hpos : 0 < ℓ.eval v := lt_of_le_of_ne hv_cl_s (Ne.symm hv0)
            rw [abs_of_pos hpos] at hl1; dsimp only [sl] at hl1; linarith
          · have hneg : ℓ.eval v < 0 := lt_of_le_of_ne hv_cl_s hv0
            rw [abs_of_neg hneg] at hl2; dsimp only [sl] at hl2; linarith
        · exact hδ₁ x hmem t ht0 (htδ.trans (min_le_left _ _))
  obtain ⟨δ, hδ_pos, hδ⟩ := haux allS fun s' hs' ↦ by
    simp only [allS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hs'
    rcases hs' with (rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hj
  refine ⟨v + δ • dir, fun s' hs' ↦ hδ s' (hallS_cov s' hs') δ hδ_pos le_rfl, ?_, ?_⟩
  · have hev : (Ls[k]).toLine2D.eval (v + δ • dir) = (Ls[k]).toLine2D.eval v +
        δ * ((Ls[k]).toLine2D.a * dir 0 + (Ls[k]).toLine2D.b * dir 1) := by
      simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hev, hv]; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      dir, mkPt_zero, mkPt_one]; ring
  · simp only [dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith

private theorem length_le_of_nodup_lt {xs : List ℕ} {n : ℕ} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  have hsub : xs.toFinset ⊆ Finset.range n := by
    intro x hx; exact Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

/-- Core inductive theorem for `rotateAroundVertexM` on a valid DCEL `D₀`. -/
private theorem rotateAroundVertexM_aux {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D₀ faceSign) (hk : k < Ls.length) {v : Pt}
    (hv_on : (Ls[k]).toLine2D.eval v = 0)
    (hv_box : -D₀.xm < v 0 ∧ v 0 < D₀.xm ∧ -D₀.ym < v 1 ∧ v 1 < D₀.ym) :
    ∀ (fuel : ℕ) (hCur : ℕ) (fCur : ℕ) (visited : List ℕ),
      fCur < D₀.faces.size → hCur ∈ D₀.faces[fCur]! →
      (D₀.hedges[hCur]!).origPt = v →
      (Ls[k]).toLine2D.eval (D₀.hedges[hCur]!).dstPt < 0 →
      visited.Nodup →
      (∀ g ∈ visited, g < D₀.faces.size ∧
        ∃ hOut ∈ D₀.faces[g]!, (D₀.hedges[hOut]!).origPt = v ∧
          (Ls[k]).toLine2D.eval (D₀.hedges[hOut]!).dstPt < 0 ∧
          cotVal Ls[k] v (D₀.hedges[hOut]!).dstPt ≤
            cotVal Ls[k] v (D₀.hedges[hCur]!).dstPt) →
      D₀.faces.size - visited.length ≤ fuel →
      ∃ (upper : List ℕ) (fNext : ℕ),
        (rotateAroundVertexM D₀ (Ls[k]).toData hCur fuel).eval realGeomOracle = fNext ∧
        (rotateAroundVertexM D₀ (Ls[k]).toData hCur fuel).countQueries realGeomOracle ≤
          ((upper ++ [fNext]).map fun g ↦ (D₀.faces[g]!).length + 7).sum ∧
        upper.Nodup ∧ (∀ g ∈ upper, g ∉ visited) ∧
        (∀ g ∈ upper, g < D₀.faces.size ∧
          (∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign g) q → (Ls[k]).toLine2D.eval q < 0) ∧
          cellClosed Ls k D₀.xm D₀.ym (faceSign g) v) ∧
        fNext < D₀.faces.size ∧
        (∃ qNext : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign fNext) qNext ∧
          (Ls[k]).toLine2D.eval qNext = 0 ∧ v 0 < qNext 0) ∧
        (∃ hInN ∈ D₀.faces[fNext]!, (D₀.hedges[hInN]!).origPt = v ∧
          0 < (Ls[k]).toLine2D.eval (D₀.hedges[hInN]!).dstPt) ∧
        (∀ D : LineArrDCEL ℝ,
          (D.hedges[hCur]!).twin = (D₀.hedges[hCur]!).twin →
          (∀ g ∈ upper ++ [fNext], AgreesOnFace D₀ D g) →
          (rotateAroundVertexM D (Ls[k]).toData hCur fuel).eval realGeomOracle = fNext ∧
          (rotateAroundVertexM D (Ls[k]).toData hCur fuel).countQueries realGeomOracle =
            (rotateAroundVertexM D₀ (Ls[k]).toData hCur fuel).countQueries realGeomOracle) := by
  intro fuel
  induction fuel with
  | zero =>
    intro hCur fCur visited hfCur hhCur horig hdst hnd hvis hfuel
    -- `g := hTwin.face` is `< D₀.faces.size` and `∉ visited`, contradicting `faces.size ≤ len`.
    have hfvCur := hV.face_valid fCur hfCur
    obtain ⟨i, hi, hsupp⟩ := edge_through_interior_pt_arrLine hfvCur hhCur
      (horig ▸ (hfvCur.edge_geom hCur hhCur).2.1) hv_box.1 hv_box.2.1 hv_box.2.2.1 hv_box.2.2.2
    have hts := hV.twin_symm fCur hfCur hCur hhCur
    rw [hsupp] at hts
    obtain ⟨hTwin, _, _, hg_lt, htw_mem, _, htw_orig, htw_dst, _, _, _, _⟩ := hts
    set g := (D₀.hedges[hTwin]!).face
    have hfvG := hV.face_valid g hg_lt
    have hg_not_vis : g ∉ visited := by
      intro hmem
      obtain ⟨_, hOut, hOut_mem, hOut_orig, hOut_dst_neg, hOut_cot⟩ := hvis g hmem
      have hndG : (D₀.faces[g]!).Nodup := List.Nodup.of_map _ hfvG.supp_nodup
      obtain ⟨idx, hidx, hget_tw, _⟩ := eval_findNextInCycleM_spec hndG htw_mem
      set nxt := (idx + 1) % (D₀.faces[g]!).length
      have hnxt_lt : nxt < (D₀.faces[g]!).length := Nat.mod_lt _ (by omega)
      set hNext := (D₀.faces[g]!)[nxt]!
      have hNext_mem : hNext ∈ D₀.faces[g]! := by
        dsimp only [hNext]; rw [getElem!_pos _ nxt hnxt_lt]; exact List.getElem_mem hnxt_lt
      have hch := hfvG.cyc_chain idx hidx
      rw [getElem!_pos _ idx hidx] at hget_tw
      rw [hget_tw] at hch
      have hNext_orig : (D₀.hedges[hNext]!).origPt = v := by rw [← hch, htw_dst, horig]
      -- `hOut = hNext` because `origPt` is `Nodup` on `D₀.faces[g]!`!
      have heq_h : hOut = hNext := by
        obtain ⟨j1, hj1, rfl⟩ := List.mem_iff_getElem.1 hOut_mem
        obtain ⟨j2, hj2, hget2⟩ := List.mem_iff_getElem.1 hNext_mem
        rw [← hget2] at hNext_orig ⊢
        have hnd_orig := face_origPt_nodup hfvG
        have h1 : ((D₀.faces[g]!).map fun x ↦ (D₀.hedges[x]!).origPt)[j1]'(by simpa using hj1) =
            ((D₀.faces[g]!).map fun x ↦ (D₀.hedges[x]!).origPt)[j2]'(by simpa using hj2) := by
          simpa using hOut_orig.trans hNext_orig.symm
        have hj_eq := (List.Nodup.getElem_inj_iff hnd_orig).1 h1
        subst hj_eq; rfl
      subst heq_h
      have hdet := face_corner_det_pos hfvG (Nat.le_of_lt hk) hV.hnodup hV.hbbox hidx
      dsimp only at hdet; rw [hget_tw, htw_orig, htw_dst, horig] at hdet
      have hlt_cot := cw_vertex_cot_strictMono Ls[k] v (D₀.hedges[hCur]!).dstPt
        (D₀.hedges[hNext]!).dstPt hv_on hdst hOut_dst_neg hdet
      dsimp only [cotVal] at hOut_cot; linarith
    have hlen_le := length_le_of_nodup_lt (List.nodup_cons.2 ⟨hg_not_vis, hnd⟩) fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hm
      · exact hg_lt
      · exact (hvis x hm).1
    simp only [List.length_cons] at hlen_le; omega
  | succ fuel ih =>
    intro hCur fCur visited hfCur hhCur horig hdst hnd hvis hfuel
    have hfvCur := hV.face_valid fCur hfCur
    obtain ⟨i, hi, hsupp⟩ := edge_through_interior_pt_arrLine hfvCur hhCur
      (horig ▸ (hfvCur.edge_geom hCur hhCur).2.1) hv_box.1 hv_box.2.1 hv_box.2.2.1 hv_box.2.2.2
    have hts := hV.twin_symm fCur hfCur hCur hhCur
    rw [hsupp] at hts
    obtain ⟨hTwin, htw_eq, _, hg_lt, htw_mem, _, htw_orig, htw_dst, _, _, _, _⟩ := hts
    set g := (D₀.hedges[hTwin]!).face
    have hfvG := hV.face_valid g hg_lt
    have hndG : (D₀.faces[g]!).Nodup := List.Nodup.of_map _ hfvG.supp_nodup
    obtain ⟨idx, hidx, hget_tw_bang, hnext_eval⟩ := eval_findNextInCycleM_spec hndG htw_mem
    have hget_tw : (D₀.faces[g]!)[idx] = hTwin := by
      rwa [getElem!_pos _ idx hidx] at hget_tw_bang
    set nxt := (idx + 1) % (D₀.faces[g]!).length
    have hnxt_lt : nxt < (D₀.faces[g]!).length := Nat.mod_lt _ (by omega)
    set hNext := (D₀.faces[g]!)[nxt]!
    have hNext_mem : hNext ∈ D₀.faces[g]! := by
      dsimp only [hNext]; rw [getElem!_pos _ nxt hnxt_lt]; exact List.getElem_mem hnxt_lt
    have hNext_orig : (D₀.hedges[hNext]!).origPt = v := by
      have hch := hfvG.cyc_chain idx hidx
      rw [hget_tw, htw_dst, horig] at hch; exact hch.symm
    have hsd_ne0 : (Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt ≠ 0 := fun h0 ↦
      face_edge_not_both_zero hfvG hk hV.hnodup hV.hbbox hNext_mem ⟨hNext_orig.symm ▸ hv_on, h0⟩
    have hdet := face_corner_det_pos hfvG (Nat.le_of_lt hk) hV.hnodup hV.hbbox hidx
    dsimp only at hdet; rw [hget_tw, htw_orig, htw_dst, horig] at hdet
    -- Unfold one step of `rotateAroundVertexM` on `D₀`.
    have hnext_ev' : (findNextInCycleM (R := ℝ) (D₀.faces[(D₀.hedges[hTwin]!).face]!) hTwin).eval
        realGeomOracle = hNext := hnext_eval
    have hstep_eval : (rotateAroundVertexM D₀ (Ls[k]).toData hCur (fuel + 1)).eval realGeomOracle =
        if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval realGeomOracle ==
            .pos) then g
        else (rotateAroundVertexM D₀ (Ls[k]).toData hNext fuel).eval realGeomOracle := by
      simp only [rotateAroundVertexM, htw_eq, eval_bind, hnext_ev', eval_evalLineM]
      change (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
          realGeomOracle == .pos) then pure g
        else rotateAroundVertexM D₀ (Ls[k]).toData hNext fuel).eval realGeomOracle = _
      split_ifs <;> simp [eval_pure]
    have hstep_q : (rotateAroundVertexM D₀ (Ls[k]).toData hCur (fuel + 1)).countQueries
          realGeomOracle ≤
        (D₀.faces[g]!).length + 7 +
        if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval realGeomOracle ==
            .pos) then 0
        else (rotateAroundVertexM D₀ (Ls[k]).toData hNext fuel).countQueries realGeomOracle := by
      have hq1 := countQueries_findNextInCycleM_le (D₀.faces[g]!) hTwin
      have hq2 := countQueries_evalLineM_le (Ls[k]).toData (D₀.hedges[hNext]!).dstX
        (D₀.hedges[hNext]!).dstY
      have hq3 := countQueries_signCodeM_le ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)
      simp only [rotateAroundVertexM, htw_eq, countQueries_bind, countQueries_gTick,
        hnext_ev', eval_evalLineM]
      change 1 + ((findNextInCycleM (R := ℝ) (D₀.faces[g]!) hTwin).countQueries realGeomOracle +
        ((evalLineM (Ls[k]).toData (D₀.hedges[hNext]!).dstX (D₀.hedges[hNext]!).dstY).countQueries
            realGeomOracle +
          ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).countQueries
              realGeomOracle +
            (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
                realGeomOracle == .pos) then pure g
              else rotateAroundVertexM D₀ (Ls[k]).toData hNext fuel).countQueries
                realGeomOracle))) ≤ _
      split_ifs
      · simp only [countQueries_pure]; omega
      · omega
    by_cases hpos : 0 < (Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt
    · have hcd : ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
          realGeomOracle == .pos) = true := by
        simp only [beq_iff_eq, eval_signCodeM_pos]; exact hpos
      have hqNext := corner_stop_enters_open hfvG hk hV.hnodup hV.hbbox hidx
        (by rw [hget_tw, htw_dst, horig]; exact hv_on)
        (by rw [hget_tw, htw_orig]; exact hdst) hpos
      dsimp only at hqNext; rw [hget_tw, htw_dst, horig] at hqNext
      refine ⟨[], g, by rw [hstep_eval, hcd]; rfl, by rw [hcd] at hstep_q; simpa using hstep_q,
        List.nodup_nil, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), hg_lt, hqNext,
        ⟨hNext, hNext_mem, hNext_orig, hpos⟩, ?_⟩
      intro D htw_D hag
      have hag_g := hag g (by simp)
      have he_tw : D.hedges[hTwin]! = D₀.hedges[hTwin]! := hag_g.2 hTwin htw_mem
      have hag_g1 : D.faces[(D₀.hedges[hTwin]!).face]! = D₀.faces[(D₀.hedges[hTwin]!).face]! :=
        hag_g.1
      have he_nxt : D.hedges[hNext]! = D₀.hedges[hNext]! := hag_g.2 hNext hNext_mem
      constructor
      · simp only [rotateAroundVertexM, htw_D, htw_eq, he_tw, hag_g1, eval_bind, hnext_ev',
          he_nxt, eval_evalLineM]
        change (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
            realGeomOracle == .pos) then pure g
          else rotateAroundVertexM D (Ls[k]).toData hNext fuel).eval realGeomOracle = g
        simp only [hcd, ↓reduceIte]; simp
      · simp only [rotateAroundVertexM, htw_D, htw_eq, he_tw, hag_g1, countQueries_bind,
          hnext_ev', he_nxt, eval_evalLineM]
        change (gTick (R := ℝ)).countQueries realGeomOracle +
          ((findNextInCycleM (R := ℝ) (D₀.faces[g]!) hTwin).countQueries realGeomOracle +
            ((evalLineM (Ls[k]).toData (D₀.hedges[hNext]!).dstX
                (D₀.hedges[hNext]!).dstY).countQueries realGeomOracle +
              ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).countQueries
                  realGeomOracle +
                (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
                    realGeomOracle == .pos) then pure g
                  else rotateAroundVertexM D (Ls[k]).toData hNext fuel).countQueries
                    realGeomOracle))) =
          (gTick (R := ℝ)).countQueries realGeomOracle +
          ((findNextInCycleM (R := ℝ) (D₀.faces[g]!) hTwin).countQueries realGeomOracle +
            ((evalLineM (Ls[k]).toData (D₀.hedges[hNext]!).dstX
                (D₀.hedges[hNext]!).dstY).countQueries realGeomOracle +
              ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).countQueries
                  realGeomOracle +
                (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
                    realGeomOracle == .pos) then pure g
                  else rotateAroundVertexM D₀ (Ls[k]).toData hNext fuel).countQueries
                    realGeomOracle)))
        simp only [hcd, ↓reduceIte]
    · have hneg : (Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt < 0 :=
        lt_of_le_of_ne (not_lt.1 hpos) hsd_ne0
      have hcd : ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
          realGeomOracle == .pos) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, eval_signCodeM_pos]; exact hpos
      have hlt_cot := cw_vertex_cot_strictMono Ls[k] v (D₀.hedges[hCur]!).dstPt
        (D₀.hedges[hNext]!).dstPt hv_on hdst hneg hdet
      have hg_not_vis : g ∉ visited := by
        intro hmem
        obtain ⟨_, hOut, hOut_mem, hOut_orig, _, hOut_cot⟩ := hvis g hmem
        have heq_h : hOut = hNext := by
          obtain ⟨j1, hj1, rfl⟩ := List.mem_iff_getElem.1 hOut_mem
          obtain ⟨j2, hj2, hget2⟩ := List.mem_iff_getElem.1 hNext_mem
          rw [← hget2] at hNext_orig ⊢
          have hnd_orig := face_origPt_nodup hfvG
          have h1 : ((D₀.faces[g]!).map fun x ↦ (D₀.hedges[x]!).origPt)[j1]'(by simpa using hj1) =
              ((D₀.faces[g]!).map fun x ↦ (D₀.hedges[x]!).origPt)[j2]'(by simpa using hj2) := by
            simpa using hOut_orig.trans hNext_orig.symm
          have hj_eq := (List.Nodup.getElem_inj_iff hnd_orig).1 h1
          subst hj_eq; rfl
        subst heq_h; dsimp only [cotVal] at hOut_cot; linarith
      have hg_neg : ∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign g) q →
          (Ls[k]).toLine2D.eval q < 0 :=
        corner_upper_tangent_neg hfvG hk hV.hnodup hV.hbbox hidx
          (by rw [hget_tw, htw_dst, horig]; exact hv_on)
          (by rw [hget_tw, htw_orig]; exact hdst) hneg
      have hg_cl_v : cellClosed Ls k D₀.xm D₀.ym (faceSign g) v := by
        rw [← hNext_orig]; exact (hfvG.edge_geom hNext hNext_mem).2.2.2.1
      have hvis' : ∀ g' ∈ g :: visited, g' < D₀.faces.size ∧
          ∃ hOut ∈ D₀.faces[g']!, (D₀.hedges[hOut]!).origPt = v ∧
            (Ls[k]).toLine2D.eval (D₀.hedges[hOut]!).dstPt < 0 ∧
            cotVal Ls[k] v (D₀.hedges[hOut]!).dstPt ≤
              cotVal Ls[k] v (D₀.hedges[hNext]!).dstPt := by
        intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hmem
        · exact ⟨hg_lt, hNext, hNext_mem, hNext_orig, hneg, le_rfl⟩
        · obtain ⟨hlt, hOut, hm, ho, hd, hc⟩ := hvis g' hmem
          exact ⟨hlt, hOut, hm, ho, hd, hc.trans hlt_cot.le⟩
      have hlen_lt : visited.length < D₀.faces.size := by
        have hle := length_le_of_nodup_lt (List.nodup_cons.2 ⟨hg_not_vis, hnd⟩) fun x hx ↦
          (hvis' x hx).1
        simp only [List.length_cons] at hle; omega
      obtain ⟨upper, fNext, hrec_ev, hrec_q, hup_nd, hup_disj, hup_spec, hfNext_lt, hqNext,
          hfNext_ent, hcong⟩ :=
        ih hNext g (g :: visited) hg_lt hNext_mem hNext_orig hneg
          (List.nodup_cons.2 ⟨hg_not_vis, hnd⟩) hvis' (by simp; omega)
      refine ⟨g :: upper, fNext, by rw [hstep_eval, hcd]; simpa using hrec_ev,
        ?_, List.nodup_cons.2 ⟨fun hm ↦ hup_disj g hm List.mem_cons_self, hup_nd⟩,
        fun x hx ↦ by
          rcases List.mem_cons.1 hx with rfl | hm
          · exact hg_not_vis
          · exact fun h ↦ hup_disj x hm (List.mem_cons_of_mem g h),
        fun x hx ↦ by
          rcases List.mem_cons.1 hx with rfl | hm
          · exact ⟨hg_lt, hg_neg, hg_cl_v⟩
          · exact hup_spec x hm,
        hfNext_lt, hqNext, hfNext_ent, ?_⟩
      · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hstep_q
        simp only [List.cons_append, List.map_cons, List.sum_cons]
        omega
      · intro D htw_D hag
        have hag_g := hag g (by simp)
        have he_tw : D.hedges[hTwin]! = D₀.hedges[hTwin]! := hag_g.2 hTwin htw_mem
        have hag_g1 : D.faces[(D₀.hedges[hTwin]!).face]! = D₀.faces[(D₀.hedges[hTwin]!).face]! :=
          hag_g.1
        have he_nxt : D.hedges[hNext]! = D₀.hedges[hNext]! := hag_g.2 hNext hNext_mem
        have hnext_ev' : (findNextInCycleM (R := ℝ) (D₀.faces[(D₀.hedges[hTwin]!).face]!)
            hTwin).eval realGeomOracle = hNext := hnext_eval
        have ⟨hce, hcq⟩ := hcong D (by rw [he_nxt]) fun x hx ↦ hag x (List.mem_cons_of_mem g hx)
        constructor
        · simp only [rotateAroundVertexM, htw_D, htw_eq, he_tw, hag_g1, eval_bind, hnext_ev',
            he_nxt, eval_evalLineM]
          change (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
              realGeomOracle == .pos) then pure g
            else rotateAroundVertexM D (Ls[k]).toData hNext fuel).eval realGeomOracle = fNext
          simp only [hcd, Bool.false_eq_true, ↓reduceIte, hce]
        · simp only [rotateAroundVertexM, htw_D, htw_eq, he_tw, hag_g1, countQueries_bind,
            hnext_ev', he_nxt, eval_evalLineM]
          change (gTick (R := ℝ)).countQueries realGeomOracle +
            ((findNextInCycleM (R := ℝ) (D₀.faces[g]!) hTwin).countQueries realGeomOracle +
              ((evalLineM (Ls[k]).toData (D₀.hedges[hNext]!).dstX
                  (D₀.hedges[hNext]!).dstY).countQueries realGeomOracle +
                ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).countQueries
                    realGeomOracle +
                  (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
                      realGeomOracle == .pos) then pure g
                    else rotateAroundVertexM D (Ls[k]).toData hNext fuel).countQueries
                      realGeomOracle))) =
            (gTick (R := ℝ)).countQueries realGeomOracle +
            ((findNextInCycleM (R := ℝ) (D₀.faces[g]!) hTwin).countQueries realGeomOracle +
              ((evalLineM (Ls[k]).toData (D₀.hedges[hNext]!).dstX
                  (D₀.hedges[hNext]!).dstY).countQueries realGeomOracle +
                ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).countQueries
                    realGeomOracle +
                  (if ((signCodeM ((Ls[k]).toLine2D.eval (D₀.hedges[hNext]!).dstPt)).eval
                      realGeomOracle == .pos) then pure g
                    else rotateAroundVertexM D₀ (Ls[k]).toData hNext fuel).countQueries
                      realGeomOracle)))
          simp only [hcd, Bool.false_eq_true, ↓reduceIte, hcq]

/-- **Complete specification of `rotateAroundVertexM`**: when `Ls[k]` exits face `f` at vertex
`v = (D₀.hedges[hOut]!).origPt` (`s v = 0`, `s(dst) < 0`), rotating clockwise around `v` with
`D₀.faces.size ≤ fuel` visits a duplicate-free list `upper` of upper-tangent unsplit faces
(`cellOpen g ⊆ {s < 0}`, `v ∈ cellClosed g`), stops at the next crossed face `fNext` with a
strictly advancing witness `qNext ∈ cellOpen fNext ∩ Ls[k]` (`v 0 < qNext 0`), uses at most
`∑_{g ∈ upper ++ [fNext]} (deg(g) + 7)` queries, and behaves identically on any partially-split
DCEL `D` agreeing with `D₀` on `hOut.twin` and on every face in `upper ++ [fNext]`. -/
theorem eval_rotateAroundVertexM {Ls : List NonVerticalLine} {k : ℕ}
    {D₀ : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D₀ faceSign) (hk : k < Ls.length)
    {f : ℕ} (hf : f < D₀.faces.size) {hOut : ℕ} (hOut_mem : hOut ∈ D₀.faces[f]!)
    (hv_on : (Ls[k]).toLine2D.eval (D₀.hedges[hOut]!).origPt = 0)
    (hd_neg : (Ls[k]).toLine2D.eval (D₀.hedges[hOut]!).dstPt < 0)
    {fuel : ℕ} (hfuel : D₀.faces.size ≤ fuel) :
    let v := (D₀.hedges[hOut]!).origPt
    ∃ (upper : List ℕ) (fNext : ℕ),
      (rotateAroundVertexM D₀ (Ls[k]).toData hOut fuel).eval realGeomOracle = fNext ∧
      (rotateAroundVertexM D₀ (Ls[k]).toData hOut fuel).countQueries realGeomOracle ≤
        ((upper ++ [fNext]).map fun g ↦ (D₀.faces[g]!).length + 7).sum ∧
      upper.Nodup ∧
      (∀ g ∈ upper, g < D₀.faces.size ∧
        (∀ q : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign g) q → (Ls[k]).toLine2D.eval q < 0) ∧
        cellClosed Ls k D₀.xm D₀.ym (faceSign g) v) ∧
      fNext < D₀.faces.size ∧
      (∃ qNext : Pt, cellOpen Ls k D₀.xm D₀.ym (faceSign fNext) qNext ∧
        (Ls[k]).toLine2D.eval qNext = 0 ∧ v 0 < qNext 0) ∧
      (∃ hInN ∈ D₀.faces[fNext]!, (D₀.hedges[hInN]!).origPt = v ∧
        0 < (Ls[k]).toLine2D.eval (D₀.hedges[hInN]!).dstPt) ∧
      (∀ D : LineArrDCEL ℝ,
        (D.hedges[hOut]!).twin = (D₀.hedges[hOut]!).twin →
        (∀ g ∈ upper ++ [fNext], AgreesOnFace D₀ D g) →
        (rotateAroundVertexM D (Ls[k]).toData hOut fuel).eval realGeomOracle = fNext ∧
        (rotateAroundVertexM D (Ls[k]).toData hOut fuel).countQueries realGeomOracle =
          (rotateAroundVertexM D₀ (Ls[k]).toData hOut fuel).countQueries realGeomOracle) := by
  intro v
  have hv_box := vertex_on_line_strict_inside_box (hV.face_valid f hf) hk hV.hnodup hV.hbbox
    hOut_mem hv_on
  obtain ⟨upper, fNext, hev, hq, hnd, _, hspec, hfN, hqN, hEnt, hcong⟩ :=
    rotateAroundVertexM_aux hV hk hv_on hv_box fuel hOut f [] hf hOut_mem rfl hd_neg
      List.nodup_nil (fun _ h ↦ by cases h) (by simpa using hfuel)
  exact ⟨upper, fNext, hev, hq, hnd, hspec, hfN, hqN, hEnt, hcong⟩

end Papers.arxiv_2604_23330

end
