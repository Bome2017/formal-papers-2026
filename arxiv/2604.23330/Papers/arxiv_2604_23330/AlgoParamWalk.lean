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

public import Papers.arxiv_2604_23330.AlgoParamLocate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical Walk Seed Location, Precomputed Edge Quality, and Slab Vertex Filter

This module implements `verticalWalkM`, `locateSeedFaceM`, `precomputeEdgeQualM`, and
`filterVerticesInSlabsM` for Section 4.3 (`AlgoParameterized.lean`, Theorem 4.3).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-- Scan `hs` (the half-edges of face `f`) to find the unique half-edge crossing `x = xSeed` with
`dstX < xSeed < origX` (and return `some (h, yExit)`). -/
private def findTopVertExitM {R : Type} [Inhabited R] (D : LineArrDCEL R) (xSeed : R) :
    List ℕ → GeomM R (Option (ℕ × R))
  | [] => pure none
  | h :: rest => do
    gTick
    let e := D.hedges[h]!
    let b1 ← gLt e.dstX xSeed
    let b2 ← gLt xSeed e.origX
    if b1 && b2 then
      let dx1 ← gSub xSeed e.origX
      let dx2 ← gSub e.dstX e.origX
      let dy ← gSub e.dstY e.origY
      let t ← gDiv dx1 dx2
      let m ← gMul t dy
      let yExit ← gAdd e.origY m
      pure (some (h, yExit))
    else
      findTopVertExitM D xSeed rest

private theorem eval_findTopVertExitM (D : LineArrDCEL ℝ) (xSeed : ℝ) :
    ∀ hs : List ℕ,
      (∀ h y, (findTopVertExitM D xSeed hs).eval realGeomOracle = some (h, y) →
        h ∈ hs ∧ (D.hedges[h]!).dstX < xSeed ∧ xSeed < (D.hedges[h]!).origX ∧
        y = edgeYAt D.hedges[h]! xSeed) ∧
      ((findTopVertExitM D xSeed hs).eval realGeomOracle = none →
        ∀ h ∈ hs, ¬((D.hedges[h]!).dstX < xSeed ∧ xSeed < (D.hedges[h]!).origX)) ∧
      (findTopVertExitM D xSeed hs).countQueries realGeomOracle ≤ 3 * hs.length + 6 := by
  intro hs
  induction hs with
  | nil =>
    simp only [findTopVertExitM, eval_pure, countQueries_pure, List.length_nil]
    exact ⟨(fun _ _ h ↦ by cases h), (fun _ _ h ↦ by cases h), by omega⟩
  | cons h rest ih =>
    simp only [findTopVertExitM, eval_bind, countQueries_bind, countQueries_gTick,
      countQueries_gLt, List.length_cons]
    by_cases hcross : (D.hedges[h]!).dstX < xSeed ∧ xSeed < (D.hedges[h]!).origX
    · have h1 : (gLt (D.hedges[h]!).dstX xSeed).eval realGeomOracle = true :=
        (eval_gLt_eq_true _ _).2 hcross.1
      have h2 : (gLt xSeed (D.hedges[h]!).origX).eval realGeomOracle = true :=
        (eval_gLt_eq_true _ _).2 hcross.2
      simp only [h1, h2, Bool.and_self, ↓reduceIte, eval_bind, eval_gSub, eval_gDiv, eval_gMul,
        eval_gAdd, eval_pure, countQueries_bind, countQueries_gSub, countQueries_gDiv,
        countQueries_gMul, countQueries_gAdd, countQueries_pure]
      refine ⟨fun h' y hEq ↦ ?_, (fun h ↦ by cases h), by omega⟩
      cases hEq
      exact ⟨List.mem_cons_self, hcross.1, hcross.2, rfl⟩
    · have hbf : ((gLt (D.hedges[h]!).dstX xSeed).eval realGeomOracle &&
          (gLt xSeed (D.hedges[h]!).origX).eval realGeomOracle) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h1 : (D.hedges[h]!).dstX < xSeed
        · exact Or.inr ((eval_gLt_eq_false _ _).2 fun h2 ↦ hcross ⟨h1, h2⟩)
        · exact Or.inl ((eval_gLt_eq_false _ _).2 h1)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r1, r2, rq⟩ := ih
      refine ⟨fun h' y heq ↦ ?_, fun hnone h' hh' ↦ ?_, by omega⟩
      · obtain ⟨hm, c1, c2, cy⟩ := r1 h' y heq
        exact ⟨List.mem_cons_of_mem h hm, c1, c2, cy⟩
      · rcases List.mem_cons.1 hh' with rfl | hm
        · exact hcross
        · exact r2 hnone h' hm

/-- Walk vertically up `x = xSeed` (which avoids all DCEL vertex `x`-coordinates) from face `f`
until reaching the face containing `(xSeed, ySeed)`. -/
def verticalWalkM {R : Type} [Inhabited R] (D : LineArrDCEL R) (xSeed ySeed : R) :
    ℕ → ℕ → GeomM R ℕ
  | 0, f => pure f
  | fuel + 1, f => do
    gTick
    let ex ← findTopVertExitM D xSeed D.faces[f]!
    match ex with
    | none => pure f
    | some (h, yExit) =>
      let done ← gLt ySeed yExit
      if done then pure f
      else
        match (D.hedges[h]!).twin with
        | none => pure f
        | some hTw => verticalWalkM D xSeed ySeed fuel (D.hedges[hTw]!).face

/-- **Exact specification and `O(m)` zone-bounded query complexity of `verticalWalkM`**. -/
theorem eval_verticalWalkM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {xSeed ySeed : ℝ} (hx_box : |xSeed| < D.xm) (hy_box : |ySeed| < D.ym)
    (hx_avoid : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!,
      (D.hedges[h]!).origX ≠ xSeed ∧ (D.hedges[h]!).dstX ≠ xSeed)
    (hy_avoid : ∀ ℓ ∈ Ls, ℓ.eval xSeed ≠ ySeed)
    {fBot : ℕ} (hfBot : fBot < D.faces.size) (hfBot_sign : ∀ i < Ls.length, faceSign fBot i =
      true) :
    let fSeed := (verticalWalkM D xSeed ySeed D.faces.size fBot).eval realGeomOracle
    fSeed < D.faces.size ∧
    cellOpen Ls Ls.length D.xm D.ym (faceSign fSeed) (mkPt xSeed ySeed) ∧
    (verticalWalkM D xSeed ySeed D.faces.size fBot).countQueries realGeomOracle ≤
      80 * Ls.length + 336 := by
  -- Helper: any point `(xSeed, y)` strictly inside an edge `h` on `Ls[i]` enters twin face above!
  have hwalk : ∀ (fuel : ℕ) (f : ℕ) (yCur : ℝ) (visited : List ℕ),
      f < D.faces.size → yCur < ySeed →
      (∃ δ > 0, ∀ y, yCur < y → y < yCur + δ →
        cellOpen Ls Ls.length D.xm D.ym (faceSign f) (mkPt xSeed y)) →
      visited.Nodup →
      (∀ g ∈ visited, g < D.faces.size ∧
        (∀ y, cellOpen Ls Ls.length D.xm D.ym (faceSign g) (mkPt xSeed y) → y < yCur)) →
      D.faces.size - visited.length ≤ fuel →
      ∃ visNew : List ℕ,
        let fRes := (verticalWalkM D xSeed ySeed fuel f).eval realGeomOracle
        fRes < D.faces.size ∧
        cellOpen Ls Ls.length D.xm D.ym (faceSign fRes) (mkPt xSeed ySeed) ∧
        visNew.Nodup ∧
        (∀ g ∈ visNew, g ∉ visited) ∧
        (∀ g ∈ visNew, g < D.faces.size ∧
          ∃ p : Pt, (Line2D.vertical xSeed).eval p = 0 ∧
            cellClosed Ls Ls.length D.xm D.ym (faceSign g) p) ∧
        (verticalWalkM D xSeed ySeed fuel f).countQueries realGeomOracle ≤
          (visNew.map fun g ↦ 3 * (D.faces[g]!).length + 8).sum := by
    intro fuel
    induction fuel with
    | zero =>
      intro f yCur visited hf _ hopen hnd hvis hfuel
      have hf_not : f ∉ visited := by
        intro hm
        obtain ⟨δ, hδ, hdel⟩ := hopen
        have hlt := (hvis f hm).2 (yCur + δ / 2) (hdel _ (by linarith) (by linarith))
        linarith
      have hcard : (f :: visited).length ≤ D.faces.size := by
        have hsub : (f :: visited).toFinset ⊆ Finset.range D.faces.size := by
          intro x hx; rw [Finset.mem_range]; rw [List.mem_toFinset] at hx
          rcases List.mem_cons.1 hx with rfl | hm
          · exact hf
          · exact (hvis x hm).1
        have := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨hf_not, hnd⟩),
          Finset.card_range] at this
        exact this
      simp only [List.length_cons] at hcard; omega
    | succ k ih =>
      intro f yCur visited hf hy_lt hopen hnd hvis hfuel
      obtain ⟨δ, hδ, hdel⟩ := hopen
      set y0 := yCur + min (δ / 2) ((ySeed - yCur) / 2)
      have hy0_gt : yCur < y0 := by
        dsimp only [y0]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.2 hy_lt))]
      have hy0_open : cellOpen Ls Ls.length D.xm D.ym (faceSign f) (mkPt xSeed y0) :=
        hdel y0 hy0_gt (by dsimp only [y0]; linarith [min_le_left (δ / 2) ((ySeed - yCur) / 2)])
      have hfv := hV.face_valid f hf
      obtain ⟨_, ⟨hTop, hhTop, hdTop, hoTop, hyTop⟩⟩ :=
        ccw_cycle_exists_vert_crossings hV hf hy0_open
      simp only [mkPt_zero, mkPt_one] at hdTop hoTop hyTop
      have hoTop_lt : xSeed < (D.hedges[hTop]!).origX :=
        lt_of_le_of_ne hoTop (Ne.symm (hx_avoid f hf hTop hhTop).1)
      obtain ⟨he1, he2, hqE⟩ := eval_findTopVertExitM D xSeed D.faces[f]!
      cases hex : (findTopVertExitM D xSeed D.faces[f]!).eval realGeomOracle with
      | none => exact absurd ⟨hdTop, hoTop_lt⟩ (he2 hex hTop hhTop)
      | some pEx =>
        rcases pEx with ⟨hEx, yEx⟩
        obtain ⟨hhEx, hdEx, hoEx, hyEx⟩ := he1 hEx yEx hex
        -- Point `pEx := (xSeed, yEx)` lies strictly inside edge `hEx`, hence on `hEx.supp`
        -- and strictly satisfying all other supports of face `f`!
        set eEx := D.hedges[hEx]!
        have hdxEx : eEx.dstX - eEx.origX ≠ 0 := by linarith
        set tEx : ℝ := (xSeed - eEx.origX) / (eEx.dstX - eEx.origX)
        have htEx0 : 0 < tEx := div_pos_of_neg_of_neg (by linarith) (by linarith)
        have htEx1 : tEx < 1 := by
          dsimp only [tEx]; rw [div_lt_one_of_neg (by linarith)]; linarith
        have hpEx_comb : mkPt xSeed yEx = (1 - tEx) • eEx.origPt + tEx • eEx.dstPt := by
          apply pt_ext <;>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, HalfEdge.origPt_eq,
              HalfEdge.dstPt_eq, mkPt_zero, mkPt_one, hyEx, edgeYAt_eq, tEx] <;>
            field_simp [hdxEx] <;> ring
        have hgEx := hfv.edge_geom hEx hhEx
        have hpEx_on : (eEx.supp.toLine Ls D.xm D.ym).eval (mkPt xSeed yEx) = 0 := by
          rw [hpEx_comb, Line2D.eval_affine_comb, hgEx.2.1, hgEx.2.2.1]; ring
        have hpEx_cl : cellClosed Ls Ls.length D.xm D.ym (faceSign f) (mkPt xSeed yEx) := by
          intro s hs
          rw [hpEx_comb, lineSatClosed_iff_eval, Line2D.eval_affine_comb]
          have h1 := hgEx.2.2.2.1 s hs; have h2 := hgEx.2.2.2.2 s hs
          rw [lineSatClosed_iff_eval] at h1 h2; split_ifs at h1 h2 ⊢ <;> nlinarith
        have hpEx_strict : ∀ s : EdgeSupport, ValidSupport Ls.length s → s ≠ eEx.supp →
            lineSat (suppSign (faceSign f) s) (s.toLine Ls D.xm D.ym) (mkPt xSeed yEx) := by
          intro s hs hne
          have hm_sat := hfv.edge_facet hEx hhEx s hs hne
          have hm_comb : eEx.midPt = (1 - (1 / 2 : ℝ)) • eEx.origPt + (1 / 2 : ℝ) • eEx.dstPt := by
            apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq,
              HalfEdge.dstPt_eq] <;> ring
          have h1 := hgEx.2.2.2.1 s hs; have h2 := hgEx.2.2.2.2 s hs
          rw [hpEx_comb, lineSat_iff_eval, Line2D.eval_affine_comb]
          rw [hm_comb, lineSat_iff_eval, Line2D.eval_affine_comb] at hm_sat
          rw [lineSatClosed_iff_eval] at h1 h2
          dsimp only [eEx] at hm_sat ⊢
          split_ifs at h1 h2 hm_sat ⊢
          · rcases h1.eq_or_lt with h10 | h1p <;> nlinarith
          · rcases h1.eq_or_lt with h10 | h1p <;> nlinarith
        -- `y0 < yEx` because `hEx` is a top edge (`dstX < xSeed < origX`) and `mkPt xSeed y0 ∈
        -- cellOpen f`!
        have hy0_lt_yEx : y0 < yEx := by
          have hccw := hfv.edge_ccw hEx hhEx (mkPt xSeed y0) hy0_open
          simp only [det2_coords, PiLp.sub_apply, HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero,
            mkPt_one] at hccw
          have hmul : (y0 - yEx) * (eEx.dstX - eEx.origX) =
              (eEx.dstX - eEx.origX) * (y0 - eEx.origY) -
                (eEx.dstY - eEx.origY) * (xSeed - eEx.origX) := by
            rw [hyEx]; simp only [edgeYAt_eq]; field_simp [hdxEx]; ring
          nlinarith
        have hzone_f : ∃ p : Pt, (Line2D.vertical xSeed).eval p = 0 ∧
            cellClosed Ls Ls.length D.xm D.ym (faceSign f) p :=
          ⟨mkPt xSeed yEx, by simp [Line2D.eval_coords], hpEx_cl⟩
        simp only [verticalWalkM, eval_bind, countQueries_bind, countQueries_gTick, hex,
          countQueries_gLt]
        by_cases hdone : ySeed < yEx
        · have hdt : (gLt ySeed yEx).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hdone
          simp only [hdt, ↓reduceIte, eval_pure, countQueries_pure]
          -- `(xSeed, ySeed)` is a strict convex combination of `(xSeed, y0) ∈ cellOpen f`
          -- and `(xSeed, yEx) ∈ cellClosed f`!
          have hySeed_gt_y0 : y0 < ySeed := by
            dsimp only [y0]; linarith [min_le_right (δ / 2) ((ySeed - yCur) / 2)]
          set s : ℝ := (ySeed - y0) / (yEx - y0)
          have hs0 : 0 < s := div_pos (by linarith) (by linarith)
          have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
          have hcomb : mkPt xSeed ySeed = (1 - s) • mkPt xSeed y0 + s • mkPt xSeed yEx := by
            apply pt_ext <;>
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, s] <;>
              field_simp [(show yEx - y0 ≠ 0 by linarith)] <;> ring
          have hopen_seed : cellOpen Ls Ls.length D.xm D.ym (faceSign f) (mkPt xSeed ySeed) := by
            intro su hsu
            rw [hcomb, lineSat_iff_eval, Line2D.eval_affine_comb]
            have h1 := hy0_open su hsu; have h2 := hpEx_cl su hsu
            rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval] at h2
            split_ifs at h1 h2 ⊢ <;> nlinarith
          have hf_not_vis : f ∉ visited := by
            intro hm; linarith [(hvis f hm).2 y0 hy0_open]
          refine ⟨[f], hf, hopen_seed, List.nodup_singleton f,
            (fun g hg ↦ by simp only [List.mem_singleton] at hg; subst hg; exact hf_not_vis),
            fun g hg ↦ ?_, by simp; omega⟩
          simp only [List.mem_singleton] at hg; subst hg; exact ⟨hf, hzone_f⟩
        · have hdf : (gLt ySeed yEx).eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hdone
          simp only [hdf, Bool.false_eq_true, ↓reduceIte]
          -- `yEx < ySeed < D.ym`, so `eEx.supp` MUST be `.arrLine i` with `eEx.twin = some hTw`!
          have hsu_arr : ∃ i < Ls.length, eEx.supp = .arrLine i := by
            cases hsu : eEx.supp with
            | arrLine i =>
              have hi : i < Ls.length := by
                have := (hfv.supp_valid hEx hhEx).1; rw [hsu] at this; exact this
              exact ⟨i, hi, rfl⟩
            | boxLeft =>
              rw [hsu] at hgEx
              simp only [EdgeSupport.toLine_boxLeft, Line2D.eval_coords, Line2D.vertical_a,
                Line2D.vertical_b, Line2D.vertical_c,
                    HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, zero_mul, add_zero,
                      one_mul] at hgEx
              linarith
            | boxRight =>
              rw [hsu] at hgEx
              simp only [EdgeSupport.toLine_boxRight,
                Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                    HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, zero_mul, add_zero,
                      one_mul] at hgEx
              linarith
            | boxBottom =>
              rw [hsu] at hpEx_on
              simp only [EdgeSupport.toLine_boxBottom, Line2D.eval_coords, Line2D.horizontal_a,
                Line2D.horizontal_b, Line2D.horizontal_c,
                    mkPt_zero, mkPt_one, zero_mul, zero_add, one_mul] at hpEx_on
              have hbot0 := hy0_open .boxBottom trivial
              simp only [lineSat_iff_eval, suppSign_boxBottom,
                EdgeSupport.toLine_boxBottom,
                    Line2D.eval_coords,
                      Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c, mkPt_zero,
                        mkPt_one, ↓reduceIte, zero_mul, zero_add, one_mul] at hbot0
              linarith
            | boxTop =>
              rw [hsu] at hpEx_on
              simp only [EdgeSupport.toLine_boxTop, Line2D.eval_coords, Line2D.horizontal_a,
                Line2D.horizontal_b, Line2D.horizontal_c,
                    mkPt_zero, mkPt_one, zero_mul, zero_add, one_mul] at hpEx_on
              linarith [(abs_lt.1 hy_box).2]
          obtain ⟨i, hi, hsu_i⟩ := hsu_arr
          have hyEx_ne : yEx ≠ ySeed := by
            intro heq; subst heq
            rw [hsu_i] at hpEx_on
            simp only [EdgeSupport.toLine_arrLine,
                NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
                  Line2D.eval_coords, mkPt_zero, mkPt_one] at hpEx_on
            have hi_mem : getLine Ls i ∈ Ls := by
              rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
            have := hy_avoid _ hi_mem
            simp only [NonVerticalLine.eval_coords] at this
            exact this (by linarith)
          have hyEx_lt : yEx < ySeed := lt_of_le_of_ne (not_lt.1 hdone) hyEx_ne
          have hts := hV.twin_symm f hf hEx hhEx
          rw [show (D.hedges[hEx]!).supp = .arrLine i from hsu_i] at hts
          obtain ⟨hTw, htw_eq, _, hfTw_lt, hhTw_mem, _, _, _, hsupp_tw, hsign_tw, _, htw_same⟩ :=
            hts
          simp only [htw_eq]
          set fNext := (D.hedges[hTw]!).face
          have hfi_true : faceSign f i = true := by
            have h0 := hy0_open (.arrLine i) hi
            rw [hsu_i] at hpEx_on
            simp only [lineSat_iff_eval, suppSign_arrLine, EdgeSupport.toLine_arrLine,
              NonVerticalLine.toLine2D_a,
                    NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c, Line2D.eval_coords,
                      mkPt_zero, mkPt_one] at h0 hpEx_on
            cases hbi : faceSign f i with
            | true => rfl
            | false => simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h0; linarith
          have hfNext_i : faceSign fNext i = false := by
            have h1 := ((hV.face_valid f hf).supp_valid hEx hhEx).2
            have h2 := ((hV.face_valid fNext hfTw_lt).supp_valid hTw hhTw_mem).2
            rw [show (D.hedges[hEx]!).supp = .arrLine i from hsu_i] at h1
            rw [hsupp_tw, hsign_tw, h1] at h2
            simp only [suppSign_arrLine, hfi_true] at h2
            exact h2.symm
          have hfNext_other : ∀ j < Ls.length, j ≠ i → faceSign fNext j = faceSign f j :=
            htw_same
          -- Show `∃ δ' > 0, ∀ y ∈ (yEx, yEx + δ'), cellOpen fNext (xSeed, y)`!
          have hopen_next : ∃ δ' > 0, ∀ y, yEx < y → y < yEx + δ' →
              cellOpen Ls Ls.length D.xm D.ym (faceSign fNext) (mkPt xSeed y) := by
            -- Upper bound on `y` from all supports `s ≠ .arrLine i` that constrain `y` from above!
            have hsup_pos : ∀ s : EdgeSupport, ValidSupport Ls.length s → s ≠ .arrLine i →
                ∃ δs > 0, ∀ y, yEx < y → y < yEx + δs →
                  lineSat (suppSign (faceSign fNext) s) (s.toLine Ls D.xm D.ym) (mkPt xSeed y) := by
              intro s hs hne
              have hs_sat := hpEx_strict s hs (hsu_i ▸ hne)
              have hs_eq : suppSign (faceSign fNext) s = suppSign (faceSign f) s := by
                cases s with
                | arrLine j => exact hfNext_other j hs (fun h1 ↦ hne (by rw [h1]))
                | _ => rfl
              rw [hs_eq]
              set ℓ := s.toLine Ls D.xm D.ym
              have hev : ∀ y : ℝ, ℓ.eval (mkPt xSeed y) =
                  ℓ.eval (mkPt xSeed yEx) + ℓ.b * (y - yEx) := by
                intro y; simp only [Line2D.eval_coords, mkPt_zero, mkPt_one]; ring
              by_cases hb0 : ℓ.b = 0
              · refine ⟨1, zero_lt_one, fun y _ _ ↦ ?_⟩
                rw [lineSat_iff_eval, hev y, hb0, zero_mul, add_zero]; exact hs_sat
              · have hev_ne : ℓ.eval (mkPt xSeed yEx) ≠ 0 := by
                  rw [lineSat_iff_eval] at hs_sat; split_ifs at hs_sat <;> linarith
                refine ⟨|ℓ.eval (mkPt xSeed yEx)| / (2 * |ℓ.b|),
                  div_pos (abs_pos.2 hev_ne)
                    (mul_pos two_pos (abs_pos.2 hb0)), fun y hy1 hy2 ↦ ?_⟩
                have hdiff : |ℓ.b * (y - yEx)| < |ℓ.eval (mkPt xSeed yEx)| := by
                  rw [abs_mul, abs_of_pos (sub_pos.2 hy1)]
                  have hlt' : y - yEx < |ℓ.eval (mkPt xSeed yEx)| / (2 * |ℓ.b|) := by linarith
                  have hbm : |ℓ.b| * (y -
                    yEx) < |ℓ.b| * (|ℓ.eval (mkPt xSeed yEx)| / (2 * |ℓ.b|)) :=
                    mul_lt_mul_of_pos_left hlt' (abs_pos.2 hb0)
                  have hsimp : |ℓ.b| * (|ℓ.eval (mkPt xSeed yEx)| / (2 * |ℓ.b|)) =
                      |ℓ.eval (mkPt xSeed yEx)| / 2 := by
                    field_simp [(abs_pos.2 hb0).ne']
                  have hap : 0 < |ℓ.eval (mkPt xSeed yEx)| :=
                    abs_pos.2 (by rw [lineSat_iff_eval] at hs_sat; split_ifs at hs_sat <;> linarith)
                  linarith
                rw [lineSat_iff_eval, hev y]
                rw [lineSat_iff_eval] at hs_sat
                split_ifs at hs_sat ⊢
                · linarith [(abs_lt.1 hdiff).1, abs_of_pos hs_sat]
                · linarith [(abs_lt.1 hdiff).2, abs_of_neg hs_sat]
            have hmin_list : ∀ L : List EdgeSupport, (∀ s ∈ L, ValidSupport Ls.length s ∧
              s ≠ .arrLine i) →
                ∃ δ' > 0, ∀ s ∈ L, ∀ y, yEx < y → y < yEx + δ' →
                  lineSat (suppSign (faceSign fNext) s) (s.toLine Ls D.xm D.ym) (mkPt xSeed y) := by
              intro L
              induction L with
              | nil => intro _; exact ⟨1, zero_lt_one, fun _ h ↦ by cases h⟩
              | cons s rest ihL =>
                intro hall
                obtain ⟨δ1, hδ1, hs1⟩ := hsup_pos s (hall s List.mem_cons_self).1
                  (hall s List.mem_cons_self).2
                obtain ⟨δ2, hδ2, hs2⟩ := ihL fun t ht ↦ hall t (List.mem_cons_of_mem s ht)
                refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht y hy1 hy2 ↦ ?_⟩
                rcases List.mem_cons.1 ht with rfl | hm
                · exact hs1 y hy1 (by linarith [min_le_left δ1 δ2])
                · exact hs2 t hm y hy1 (by linarith [min_le_right δ1 δ2])
            let otherSupps : List EdgeSupport :=
              [.boxLeft, .boxRight, .boxBottom, .boxTop] ++
                ((List.range Ls.length).filter (fun j ↦ j != i)).map EdgeSupport.arrLine
            obtain ⟨δ', hδ', hoth⟩ := hmin_list otherSupps fun s hs ↦ by
              simp only [otherSupps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hs
              rcases hs with (rfl | rfl | rfl | rfl) | ⟨j, ⟨hj, hjne⟩, rfl⟩
              · exact ⟨trivial, by intro h; cases h⟩
              · exact ⟨trivial, by intro h; cases h⟩
              · exact ⟨trivial, by intro h; cases h⟩
              · exact ⟨trivial, by intro h; cases h⟩
              · exact ⟨hj, fun h ↦ hjne (by cases h; rfl)⟩
            refine ⟨δ', hδ', fun y hy1 hy2 s hs ↦ ?_⟩
            by_cases hsi : s = .arrLine i
            · subst hsi
              rw [hsu_i] at hpEx_on
              simp only [lineSat_iff_eval, suppSign_arrLine, hfNext_i, Bool.false_eq_true,
                ↓reduceIte,
                  EdgeSupport.toLine_arrLine, NonVerticalLine.toLine2D_a,
                        NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c, Line2D.eval_coords,
                          mkPt_zero, mkPt_one] at hpEx_on ⊢
              linarith
            · apply hoth s _ y hy1 hy2
              simp only [otherSupps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne]
              cases s with
              | boxLeft => simp
              | boxRight => simp
              | boxBottom => simp
              | boxTop => simp
              | arrLine j =>
                right; exact ⟨j, ⟨hs, fun h1 ↦ hsi (by rw [h1])⟩, rfl⟩
          -- `f ∉ visited`, and every `g ∈ f :: visited` has open `y < yEx`!
          have hf_not_vis : f ∉ visited := by
            intro hm; linarith [(hvis f hm).2 y0 hy0_open]
          have hvis' : ∀ g ∈ f :: visited, g < D.faces.size ∧
              (∀ y, cellOpen Ls Ls.length D.xm D.ym (faceSign g) (mkPt xSeed y) → y < yEx) := by
            intro g hg
            rcases List.mem_cons.1 hg with rfl | hm
            · refine ⟨hf, fun y hy ↦ ?_⟩
              have h1 := hy (.arrLine i) hi
              rw [hsu_i] at hpEx_on
              simp only [lineSat_iff_eval, suppSign_arrLine, hfi_true, ↓reduceIte,
                EdgeSupport.toLine_arrLine,
                      NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                        NonVerticalLine.toLine2D_c, Line2D.eval_coords, mkPt_zero,
                          mkPt_one] at h1 hpEx_on
              linarith
            · exact ⟨(hvis g hm).1, fun y hy ↦ ((hvis g hm).2 y hy).trans (hy0_gt.trans hy0_lt_yEx)⟩
          have hnd' : (f :: visited).Nodup := List.nodup_cons.2 ⟨hf_not_vis, hnd⟩
          have hlen_lt : visited.length < D.faces.size := by
            have hsub : (f :: visited).toFinset ⊆ Finset.range D.faces.size := by
              intro x hx; rw [Finset.mem_range]; rw [List.mem_toFinset] at hx
              exact (hvis' x hx).1
            have := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd', Finset.card_range, List.length_cons] at this
            omega
          obtain ⟨visRec, hfR, hoR, hndR, hdisjR, hspecR, hqR⟩ :=
            ih fNext yEx (f :: visited) hfTw_lt hyEx_lt hopen_next hnd' hvis'
              (by simp only [List.length_cons]; omega)
          have hf_not_rec : f ∉ visRec := fun hmf ↦ hdisjR f hmf List.mem_cons_self
          refine ⟨f :: visRec, hfR, hoR, List.nodup_cons.2 ⟨hf_not_rec, hndR⟩,
            fun g hg ↦ ?_, fun g hg ↦ ?_, ?_⟩
          · rcases List.mem_cons.1 hg with rfl | hmr
            · exact hf_not_vis
            · exact fun hmv ↦ hdisjR g hmr (List.mem_cons_of_mem f hmv)
          · rcases List.mem_cons.1 hg with rfl | hmr
            · exact ⟨hf, hzone_f⟩
            · exact hspecR g hmr
          · simp only [List.map_cons, List.sum_cons]; omega
  -- Apply `hwalk` starting from `(fBot, -D.ym)`.
  have hopen_bot : ∃ δ > 0, ∀ y, -D.ym < y → y < -D.ym + δ →
      cellOpen Ls Ls.length D.xm D.ym (faceSign fBot) (mkPt xSeed y) := by
    have hmin_hi : ∃ yHi : ℝ, -D.ym < yHi ∧ yHi ≤ D.ym ∧ ∀ ℓ ∈ Ls, yHi ≤ ℓ.eval xSeed := by
      have haux : ∀ L : List NonVerticalLine, (∀ ℓ ∈ L, ℓ ∈ Ls) →
          ∃ yHi : ℝ, -D.ym < yHi ∧ yHi ≤ D.ym ∧ ∀ ℓ ∈ L, yHi ≤ ℓ.eval xSeed := by
        intro L
        induction L with
        | nil =>
          intro _; exact ⟨D.ym, by linarith [hV.hbbox.2.1], le_rfl, fun _ h ↦ by cases h⟩
        | cons ℓ rest ih =>
          intro hall
          obtain ⟨y, hy1, hy2, hyR⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem ℓ hx)
          have hℓy := (abs_lt.1 (bbox_abs_eval_lt hV.hbbox (hall ℓ List.mem_cons_self) hx_box.le)).1
          refine ⟨min y (ℓ.eval xSeed), lt_min hy1 hℓy, (min_le_left _ _).trans hy2, fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hm
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hyR x hm)
      exact haux Ls fun _ h ↦ h
    obtain ⟨yHi, hy1, hy2, hyL⟩ := hmin_hi
    refine ⟨yHi - (-D.ym), by linarith, fun y h1 h2 s hs ↦ ?_⟩
    cases s with
    | boxLeft =>
      simp only [lineSat_iff_eval, suppSign_boxLeft, EdgeSupport.toLine_boxLeft, Line2D.eval_coords,
        Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c, mkPt_zero,
              ↓reduceIte, zero_mul, add_zero, one_mul]; linarith [(abs_lt.1 hx_box).1]
    | boxRight =>
      simp only [lineSat_iff_eval, suppSign_boxRight, EdgeSupport.toLine_boxRight,
          Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c, mkPt_zero,
              Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero,
                one_mul]; linarith [(abs_lt.1 hx_box).2]
    | boxBottom =>
      simp only [lineSat_iff_eval, suppSign_boxBottom,
        EdgeSupport.toLine_boxBottom, Line2D.eval_coords, Line2D.horizontal_a, Line2D.horizontal_b,
          Line2D.horizontal_c,
              mkPt_one, ↓reduceIte, zero_mul, zero_add, one_mul]; linarith
    | boxTop =>
      simp only [lineSat_iff_eval, suppSign_boxTop, EdgeSupport.toLine_boxTop, Line2D.eval_coords,
        Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c,
              mkPt_one, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul]; linarith
    | arrLine i =>
      have hi_mem : getLine Ls i ∈ Ls := by rw [getLine_eq_getElem hs]; exact List.getElem_mem hs
      have hli := hyL _ hi_mem
      simp only [lineSat_iff_eval, suppSign_arrLine, hfBot_sign i hs, EdgeSupport.toLine_arrLine,
        NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
              NonVerticalLine.toLine2D_c, Line2D.eval_coords, mkPt_zero, mkPt_one, ↓reduceIte]
      simp only [NonVerticalLine.eval_coords] at hli; linarith
  obtain ⟨visAll, hfRes, hoRes, hndAll, _, hspecAll, hqWalk⟩ :=
    hwalk D.faces.size fBot (-D.ym) [] hfBot (abs_lt.1 hy_box).1 hopen_bot List.nodup_nil
      (fun _ h ↦ by cases h) (by simp)
  have hne_vert : ∀ s : EdgeSupport, ValidSupport Ls.length s →
      (s.toLine Ls D.xm D.ym).toSet ≠ (Line2D.vertical xSeed).toSet := by
    intro s _ heq
    cases s with
    | boxLeft =>
      have hm : mkPt xSeed 0 ∈ (Line2D.vertical (-D.xm)).toSet := by
        rw [show (EdgeSupport.boxLeft.toLine Ls D.xm D.ym) =
          Line2D.vertical (-D.xm) from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      rw [Line2D.mem_toSet_iff] at hm; simp at hm; linarith [(abs_lt.1 hx_box).1]
    | boxRight =>
      have hm : mkPt xSeed 0 ∈ (Line2D.vertical D.xm).toSet := by
        rw [show (EdgeSupport.boxRight.toLine Ls D.xm D.ym) = Line2D.vertical D.xm from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      rw [Line2D.mem_toSet_iff] at hm; simp at hm; linarith [(abs_lt.1 hx_box).2]
    | boxBottom =>
      have h0 : mkPt xSeed 0 ∈ (Line2D.horizontal (-D.ym)).toSet := by
        rw [show (EdgeSupport.boxBottom.toLine Ls D.xm D.ym) =
          Line2D.horizontal (-D.ym) from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      have h1 : mkPt xSeed 1 ∈ (Line2D.horizontal (-D.ym)).toSet := by
        rw [show (EdgeSupport.boxBottom.toLine Ls D.xm D.ym) =
          Line2D.horizontal (-D.ym) from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      rw [Line2D.mem_toSet_iff] at h0 h1; simp at h0 h1; linarith
    | boxTop =>
      have h0 : mkPt xSeed 0 ∈ (Line2D.horizontal D.ym).toSet := by
        rw [show (EdgeSupport.boxTop.toLine Ls D.xm D.ym) = Line2D.horizontal D.ym from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      have h1 : mkPt xSeed 1 ∈ (Line2D.horizontal D.ym).toSet := by
        rw [show (EdgeSupport.boxTop.toLine Ls D.xm D.ym) = Line2D.horizontal D.ym from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      rw [Line2D.mem_toSet_iff] at h0 h1; simp at h0 h1; linarith
    | arrLine i =>
      have h0 : mkPt xSeed 0 ∈ (getLine Ls i).toLine2D.toSet := by
        rw [show (EdgeSupport.arrLine i).toLine Ls D.xm D.ym =
          (getLine Ls i).toLine2D from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      have h1 : mkPt xSeed 1 ∈ (getLine Ls i).toLine2D.toSet := by
        rw [show (EdgeSupport.arrLine i).toLine Ls D.xm D.ym =
          (getLine Ls i).toLine2D from rfl] at heq
        rw [heq, Line2D.mem_toSet_iff]; simp
      rw [Line2D.mem_toSet_iff] at h0 h1
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        mkPt_zero, mkPt_one] at h0 h1; linarith
  have hzone := sum_zone_deg_le_line hV (Line2D.vertical xSeed) hne_vert visAll hndAll hspecAll
  have hw : (visAll.map fun g ↦ 3 * (D.faces[g]!).length + 8).sum ≤
      7 * (visAll.map fun g ↦ (D.faces[g]!).length).sum := by
    have hge2 : ∀ g ∈ visAll, 2 ≤ (D.faces[g]!).length := fun g hg ↦
      face_cyc_length_ge_two (hV.face_valid g (hspecAll g hg).1)
    suffices ∀ L : List ℕ, (∀ g ∈ L, 2 ≤ (D.faces[g]!).length) →
        (L.map fun g ↦ 3 * (D.faces[g]!).length + 8).sum ≤
          7 * (L.map fun g ↦ (D.faces[g]!).length).sum from this visAll hge2
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ihw =>
      intro hL
      simp only [List.map_cons, List.sum_cons]
      have hx := hL x List.mem_cons_self
      have hxs := ihw fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      omega
  exact ⟨hfRes, hoRes, by omega⟩

private def optMinRightM {R : Type} (b : R) (uOpt : Option R) : GeomM R R :=
  match uOpt with
  | none => pure b
  | some u => gMin b u

/-- Locate a seed face `fSeed` of `D` whose open cell meets `T.toOpenSet` (or `none` iff
`T.toOpenSet = ∅`) in `O(m + log(vx.size + 1))` geometric operations. -/
def locateSeedFaceM {R : Type} [Inhabited R] (D : LineArrDCEL R) (Ls : List (LineData R))
    (vx : Array R) (fBot : ℕ) (T : BowtieSlab R) : GeomM R (Option ℕ) := do
  let intv ← slabSeedIntervalM D.xm T
  match intv with
  | none => pure none
  | some (a, b) =>
    let uOpt ← upperBoundM vx a
    let r ← optMinRightM b uOpt
    let s ← gAdd a r
    let two ← gConst 2
    let xSeed ← gDiv s two
    let lx ← gMul T.lower.a xSeed; let yLo ← gAdd lx T.lower.b
    let ux ← gMul T.upper.a xSeed; let yHi ← gAdd ux T.upper.b
    let ySeed ← pickAvoidYM yLo yHi xSeed Ls
    let fSeed ← verticalWalkM D xSeed ySeed D.faces.size fBot
    pure (some fSeed)

theorem eval_locateSeedFaceM {Ls : List NonVerticalLine} {slabs : List (BowtieSlab ℝ)}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) (hSB : SlabBBoxValid Ls slabs D.xm D.ym)
    {vx : Array ℝ} (hsort : ∀ i j, i < j → j < vx.size → vx[i]! ≤ vx[j]!)
    (hvx_cov : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!,
      (∃ i < vx.size, vx[i]! = (D.hedges[h]!).origX) ∧
      (∃ j < vx.size, vx[j]! = (D.hedges[h]!).dstX))
    {fBot : ℕ} (hfBot : fBot < D.faces.size) (hfBot_sign : ∀ i < Ls.length, faceSign fBot i = true)
    {T : BowtieSlab ℝ} (hT : T ∈ slabs) :
    let res := (locateSeedFaceM D (Ls.map NonVerticalLine.toData) vx fBot T).eval realGeomOracle
    (res = none → T.toOpenSet = ∅) ∧
    (∀ fSeed, res = some fSeed → fSeed < D.faces.size ∧
      ∃ p ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign fSeed) p) ∧
    (locateSeedFaceM D (Ls.map NonVerticalLine.toData) vx fBot T).countQueries realGeomOracle ≤
      85 * Ls.length + 2 * Nat.clog 2 (vx.size + 1) + 375 := by
  obtain ⟨hS_some, hS_none, hqS⟩ := eval_slabSeedIntervalM hSB hT
  simp only [locateSeedFaceM, eval_bind, countQueries_bind]
  cases hint : (slabSeedIntervalM D.xm T).eval realGeomOracle with
  | none =>
    simp only [eval_pure, countQueries_pure]
    exact ⟨fun _ ↦ hS_none hint, (fun _ h ↦ by cases h), by omega⟩
  | some ab =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha_lo, hab, hb_hi, hin_ab⟩ := hS_some a b hint
    obtain ⟨hu_some, hu_none, hqU⟩ := eval_upperBoundM hsort a
    set uOpt := (upperBoundM vx a).eval realGeomOracle
    have hr_prop : let r := (optMinRightM b uOpt).eval realGeomOracle
        a < r ∧ r ≤ b ∧ (∀ i < vx.size, vx[i]! ≤ a ∨ r ≤ vx[i]!) ∧
        (optMinRightM b uOpt).countQueries realGeomOracle ≤ 1 := by
      cases hu : uOpt with
      | none =>
        exact ⟨hab, le_rfl, fun i hi ↦ Or.inl (hu_none hu i hi), by simp [optMinRightM]⟩
      | some u =>
        obtain ⟨hau, hsplit⟩ := hu_some u hu
        simp only [optMinRightM, eval_gMin, countQueries_gMin]
        refine ⟨lt_min hab hau, min_le_left _ _, fun i hi ↦ ?_, le_rfl⟩
        exact (hsplit i hi).elim Or.inl fun hui ↦ Or.inr ((min_le_right _ _).trans hui)
    obtain ⟨hr_gt, hr_le, hr_split, hqR⟩ := hr_prop
    set r := (optMinRightM b uOpt).eval realGeomOracle
    set xSeed : ℝ := (a + r) / 2
    have hx_a : a < xSeed := by dsimp only [xSeed]; linarith
    have hx_r : xSeed < r := by dsimp only [xSeed]; linarith
    have hx_b : xSeed < b := hx_r.trans_le hr_le
    have hx_box : |xSeed| < D.xm := abs_lt.2 ⟨by linarith, by linarith⟩
    have hx_avoid : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!,
        (D.hedges[h]!).origX ≠ xSeed ∧ (D.hedges[h]!).dstX ≠ xSeed := by
      intro f hf h hh
      obtain ⟨⟨i, hi, hgi⟩, ⟨j, hj, hgj⟩⟩ := hvx_cov f hf h hh
      constructor
      · rw [← hgi]; rcases hr_split i hi with h1 | h1 <;> linarith
      · rw [← hgj]; rcases hr_split j hj with h1 | h1 <;> linarith
    obtain ⟨hx_slab, hx_LU⟩ := hin_ab xSeed hx_a hx_b
    obtain ⟨hy_lo, hy_hi, hy_avoid, hqY⟩ := eval_pickAvoidYM hx_LU xSeed Ls
    set ySeed := (pickAvoidYM (T.lower.eval xSeed) (T.upper.eval xSeed) xSeed
      (Ls.map NonVerticalLine.toData)).eval realGeomOracle
    have hT_y : |T.lower.eval xSeed| < D.ym ∧ |T.upper.eval xSeed| < D.ym := by
      obtain ⟨hL, hU⟩ := hSB.slab_y T hT
      constructor
      · calc |T.lower.a * xSeed + T.lower.b| ≤ |T.lower.a * xSeed| + |T.lower.b| := abs_add_le _ _
          _ = |T.lower.a| * |xSeed| + |T.lower.b| := by rw [abs_mul]
          _ ≤ |T.lower.a| * D.xm + |T.lower.b| := by nlinarith [abs_nonneg T.lower.a, hx_box.le]
          _ < D.ym := hL
      · calc |T.upper.a * xSeed + T.upper.b| ≤ |T.upper.a * xSeed| + |T.upper.b| := abs_add_le _ _
          _ = |T.upper.a| * |xSeed| + |T.upper.b| := by rw [abs_mul]
          _ ≤ |T.upper.a| * D.xm + |T.upper.b| := by nlinarith [abs_nonneg T.upper.a, hx_box.le]
          _ < D.ym := hU
    have hy_box : |ySeed| < D.ym := abs_lt.2 ⟨by linarith [(abs_lt.1 hT_y.1).1],
      by linarith [(abs_lt.1 hT_y.2).2]⟩
    obtain ⟨hfSeed, hoSeed, hqW⟩ :=
      eval_verticalWalkM hV hx_box hy_box hx_avoid hy_avoid hfBot hfBot_sign
    simp only [eval_bind, eval_gAdd, eval_gConst, eval_gDiv, eval_gMul, eval_pure, Rat.cast_ofNat,
      countQueries_bind, countQueries_gAdd, countQueries_gConst, countQueries_gDiv,
      countQueries_gMul, countQueries_pure]
    dsimp only [uOpt, r, xSeed, ySeed, AffineData.eval_coords] at hfSeed hoSeed hqR hqY hqW ⊢
    refine ⟨(fun h ↦ by cases h), fun fS hfS ↦ ?_, by omega⟩
    cases hfS
    exact ⟨hfSeed, mkPt xSeed ySeed, ⟨by simpa using hx_slab, by simpa using hy_lo,
      by simpa using hy_hi⟩, hoSeed⟩

/-! ### Part 4: Precomputing `edgeQual` (`O(k²)`) and slab vertex filter (`O(k² log n)`) -/

private def precomputeFaceEdgesM {R : Type} [Inhabited R] (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) (hF hTarget : ℕ) :
    List ℕ → Array Bool → GeomM R (Array Bool)
  | [], arr => pure arr
  | h :: rest, arr => do
    gTick
    let e := D.hedges[h]!
    match e.supp with
    | .arrLine i =>
      let half ← gConst (1 / 2)
      let sx ← gAdd e.origX e.dstX; let mx ← gMul sx half
      let sy ← gAdd e.origY e.dstY; let my ← gMul sy half
      let (_, _, hAdd, _) ← crossStepDeltaM e.sign mx my 0 0 0 0 users[i]!
      let arr' := arr.set! h (decide (hF + hAdd ≥ hTarget))
      precomputeFaceEdgesM D users hF hTarget rest arr'
    | _ => precomputeFaceEdgesM D users hF hTarget rest arr

private def precomputeEdgesLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) (hourArr : Array ℕ) (hTarget : ℕ) :
    List ℕ → Array Bool → GeomM R (Array Bool)
  | [], arr => pure arr
  | f :: rest, arr => do
    gTick
    let arr1 ← precomputeFaceEdgesM D users hourArr[f]! hTarget D.faces[f]! arr
    precomputeEdgesLoopM D users hourArr hTarget rest arr1

/-- Precompute a Boolean array `edgeQual` (indexed by half-edge ID) indicating which arrangement
half-edges of `D` have midpoint meeting closed hourglass threshold `hTarget`, in `O(k²)`. -/
def precomputeEdgeQualM {R : Type} [Inhabited R] (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) (hourArr : Array ℕ) (hTarget : ℕ) :
    GeomM R (Array Bool) :=
  precomputeEdgesLoopM D users hourArr hTarget (List.range D.faces.size)
    (Array.replicate D.hedges.size false)

theorem eval_precomputeEdgeQualM {H : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid H H.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {bowArr hourArr : Array ℕ}
    (hcnt : ∀ f < D.faces.size,
      bowArr[f]! = exactBowCount H D f ∧ hourArr[f]! = exactHourCount H D f)
    (hTarget : ℕ) :
    let eqArr := (precomputeEdgeQualM D users hourArr hTarget).eval realGeomOracle
    (∀ f < D.faces.size, ∀ h ∈ D.faces[f]!, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
      (eqArr[h]! = true ↔ pointHourCountClosed H (D.hedges[h]!).midPt ≥ hTarget)) ∧
    (precomputeEdgeQualM D users hourArr hTarget).countQueries realGeomOracle ≤
      32 * (Ls.length + 4) ^ 2 + 28 * (Ls.length + 3) * H.length := by
  have hface : ∀ (f : ℕ) (hf : f < D.faces.size) (hs : List ℕ)
      (hsub : ∀ h ∈ hs, h ∈ D.faces[f]!) (arr : Array Bool), arr.size = D.hedges.size →
      let out := (precomputeFaceEdgesM D users hourArr[f]! hTarget hs arr).eval realGeomOracle
      out.size = D.hedges.size ∧
      (∀ x, x ∉ hs → out[x]! = arr[x]!) ∧
      (∀ h ∈ hs, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
        (out[h]! = true ↔ pointHourCountClosed H (D.hedges[h]!).midPt ≥ hTarget)) ∧
      (precomputeFaceEdgesM D users hourArr[f]! hTarget hs arr).countQueries realGeomOracle ≤
        (hs.map (edgeScanCost D users)).sum := by
    intro f hf hs
    induction hs with
    | nil =>
      intro _ arr hsz
      simp only [precomputeFaceEdgesM, eval_pure, countQueries_pure, List.map_nil, List.sum_nil]
      exact ⟨hsz, fun _ _ ↦ trivial, (fun _ h ↦ by cases h), le_rfl⟩
    | cons h rest ih =>
      intro hsub arr hsz
      have hh : h ∈ D.faces[f]! := hsub h List.mem_cons_self
      have hrest : ∀ x ∈ rest, x ∈ D.faces[f]! := fun x hx ↦ hsub x (List.mem_cons_of_mem h hx)
      have hh_lt : h < D.hedges.size := ((hV.face_valid f hf).hedges_valid h hh).1
      simp only [precomputeFaceEdgesM, eval_bind, countQueries_bind, countQueries_gTick,
        List.map_cons, List.sum_cons]
      cases hsu : (D.hedges[h]!).supp with
      | arrLine i =>
        have hi : i < Ls.length := by
          have := ((hV.face_valid f hf).supp_valid h hh).1; rw [hsu] at this; exact this
        have hmid_on : (getLine Ls i).toLine2D.eval (D.hedges[h]!).midPt = 0 := by
          have hg := (hV.face_valid f hf).edge_geom h hh; rw [hsu] at hg
          simp only [EdgeSupport.toLine_arrLine] at hg
          have hmc : (D.hedges[h]!).midPt =
              (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
            apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq,
              HalfEdge.dstPt_eq] <;> ring
          rw [hmc, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
        have hmid_sat : ∀ j, j < Ls.length → j ≠ i →
            lineSat (faceSign f j) (getLine Ls j).toLine2D (D.hedges[h]!).midPt := fun j hj hjne ↦
          (hV.face_valid f hf).edge_facet h hh (.arrLine j) hj
            (by rw [hsu]; intro h1; cases h1; exact hjne rfl)
        have hstep := crossStepDeltaM_exact_on_edge hD hV hf hh hi hsu hmid_on hmid_sat
        have hmx : ((D.hedges[h]!).origX + (D.hedges[h]!).dstX) * ((1 / 2 : ℚ) : ℝ) =
            (D.hedges[h]!).midPt 0 := by simp [HalfEdge.midPt_eq]; ring
        have hmy : ((D.hedges[h]!).origY + (D.hedges[h]!).dstY) * ((1 / 2 : ℚ) : ℝ) =
            (D.hedges[h]!).midPt 1 := by simp [HalfEdge.midPt_eq]; ring
        simp only [eval_bind, countQueries_bind, eval_gConst, eval_gAdd, eval_gMul,
          countQueries_gConst, countQueries_gAdd, countQueries_gMul, hmx, hmy]
        set resC := (crossStepDeltaM (D.hedges[h]!).sign ((D.hedges[h]!).midPt 0)
          ((D.hedges[h]!).midPt 1) 0 0 0 0 users[i]!).eval realGeomOracle
        have hqC : (crossStepDeltaM (D.hedges[h]!).sign ((D.hedges[h]!).midPt 0)
            ((D.hedges[h]!).midPt 1) 0 0 0 0 users[i]!).countQueries realGeomOracle ≤
            7 * users[i]!.length :=
          countQueries_crossStepDeltaM_le _ _ _ 0 0 0 0 users[i]!
        set bVal : Bool := decide (hourArr[f]! + resC.2.2.1 ≥ hTarget)
        obtain ⟨h1, h2, h3, hqR⟩ := ih hrest (arr.set! h bVal)
          ((array_size_set! _ _ _).trans hsz)
        refine ⟨h1, fun x hx ↦ ?_, fun h' hh' i' hi' hsu' ↦ ?_, ?_⟩
        · have hxne : x ≠ h := fun he ↦ hx (he ▸ List.mem_cons_self)
          have hxr : x ∉ rest := fun hm ↦ hx (List.mem_cons_of_mem h hm)
          rw [h2 x hxr, array_getElem!_set!_ne arr hxne bVal]
        · rcases List.mem_cons.1 hh' with rfl | hmr
          · by_cases hhr : h' ∈ rest
            · exact h3 h' hhr i' hi' hsu'
            · rw [h2 h' hhr, array_getElem!_set!_self arr (hsz.symm ▸ hh_lt) bVal]
              simp only [bVal, decide_eq_true_eq, (hcnt f hf).2]
              dsimp only [resC]; rw [hstep.2.2.1]
          · exact h3 h' hmr i' hi' hsu'
        · have hec : edgeScanCost D users h = 7 * users[i]!.length + 6 :=
            edgeScanCost_of_arrLine hsu
          dsimp only [bVal, resC] at hqR ⊢
          omega
      | boxLeft =>
        dsimp only
        obtain ⟨h1, h2, h3, hqR⟩ := ih hrest arr hsz
        refine ⟨h1, fun x hx ↦ h2 x (fun hm ↦ hx (List.mem_cons_of_mem h hm)),
          fun h' hh' i' hi' hsu' ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hh' with rfl | hmr
          · rw [hsu] at hsu'; cases hsu'
          · exact h3 h' hmr i' hi' hsu'
        · have hec : edgeScanCost D users h = 1 :=
            edgeScanCost_of_box (by rw [hsu]; rfl)
          omega
      | boxRight =>
        dsimp only
        obtain ⟨h1, h2, h3, hqR⟩ := ih hrest arr hsz
        refine ⟨h1, fun x hx ↦ h2 x (fun hm ↦ hx (List.mem_cons_of_mem h hm)),
          fun h' hh' i' hi' hsu' ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hh' with rfl | hmr
          · rw [hsu] at hsu'; cases hsu'
          · exact h3 h' hmr i' hi' hsu'
        · have hec : edgeScanCost D users h = 1 :=
            edgeScanCost_of_box (by rw [hsu]; rfl)
          omega
      | boxBottom =>
        dsimp only
        obtain ⟨h1, h2, h3, hqR⟩ := ih hrest arr hsz
        refine ⟨h1, fun x hx ↦ h2 x (fun hm ↦ hx (List.mem_cons_of_mem h hm)),
          fun h' hh' i' hi' hsu' ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hh' with rfl | hmr
          · rw [hsu] at hsu'; cases hsu'
          · exact h3 h' hmr i' hi' hsu'
        · have hec : edgeScanCost D users h = 1 :=
            edgeScanCost_of_box (by rw [hsu]; rfl)
          omega
      | boxTop =>
        dsimp only
        obtain ⟨h1, h2, h3, hqR⟩ := ih hrest arr hsz
        refine ⟨h1, fun x hx ↦ h2 x (fun hm ↦ hx (List.mem_cons_of_mem h hm)),
          fun h' hh' i' hi' hsu' ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hh' with rfl | hmr
          · rw [hsu] at hsu'; cases hsu'
          · exact h3 h' hmr i' hi' hsu'
        · have hec : edgeScanCost D users h = 1 :=
            edgeScanCost_of_box (by rw [hsu]; rfl)
          omega
  -- Half-edges of distinct faces are disjoint (`(D.hedges[h]!).face = f`), so later faces never
  -- overwrite earlier faces' entries!
  have hloop : ∀ (fs : List ℕ) (hnd : fs.Nodup) (hlt : ∀ f ∈ fs, f < D.faces.size)
      (arr : Array Bool), arr.size = D.hedges.size →
      let out := (precomputeEdgesLoopM D users hourArr hTarget fs arr).eval realGeomOracle
      (∀ x, (∀ f ∈ fs, x ∉ D.faces[f]!) → out[x]! = arr[x]!) ∧
      (∀ f ∈ fs, ∀ h ∈ D.faces[f]!, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
        (out[h]! = true ↔ pointHourCountClosed H (D.hedges[h]!).midPt ≥ hTarget)) ∧
      (precomputeEdgesLoopM D users hourArr hTarget fs arr).countQueries realGeomOracle ≤
        fs.length + (fs.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := by
    intro fs
    induction fs with
    | nil =>
      intro _ _ arr _
      simp only [precomputeEdgesLoopM, eval_pure, countQueries_pure, List.length_nil, List.map_nil,
        List.sum_nil]
      exact ⟨fun _ _ ↦ trivial, (fun _ h ↦ by cases h), le_rfl⟩
    | cons f rest ih =>
      intro hnd hlt arr hsz
      obtain ⟨hf_not, hnd_r⟩ := List.nodup_cons.1 hnd
      have hf : f < D.faces.size := hlt f List.mem_cons_self
      have hlt_r : ∀ g ∈ rest, g < D.faces.size := fun g hg ↦ hlt g (List.mem_cons_of_mem f hg)
      obtain ⟨hsz1, hpres1, hspec1, hq1⟩ := hface f hf D.faces[f]! (fun _ h ↦ h) arr hsz
      set arr1 := (precomputeFaceEdgesM D users hourArr[f]! hTarget D.faces[f]! arr).eval
        realGeomOracle
      obtain ⟨hpres2, hspec2, hq2⟩ := ih hnd_r hlt_r arr1 hsz1
      simp only [precomputeEdgesLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons, List.map_cons, List.sum_cons]
      dsimp only [arr1] at hq2
      refine ⟨fun x hx ↦ ?_, fun g hg h hh i hi hsu ↦ ?_, by omega⟩
      · rw [hpres2 x fun g hg ↦ hx g (List.mem_cons_of_mem f hg)]
        exact hpres1 x (hx f List.mem_cons_self)
      · rcases List.mem_cons.1 hg with rfl | hmr
        · have hnot_r : ∀ g' ∈ rest, h ∉ D.faces[g']! := by
            intro g' hg' hhg'
            have h1 := ((hV.face_valid g hf).hedges_valid h hh).2
            have h2 := ((hV.face_valid g' (hlt_r g' hg')).hedges_valid h hhg').2
            have : g = g' := h1.symm.trans h2
            exact hf_not (this ▸ hg')
          rw [hpres2 h hnot_r]
          exact hspec1 h hh i hi hsu
        · exact hspec2 g hmr h hh i hi hsu
  obtain ⟨_, hspec, hq⟩ := hloop (List.range D.faces.size) List.nodup_range
    (fun f hf ↦ List.mem_range.1 hf) (Array.replicate D.hedges.size false) (by simp)
  rw [List.length_range] at hq
  have hfsz := faces_size_le hV
  have hscan := sum_all_edgeScanCost_le hD hV (List.range D.faces.size) List.nodup_range
    (fun f hf ↦ List.mem_range.1 hf)
  simp only [precomputeEdgeQualM]
  exact ⟨fun f hf h hh i hi hsu ↦ hspec f (List.mem_range.2 hf) h hh i hi hsu, by omega⟩

private def getSlab {R : Type} [Inhabited R] (slabArr : Array (BowtieSlab R)) (i : ℕ) :
    BowtieSlab R :=
  slabArr.getD i ⟨none, none, ⟨default, default⟩, ⟨default, default⟩⟩

/-- Binary search in a nonempty `ValidBowtieSlabs` array `slabArr` for the smallest index `j`
with `(getSlab slabArr j).xHi = none ∨ x ≤ b_j`. -/
private def findSlabIdxAuxM {R : Type} [Inhabited R] (slabArr : Array (BowtieSlab R)) (x : R) :
    ℕ → ℕ → ℕ → GeomM R ℕ
  | 0, _, hi => pure hi
  | fuel + 1, lo, hi => do
    gTick
    if lo < hi then
      let mid := (lo + hi) / 2
      match (getSlab slabArr mid).xHi with
      | none => findSlabIdxAuxM slabArr x fuel lo mid
      | some b =>
        let isLe ← gLe x b
        if isLe then findSlabIdxAuxM slabArr x fuel lo mid
        else findSlabIdxAuxM slabArr x fuel (mid + 1) hi
    else pure hi

/-- Test whether `(vx, vy)` belongs to `⋃ T ∈ slabs, T.toSet` in `O(log(slabArr.size + 1))`. -/
def pointInSlabsM {R : Type} [Inhabited R] (slabArr : Array (BowtieSlab R)) (vx vy : R) :
    GeomM R Bool := do
  let j ← findSlabIdxAuxM slabArr vx (Nat.clog 2 (slabArr.size + 1) + 1) 0 (slabArr.size - 1)
  let T := getSlab slabArr j
  let lp ← gMul T.lower.a vx; let lv ← gAdd lp T.lower.b
  let up ← gMul T.upper.a vx; let uv ← gAdd up T.upper.b
  let b1 ← gLe lv vy
  let b2 ← gLe vy uv
  pure (b1 && b2)

private theorem validBowtieSlabs_getElem_props {L U : ℝ → ℝ} :
    ∀ {xLo : Option ℝ} {slabs : List (BowtieSlab ℝ)}, ValidBowtieSlabs L U xLo slabs →
      0 < slabs.length ∧
      (∀ i (hi : i < slabs.length),
        (i + 1 = slabs.length → slabs[i].xHi = none) ∧
        (∀ hnext : i + 1 < slabs.length, ∃ b, slabs[i].xHi = some b ∧ slabs[i + 1].xLo = some b)) ∧
      (∀ i j (hij : i < j) (hj : j < slabs.length),
        ∀ b₁ b₂, (slabs[i]'(hij.trans hj)).xHi = some b₁ → slabs[j].xHi = some b₂ → b₁ < b₂) ∧
      (∀ i (hi : i < slabs.length) (x : ℝ),
        InClosedSlab slabs[i].xLo slabs[i].xHi x →
          slabs[i].lower.eval x = L x ∧ slabs[i].upper.eval x = U x) ∧
      (∀ i (hi : i < slabs.length) (a : ℝ), xLo = some a →
        ∀ b, slabs[i].xHi = some b → a < b) := by
  intro xLo slabs hV
  induction slabs generalizing xLo with
  | nil => exact False.elim hV
  | cons s rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hxLo, hxHi, hag⟩ := hV
      refine ⟨by simp, fun i hi ↦ ?_, fun i j hij hj ↦ by simp at hj; omega,
        fun i hi x hx ↦ ?_, fun i hi a ha b hb ↦ ?_⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact ⟨fun _ ↦ hxHi, fun h ↦ by simp at h⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hag x (hxLo ▸ hxHi ▸ hx)
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [hxHi] at hb
    | cons t ts =>
      obtain ⟨b, hxLo, hxHi, hlt, hag, hVt⟩ := hV
      obtain ⟨hlen, hstep, hmono, hev, hgt⟩ := ih hVt
      have ht_xLo : t.xLo = some b := by
        cases ts with
        | nil => exact hVt.1
        | cons _ _ => exact hVt.choose_spec.1
      refine ⟨by simp, fun i hi ↦ ?_, fun i j hij hj b₁ b₂ hb1 hb2 ↦ ?_,
        fun i hi x hx ↦ ?_, fun i hi a ha c hc ↦ ?_⟩
      · cases i with
        | zero =>
          simp only [List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨fun h ↦ by omega, fun _ ↦ ⟨b, hxHi, ht_xLo⟩⟩
        | succ i' =>
          have hi' : i' < (t :: ts).length := by simp only [List.length_cons] at hi ⊢; omega
          obtain ⟨h1, h2⟩ := hstep i' hi'
          exact ⟨fun h ↦ h1 (by simp only [List.length_cons] at h ⊢; omega),
            fun h ↦ h2 (by simp only [List.length_cons] at h ⊢; omega)⟩
      · cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb1 hb2
            rw [hxHi] at hb1; cases hb1
            exact hgt j' (by simp only [List.length_cons] at hj ⊢; omega) b rfl b₂ hb2
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact hmono i' j' (by omega) (by simp only [List.length_cons] at hj ⊢; omega)
              b₁ b₂ hb1 hb2
      · cases i with
        | zero => exact hag x (hxLo ▸ hxHi ▸ hx)
        | succ i' => exact hev i' (by simp only [List.length_cons] at hi ⊢; omega) x hx
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, hxHi, Option.some.injEq] at hc
          subst hc; rw [ha] at hlt; exact hlt
        | succ i' =>
          have hbc := hgt i' (by simp only [List.length_cons] at hi ⊢; omega) b rfl c hc
          rw [ha, optLt_some_some] at hlt; linarith

theorem eval_pointInSlabsM {L U : ℝ → ℝ} {slabs : List (BowtieSlab ℝ)}
    (hV : ValidBowtieSlabs L U none slabs) (vx vy : ℝ) :
    ((pointInSlabsM slabs.toArray vx vy).eval realGeomOracle = true ↔
      mkPt vx vy ∈ (⋃ T ∈ slabs, T.toSet)) ∧
    (pointInSlabsM slabs.toArray vx vy).countQueries realGeomOracle ≤
      2 * (Nat.clog 2 (slabs.length + 1) + 1) + 6 := by
  obtain ⟨hlen, hstep, hmono, hev, _⟩ := validBowtieSlabs_getElem_props hV
  set arr := slabs.toArray
  have hsz : arr.size = slabs.length := List.size_toArray
  have hget : ∀ i (hi : i < slabs.length), getSlab arr i = slabs[i] := fun i hi ↦ by
    simp [getSlab, Array.getD, arr, hi]
  have hxLo0 : slabs[0].xLo = none := by
    cases slabs with
    | nil => exact False.elim hV
    | cons s rest =>
      cases rest with
      | nil => exact hV.1
      | cons _ _ => exact hV.choose_spec.1
  have hbin : ∀ (fuel lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi < slabs.length), hi - lo < 2 ^ fuel →
      (∀ i (hil : i < lo),
        ∃ b, (slabs[i]'(by omega)).xHi = some b ∧ b < vx) →
      (∀ b, slabs[hi].xHi = some b → vx ≤ b) →
      let j := (findSlabIdxAuxM arr vx fuel lo hi).eval realGeomOracle
      ∃ hj : j < slabs.length, InClosedSlab slabs[j].xLo slabs[j].xHi vx ∧
      (findSlabIdxAuxM arr vx fuel lo hi).countQueries realGeomOracle ≤ 2 * fuel := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hi hle hhi hpow hlo hhi_ok
      have heq : lo = hi := by simp at hpow; omega
      subst heq
      simp only [findSlabIdxAuxM, eval_pure, countQueries_pure]
      refine ⟨hhi, ⟨fun a ha ↦ ?_, hhi_ok⟩, le_rfl⟩
      cases lo with
      | zero => rw [hxLo0] at ha; cases ha
      | succ k =>
        obtain ⟨b, hb_hi, hb_lo⟩ := (hstep k (by omega)).2 (by omega)
        obtain ⟨b', hb'_hi, hlt'⟩ := hlo k (by omega)
        rw [hb_hi] at hb'_hi; cases hb'_hi; rw [hb_lo] at ha; cases ha; exact hlt'.le
    | succ f ih =>
      intro lo hi hle hhi hpow hlo hhi_ok
      by_cases hlt : lo < hi
      · set mid := (lo + hi) / 2
        have hmid_ge : lo ≤ mid := by omega
        have hmid_lt : mid < hi := by omega
        have hmid_sz : mid < slabs.length := hmid_lt.trans hhi
        have hpow_l : mid - lo < 2 ^ f := by rw [pow_succ] at hpow; omega
        have hpow_r : hi - (mid + 1) < 2 ^ f := by rw [pow_succ] at hpow; omega
        have hmid_eq : getSlab arr ((lo + hi) / 2) = slabs[mid] := hget mid hmid_sz
        simp only [findSlabIdxAuxM, hlt, ↓reduceIte, eval_bind, countQueries_bind,
          countQueries_gTick, hmid_eq]
        rcases Option.eq_none_or_eq_some slabs[mid].xHi with hxm | ⟨b, hxm⟩
        · simp only [hxm]
          obtain ⟨j1, j2, jq⟩ := ih lo mid hmid_ge hmid_sz hpow_l
            (fun i hil ↦ hlo i hil) (fun _ h ↦ by rw [hxm] at h; cases h)
          dsimp only [mid] at jq
          exact ⟨j1, j2, by omega⟩
        · simp only [hxm, eval_bind, countQueries_bind, countQueries_gLe]
          by_cases hxb : vx ≤ b
          · have hlt_t : (gLe vx b).eval realGeomOracle = true := (eval_gLe_eq_true _ _).2 hxb
            simp only [hlt_t, ↓reduceIte]
            obtain ⟨j1, j2, jq⟩ := ih lo mid hmid_ge hmid_sz hpow_l
              (fun i hil ↦ hlo i hil) (fun b' hb' ↦ by rw [hxm] at hb'; cases hb'; exact hxb)
            dsimp only [mid] at jq
            exact ⟨j1, j2, by omega⟩
          · have hlt_f : (gLe vx b).eval realGeomOracle = false := by
              rw [Bool.eq_false_iff]; intro h; exact hxb ((eval_gLe_eq_true _ _).1 h)
            simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
            have hlo' : ∀ i (him : i < mid + 1),
                ∃ b', (slabs[i]'(by omega)).xHi = some b' ∧ b' < vx := fun i him ↦ by
              by_cases he : i = mid
              · subst he; exact ⟨b, hxm, not_le.1 hxb⟩
              · obtain ⟨b', hb', _⟩ := (hstep i (by omega)).2 (by omega)
                exact ⟨b', hb', (hmono i mid (by omega) hmid_sz b' b hb' hxm).trans (not_le.1 hxb)⟩
            obtain ⟨j1, j2, jq⟩ := ih (mid + 1) hi (by omega) hhi hpow_r hlo' hhi_ok
            dsimp only [mid] at jq
            exact ⟨j1, j2, by omega⟩
      · have heq : lo = hi := by omega
        subst heq
        simp only [findSlabIdxAuxM, hlt, ↓reduceIte, eval_bind, eval_pure, countQueries_bind,
          countQueries_gTick, countQueries_pure]
        refine ⟨hhi, ⟨fun a ha ↦ ?_, hhi_ok⟩, by omega⟩
        cases lo with
        | zero => rw [hxLo0] at ha; cases ha
        | succ k =>
          obtain ⟨b, hb_hi, hb_lo⟩ := (hstep k (by omega)).2 (by omega)
          obtain ⟨b', hb'_hi, hlt'⟩ := hlo k (by omega)
          rw [hb_hi] at hb'_hi; cases hb'_hi; rw [hb_lo] at ha; cases ha; exact hlt'.le
  have hpow : (slabs.length - 1) - 0 < 2 ^ (Nat.clog 2 (slabs.length + 1) + 1) := by
    have h1 : slabs.length + 1 ≤ 2 ^ Nat.clog 2 (slabs.length + 1) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (slabs.length + 1) ≤ 2 ^ (Nat.clog 2 (slabs.length + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hlast_none : slabs[slabs.length - 1].xHi = none :=
    (hstep (slabs.length - 1) (by omega)).1 (by omega)
  obtain ⟨hj_lt, hj_cl, hqB⟩ := hbin (Nat.clog 2 (slabs.length + 1) + 1) 0 (slabs.length - 1)
    (Nat.zero_le _) (by omega) hpow (fun _ h ↦ by omega)
      (fun _ h ↦ by rw [hlast_none] at h; cases h)
  set j := (findSlabIdxAuxM arr vx (Nat.clog 2 (slabs.length + 1) + 1) 0 (slabs.length - 1)).eval
    realGeomOracle
  obtain ⟨hL_eq, hU_eq⟩ := hev j hj_lt vx hj_cl
  have hUnion := validBowtieSlabs_iUnion_eq hV
  simp only [pointInSlabsM, eval_bind, eval_gMul, eval_gAdd, eval_pure, countQueries_bind,
    countQueries_gMul, countQueries_gAdd, countQueries_gLe, countQueries_pure]
  have hsz' : slabs.toArray.size = slabs.length := hsz
  rw [hsz']
  refine ⟨?_, by dsimp only [arr] at hqB ⊢; omega⟩
  rw [hUnion, Bool.and_eq_true, eval_gLe_eq_true, eval_gLe_eq_true]
  change ((getSlab arr j).lower.eval vx ≤ vy ∧ vy ≤ (getSlab arr j).upper.eval vx) ↔ _
  rw [hget j hj_lt, hL_eq, hU_eq]
  simp only [Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
  exact ⟨fun h ↦ ⟨(fun _ h' ↦ by cases h'), h⟩, fun h ↦ h.2⟩

/-- Filter singleton vertex regions emitted by `emitVerticesM` against `slabArr` in
`O(vRegs.length * log(slabArr.size + 1))`. -/
def filterVerticesInSlabsM {R : Type} [Inhabited R] (slabArr : Array (BowtieSlab R)) :
    PlanarRegionData R → GeomM R (PlanarRegionData R)
  | [] => pure []
  | P :: rest => do
    gTick
    let rest' ← filterVerticesInSlabsM slabArr rest
    match P with
    | h0 :: _ :: h2 :: _ =>
      let ok ← pointInSlabsM slabArr h0.c h2.c
      if ok then pure (P :: rest') else pure rest'
    | _ => pure rest'

theorem eval_filterVerticesInSlabsM {L U : ℝ → ℝ} {slabs : List (BowtieSlab ℝ)}
    (hV : ValidBowtieSlabs L U none slabs) :
    ∀ (vRegs : PlanarRegionData ℝ),
      (∀ P ∈ vRegs, ∃ vx vy : ℝ, P = [⟨1, 0, vx⟩, ⟨-1, 0, -vx⟩, ⟨0, 1, vy⟩, ⟨0, -1, -vy⟩]) →
      ((filterVerticesInSlabsM slabs.toArray vRegs).eval realGeomOracle).toSet =
        vRegs.toSet ∩ (⋃ T ∈ slabs, T.toSet) ∧
      (filterVerticesInSlabsM slabs.toArray vRegs).countQueries realGeomOracle ≤
        vRegs.length * (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) := by
  intro vRegs
  induction vRegs with
  | nil =>
    intro _
    simp only [filterVerticesInSlabsM, eval_pure, countQueries_pure, List.length_nil, zero_mul]
    refine ⟨?_, le_rfl⟩
    ext p; simp
  | cons P rest ih =>
    intro hform
    obtain ⟨vx, vy, hP⟩ := hform P List.mem_cons_self
    obtain ⟨hsetR, hqR⟩ := ih fun Q hQ ↦ hform Q (List.mem_cons_of_mem P hQ)
    obtain ⟨hpt_iff, hqPt⟩ := eval_pointInSlabsM hV vx vy
    have hP_mem : ∀ p : Pt, p ∈ P.toSet ↔ p = mkPt vx vy := fun p ↦ by
      rw [hP]; simp only [mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ by apply pt_ext <;> simp <;> linarith,
        fun h ↦ by subst h; simp⟩
    simp only [filterVerticesInSlabsM, eval_bind, countQueries_bind, countQueries_gTick,
      List.length_cons, hP]
    by_cases hok : (pointInSlabsM slabs.toArray vx vy).eval realGeomOracle = true
    · simp only [hok, ↓reduceIte, eval_pure, countQueries_pure]
      refine ⟨?_, ?_⟩
      · ext p
        simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp, Set.mem_inter_iff]
        have hr_mem : (∃ Q ∈ (filterVerticesInSlabsM slabs.toArray rest).eval realGeomOracle,
            p ∈ Q.toSet) ↔ (∃ Q ∈ rest, p ∈ Q.toSet) ∧ p ∈ (⋃ T ∈ slabs, T.toSet) := by
          have := congrArg (p ∈ ·) hsetR
          simpa only [mem_planarRegionData_toSet, Set.mem_inter_iff] using eq_iff_iff.1 this
        rw [hr_mem]
        have hP_eq : p ∈ ConvexRegionData.toSet
            [⟨1, 0, vx⟩, ⟨-1, 0, -vx⟩, ⟨0, 1, vy⟩, ⟨0, -1, -vy⟩] ↔ p = mkPt vx vy := by
          rw [← hP]; exact hP_mem p
        rw [hP_eq]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hpt_iff.1 hok⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · have hmul : (rest.length + 1) * (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) =
            rest.length * (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) +
            (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) := by ring
        omega
    · have hokf : (pointInSlabsM slabs.toArray vx vy).eval realGeomOracle = false :=
        Bool.eq_false_iff.2 hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
      refine ⟨?_, ?_⟩
      · ext p
        rw [hsetR]
        simp only [Set.mem_inter_iff, mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp]
        have hP_eq : p ∈ ConvexRegionData.toSet
            [⟨1, 0, vx⟩, ⟨-1, 0, -vx⟩, ⟨0, 1, vy⟩, ⟨0, -1, -vy⟩] ↔ p = mkPt vx vy := by
          rw [← hP]; exact hP_mem p
        rw [hP_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd (hpt_iff.2 h2) hok
          · exact ⟨h1, h2⟩
      · have hmul : (rest.length + 1) * (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) =
            rest.length * (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) +
            (2 * (Nat.clog 2 (slabs.length + 1) + 1) + 7) := by ring
        omega

end Papers.arxiv_2604_23330

end
