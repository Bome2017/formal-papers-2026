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

public import Papers.arxiv_2604_23330.DCELSplit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DCEL Line-Walk Geometry, Edge Transitions, and Left-Wall Search

This module supplies all single-step geometric and algorithmic primitives needed by
`LineArrDCEL.lean` to walk a new line `Ls[k]` across a valid DCEL `𝒜_k` in `O(k)` queries:

* **Unsplit-face geometry**: `unsplitFace_atMost_one_pt_on_line`, `unsplitFace_constant_sign`, and
  `unsplitFace_upgrade` (`FaceValid Ls (k + 1)` for every face disjoint from `Ls[k]`).
* **Crossed-face `x`-interval and interior-vertex geometry**: `crossedFace_line_x_bounds`,
  `vertex_on_line_strict_inside_box`, `edge_through_interior_pt_arrLine`.
* **Interior edge-exit transition**: `nextCrossedFace_of_edge_exit`.
* **Left-wall starting edge & list update**: `findLeftEdgeLoopM`, `eval_findLeftEdgeLoopM_valid`,
  `replaceInListM`, `replaceInListPure`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

private theorem validSupport_succ {k : ℕ} {s : EdgeSupport} (hs : ValidSupport k s) :
    ValidSupport (k + 1) s := by
  cases s with
  | arrLine i => exact Nat.lt_succ_of_lt hs
  | _ => trivial

private theorem halfEdge_midPt_comb (e : HalfEdge ℝ) :
    e.midPt = (1 - (1 / 2 : ℝ)) • e.origPt + (1 / 2 : ℝ) • e.dstPt := by
  apply pt_ext <;> simp only [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] <;> ring

private theorem cellClosed_affine_comb {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} {p q : Pt} (hp : cellClosed Ls k xm ym σ p)
    (hq : cellClosed Ls k xm ym σ q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cellClosed Ls k xm ym σ ((1 - t) • p + t • q) := by
  intro s hs
  have h1 := hp s hs
  have h2 := hq s hs
  rw [lineSatClosed_iff_eval, Line2D.eval_affine_comb]
  rw [lineSatClosed_iff_eval] at h1 h2
  split_ifs at h1 h2 ⊢ <;> nlinarith

private theorem cellOpen_of_open_closed_comb {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} {q p : Pt} (hq : cellOpen Ls k xm ym σ q)
    (hp : cellClosed Ls k xm ym σ p) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    cellOpen Ls k xm ym σ ((1 - t) • q + t • p) := by
  intro s hs
  have h1 := hq s hs
  have h2 := hp s hs
  rw [lineSat_iff_eval, Line2D.eval_affine_comb]
  rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval] at h2
  split_ifs at h1 h2 ⊢ <;> nlinarith

/-! ### Part 1: Unsplit-face geometry and `FaceValid` upgrade -/

/-- Any face whose open cell is disjoint from `Ls[k]` meets `Ls[k]` in at most one point of its
closed cell. -/
theorem unsplitFace_atMost_one_pt_on_line {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (_hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    (hunsplit : ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → (Ls[k]).toLine2D.eval q ≠ 0)
    {p₁ p₂ : Pt} (hp₁ : cellClosed Ls k D.xm D.ym σ p₁) (hp₂ : cellClosed Ls k D.xm D.ym σ p₂)
    (hs₁ : (Ls[k]).toLine2D.eval p₁ = 0) (hs₂ : (Ls[k]).toLine2D.eval p₂ = 0) :
    p₁ = p₂ := by
  by_contra hne
  set m : Pt := (1 - (1 / 2 : ℝ)) • p₁ + (1 / 2 : ℝ) • p₂
  have hm_cl : cellClosed Ls k D.xm D.ym σ m :=
    cellClosed_affine_comb hp₁ hp₂ (by norm_num) (by norm_num)
  have hm_s0 : (Ls[k]).toLine2D.eval m = 0 := by
    rw [Line2D.eval_affine_comb, hs₁, hs₂]; ring
  have hm_not_open : ¬cellOpen Ls k D.xm D.ym σ m := fun ho ↦ hunsplit m ho hm_s0
  simp only [cellOpen_iff_forall, not_forall] at hm_not_open
  obtain ⟨s₀, hs₀, hnsat⟩ := hm_not_open
  have hm_s₀ : (s₀.toLine Ls D.xm D.ym).eval m = 0 := by
    have hcl := hm_cl s₀ hs₀
    rw [lineSatClosed_iff_eval] at hcl; rw [lineSat_iff_eval] at hnsat
    split_ifs at hcl hnsat <;> linarith
  have h1_s₀ : (s₀.toLine Ls D.xm D.ym).eval p₁ = 0 := by
    have h1 := hp₁ s₀ hs₀; have h2 := hp₂ s₀ hs₀
    rw [Line2D.eval_affine_comb] at hm_s₀
    rw [lineSatClosed_iff_eval] at h1 h2
    split_ifs at h1 h2 <;> linarith
  have h2_s₀ : (s₀.toLine Ls D.xm D.ym).eval p₂ = 0 := by
    have h1 := hp₁ s₀ hs₀; have h2 := hp₂ s₀ hs₀
    rw [Line2D.eval_affine_comb] at hm_s₀
    rw [lineSatClosed_iff_eval] at h1 h2
    split_ifs at h1 h2 <;> linarith
  have hset : (s₀.toLine Ls D.xm D.ym).toSet =
      ((EdgeSupport.arrLine k).toLine Ls D.xm D.ym).toSet := by
    rw [EdgeSupport.toLine_arrLine, getLine_eq_getElem hk]
    exact line2D_toSet_eq_of_two_pts hne h1_s₀ h2_s₀ hs₁ hs₂
  have hseq := suppLine_inj (Nat.succ_le_of_lt hk) hnodup hB (validSupport_succ hs₀)
    (show ValidSupport (k + 1) (.arrLine k) from Nat.lt_succ_self k) hset
  rw [hseq] at hs₀
  exact Nat.lt_irrefl k hs₀

/-- If `Ls[k]` avoids `cellOpen Ls k D.xm D.ym σ`, then `Ls[k]` has constant strict sign on it. -/
theorem unsplitFace_constant_sign {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length)
    (hunsplit : ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → (Ls[k]).toLine2D.eval q ≠ 0) :
    ∃ b : Bool, ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → lineSat b (Ls[k]).toLine2D q := by
  obtain ⟨q₀, hq₀⟩ := hfv.open_nonempty
  have hne0 := hunsplit q₀ hq₀
  refine ⟨decide (0 < (Ls[k]).toLine2D.eval q₀), fun q hq ↦ ?_⟩
  have hneq := hunsplit q hq
  by_cases hpos0 : 0 < (Ls[k]).toLine2D.eval q₀
  · simp only [decide_eq_true_eq, hpos0, lineSat_iff_eval, ↓reduceIte]
    by_contra hle
    have hnegq : (Ls[k]).toLine2D.eval q < 0 := lt_of_le_of_ne (not_lt.1 hle) hneq
    set t := (Ls[k]).toLine2D.eval q₀ / ((Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval q)
    have hden : 0 < (Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval q := by linarith
    have ht0 : 0 < t := div_pos hpos0 hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    have hcomb := cellOpen_of_open_closed_comb hq₀ (cellOpen_subset_cellClosed hq) ht0.le ht1
    have hs0 : (Ls[k]).toLine2D.eval ((1 - t) • q₀ + t • q) = 0 := by
      rw [Line2D.eval_affine_comb]; dsimp only [t]; field_simp [hden.ne']; ring
    exact hunsplit _ hcomb hs0
  · have hneg0 : (Ls[k]).toLine2D.eval q₀ < 0 := lt_of_le_of_ne (not_lt.1 hpos0) hne0
    simp only [decide_eq_true_eq, hpos0, lineSat_iff_eval, ↓reduceIte]
    by_contra hge
    have hposq : 0 < (Ls[k]).toLine2D.eval q := lt_of_le_of_ne (not_lt.1 hge) hneq.symm
    set t := (Ls[k]).toLine2D.eval q₀ / ((Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval q)
    have hden : (Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval q < 0 := by linarith
    have ht0 : 0 < t := div_pos_of_neg_of_neg hneg0 hden
    have ht1 : t < 1 := (div_lt_one_of_neg hden).2 (by linarith)
    have hcomb := cellOpen_of_open_closed_comb hq₀ (cellOpen_subset_cellClosed hq) ht0.le ht1
    have hs0 : (Ls[k]).toLine2D.eval ((1 - t) • q₀ + t • q) = 0 := by
      rw [Line2D.eval_affine_comb]; dsimp only [t]; have hne := hden.ne; field_simp; ring
    exact hunsplit _ hcomb hs0

/-- Any point in `cellClosed` of an unsplit face with constant strict sign `b` satisfies weak
`lineSatClosed b` on `Ls[k]`. -/
theorem unsplitFace_closed_sat {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) {b : Bool}
    (hconst : ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → lineSat b (Ls[k]).toLine2D q)
    {p : Pt} (hp : cellClosed Ls k D.xm D.ym σ p) :
    lineSatClosed b (Ls[k]).toLine2D p := by
  obtain ⟨q₀, hq₀⟩ := hfv.open_nonempty
  have hq0_sat := hconst q₀ hq₀
  rw [lineSat_iff_eval] at hq0_sat; rw [lineSatClosed_iff_eval]
  by_contra hbad
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq0_sat hbad
    have hp_pos : 0 < (Ls[k]).toLine2D.eval p := not_le.1 hbad
    set t := (Ls[k]).toLine2D.eval q₀ / ((Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval p)
    have hden : (Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval p < 0 := by linarith
    have ht0 : 0 < t := div_pos_of_neg_of_neg hq0_sat hden
    have ht1 : t < 1 := (div_lt_one_of_neg hden).2 (by linarith)
    have hm := cellOpen_of_open_closed_comb hq₀ hp ht0.le ht1
    have hms := hconst _ hm
    simp only [lineSat_iff_eval, Bool.false_eq_true, ↓reduceIte, Line2D.eval_affine_comb] at hms
    have h0 : (1 - t) * (Ls[k]).toLine2D.eval q₀ + t * (Ls[k]).toLine2D.eval p = 0 := by
      dsimp only [t]; have hne := hden.ne; field_simp; ring
    linarith
  · simp only [↓reduceIte] at hq0_sat hbad
    have hp_neg : (Ls[k]).toLine2D.eval p < 0 := not_le.1 hbad
    set t := (Ls[k]).toLine2D.eval q₀ / ((Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval p)
    have hden : 0 < (Ls[k]).toLine2D.eval q₀ - (Ls[k]).toLine2D.eval p := by linarith
    have ht0 : 0 < t := div_pos hq0_sat hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    have hm := cellOpen_of_open_closed_comb hq₀ hp ht0.le ht1
    have hms := hconst _ hm
    simp only [lineSat_iff_eval, ↓reduceIte, Line2D.eval_affine_comb] at hms
    have h0 : (1 - t) * (Ls[k]).toLine2D.eval q₀ + t * (Ls[k]).toLine2D.eval p = 0 := by
      dsimp only [t]; field_simp [hden.ne']; ring
    linarith

/-- **Unsplit face upgrade**: if `Ls[k]` has constant strict sign `b` on `cellOpen f`, then `f`
remains a valid face at level `k + 1` with sign vector `updateSign σ k b`. -/
theorem unsplitFace_upgrade {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym) {b : Bool}
    (hconst : ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → lineSat b (Ls[k]).toLine2D q) :
    FaceValid Ls (k + 1) D f (updateSign σ k b) := by
  have hunsplit : ∀ q : Pt, cellOpen Ls k D.xm D.ym σ q → (Ls[k]).toLine2D.eval q ≠ 0 := by
    intro q hq h0
    have hs := hconst q hq
    rw [lineSat_iff_eval, h0] at hs; split_ifs at hs <;> linarith
  refine ⟨hfv.f_lt, ?_, hfv.cyc_ne, hfv.hedges_valid, ?_, hfv.supp_nodup, ?_, ?_, ?_,
    hfv.cyc_chain, ?_⟩
  · obtain ⟨q, hq⟩ := hfv.open_nonempty
    refine ⟨q, fun s hs ↦ ?_⟩
    cases s with
    | arrLine i =>
      by_cases hik : i = k
      · subst hik
        simpa [getLine_eq_getElem hk] using hconst q hq
      · have hi : ValidSupport k (.arrLine i) := by simp only [validSupport_arrLine] at hs ⊢; omega
        rw [split_suppSign_old σ k b hi]; exact hq (.arrLine i) hi
    | boxLeft => exact hq .boxLeft trivial
    | boxRight => exact hq .boxRight trivial
    | boxBottom => exact hq .boxBottom trivial
    | boxTop => exact hq .boxTop trivial
  · intro h hh
    have hv := hfv.supp_valid h hh
    rw [split_suppSign_old σ k b hv.1]
    exact ⟨validSupport_succ hv.1, hv.2⟩
  · intro h hh
    have hg := hfv.edge_geom h hh
    exact ⟨hg.1, hg.2.1, hg.2.2.1,
      split_cellClosed_upgrade hk b hg.2.2.2.1 (unsplitFace_closed_sat hfv hk hconst hg.2.2.2.1),
      split_cellClosed_upgrade hk b hg.2.2.2.2 (unsplitFace_closed_sat hfv hk hconst hg.2.2.2.2)⟩
  · intro h hh s hs hsne
    by_cases hsk : s = .arrLine k
    · subst hsk
      have hg := hfv.edge_geom h hh
      have ho := unsplitFace_closed_sat hfv hk hconst hg.2.2.2.1
      have hd := unsplitFace_closed_sat hfv hk hconst hg.2.2.2.2
      simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
        getLine_eq_getElem hk]
      rw [lineSat_iff_eval, halfEdge_midPt_comb, Line2D.eval_affine_comb]
      rw [lineSatClosed_iff_eval] at ho hd
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at ho hd ⊢
        by_contra hge
        have ho0 : (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt = 0 := by linarith
        have hd0 : (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt = 0 := by linarith
        exact hg.1 (unsplitFace_atMost_one_pt_on_line hfv hk hnodup hB hunsplit
          hg.2.2.2.1 hg.2.2.2.2 ho0 hd0)
      · simp only [↓reduceIte] at ho hd ⊢
        by_contra hle
        have ho0 : (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt = 0 := by linarith
        have hd0 : (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt = 0 := by linarith
        exact hg.1 (unsplitFace_atMost_one_pt_on_line hfv hk hnodup hB hunsplit
          hg.2.2.2.1 hg.2.2.2.2 ho0 hd0)
    · have hs_k : ValidSupport k s := by
        cases s with
        | arrLine i =>
          simp only [validSupport_arrLine] at hs ⊢
          have : i ≠ k := fun h ↦ hsk (by rw [h]); omega
        | _ => trivial
      rw [split_suppSign_old σ k b hs_k]
      exact hfv.edge_facet h hh s hs_k hsne
  · intro h hh q hq
    exact hfv.edge_ccw h hh q (split_cellOpen_downgrade hk b hq).1
  · intro s hs ⟨p, hp0, hp_other⟩
    by_cases hsk : s = .arrLine k
    · subst hsk
      have hp_open : cellOpen Ls k D.xm D.ym σ p := by
        intro s' hs'
        have hne : s' ≠ .arrLine k := by
          intro heq; rw [heq] at hs'; exact Nat.lt_irrefl k hs'
        have h1 := hp_other s' (validSupport_succ hs') hne
        rwa [split_suppSign_old σ k b hs'] at h1
      simp only [EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk] at hp0
      exact absurd hp0 (hunsplit p hp_open)
    · have hs_k : ValidSupport k s := by
        cases s with
        | arrLine i =>
          simp only [validSupport_arrLine] at hs ⊢
          have : i ≠ k := fun h ↦ hsk (by rw [h]); omega
        | _ => trivial
      exact hfv.facet_covered s hs_k ⟨p, hp0, fun s' hs' hne ↦ by
        have h1 := hp_other s' (validSupport_succ hs') hne
        rwa [split_suppSign_old σ k b hs'] at h1⟩

/-! ### Part 2: Crossed-face `x`-bounds and interior-vertex box geometry -/

/-- Every point on `cellClosed f ∩ Ls[k]` of a crossed face `f` lies in `[qIn 0, qOut 0]`. -/
theorem crossedFace_line_x_bounds {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) {q₀ : Pt}
    (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    {hIn hOut : ℕ} (hIn_mem : hIn ∈ D.faces[f]!) (hOut_mem : hOut ∈ D.faces[f]!)
    (hqIn_lt : (edgeCrossPt (D.hedges[hIn]!) ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).dstPt)) 0 < q₀ 0)
    (hqOut_gt : q₀ 0 < (edgeCrossPt (D.hedges[hOut]!)
      ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt)) 0)
    (hqIn_on : ((D.hedges[hIn]!).supp.toLine Ls D.xm D.ym).eval
      (edgeCrossPt (D.hedges[hIn]!) ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).origPt)
        ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).dstPt)) = 0)
    (hqOut_on : ((D.hedges[hOut]!).supp.toLine Ls D.xm D.ym).eval
      (edgeCrossPt (D.hedges[hOut]!) ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
        ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt)) = 0)
    (hqIn_s0 : (Ls[k]).toLine2D.eval
      (edgeCrossPt (D.hedges[hIn]!) ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).origPt)
        ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).dstPt)) = 0)
    (hqOut_s0 : (Ls[k]).toLine2D.eval
      (edgeCrossPt (D.hedges[hOut]!) ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
        ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt)) = 0)
    {p : Pt} (hp : cellClosed Ls k D.xm D.ym σ p) (hp_on : (Ls[k]).toLine2D.eval p = 0) :
    (edgeCrossPt (D.hedges[hIn]!) ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).dstPt)) 0 ≤ p 0 ∧
    p 0 ≤ (edgeCrossPt (D.hedges[hOut]!) ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt)) 0 := by
  set qIn := edgeCrossPt (D.hedges[hIn]!) ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).origPt)
    ((Ls[k]).toLine2D.eval (D.hedges[hIn]!).dstPt)
  set qOut := edgeCrossPt (D.hedges[hOut]!) ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
    ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt)
  have hy : ∀ r : Pt, (Ls[k]).toLine2D.eval r = 0 →
      r 1 = (Ls[k]).slope * r 0 + (Ls[k]).intercept := by
    intro r hr; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr; linarith
  constructor
  · by_contra hlt; push Not at hlt
    set t := (q₀ 0 - qIn 0) / (q₀ 0 - p 0)
    have hden : 0 < q₀ 0 - p 0 := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    have hcomb_eq : (1 - t) • q₀ + t • p = qIn := by
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hy q₀ hq₀_on, hy p hp_on, hy qIn hqIn_s0, t]
        field_simp [hden.ne']; ring
    have hopen := hcomb_eq ▸ cellOpen_of_open_closed_comb hq₀ hp ht0.le ht1
    have hs := hopen (D.hedges[hIn]!).supp (hfv.supp_valid hIn hIn_mem).1
    rw [lineSat_iff_eval, hqIn_on] at hs; split_ifs at hs <;> linarith
  · by_contra hgt; push Not at hgt
    set t := (qOut 0 - q₀ 0) / (p 0 - q₀ 0)
    have hden : 0 < p 0 - q₀ 0 := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    have hcomb_eq : (1 - t) • q₀ + t • p = qOut := by
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hy q₀ hq₀_on, hy p hp_on, hy qOut hqOut_s0, t]
        field_simp [hden.ne']; ring
    have hopen := hcomb_eq ▸ cellOpen_of_open_closed_comb hq₀ hp ht0.le ht1
    have hs := hopen (D.hedges[hOut]!).supp (hfv.supp_valid hOut hOut_mem).1
    rw [lineSat_iff_eval, hqOut_on] at hs; split_ifs at hs <;> linarith

/-- Any vertex `v = eOut.origPt` of a valid face `f` lying on `Ls[k]` sits strictly inside the
open bounding box `(-D.xm, D.xm) × (-D.ym, D.ym)`. -/
theorem vertex_on_line_strict_inside_box {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {hOut : ℕ} (hOut_mem : hOut ∈ D.faces[f]!)
    (hv_on : (Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt = 0) :
    let v := (D.hedges[hOut]!).origPt;
    -D.xm < v 0 ∧ v 0 < D.xm ∧ -D.ym < v 1 ∧ v 1 < D.ym := by
  intro v
  have hg := hfv.edge_geom hOut hOut_mem
  have hv_box := (cellClosed_iff Ls k D.xm D.ym σ v).1 hg.2.2.2.1
  have hv_abs_x : |v 0| ≤ D.xm := abs_le.2 ⟨hv_box.1.1, hv_box.1.2.1⟩
  have hv_y_eq : v 1 = (Ls[k]).eval (v 0) := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords] at hv_on
    simp only [NonVerticalLine.eval_coords]; linarith
  have hv_abs_y : |v 1| < D.ym := by
    rw [hv_y_eq]; exact bbox_abs_eval_lt hB (List.getElem_mem hk) hv_abs_x
  have ⟨hy1, hy2⟩ := abs_lt.1 hv_abs_y
  have hlen2 : 2 ≤ (D.faces[f]!).length := face_cyc_length_ge_two hfv
  obtain ⟨idx, hidx, hget_out⟩ := List.mem_iff_getElem.1 hOut_mem
  set prevIdx := (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length
  have hprev_lt : prevIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
  have hprev_ne : prevIdx ≠ idx := by
    dsimp only [prevIdx]
    by_cases h0 : idx = 0
    · subst h0; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : idx + (D.faces[f]!).length - 1 = (idx - 1) + (D.faces[f]!).length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hprev_succ : (prevIdx + 1) % (D.faces[f]!).length = idx := by
    dsimp only [prevIdx]
    by_cases h0 : idx = 0
    · subst h0
      have h1 : (0 + (D.faces[f]!).length - 1) % (D.faces[f]!).length =
          (D.faces[f]!).length - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show (D.faces[f]!).length - 1 + 1 = (D.faces[f]!).length by omega, Nat.mod_self]
    · have h1 : (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length = idx - 1 := by
        rw [show idx + (D.faces[f]!).length - 1 = (idx - 1) + (D.faces[f]!).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx]
  set hPrev := (D.faces[f]!)[prevIdx]
  have hPrev_mem : hPrev ∈ D.faces[f]! := List.getElem_mem hprev_lt
  have hv_prev_dst : (D.hedges[hPrev]!).dstPt = v := by
    have hch := hfv.cyc_chain prevIdx hprev_lt
    rw [hprev_succ, getElem!_pos _ idx hidx, hget_out] at hch
    exact hch
  have hsupp_ne : (D.hedges[hPrev]!).supp ≠ (D.hedges[hOut]!).supp := by
    intro heq
    have h1 : ((D.faces[f]!).map fun h ↦ (D.hedges[h]!).supp)[prevIdx]'(by simpa using hprev_lt) =
        ((D.faces[f]!).map fun h ↦ (D.hedges[h]!).supp)[idx]'(by simpa using hidx) := by
      simpa [hPrev, hget_out] using heq
    exact hprev_ne ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1)
  have hwall_contra : ∀ (s : EdgeSupport), ValidSupport k s →
      (s.toLine Ls D.xm D.ym).eval v = 0 →
      (v 0 = -D.xm → s ≠ .boxLeft → False) ∧ (v 0 = D.xm → s ≠ .boxRight → False) := by
    intro s hs hv_s
    have hxm_pos : 0 < D.xm := hB.1
    constructor
    · intro hx hne
      cases s with
      | boxLeft => exact hne rfl
      | boxRight =>
        simp [Line2D.eval_coords, hx] at hv_s; linarith
      | boxBottom =>
        simp [Line2D.eval_coords] at hv_s; linarith
      | boxTop =>
        simp [Line2D.eval_coords] at hv_s; linarith
      | arrLine i =>
        have hi : i < Ls.length := Nat.lt_trans hs hk
        simp only [EdgeSupport.toLine_arrLine,
            getLine_eq_getElem hi, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
              NonVerticalLine.toLine2D_c, Line2D.eval_coords, hx] at hv_s
        have hli : (Ls[i]).eval (-D.xm) = (Ls[k]).eval (-D.xm) := by
          have hv1 : v 1 = (Ls[k]).eval (-D.xm) := by rw [← hx]; exact hv_y_eq
          simp only [NonVerticalLine.eval_coords] at hv1 ⊢; linarith
        have hne_l : Ls[i] ≠ Ls[k] := by
          intro heq
          have : i = k := (List.Nodup.getElem_inj_iff hnodup).1 heq
          simp only [validSupport_arrLine] at hs; omega
        exact (bbox_distinct_on_walls hB (List.getElem_mem hi) (List.getElem_mem hk) hne_l).1 hli
    · intro hx hne
      cases s with
      | boxLeft =>
        simp [Line2D.eval_coords, hx] at hv_s; linarith
      | boxRight => exact hne rfl
      | boxBottom =>
        simp [Line2D.eval_coords] at hv_s; linarith
      | boxTop =>
        simp [Line2D.eval_coords] at hv_s; linarith
      | arrLine i =>
        have hi : i < Ls.length := Nat.lt_trans hs hk
        simp only [EdgeSupport.toLine_arrLine,
            getLine_eq_getElem hi, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
              NonVerticalLine.toLine2D_c, Line2D.eval_coords, hx] at hv_s
        have hli : (Ls[i]).eval D.xm = (Ls[k]).eval D.xm := by
          have hv1 : v 1 = (Ls[k]).eval D.xm := by rw [← hx]; exact hv_y_eq
          simp only [NonVerticalLine.eval_coords] at hv1 ⊢; linarith
        have hne_l : Ls[i] ≠ Ls[k] := by
          intro heq
          have : i = k := (List.Nodup.getElem_inj_iff hnodup).1 heq
          simp only [validSupport_arrLine] at hs; omega
        exact (bbox_distinct_on_walls hB (List.getElem_mem hi) (List.getElem_mem hk) hne_l).2 hli
  have hv_prev_on : ((D.hedges[hPrev]!).supp.toLine Ls D.xm D.ym).eval v = 0 := by
    rw [← hv_prev_dst]; exact (hfv.edge_geom hPrev hPrev_mem).2.2.1
  have hx1 : -D.xm < v 0 := lt_of_le_of_ne hv_box.1.1 fun heq ↦ by
    by_cases h1 : (D.hedges[hOut]!).supp = .boxLeft
    · exact (hwall_contra _ (hfv.supp_valid hPrev hPrev_mem).1 hv_prev_on).1 heq.symm
        (fun h2 ↦ hsupp_ne (h2.trans h1.symm))
    · exact (hwall_contra _ (hfv.supp_valid hOut hOut_mem).1 hg.2.1).1 heq.symm h1
  have hx2 : v 0 < D.xm := lt_of_le_of_ne hv_box.1.2.1 fun heq ↦ by
    by_cases h1 : (D.hedges[hOut]!).supp = .boxRight
    · exact (hwall_contra _ (hfv.supp_valid hPrev hPrev_mem).1 hv_prev_on).2 heq
        (fun h2 ↦ hsupp_ne (h2.trans h1.symm))
    · exact (hwall_contra _ (hfv.supp_valid hOut hOut_mem).1 hg.2.1).2 heq h1
  exact ⟨hx1, hx2, hy1, hy2⟩

/-- Any half-edge passing through a point strictly inside `(-D.xm, D.xm) × (-D.ym, D.ym)` has
support `.arrLine i` for some `i < k`. -/
theorem edge_through_interior_pt_arrLine {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    {h : ℕ} (hh : h ∈ D.faces[f]!) {p : Pt}
    (hp_on : ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval p = 0)
    (hx1 : -D.xm < p 0) (hx2 : p 0 < D.xm) (hy1 : -D.ym < p 1) (hy2 : p 1 < D.ym) :
    ∃ i, i < k ∧ (D.hedges[h]!).supp = .arrLine i := by
  have hs := (hfv.supp_valid h hh).1
  cases hsupp : (D.hedges[h]!).supp with
  | arrLine i => rw [hsupp] at hs; exact ⟨i, hs, rfl⟩
  | boxLeft =>
    rw [hsupp] at hp_on; simp [Line2D.eval_coords] at hp_on; linarith
  | boxRight =>
    rw [hsupp] at hp_on; simp [Line2D.eval_coords] at hp_on; linarith
  | boxBottom =>
    rw [hsupp] at hp_on
    simp [Line2D.eval_coords] at hp_on; linarith
  | boxTop =>
    rw [hsupp] at hp_on
    simp [Line2D.eval_coords] at hp_on; linarith

/-! ### Part 3: Interior edge-exit transition -/

/-- **Edge-crossing transition**: when `Ls[k]` exits a crossed face `f` through the interior of
half-edge `hOut` (`0 < s(orig)` and `s(dst) < 0`), then:
- Either `hOut.supp = .boxRight`, `hOut.twin = none`, and `qOut 0 = D.xm`;
- Or `hOut.supp = .arrLine i` (`i < k`), `hOut.twin = some hTwin`, and `fNext = hTwin.face` is
  crossed by `Ls[k]` at a point `qNext ∈ cellOpen fNext` with `qOut 0 < qNext 0`. -/
theorem nextCrossedFace_of_edge_exit {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D faceSign) (hk : k < Ls.length)
    {f : ℕ} (hf : f < D.faces.size) {q₀ : Pt}
    (hq₀ : cellOpen Ls k D.xm D.ym (faceSign f) q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    {hOut : ℕ} (hOut_mem : hOut ∈ D.faces[f]!)
    (ho_pos : 0 < (Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
    (hd_neg : (Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt < 0)
    (hqOut_gt : q₀ 0 < (edgeCrossPt (D.hedges[hOut]!)
      ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[hOut]!).dstPt)) 0) :
    let eOut := D.hedges[hOut]!
    let qOut := edgeCrossPt eOut ((Ls[k]).toLine2D.eval eOut.origPt)
      ((Ls[k]).toLine2D.eval eOut.dstPt)
    (eOut.supp = .boxRight ∧ eOut.twin = none ∧ qOut 0 = D.xm) ∨
    (∃ i hTwin, i < k ∧ eOut.supp = .arrLine i ∧ eOut.twin = some hTwin ∧
      let fNext := (D.hedges[hTwin]!).face
      fNext < D.faces.size ∧ fNext ≠ f ∧ hTwin ∈ D.faces[fNext]! ∧
      ∃ qNext : Pt, cellOpen Ls k D.xm D.ym (faceSign fNext) qNext ∧
        (Ls[k]).toLine2D.eval qNext = 0 ∧ qOut 0 < qNext 0) := by
  intro eOut qOut
  have hfv := hV.face_valid f hf
  have hspec := edgeCrossPt_spec hfv hk hOut_mem (Or.inr (Or.inl ⟨ho_pos, hd_neg⟩))
  have hqOut_s0 : (Ls[k]).toLine2D.eval qOut = 0 := hspec.1
  have hqOut_cl : cellClosed Ls k D.xm D.ym (faceSign f) qOut := hspec.2.1
  have hqOut_on : (eOut.supp.toLine Ls D.xm D.ym).eval qOut = 0 := hspec.2.2.1
  have hqOut_t := hspec.2.2.2 ho_pos.ne'
  obtain ⟨ht0, ht1, hqOut_eq⟩ := hqOut_t
  have hq0_box := (cellOpen_iff Ls k D.xm D.ym (faceSign f) q₀).1 hq₀
  have hqOut_box := (cellClosed_iff Ls k D.xm D.ym (faceSign f) qOut).1 hqOut_cl
  have hqOut_y_eq : qOut 1 = (Ls[k]).eval (qOut 0) := by
    have h1 := hqOut_s0
    rw [NonVerticalLine.eval_toLine2D] at h1
    simp only [NonVerticalLine.eval_coords]; linarith
  have hqOut_abs_y : |qOut 1| < D.ym := by
    rw [hqOut_y_eq]
    exact bbox_abs_eval_lt hV.hbbox (List.getElem_mem hk)
      (abs_le.2 ⟨hqOut_box.1.1, hqOut_box.1.2.1⟩)
  have ⟨hy1, hy2⟩ := abs_lt.1 hqOut_abs_y
  have hts := hV.twin_symm f hf hOut hOut_mem
  have hs_v := (hfv.supp_valid hOut hOut_mem).1
  cases hsupp : eOut.supp with
  | boxLeft =>
    rw [hsupp, EdgeSupport.toLine_boxLeft, Line2D.eval_vertical] at hqOut_on; linarith
  | boxBottom =>
    rw [hsupp, EdgeSupport.toLine_boxBottom, Line2D.eval_horizontal] at hqOut_on; linarith
  | boxTop =>
    rw [hsupp, EdgeSupport.toLine_boxTop, Line2D.eval_horizontal] at hqOut_on; linarith
  | boxRight =>
    left
    rw [hsupp] at hts
    rw [hsupp, EdgeSupport.toLine_boxRight, Line2D.eval_vertical] at hqOut_on
    exact ⟨rfl, hts, by linarith⟩
  | arrLine i =>
    right
    rw [hsupp] at hts hs_v
    obtain ⟨hTwin, htw_eq, _, hfNext_lt, htw_mem, _, _, _, _, _, hfNext_ne, hsign_eq⟩ := hts
    refine ⟨i, hTwin, hs_v, rfl, htw_eq, hfNext_lt, hfNext_ne, htw_mem, ?_⟩
    have hqOut_strict : ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ .arrLine i →
        lineSat (suppSign (faceSign (D.hedges[hTwin]!).face) s')
          (s'.toLine Ls D.xm D.ym) qOut := by
      intro s' hs' hne
      have hss_eq : suppSign (faceSign (D.hedges[hTwin]!).face) s' =
          suppSign (faceSign f) s' := by
        cases s' with
        | arrLine j =>
          have hjne : j ≠ i := fun h ↦ hne (by rw [h])
          exact hsign_eq j hs' hjne
        | _ => rfl
      rw [hss_eq]
      have hmid := hfv.edge_facet hOut hOut_mem s' hs' (by rw [hsupp]; exact hne)
      have hg := hfv.edge_geom hOut hOut_mem
      have h1 := hg.2.2.2.1 s' hs'
      have h2 := hg.2.2.2.2 s' hs'
      rw [halfEdge_midPt_comb, lineSat_iff_eval, Line2D.eval_affine_comb] at hmid
      rw [lineSatClosed_iff_eval] at h1 h2
      have hqOut_eq' : qOut = (1 - (Ls[k]).toLine2D.eval eOut.origPt /
          ((Ls[k]).toLine2D.eval eOut.origPt - (Ls[k]).toLine2D.eval eOut.dstPt)) • eOut.origPt +
          ((Ls[k]).toLine2D.eval eOut.origPt /
          ((Ls[k]).toLine2D.eval eOut.origPt - (Ls[k]).toLine2D.eval eOut.dstPt)) • eOut.dstPt :=
        hqOut_eq
      rw [lineSat_iff_eval, hqOut_eq', Line2D.eval_affine_comb]
      split_ifs at hmid h1 h2 ⊢
      · have hstrict : 0 < (s'.toLine Ls D.xm D.ym).eval eOut.origPt ∨
            0 < (s'.toLine Ls D.xm D.ym).eval eOut.dstPt := by
          by_contra hc; push Not at hc; linarith
        rcases hstrict with ha | hb <;> nlinarith
      · have hstrict : (s'.toLine Ls D.xm D.ym).eval eOut.origPt < 0 ∨
            (s'.toLine Ls D.xm D.ym).eval eOut.dstPt < 0 := by
          by_contra hc; push Not at hc; linarith
        rcases hstrict with ha | hb <;> nlinarith
    set dir : Pt := mkPt 1 (Ls[k]).slope
    have hdir_eval : ∀ ℓ : Line2D, ∀ δ : ℝ, ℓ.eval (qOut + δ • dir) =
        ℓ.eval qOut + δ * (ℓ.a * dir 0 + ℓ.b * dir 1) := by
      intro ℓ δ; simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧
        ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ .arrLine i →
          lineSat (suppSign (faceSign (D.hedges[hTwin]!).face) s')
            (s'.toLine Ls D.xm D.ym) (qOut + δ • dir) := by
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
          simp only [allS, List.mem_append, List.mem_map, List.mem_range]
          right; exact ⟨j, hs', rfl⟩
      have haux : ∀ L : List EdgeSupport, (∀ s' ∈ L, ValidSupport k s') →
          ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ L, s' ≠ .arrLine i →
            lineSat (suppSign (faceSign (D.hedges[hTwin]!).face) s')
              (s'.toLine Ls D.xm D.ym) (qOut + δ • dir) := by
        intro L
        induction L with
        | nil => intro _; exact ⟨1, one_pos, fun _ h ↦ by cases h⟩
        | cons s' tl ih =>
          intro hvalid
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih fun x hx ↦ hvalid x (List.mem_cons_of_mem s' hx)
          by_cases hsi : s' = .arrLine i
          · refine ⟨δ₁, hδ₁_pos, fun x hx hne ↦ ?_⟩
            rcases List.mem_cons.1 hx with rfl | hmem
            · exact absurd hsi hne
            · exact hδ₁ x hmem hne
          · have hs'_v := hvalid s' List.mem_cons_self
            have hst := hqOut_strict s' hs'_v hsi
            set ℓ := s'.toLine Ls D.xm D.ym
            set sl := ℓ.a * dir 0 + ℓ.b * dir 1
            have hval_pos : 0 < |ℓ.eval qOut| := by
              rw [lineSat_iff_eval] at hst; split_ifs at hst <;> exact abs_pos.2 (by linarith)
            set δ₂ := |ℓ.eval qOut| / (2 * (|sl| + 1))
            have hδ₂_pos : 0 < δ₂ := div_pos hval_pos (by positivity)
            set δ := min δ₁ δ₂
            have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
            refine ⟨δ, hδ_pos, fun x hx hne ↦ ?_⟩
            rcases List.mem_cons.1 hx with rfl | hmem
            · rw [lineSat_iff_eval, hdir_eval]; rw [lineSat_iff_eval] at hst
              have hstep : |δ * sl| < |ℓ.eval qOut| := by
                have hle1 : δ ≤ δ₂ := min_le_right _ _
                have hden : 0 < 2 * (|sl| + 1) := by positivity
                calc |δ * sl| = δ * |sl| := by rw [abs_mul, abs_of_pos hδ_pos]
                  _ ≤ δ₂ * |sl| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
                  _ < δ₂ * (2 * (|sl| + 1)) :=
                    mul_lt_mul_of_pos_left (by linarith [abs_nonneg sl]) hδ₂_pos
                  _ = |ℓ.eval qOut| := div_mul_cancel₀ _ hden.ne'
              have ⟨hl1, hl2⟩ := abs_lt.1 hstep
              split_ifs at hst ⊢
              · rw [abs_of_pos hst] at hl1; linarith
              · rw [abs_of_neg hst] at hl2; linarith
            · have hsub : 0 < δ ∧ δ ≤ δ₁ := ⟨hδ_pos, min_le_left _ _⟩
              have h1 := hqOut_strict x (hvalid x (List.mem_cons_of_mem s' hmem)) hne
              have h2 := hδ₁ x hmem hne
              have hcomb : qOut + δ • dir =
                  (1 - δ / δ₁) • qOut + (δ / δ₁) • (qOut + δ₁ • dir) := by
                apply pt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
                  field_simp [hδ₁_pos.ne'] <;> ring
              rw [hcomb, lineSat_iff_eval, Line2D.eval_affine_comb]
              rw [lineSat_iff_eval] at h1 h2
              have hr0 : 0 < δ / δ₁ := div_pos hδ_pos hδ₁_pos
              have hr1 : δ / δ₁ ≤ 1 := (div_le_one hδ₁_pos).2 hsub.2
              split_ifs at h1 h2 ⊢ <;> nlinarith
      obtain ⟨δ, hδ_pos, hδ⟩ := haux allS fun s' hs' ↦ by
        simp only [allS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hs'
        rcases hs' with (rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
        · trivial
        · trivial
        · trivial
        · trivial
        · exact hj
      exact ⟨δ, hδ_pos, fun s' hs' hne ↦ hδ s' (hallS_cov s' hs') hne⟩
    obtain ⟨δ, hδ_pos, hδ_other⟩ := hex_δ
    set qNext := qOut + δ • dir
    have hqNext_s0 : (Ls[k]).toLine2D.eval qNext = 0 := by
      rw [hdir_eval, hqOut_s0]
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, dir, mkPt_zero,
        mkPt_one]; ring
    have hqNext_gt : qOut 0 < qNext 0 := by
      simp only [qNext, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith
    have hq0_eq : q₀ = qOut + (q₀ 0 - qOut 0) • dir := by
      have hy : ∀ r : Pt, (Ls[k]).toLine2D.eval r = 0 →
          r 1 = (Ls[k]).slope * r 0 + (Ls[k]).intercept := by
        intro r hr; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr; linarith
      apply pt_ext
      · simp only [dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; ring
      · simp only [dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one,
          hy q₀ hq₀_on, hy qOut hqOut_s0]; ring
    have hsign_flip : faceSign (D.hedges[hTwin]!).face i = !(faceSign f i) := by
      have h1 := (hfv.supp_valid hOut hOut_mem).2
      have h2 := ((hV.face_valid _ hfNext_lt).supp_valid hTwin htw_mem).2
      have hts2 := hV.twin_symm f hf hOut hOut_mem
      rw [hsupp] at hts2 h1
      obtain ⟨hTwin', htw_eq', _, _, _, _, _, _, hsupp_tw, hsign_tw, _, _⟩ := hts2
      rw [htw_eq] at htw_eq'; cases htw_eq'
      rw [hsupp_tw] at h2
      simp only [suppSign_arrLine] at h1 h2
      rw [← h2, hsign_tw, h1]
    have hqNext_i : lineSat (suppSign (faceSign (D.hedges[hTwin]!).face) (.arrLine i))
        ((EdgeSupport.arrLine i).toLine Ls D.xm D.ym) qNext := by
      have hq0_i := hq₀ (.arrLine i) hs_v
      rw [hq0_eq, lineSat_iff_eval, hdir_eval] at hq0_i
      rw [hsupp] at hqOut_on
      rw [hqOut_on, zero_add] at hq0_i
      simp only [suppSign_arrLine, hsign_flip]
      rw [lineSat_iff_eval, hdir_eval, hqOut_on, zero_add]
      have hneg_dx : q₀ 0 - qOut 0 < 0 := by linarith
      cases hb : faceSign f i
      · simp only [hb, suppSign_arrLine, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hq0_i ⊢
        exact mul_pos hδ_pos (pos_of_mul_neg_right hq0_i hneg_dx.le)
      · simp only [hb, suppSign_arrLine, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq0_i ⊢
        exact mul_neg_of_pos_of_neg hδ_pos (neg_of_mul_pos_right hq0_i hneg_dx.le)
    refine ⟨qNext, fun s' hs' ↦ ?_, hqNext_s0, hqNext_gt⟩
    by_cases hsi : s' = .arrLine i
    · subst hsi; exact hqNext_i
    · exact hδ_other s' hs' hsi

/-! ### Part 4: Left-wall starting edge and list replacement -/

/-- Scan `D.leftEdges` for the unique `.boxLeft` half-edge crossed by `ld`
(`s(orig) < 0 < s(dst)`). -/
def findLeftEdgeLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R) (ld : LineData R) :
    List ℕ → GeomM R (Option ℕ)
  | [] => pure none
  | h :: hs => do
    let e := D.hedges[h]!
    let so ← evalLineM ld e.origX e.origY
    let sd ← evalLineM ld e.dstX e.dstY
    let cs ← signCodeM so
    let cd ← signCodeM sd
    if cs == .neg && cd == .pos then pure (some h)
    else findLeftEdgeLoopM D ld hs

theorem countQueries_findLeftEdgeLoopM_le (D : LineArrDCEL ℝ) (ld : LineData ℝ) (hs : List ℕ) :
    (findLeftEdgeLoopM D ld hs).countQueries realGeomOracle ≤ 12 * hs.length := by
  induction hs with
  | nil => simp [findLeftEdgeLoopM]
  | cons h tl ih =>
    simp only [findLeftEdgeLoopM, countQueries_bind, List.length_cons]
    have h1 := countQueries_evalLineM_le ld (D.hedges[h]!).origX (D.hedges[h]!).origY
    have h2 := countQueries_evalLineM_le ld (D.hedges[h]!).dstX (D.hedges[h]!).dstY
    have h3 := countQueries_signCodeM_le ((evalLineM ld (D.hedges[h]!).origX
      (D.hedges[h]!).origY).eval realGeomOracle)
    have h4 := countQueries_signCodeM_le ((evalLineM ld (D.hedges[h]!).dstX
      (D.hedges[h]!).dstY).eval realGeomOracle)
    split_ifs
    · simp only [countQueries_pure]; omega
    · omega

private theorem eval_findLeftEdgeLoopM_spec (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine)
    (hs : List ℕ) :
    (∀ h, (findLeftEdgeLoopM D ℓ.toData hs).eval realGeomOracle = some h →
      h ∈ hs ∧ ℓ.toLine2D.eval (D.hedges[h]!).origPt < 0 ∧
      0 < ℓ.toLine2D.eval (D.hedges[h]!).dstPt) ∧
    ((findLeftEdgeLoopM D ℓ.toData hs).eval realGeomOracle = none →
      ∀ h ∈ hs, ¬(ℓ.toLine2D.eval (D.hedges[h]!).origPt < 0 ∧
        0 < ℓ.toLine2D.eval (D.hedges[h]!).dstPt)) := by
  induction hs with
  | nil => simp [findLeftEdgeLoopM]
  | cons h tl ih =>
    simp only [findLeftEdgeLoopM, eval_bind, eval_evalLineM]
    change (∀ h', (if ((signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).origPt)).eval realGeomOracle ==
        .neg && (signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).dstPt)).eval realGeomOracle == .pos)
        then pure (some h)
        else findLeftEdgeLoopM D ℓ.toData tl).eval realGeomOracle = some h' → _) ∧
      ((if ((signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).origPt)).eval realGeomOracle ==
        .neg && (signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).dstPt)).eval realGeomOracle == .pos)
        then pure (some h)
        else findLeftEdgeLoopM D ℓ.toData tl).eval realGeomOracle = none → _)
    have hneg : ((signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).origPt)).eval realGeomOracle == .neg) =
        true ↔ ℓ.toLine2D.eval (D.hedges[h]!).origPt < 0 := by
      simp only [beq_iff_eq, eval_signCodeM_neg]
    have hpos : ((signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).dstPt)).eval realGeomOracle == .pos) =
        true ↔ 0 < ℓ.toLine2D.eval (D.hedges[h]!).dstPt := by
      simp only [beq_iff_eq, eval_signCodeM_pos]
    by_cases hcond : ((signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).origPt)).eval realGeomOracle ==
        .neg && (signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).dstPt)).eval realGeomOracle == .pos) =
        true
    · simp only [hcond, ↓reduceIte, eval_pure, Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff,
        and_true]
      intro h' heq; subst heq
      rw [Bool.and_eq_true] at hcond
      exact ⟨List.mem_cons_self, hneg.1 hcond.1, hpos.1 hcond.2⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hnot_h : ¬(ℓ.toLine2D.eval (D.hedges[h]!).origPt < 0 ∧
          0 < ℓ.toLine2D.eval (D.hedges[h]!).dstPt) := by
        rintro ⟨h1, h2⟩
        apply hcond; rw [Bool.and_eq_true]; exact ⟨hneg.2 h1, hpos.2 h2⟩
      refine ⟨fun h' heq ↦ ?_, fun hnone h' hh' ↦ ?_⟩
      · obtain ⟨hm, h1, h2⟩ := ih.1 h' heq
        exact ⟨List.mem_cons_of_mem h hm, h1, h2⟩
      · rcases List.mem_cons.1 hh' with rfl | hmem
        · exact hnot_h
        · exact ih.2 hnone h' hmem

/-- **Left-wall starting edge correctness**: `findLeftEdgeLoopM` on `D.leftEdges` returns
`some hStart` belonging to the leftmost face `f₀` crossed by `Ls[k]`, with `s(orig) < 0 < s(dst)`
and a witness `q₀ ∈ cellOpen f₀ ∩ Ls[k]`. -/
theorem eval_findLeftEdgeLoopM_valid {Ls : List NonVerticalLine} {k : ℕ}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls k D faceSign) (hk : k < Ls.length) :
    ∃ hStart, (findLeftEdgeLoopM D (Ls[k]).toData D.leftEdges).eval realGeomOracle = some hStart ∧
      hStart ∈ D.leftEdges ∧
      let f₀ := (D.hedges[hStart]!).face
      f₀ < D.faces.size ∧ hStart ∈ D.faces[f₀]! ∧ (D.hedges[hStart]!).supp = .boxLeft ∧
      (Ls[k]).toLine2D.eval (D.hedges[hStart]!).origPt < 0 ∧
      0 < (Ls[k]).toLine2D.eval (D.hedges[hStart]!).dstPt ∧
      ∃ q₀ : Pt, cellOpen Ls k D.xm D.ym (faceSign f₀) q₀ ∧ (Ls[k]).toLine2D.eval q₀ = 0 := by
  have hspec := eval_findLeftEdgeLoopM_spec D Ls[k] D.leftEdges
  set yL := (Ls[k]).eval (-D.xm)
  set pL : Pt := mkPt (-D.xm) yL
  have hpL_s0 : (Ls[k]).toLine2D.eval pL = 0 := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, pL, yL, NonVerticalLine.eval_coords, mkPt_zero, mkPt_one]; ring
  have hpL_y : |yL| < D.ym := bbox_abs_eval_lt hV.hbbox (List.getElem_mem hk)
    (by rw [abs_neg, abs_of_pos hV.hbbox.1])
  have ⟨hyL1, hyL2⟩ := abs_lt.1 hpL_y
  have hpL_ne : ∀ i, i < k → (getLine Ls i).toLine2D.eval pL ≠ 0 := by
    intro i hi h0
    have hi_lt : i < Ls.length := hi.trans hk
    rw [getLine_eq_getElem hi_lt] at h0
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, pL, mkPt_zero, mkPt_one] at h0
    have heq_y : (Ls[i]).eval (-D.xm) = (Ls[k]).eval (-D.xm) := by
      simp only [NonVerticalLine.eval_coords, yL] at h0 ⊢; linarith
    have hne : Ls[i] ≠ Ls[k] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hV.hnodup).1 h; omega
    exact (bbox_distinct_on_walls hV.hbbox (List.getElem_mem hi_lt)
      (List.getElem_mem hk) hne).1 heq_y
  set dir : Pt := mkPt 1 (Ls[k]).slope
  have hdir_eval : ∀ ℓ : Line2D, ∀ t : ℝ, ℓ.eval (pL + t • dir) =
      ℓ.eval pL + t * (ℓ.a * dir 0 + ℓ.b * dir 1) := by
    intro ℓ t; simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ε < 2 * D.xm ∧
      -D.ym < (pL + ε • dir) 1 ∧ (pL + ε • dir) 1 < D.ym ∧
      ∀ i, i < k → ∀ t : ℝ, 0 ≤ t → t ≤ ε →
        (getLine Ls i).toLine2D.eval (pL + t • dir) ≠ 0 := by
    have haux : ∀ m : ℕ, m ≤ k → ∃ ε : ℝ, 0 < ε ∧ ε < 2 * D.xm ∧
        -D.ym < (pL + ε • dir) 1 ∧ (pL + ε • dir) 1 < D.ym ∧
        ∀ i, i < m → ∀ t : ℝ, 0 ≤ t → t ≤ ε →
          (getLine Ls i).toLine2D.eval (pL + t • dir) ≠ 0 := by
      intro m hm
      induction m with
      | zero =>
        set δy := min (yL + D.ym) (D.ym - yL)
        have hδy : 0 < δy := lt_min (by linarith) (by linarith)
        set ε := min D.xm (δy / (2 * (|(Ls[k]).slope| + 1)))
        have hε_pos : 0 < ε := lt_min hV.hbbox.1 (div_pos hδy (by positivity))
        have hstep : |ε * (Ls[k]).slope| < δy := by
          have h1 : ε ≤ δy / (2 * (|(Ls[k]).slope| + 1)) := min_le_right _ _
          have hd : 0 < 2 * (|(Ls[k]).slope| + 1) := by positivity
          calc |ε * (Ls[k]).slope| = ε * |(Ls[k]).slope| := by rw [abs_mul, abs_of_pos hε_pos]
            _ ≤ (δy / (2 * (|(Ls[k]).slope| + 1))) * |(Ls[k]).slope| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ < (δy / (2 * (|(Ls[k]).slope| + 1))) * (2 * (|(Ls[k]).slope| + 1)) :=
              mul_lt_mul_of_pos_left (by linarith [abs_nonneg (Ls[k]).slope]) (div_pos hδy hd)
            _ = δy := div_mul_cancel₀ _ hd.ne'
        refine ⟨ε, hε_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith [hV.hbbox.1]), ?_, ?_,
          fun _ h ↦ by omega⟩
        · simp only [pL, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
          linarith [(abs_lt.1 hstep).1, min_le_left (yL + D.ym) (D.ym - yL)]
        · simp only [pL, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
          linarith [(abs_lt.1 hstep).2, min_le_right (yL + D.ym) (D.ym - yL)]
      | succ m ih =>
        obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁_y1, hε₁_y2, hε₁_ne⟩ := ih (by omega)
        set ℓ := (getLine Ls m).toLine2D
        have hm_ne : ℓ.eval pL ≠ 0 := hpL_ne m (by omega)
        set sl := ℓ.a * dir 0 + ℓ.b * dir 1
        set ε₂ := |ℓ.eval pL| / (2 * (|sl| + 1))
        have hε₂_pos : 0 < ε₂ := div_pos (abs_pos.2 hm_ne) (by positivity)
        set ε := min ε₁ ε₂
        have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
        have hcomb : pL + ε • dir = (1 - ε / ε₁) • pL + (ε / ε₁) • (pL + ε₁ • dir) := by
          apply pt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
            field_simp [hε₁_pos.ne'] <;> ring
        have hr0 : 0 < ε / ε₁ := div_pos hε_pos hε₁_pos
        have hr1 : ε / ε₁ ≤ 1 := (div_le_one hε₁_pos).2 (min_le_left _ _)
        refine ⟨ε, hε_pos, lt_of_le_of_lt (min_le_left _ _) hε₁_lt, ?_, ?_,
          fun i hi t ht0 htε ↦ ?_⟩
        · have hp1 : pL 1 = yL := mkPt_one _ _
          rw [hcomb, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            hp1]
          nlinarith
        · have hp1 : pL 1 = yL := mkPt_one _ _
          rw [hcomb, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            hp1]
          nlinarith
        · by_cases him : i = m
          · subst him
            rw [hdir_eval]
            have hstep : |t * sl| < |ℓ.eval pL| := by
              have h1 : t ≤ ε₂ := htε.trans (min_le_right _ _)
              have hd : 0 < 2 * (|sl| + 1) := by positivity
              calc |t * sl| = t * |sl| := by rw [abs_mul, abs_of_nonneg ht0]
                _ ≤ ε₂ * |sl| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                _ < ε₂ * (2 * (|sl| + 1)) :=
                  mul_lt_mul_of_pos_left (by linarith [abs_nonneg sl]) hε₂_pos
                _ = |ℓ.eval pL| := div_mul_cancel₀ _ hd.ne'
            intro h0
            have : |ℓ.eval pL| = |t * sl| := by
              rw [show ℓ.eval pL = -(t * sl) by linarith, abs_neg]
            linarith
          · exact hε₁_ne i (by omega) t ht0 (htε.trans (min_le_left _ _))
    exact haux k le_rfl
  obtain ⟨ε, hε_pos, hε_lt, hε_y1, hε_y2, hε_ne⟩ := hex_ε
  set q₀ := pL + ε • dir
  have hq₀_x1 : -D.xm < q₀ 0 := by
    simp only [q₀, pL, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith
  have hq₀_x2 : q₀ 0 < D.xm := by
    simp only [q₀, pL, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith
  have hq₀_s0 : (Ls[k]).toLine2D.eval q₀ = 0 := by
    rw [hdir_eval, hpL_s0]; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      dir, mkPt_zero, mkPt_one]; ring
  obtain ⟨f₀, hf₀_lt, hq₀_open⟩ := hV.faces_cover q₀ hq₀_x1 hq₀_x2 hε_y1 hε_y2
    (fun i hi ↦ hε_ne i hi ε hε_pos.le le_rfl)
  -- `pL` has the same strict sign as `q₀` on all `i < k`, witnessing facet `.boxLeft` of `f₀`.
  have hpL_sat : ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ .boxLeft →
      lineSat (suppSign (faceSign f₀) s') (s'.toLine Ls D.xm D.ym) pL := by
    intro s' hs' hne
    cases s' with
    | boxLeft => exact absurd rfl hne
    | boxRight =>
      simp only [suppSign_boxRight, EdgeSupport.toLine_boxRight,
          Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c, Line2D.eval_coords,
              lineSat_iff_eval, pL, mkPt_zero, Bool.false_eq_true, ↓reduceIte]
      linarith [hV.hbbox.1]
    | boxBottom =>
      simp only [suppSign_boxBottom, EdgeSupport.toLine_boxBottom, Line2D.horizontal_a,
        Line2D.horizontal_b, Line2D.horizontal_c, Line2D.eval_coords,
              lineSat_iff_eval, pL, mkPt_one, ↓reduceIte]; linarith
    | boxTop =>
      simp only [suppSign_boxTop,
        EdgeSupport.toLine_boxTop, Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c,
          Line2D.eval_coords,
              lineSat_iff_eval, pL, mkPt_one, Bool.false_eq_true, ↓reduceIte]; linarith
    | arrLine i =>
      have hq := hq₀_open (.arrLine i) hs'
      have h0 := hpL_ne i hs'
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at hq ⊢
      by_cases hb : faceSign f₀ i = true
      · simp only [hb, ↓reduceIte] at hq ⊢
        by_contra hle
        have hneg : (getLine Ls i).toLine2D.eval pL < 0 := lt_of_le_of_ne (not_lt.1 hle) h0
        set t := -(getLine Ls i).toLine2D.eval pL /
          ((getLine Ls i).toLine2D.eval q₀ - (getLine Ls i).toLine2D.eval pL) * ε
        have hden : 0 < (getLine Ls i).toLine2D.eval q₀ - (getLine Ls i).toLine2D.eval pL := by
          linarith
        have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (by linarith) hden.le) hε_pos.le
        have htε : t ≤ ε := by
          have hfrac : -(getLine Ls i).toLine2D.eval pL /
              ((getLine Ls i).toLine2D.eval q₀ - (getLine Ls i).toLine2D.eval pL) ≤ 1 :=
            (div_le_one hden).2 (by linarith)
          nlinarith
        apply hε_ne i hs' t ht0 htε
        have heq : (getLine Ls i).toLine2D.eval (pL + t • dir) =
            (1 - t / ε) * (getLine Ls i).toLine2D.eval pL +
            (t / ε) * (getLine Ls i).toLine2D.eval q₀ := by
          rw [hdir_eval, hdir_eval]; field_simp [hε_pos.ne']; ring
        rw [heq]; dsimp only [t]; field_simp [hε_pos.ne', hden.ne']; ring
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq ⊢
        by_contra hge
        have hpos : 0 < (getLine Ls i).toLine2D.eval pL := lt_of_le_of_ne (not_lt.1 hge) h0.symm
        set t := (getLine Ls i).toLine2D.eval pL /
          ((getLine Ls i).toLine2D.eval pL - (getLine Ls i).toLine2D.eval q₀) * ε
        have hden : 0 < (getLine Ls i).toLine2D.eval pL - (getLine Ls i).toLine2D.eval q₀ := by
          linarith
        have ht0 : 0 ≤ t := mul_nonneg (div_nonneg hpos.le hden.le) hε_pos.le
        have htε : t ≤ ε := by
          have hfrac : (getLine Ls i).toLine2D.eval pL /
              ((getLine Ls i).toLine2D.eval pL - (getLine Ls i).toLine2D.eval q₀) ≤ 1 :=
            (div_le_one hden).2 (by linarith)
          nlinarith
        apply hε_ne i hs' t ht0 htε
        have heq : (getLine Ls i).toLine2D.eval (pL + t • dir) =
            (1 - t / ε) * (getLine Ls i).toLine2D.eval pL +
            (t / ε) * (getLine Ls i).toLine2D.eval q₀ := by
          rw [hdir_eval, hdir_eval]; field_simp [hε_pos.ne']; ring
        rw [heq]; dsimp only [t]; field_simp [hε_pos.ne', hden.ne']; ring
  have hfv₀ := hV.face_valid f₀ hf₀_lt
  obtain ⟨h0, hh0_mem, hh0_supp⟩ := hfv₀.facet_covered .boxLeft trivial
    ⟨pL, by simp [Line2D.eval_coords, pL], hpL_sat⟩
  have hh0_left : h0 ∈ D.leftEdges := (hV.left_mem_iff h0).2 ⟨f₀, hf₀_lt, hh0_mem, hh0_supp⟩
  have hpL_cl : cellClosed Ls k D.xm D.ym (faceSign f₀) pL := by
    intro s' hs'
    by_cases hbl : s' = .boxLeft
    · subst hbl
      simp [Line2D.eval_coords, lineSatClosed_iff_eval, pL]
    · have h1 := hpL_sat s' hs' hbl
      rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval]; split_ifs at h1 ⊢ <;> linarith
  obtain ⟨t, ht0, ht1, hpL_seg⟩ := face_edge_subset_segment hfv₀ hh0_mem hpL_cl
    (by rw [hh0_supp]; simp [Line2D.eval_coords, pL])
  have hg0 := hfv₀.edge_geom h0 hh0_mem
  have hor_x : (D.hedges[h0]!).origPt 0 = -D.xm := by
    have h1 := hg0.2.1; rw [hh0_supp] at h1
    simp [Line2D.eval_coords] at h1 ⊢; linarith
  have hds_x : (D.hedges[h0]!).dstPt 0 = -D.xm := by
    have h1 := hg0.2.2.1; rw [hh0_supp] at h1
    simp [Line2D.eval_coords] at h1 ⊢; linarith
  have hccw0 := hfv₀.edge_ccw h0 hh0_mem q₀ hq₀_open
  have hdy_neg : (D.hedges[h0]!).dstPt 1 < (D.hedges[h0]!).origPt 1 := by
    simp only [det2_coords, PiLp.sub_apply, hor_x, hds_x] at hccw0
    nlinarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by
    subst h; simp only [sub_zero, one_smul, zero_smul, add_zero] at hpL_seg
    have h1 := vertex_on_line_strict_inside_box hfv₀ hk hV.hnodup hV.hbbox hh0_mem
      (hpL_seg ▸ hpL_s0)
    linarith [hor_x, h1.1]
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h ↦ by
    subst h; simp only [sub_self, zero_smul, one_smul, zero_add] at hpL_seg
    -- `dstPt` is also a vertex of `f₀` (`origPt` of next edge in cycle)!
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hh0_mem
    set nxt := (idx + 1) % (D.faces[f₀]!).length
    have hnxt_lt : nxt < (D.faces[f₀]!).length := Nat.mod_lt _ (by omega)
    have hch := hfv₀.cyc_chain idx hidx
    rw [hget, getElem!_pos _ nxt hnxt_lt] at hch
    have h1 := vertex_on_line_strict_inside_box hfv₀ hk hV.hnodup hV.hbbox
      (List.getElem_mem hnxt_lt) (by rw [← hch, ← hpL_seg]; exact hpL_s0)
    rw [← hch] at h1; linarith [hds_x, h1.1]
  have hh0_signs : (Ls[k]).toLine2D.eval (D.hedges[h0]!).origPt < 0 ∧
      0 < (Ls[k]).toLine2D.eval (D.hedges[h0]!).dstPt := by
    have hy_pL : yL = (1 - t) * (D.hedges[h0]!).origPt 1 + t * (D.hedges[h0]!).dstPt 1 := by
      have := congrArg (fun p : Pt ↦ p 1) hpL_seg
      simp only [pL, mkPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    have hor_eval : (Ls[k]).toLine2D.eval (D.hedges[h0]!).origPt =
        yL - (D.hedges[h0]!).origPt 1 := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords, hor_x, yL, NonVerticalLine.eval_coords]; ring
    have hds_eval : (Ls[k]).toLine2D.eval (D.hedges[h0]!).dstPt =
        yL - (D.hedges[h0]!).dstPt 1 := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords, hds_x, yL, NonVerticalLine.eval_coords]; ring
    rw [hor_eval, hds_eval, hy_pL]; constructor <;> nlinarith
  -- Now `findLeftEdgeLoopM` cannot return `none`, so it returns `some hStart`!
  cases hres : (findLeftEdgeLoopM D (Ls[k]).toData D.leftEdges).eval realGeomOracle with
  | none => exact absurd hh0_signs (hspec.2 hres h0 hh0_left)
  | some hStart =>
    obtain ⟨hStart_left, hso, hsd⟩ := hspec.1 hStart hres
    obtain ⟨fS, hfS_lt, hhS_mem, hhS_supp⟩ := (hV.left_mem_iff hStart).1 hStart_left
    have hfvS := hV.face_valid fS hfS_lt
    have hfS_face : (D.hedges[hStart]!).face = fS := (hfvS.hedges_valid hStart hhS_mem).2
    -- Construct a witness `qS ∈ cellOpen fS ∩ Ls[k]` right from `hStart`!
    set qS := edgeCrossPt (D.hedges[hStart]!)
      ((Ls[k]).toLine2D.eval (D.hedges[hStart]!).origPt)
      ((Ls[k]).toLine2D.eval (D.hedges[hStart]!).dstPt)
    have hcross := edgeCrossPt_spec hfvS hk hhS_mem (Or.inl (Or.inl ⟨hso, hsd⟩))
    have hqS_s0 : (Ls[k]).toLine2D.eval qS = 0 := hcross.1
    have hqS_on : ((D.hedges[hStart]!).supp.toLine Ls D.xm D.ym).eval qS = 0 := hcross.2.2.1
    obtain ⟨htS0, htS1, hqS_eq⟩ := hcross.2.2.2 hso.ne
    have hqS_eq_pL : qS = pL := by
      rw [hhS_supp, EdgeSupport.toLine_boxLeft, Line2D.eval_vertical] at hqS_on
      have hx : qS 0 = -D.xm := by linarith
      rw [NonVerticalLine.eval_toLine2D, hx] at hqS_s0
      apply pt_ext
      · simp [pL, hx]
      · simp only [pL, mkPt_one, yL, NonVerticalLine.eval_coords]; linarith
    have hpL_strict_S : ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ .boxLeft →
        lineSat (suppSign (faceSign fS) s') (s'.toLine Ls D.xm D.ym) pL := by
      intro s' hs' hne
      have hmid := hfvS.edge_facet hStart hhS_mem s' hs' (by rw [hhS_supp]; exact hne)
      have hgS := hfvS.edge_geom hStart hhS_mem
      have h1 := hgS.2.2.2.1 s' hs'
      have h2 := hgS.2.2.2.2 s' hs'
      rw [halfEdge_midPt_comb, lineSat_iff_eval, Line2D.eval_affine_comb] at hmid
      rw [lineSatClosed_iff_eval] at h1 h2
      set tS := (Ls[k]).toLine2D.eval (D.hedges[hStart]!).origPt /
        ((Ls[k]).toLine2D.eval (D.hedges[hStart]!).origPt -
          (Ls[k]).toLine2D.eval (D.hedges[hStart]!).dstPt)
      have hqS_eq' : qS = (1 - tS) • (D.hedges[hStart]!).origPt +
          tS • (D.hedges[hStart]!).dstPt := hqS_eq
      rw [← hqS_eq_pL, hqS_eq', lineSat_iff_eval, Line2D.eval_affine_comb]
      set a := (s'.toLine Ls D.xm D.ym).eval (D.hedges[hStart]!).origPt
      set b := (s'.toLine Ls D.xm D.ym).eval (D.hedges[hStart]!).dstPt
      by_cases hb : suppSign (faceSign fS) s' = true
      · simp only [hb, ↓reduceIte] at hmid h1 h2 ⊢
        have hstrict : 0 < a ∨ 0 < b := by by_contra hc; push Not at hc; linarith
        rcases hstrict with ha | hb'
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 htS1) ha) (mul_nonneg htS0.le h2)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 htS1.le) h1) (mul_pos htS0 hb')
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmid h1 h2 ⊢
        have hstrict : a < 0 ∨ b < 0 := by by_contra hc; push Not at hc; linarith
        rcases hstrict with ha | hb'
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.2 htS1) ha)
            (mul_nonpos_of_nonneg_of_nonpos htS0.le h2)
        · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 htS1.le) h1)
            (mul_neg_of_pos_of_neg htS0 hb')
    have hq₀_open_S : cellOpen Ls k D.xm D.ym (faceSign fS) q₀ := by
      have hfS_eq_f0 : fS = f₀ := by
        by_contra hne
        obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint fS f₀ hfS_lt hf₀_lt hne
        have h1 := hpL_strict_S (.arrLine i) hi (by simp)
        have h2 := hpL_sat (.arrLine i) hi (by simp)
        simp only [suppSign_arrLine, lineSat_iff_eval] at h1 h2
        cases hbi : faceSign fS i
        · cases hbj : faceSign f₀ i
          · exact hdiff (hbi.trans hbj.symm)
          · simp only [hbi, hbj, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
        · cases hbj : faceSign f₀ i
          · simp only [hbi, hbj, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
          · exact hdiff (hbi.trans hbj.symm)
      subst hfS_eq_f0; exact hq₀_open
    refine ⟨hStart, rfl, hStart_left, ?_⟩
    dsimp only
    rw [hfS_face]
    exact ⟨hfS_lt, hhS_mem, hhS_supp, hso, hsd, q₀, hq₀_open_S, hq₀_s0⟩

/-- Pure replacement of every occurrence of `target` by `repl` in a list. -/
@[expose] def replaceInListPure (target : ℕ) (repl : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x == target then repl ++ replaceInListPure target repl xs
               else x :: replaceInListPure target repl xs

/-- Monadic list replacement charging one `gTick` per element. -/
def replaceInListM {R : Type} (target : ℕ) (repl : List ℕ) : List ℕ → GeomM R (List ℕ)
  | [] => pure []
  | x :: xs => do
    gTick
    let rest ← replaceInListM target repl xs
    if x == target then pure (repl ++ rest) else pure (x :: rest)

theorem eval_replaceInListM (t : ℕ) (repl xs : List ℕ) :
    (replaceInListM (R := ℝ) t repl xs).eval realGeomOracle = replaceInListPure t repl xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [replaceInListM, replaceInListPure, eval_bind, ih]
    split_ifs <;> rfl

theorem countQueries_replaceInListM_le (t : ℕ) (repl xs : List ℕ) :
    (replaceInListM (R := ℝ) t repl xs).countQueries realGeomOracle ≤ xs.length := by
  induction xs with
  | nil => simp [replaceInListM]
  | cons x tl ih =>
    simp only [replaceInListM, countQueries_bind, countQueries_gTick, List.length_cons]
    split_ifs <;> simp only [countQueries_pure] <;> omega

theorem mem_replaceInListPure {t : ℕ} {repl xs : List ℕ} (ht : t ∈ xs) {y : ℕ} :
    y ∈ replaceInListPure t repl xs ↔ y ∈ repl ∨ (y ∈ xs ∧ y ≠ t) := by
  induction xs with
  | nil => cases ht
  | cons x tl ih =>
    simp only [replaceInListPure]
    by_cases hxt : x = t
    · subst hxt
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_cons]
      by_cases htl : x ∈ tl
      · rw [ih htl]; tauto
      · have hnot : replaceInListPure x repl tl = tl := by
          clear ih ht; induction tl with
          | nil => rfl
          | cons z zs ihz =>
            have hzx : z ≠ x := fun h ↦ by subst h; exact htl List.mem_cons_self
            simp [replaceInListPure, hzx, ihz (fun h ↦ htl (List.mem_cons_of_mem z h))]
        rw [hnot]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h, fun heq ↦ htl (heq ▸ h)⟩
        · rintro (h | ⟨rfl | h, hne⟩)
          · exact Or.inl h
          · exact absurd rfl hne
          · exact Or.inr h
    · have hbeq : (x == t) = false := beq_false_of_ne hxt
      have htl : t ∈ tl := (List.mem_cons.1 ht).resolve_left (Ne.symm hxt)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih htl]
      constructor
      · rintro (rfl | h | ⟨hm, hne⟩)
        · exact Or.inr ⟨Or.inl rfl, hxt⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hm, hne⟩
      · rintro (h | ⟨rfl | hm, hne⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hm, hne⟩)

theorem nodup_replaceInListPure {t : ℕ} {repl xs : List ℕ}
    (hxs : xs.Nodup) (hrepl : repl.Nodup) (hdisj : ∀ r ∈ repl, r ∉ xs) :
    (replaceInListPure t repl xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
    have ⟨hx_not, htl_nd⟩ := List.nodup_cons.1 hxs
    have hdisj_tl : ∀ r ∈ repl, r ∉ tl := fun r hr hm ↦ hdisj r hr (List.mem_cons_of_mem x hm)
    simp only [replaceInListPure]
    by_cases hxt : x = t
    · subst hxt
      simp only [beq_self_eq_true, ↓reduceIte]
      have hnot : replaceInListPure x repl tl = tl := by
        clear ih hxs htl_nd hdisj hdisj_tl
        induction tl with
        | nil => rfl
        | cons z zs ihz =>
          have hzx : z ≠ x := fun h ↦ by subst h; exact hx_not List.mem_cons_self
          simp [replaceInListPure, hzx, ihz (fun h ↦ hx_not (List.mem_cons_of_mem z h))]
      rw [hnot, List.nodup_append]
      exact ⟨hrepl, htl_nd, fun a ha b hb hab ↦ hdisj_tl a ha (hab ▸ hb)⟩
    · have hbeq : (x == t) = false := beq_false_of_ne hxt
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hm ↦ ?_, ih htl_nd hdisj_tl⟩
      by_cases htl : t ∈ tl
      · rcases (mem_replaceInListPure htl).1 hm with h1 | ⟨h2, _⟩
        · exact hdisj x h1 List.mem_cons_self
        · exact hx_not h2
      · have hnot : replaceInListPure t repl tl = tl := by
          clear ih hxs htl_nd hdisj hdisj_tl hm hx_not
          induction tl with
          | nil => rfl
          | cons z zs ihz =>
            have hzt : z ≠ t := fun h ↦ by subst h; exact htl List.mem_cons_self
            simp [replaceInListPure, hzt, ihz (fun h ↦ htl (List.mem_cons_of_mem z h))]
        rw [hnot] at hm; exact hx_not hm

theorem length_replaceInListPure {t : ℕ} {repl xs : List ℕ} (hxs : xs.Nodup) (ht : t ∈ xs) :
    (replaceInListPure t repl xs).length + 1 = xs.length + repl.length := by
  induction xs with
  | nil => cases ht
  | cons x tl ih =>
    have ⟨hx_not, htl_nd⟩ := List.nodup_cons.1 hxs
    simp only [replaceInListPure]
    by_cases hxt : x = t
    · subst hxt
      have hnot : replaceInListPure x repl tl = tl := by
        clear ih hxs htl_nd ht
        induction tl with
        | nil => rfl
        | cons z zs ihz =>
          have hzx : z ≠ x := fun h ↦ by subst h; exact hx_not List.mem_cons_self
          simp [replaceInListPure, hzx, ihz (fun h ↦ hx_not (List.mem_cons_of_mem z h))]
      simp [hnot]; omega
    · have hbeq : (x == t) = false := beq_false_of_ne hxt
      have htl : t ∈ tl := (List.mem_cons.1 ht).resolve_left (Ne.symm hxt)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih htl_nd htl; omega

end Papers.arxiv_2604_23330

end
