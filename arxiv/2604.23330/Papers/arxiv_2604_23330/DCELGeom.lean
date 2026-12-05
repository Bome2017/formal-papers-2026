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

public import Papers.arxiv_2604_23330.DCELCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Face Boundary Geometry and Line-Crossing Characterization

This module proves the pure convex-geometric theorems on `FaceValid` polygon cycles used by the
incremental DCEL line-insertion algorithm (`DCELSplit.lean`, `LineArrDCEL.lean`):

* `face_edge_subset_segment`: for any edge `h` of a valid face `f`, every point of `cellClosed f`
  lying on `h.supp` belongs to `segment ℝ h.origPt h.dstPt`.
* `face_vertex_atMost_two_edges` and `face_origPt_nodup`: at most two edges of a valid face meet
  at any point, so all vertices along the boundary cycle are pairwise distinct.
* `face_corner_det_pos`: consecutive half-edges `(u → v)` and `(v → w)` of a valid face turn
  strictly left (`0 < det2 (w - v) (u - v)`).
* `det2_line_eval_eq`: exact algebraic identity relating `det2 (u - q₀) (v - q₀)` to signed line
  evaluations `ℓ.toLine2D.eval u` and `ℓ.toLine2D.eval v` when `q₀ ∈ ℓ`.
* `crossedFace_unique_entry_exit`: if a new non-vertical line `ℓ_k` crosses `cellOpen f`, then
  along the CCW boundary cycle `D.faces[f]!` there is a unique entry index and a unique exit index,
  and rotating the cycle to start at the entry cleanly separates the lower (`≥ 0`) and upper (`≤ 0`)
  boundary arcs.

## Main definitions

* `isEntrySign`, `isExitSign`: exact predicates for entry and exit edges along a CCW boundary cycle.

## Main results

* `face_edge_subset_segment`, `face_origPt_nodup`, `face_corner_det_pos`.
* `crossedFace_unique_entry_exit`: exact unique entry/exit and arc partition for a crossed face.
-/

public section

namespace Papers.arxiv_2604_23330

/-! ### Part 1: Basic boundary, vertex, and corner geometry of `FaceValid` -/

/-- Exact 1-line identity: if `q₀` lies on non-vertical line `ℓ`, then
`det2 (u - q₀) (v - q₀) = ℓ.toLine2D.eval u * (v 0 - q₀ 0) - ℓ.toLine2D.eval v * (u 0 - q₀ 0)`. -/
theorem det2_line_eval_eq (ℓ : NonVerticalLine) (q₀ u v : Pt) (hq₀ : ℓ.toLine2D.eval q₀ = 0) :
    det2 (u - q₀) (v - q₀) =
      ℓ.toLine2D.eval u * (v 0 - q₀ 0) - ℓ.toLine2D.eval v * (u 0 - q₀ 0) := by
  simp only [det2_coords, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
    NonVerticalLine.toLine2D_c, Line2D.eval_coords, PiLp.sub_apply] at hq₀ ⊢
  have hb : ℓ.intercept = q₀ 1 - ℓ.slope * q₀ 0 := by linarith
  rw [hb]; ring

/-- Every point on a line `ℓ` with `ℓ.eval u = 0`, `ℓ.eval v = 0`, `u ≠ v` is an affine combination
`(1 - t) • u + t • v`. -/
theorem mem_line_affine_param {ℓ : Line2D} {u v p : Pt} (huv : u ≠ v)
    (hu : ℓ.eval u = 0) (hv : ℓ.eval v = 0) (hp : ℓ.eval p = 0) :
    ∃ t : ℝ, p = (1 - t) • u + t • v := by
  have hdx_or_dy : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
    by_contra h; push Not at h
    exact huv (pt_ext (by linarith) (by linarith))
  have hcol : (p 0 - u 0) * (v 1 - u 1) = (p 1 - u 1) * (v 0 - u 0) := by
    simp only [Line2D.eval_coords] at hu hv hp
    rcases ℓ.nondegenerate with ha | hb
    · have h1 : ℓ.a * (p 0 - u 0) = -ℓ.b * (p 1 - u 1) := by linarith
      have h2 : ℓ.a * (v 0 - u 0) = -ℓ.b * (v 1 - u 1) := by linarith
      have h3 : ℓ.a * ((p 0 - u 0) * (v 1 - u 1) - (p 1 - u 1) * (v 0 - u 0)) = 0 := by
        calc ℓ.a * ((p 0 - u 0) * (v 1 - u 1) - (p 1 - u 1) * (v 0 - u 0))
            = (ℓ.a * (p 0 - u 0)) * (v 1 - u 1) - (p 1 - u 1) * (ℓ.a * (v 0 - u 0)) := by ring
          _ = (-ℓ.b * (p 1 - u 1)) * (v 1 - u 1) - (p 1 - u 1) * (-ℓ.b * (v 1 - u 1)) := by
              rw [h1, h2]
          _ = 0 := by ring
      linarith [(mul_eq_zero.1 h3).resolve_left ha]
    · have h1 : ℓ.b * (p 1 - u 1) = -ℓ.a * (p 0 - u 0) := by linarith
      have h2 : ℓ.b * (v 1 - u 1) = -ℓ.a * (v 0 - u 0) := by linarith
      have h3 : ℓ.b * ((p 0 - u 0) * (v 1 - u 1) - (p 1 - u 1) * (v 0 - u 0)) = 0 := by
        calc ℓ.b * ((p 0 - u 0) * (v 1 - u 1) - (p 1 - u 1) * (v 0 - u 0))
            = (p 0 - u 0) * (ℓ.b * (v 1 - u 1)) - (ℓ.b * (p 1 - u 1)) * (v 0 - u 0) := by ring
          _ = (p 0 - u 0) * (-ℓ.a * (v 0 - u 0)) - (-ℓ.a * (p 0 - u 0)) * (v 0 - u 0) := by
              rw [h1, h2]
          _ = 0 := by ring
      linarith [(mul_eq_zero.1 h3).resolve_left hb]
  rcases hdx_or_dy with hdx | hdy
  · refine ⟨(p 0 - u 0) / (v 0 - u 0), pt_ext ?_ ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hdx] <;> linarith
  · refine ⟨(p 1 - u 1) / (v 1 - u 1), pt_ext ?_ ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hdy] <;> linarith

/-- Two lines sharing two distinct points have identical point sets. -/
theorem line2D_toSet_eq_of_two_pts {ℓ₁ ℓ₂ : Line2D} {u v : Pt} (huv : u ≠ v)
    (h1u : ℓ₁.eval u = 0) (h1v : ℓ₁.eval v = 0) (h2u : ℓ₂.eval u = 0) (h2v : ℓ₂.eval v = 0) :
    ℓ₁.toSet = ℓ₂.toSet := by
  ext p
  rw [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval]
  constructor
  · intro hp
    obtain ⟨t, rfl⟩ := mem_line_affine_param huv h1u h1v hp
    rw [Line2D.eval_affine_comb, h2u, h2v]; ring
  · intro hp
    obtain ⟨t, rfl⟩ := mem_line_affine_param huv h2u h2v hp
    rw [Line2D.eval_affine_comb, h1u, h1v]; ring

/-- On any `FaceValid` face, `cellClosed` satisfies `0 ≤ det2 (e.dstPt - e.origPt) (p - e.origPt)`
for every half-edge `e` of the face. -/
theorem face_edge_ccw_closed {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ) {h : ℕ} (hh : h ∈ D.faces[f]!)
    {p : Pt} (hp : cellClosed Ls k D.xm D.ym σ p) :
    0 ≤ det2 ((D.hedges[h]!).dstPt - (D.hedges[h]!).origPt) (p - (D.hedges[h]!).origPt) := by
  obtain ⟨q, hq⟩ := hfv.open_nonempty
  have hdet_q := hfv.edge_ccw h hh q hq
  by_contra hneg; push Not at hneg
  set d_p := det2 ((D.hedges[h]!).dstPt - (D.hedges[h]!).origPt) (p - (D.hedges[h]!).origPt)
  set d_q := det2 ((D.hedges[h]!).dstPt - (D.hedges[h]!).origPt) (q - (D.hedges[h]!).origPt)
  set t := (-d_p) / (2 * (d_q - d_p))
  have hden : 0 < d_q - d_p := by linarith
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
  set r := (1 - t) • p + t • q
  have hr_open : cellOpen Ls k D.xm D.ym σ r := by
    intro s hs
    have h1 := hp s hs; have h2 := hq s hs
    rw [lineSat_iff_eval,
      Line2D.eval_affine_comb]; rw [lineSatClosed_iff_eval] at h1; rw [lineSat_iff_eval] at h2
    split_ifs at h1 h2 ⊢ <;> nlinarith
  have hdet_r := hfv.edge_ccw h hh r hr_open
  have hlin : det2 ((D.hedges[h]!).dstPt - (D.hedges[h]!).origPt) (r - (D.hedges[h]!).origPt) =
      (1 - t) * d_p + t * d_q := by
    simp only [det2_coords, r, d_p, d_q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring
  rw [hlin] at hdet_r
  have hval : (1 - t) * d_p + t * d_q = d_p / 2 := by
    dsimp only [t]; field_simp [hden.ne']; ring
  linarith

/-- Every valid face cycle has length at least 2 (in fact ≥ 3). -/
theorem face_cyc_length_ge_two {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ) :
    2 ≤ (D.faces[f]!).length := by
  cases hcyc : D.faces[f]! with
  | nil => exact absurd hcyc hfv.cyc_ne
  | cons h0 rest =>
    cases rest with
    | nil =>
      exfalso
      have hch := hfv.cyc_chain 0 (by simp [hcyc])
      simp only [hcyc, List.length_cons, List.length_nil, Nat.mod_self,
        List.getElem_cons_zero] at hch
      have hget : ([h0] : List ℕ)[0]! = h0 := rfl
      rw [hget] at hch
      exact (hfv.edge_geom h0 (by simp [hcyc])).1 hch.symm
    | cons _ _ => simp

/-- **Exact segment characterization of a face edge**:
every point `p ∈ cellClosed f` lying on `(D.hedges[h]!).supp.toLine` lies on the closed segment
`[origPt, dstPt]`. -/
theorem face_edge_subset_segment {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    {h : ℕ} (hh : h ∈ D.faces[f]!)
    {p : Pt} (hp_cl : cellClosed Ls k D.xm D.ym σ p)
    (hp_line : ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval p = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt := by
  have hg := hfv.edge_geom h hh
  obtain ⟨t, rfl⟩ := mem_line_affine_param hg.1 hg.2.1 hg.2.2.1 hp_line
  refine ⟨t, ?_, ?_, rfl⟩
  · -- Show `0 ≤ t` using the PREVIOUS edge `h_prev` ending at `origPt`!
    rw [List.mem_iff_getElem] at hh
    obtain ⟨idx, hidx, rfl⟩ := hh
    set cyc := D.faces[f]!
    have hlen2 : 2 ≤ cyc.length := face_cyc_length_ge_two hfv
    set prevIdx := (idx + cyc.length - 1) % cyc.length
    have hprev_lt : prevIdx < cyc.length := Nat.mod_lt _ (by omega)
    have hprev_succ : (prevIdx + 1) % cyc.length = idx := by
      dsimp only [prevIdx]
      rw [Nat.mod_add_mod]
      have : idx + cyc.length - 1 + 1 = idx + cyc.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    have hch := hfv.cyc_chain prevIdx hprev_lt
    have hget_idx : cyc[idx]! = cyc[idx] := by simp [getElem!_pos, hidx]
    have hprev_dst : (D.hedges[cyc[prevIdx]]!).dstPt = (D.hedges[cyc[idx]]!).origPt := by
      simpa [cyc, hprev_succ, hget_idx] using hch
    have hprev_ne_idx : prevIdx ≠ idx := by
      intro heq
      have h1 : (idx + 1) % cyc.length = idx := by simpa [heq] using hprev_succ
      by_cases hlast : idx + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · have : idx + 1 = cyc.length := by omega
        rw [this, Nat.mod_self] at h1; omega
    have hsupp_ne : (D.hedges[cyc[prevIdx]]!).supp ≠ (D.hedges[cyc[idx]]!).supp := by
      intro heq
      have h1 : (cyc.map fun x ↦ (D.hedges[x]!).supp)[prevIdx]'(by simpa using hprev_lt) =
          (cyc.map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simpa using hidx) := by simpa using heq
      exact hprev_ne_idx ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1)
    set sPrev := (D.hedges[cyc[prevIdx]]!).supp
    have hsPrev_v : ValidSupport k sPrev := (hfv.supp_valid _ (List.getElem_mem hprev_lt)).1
    have horig_zero : (sPrev.toLine Ls D.xm D.ym).eval (D.hedges[cyc[idx]]!).origPt = 0 := by
      rw [← hprev_dst]; exact (hfv.edge_geom _ (List.getElem_mem hprev_lt)).2.2.1
    have hmid_sat := hfv.edge_facet _ (List.getElem_mem hidx) sPrev hsPrev_v hsupp_ne
    have hmid_eq : (D.hedges[cyc[idx]]!).midPt =
        (1 - (1 / 2 : ℝ)) • (D.hedges[cyc[idx]]!).origPt +
        (1 / 2 : ℝ) • (D.hedges[cyc[idx]]!).dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hmid_eq, lineSat_iff_eval, Line2D.eval_affine_comb, horig_zero] at hmid_sat
    have hp_sat := hp_cl sPrev hsPrev_v
    rw [lineSatClosed_iff_eval, Line2D.eval_affine_comb, horig_zero] at hp_sat
    split_ifs at hmid_sat hp_sat <;> nlinarith
  · -- Show `t ≤ 1` using the NEXT edge `h_next` starting at `dstPt`!
    rw [List.mem_iff_getElem] at hh
    obtain ⟨idx, hidx, rfl⟩ := hh
    set cyc := D.faces[f]!
    have hlen2 : 2 ≤ cyc.length := face_cyc_length_ge_two hfv
    set nextIdx := (idx + 1) % cyc.length
    have hnext_lt : nextIdx < cyc.length := Nat.mod_lt _ (by omega)
    have hch := hfv.cyc_chain idx hidx
    have hget_next : cyc[nextIdx]! = cyc[nextIdx] := by simp [getElem!_pos, hnext_lt]
    have hnext_orig : (D.hedges[cyc[idx]]!).dstPt = (D.hedges[cyc[nextIdx]]!).origPt := by
      simpa [cyc, nextIdx, hget_next] using hch
    have hnext_ne_idx : nextIdx ≠ idx := by
      dsimp only [nextIdx]
      by_cases hlast : idx + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have : idx + 1 = cyc.length := by omega
        rw [this, Nat.mod_self]; omega
    have hsupp_ne : (D.hedges[cyc[nextIdx]]!).supp ≠ (D.hedges[cyc[idx]]!).supp := by
      intro heq
      have h1 : (cyc.map fun x ↦ (D.hedges[x]!).supp)[nextIdx]'(by simpa using hnext_lt) =
          (cyc.map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simpa using hidx) := by simpa using heq
      exact hnext_ne_idx ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1)
    set sNext := (D.hedges[cyc[nextIdx]]!).supp
    have hsNext_v : ValidSupport k sNext := (hfv.supp_valid _ (List.getElem_mem hnext_lt)).1
    have hdst_zero : (sNext.toLine Ls D.xm D.ym).eval (D.hedges[cyc[idx]]!).dstPt = 0 := by
      rw [hnext_orig]; exact (hfv.edge_geom _ (List.getElem_mem hnext_lt)).2.1
    have hmid_sat := hfv.edge_facet _ (List.getElem_mem hidx) sNext hsNext_v hsupp_ne
    have hmid_eq : (D.hedges[cyc[idx]]!).midPt =
        (1 - (1 / 2 : ℝ)) • (D.hedges[cyc[idx]]!).origPt +
        (1 / 2 : ℝ) • (D.hedges[cyc[idx]]!).dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hmid_eq, lineSat_iff_eval, Line2D.eval_affine_comb, hdst_zero] at hmid_sat
    have hp_sat := hp_cl sNext hsNext_v
    rw [lineSatClosed_iff_eval, Line2D.eval_affine_comb, hdst_zero] at hp_sat
    split_ifs at hmid_sat hp_sat <;> nlinarith

/-- **5-line linear-algebra lemma**: at most two distinct edges of a valid face can pass through
the same point `v`. -/
theorem face_vertex_atMost_two_edges {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (v : Pt) {h₁ h₂ h₃ : ℕ} (hh₁ : h₁ ∈ D.faces[f]!) (hh₂ : h₂ ∈ D.faces[f]!)
    (hh₃ : h₃ ∈ D.faces[f]!)
    (hv₁ : ((D.hedges[h₁]!).supp.toLine Ls D.xm D.ym).eval v = 0)
    (hv₂ : ((D.hedges[h₂]!).supp.toLine Ls D.xm D.ym).eval v = 0)
    (hv₃ : ((D.hedges[h₃]!).supp.toLine Ls D.xm D.ym).eval v = 0) :
    h₁ = h₂ ∨ h₂ = h₃ ∨ h₁ = h₃ := by
  by_contra hne; push Not at hne
  obtain ⟨h12, h23, h13⟩ := hne
  -- Helper: distinct edges in `D.faces[f]!` have distinct supports
  have hsupp_ne : ∀ {a b : ℕ}, a ∈ D.faces[f]! → b ∈ D.faces[f]! → a ≠ b →
      (D.hedges[a]!).supp ≠ (D.hedges[b]!).supp := by
    intro a b ha hb hab heq
    rw [List.mem_iff_getElem] at ha hb
    obtain ⟨ia, hia, rfl⟩ := ha; obtain ⟨ib, hib, rfl⟩ := hb
    have h1 : ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[ia]'(by simpa using hia) =
        ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[ib]'(by simpa using hib) := by
      simpa using heq
    have hi_eq := (List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1
    subst hi_eq; exact hab rfl
  have hs12 := hsupp_ne hh₁ hh₂ h12
  have hs23 := hsupp_ne hh₂ hh₃ h23
  have hs13 := hsupp_ne hh₁ hh₃ h13
  -- Define oriented linear forms `L_j(w) = ± (s_j.eval (v + w))` so `L_j(0) = 0` and
  -- `L_j(m_j - v) = 0`, `L_i(m_j - v) > 0` for `i ≠ j`!
  let Lf : ℕ → Pt → ℝ := fun h w ↦
    let s := (D.hedges[h]!).supp
    let ℓ := s.toLine Ls D.xm D.ym
    let raw := ℓ.a * w 0 + ℓ.b * w 1
    if suppSign σ s then raw else -raw
  have hLf_eq : ∀ (h : ℕ) (p : Pt),
      ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval v = 0 →
      Lf h (p - v) = if suppSign σ (D.hedges[h]!).supp then
        ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval p
      else -(((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval p) := by
    intro h p hv0
    simp only [Lf, Line2D.eval_coords, PiLp.sub_apply] at hv0 ⊢
    split_ifs <;> linarith
  have hLf_lin : ∀ h (α β : ℝ) (x y : Pt), Lf h (α • x + β • y) = α * Lf h x + β * Lf h y := by
    intro h α β x y
    simp only [Lf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  set w₁ : Pt := (D.hedges[h₁]!).midPt - v
  set w₂ : Pt := (D.hedges[h₂]!).midPt - v
  set w₃ : Pt := (D.hedges[h₃]!).midPt - v
  have hmid0 : ∀ h ∈ D.faces[f]!, ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval
      (D.hedges[h]!).midPt = 0 := by
    intro h hh
    have hg := hfv.edge_geom h hh
    have hm : (D.hedges[h]!).midPt =
        (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hm, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
  have hpos_ij : ∀ {a b : ℕ}, a ∈ D.faces[f]! → b ∈ D.faces[f]! →
      (D.hedges[a]!).supp ≠ (D.hedges[b]!).supp →
      ((D.hedges[a]!).supp.toLine Ls D.xm D.ym).eval v = 0 →
      0 < Lf a ((D.hedges[b]!).midPt - v) := by
    intro a b ha hb hsne hva
    rw [hLf_eq a _ hva]
    have hf := hfv.edge_facet b hb _ (hfv.supp_valid a ha).1 hsne
    rw [lineSat_iff_eval] at hf; split_ifs at hf ⊢ <;> linarith
  have hzero_ii : ∀ {a : ℕ}, a ∈ D.faces[f]! →
      ((D.hedges[a]!).supp.toLine Ls D.xm D.ym).eval v = 0 →
      Lf a ((D.hedges[a]!).midPt - v) = 0 := by
    intro a ha hva
    rw [hLf_eq a _ hva, hmid0 a ha]; split_ifs <;> ring
  have h11 : Lf h₁ w₁ = 0 := hzero_ii hh₁ hv₁
  have h22 : Lf h₂ w₂ = 0 := hzero_ii hh₂ hv₂
  have h33 : Lf h₃ w₃ = 0 := hzero_ii hh₃ hv₃
  have h12p : 0 < Lf h₁ w₂ := hpos_ij hh₁ hh₂ hs12 hv₁
  have h13p : 0 < Lf h₁ w₃ := hpos_ij hh₁ hh₃ hs13 hv₁
  have h21p : 0 < Lf h₂ w₁ := hpos_ij hh₂ hh₁ hs12.symm hv₂
  have h23p : 0 < Lf h₂ w₃ := hpos_ij hh₂ hh₃ hs23 hv₂
  have h31p : 0 < Lf h₃ w₁ := hpos_ij hh₃ hh₁ hs13.symm hv₃
  have h32p : 0 < Lf h₃ w₂ := hpos_ij hh₃ hh₂ hs23.symm hv₃
  -- `w₁` and `w₃` are linearly independent (`det2 w₁ w₃ ≠ 0`):
  have hdet13 : det2 w₁ w₃ ≠ 0 := by
    intro h0
    have hw3_ne : w₃ ≠ 0 := by
      intro hw0; rw [hw0] at h13p
      simp only [Lf, PiLp.zero_apply, mul_zero, add_zero, neg_zero, ite_self] at h13p
      linarith
    have hprop : ∃ c : ℝ, w₁ = c • w₃ := by
      by_cases hx : w₃ 0 ≠ 0
      · refine ⟨w₁ 0 / w₃ 0, pt_ext ?_ ?_⟩ <;>
          simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hx]
        simp only [det2_coords] at h0; linarith
      · push Not at hx
        have hy : w₃ 1 ≠ 0 := fun hy0 ↦ hw3_ne (pt_ext hx hy0)
        refine ⟨w₁ 1 / w₃ 1, pt_ext ?_ ?_⟩ <;>
          simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hy]
        simp only [det2_coords, hx, mul_zero, sub_zero] at h0
        have hw10 : w₁ 0 = 0 := (mul_eq_zero.1 h0).resolve_right hy
        rw [hx, hw10]; ring
    obtain ⟨c, hc⟩ := hprop
    have h3w1 : Lf h₃ w₁ = 0 := by
      have hc2 : w₁ = c • w₃ + (0 : ℝ) • w₃ := by simp [hc]
      rw [hc2, hLf_lin, h33]; ring
    linarith
  -- Write `w₂ = α • w₁ + β • w₃` by Cramer's rule!
  set α := det2 w₂ w₃ / det2 w₁ w₃
  set β := det2 w₁ w₂ / det2 w₁ w₃
  have hw2_eq : w₂ = α • w₁ + β • w₃ := by
    have hdet13' : w₁ 0 * w₃ 1 - w₁ 1 * w₃ 0 ≠ 0 := hdet13
    apply pt_ext <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, det2_coords];
       rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet13']; ring)
  have h1 := hLf_lin h₁ α β w₁ w₃
  rw [← hw2_eq, h11, mul_zero, zero_add] at h1
  have hβ : 0 < β := pos_of_mul_pos_left (h1 ▸ h12p) h13p.le
  have h3 := hLf_lin h₃ α β w₁ w₃
  rw [← hw2_eq, h33, mul_zero, add_zero] at h3
  have hα : 0 < α := pos_of_mul_pos_left (h3 ▸ h32p) h31p.le
  have h2 := hLf_lin h₂ α β w₁ w₃
  rw [← hw2_eq, h22] at h2
  nlinarith

/-- All `origPt` vertices along a valid face's boundary cycle are pairwise distinct. -/
theorem face_origPt_nodup {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ) :
    ((D.faces[f]!).map fun h ↦ (D.hedges[h]!).origPt).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  dsimp only
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  by_contra hij
  set cyc := D.faces[f]!
  have hlen2 : 2 ≤ cyc.length := face_cyc_length_ge_two hfv
  set pi := (i + cyc.length - 1) % cyc.length
  have hpi_lt : pi < cyc.length := Nat.mod_lt _ (by omega)
  have hpi_succ : (pi + 1) % cyc.length = i := by
    dsimp only [pi]; rw [Nat.mod_add_mod]
    have : i + cyc.length - 1 + 1 = i + cyc.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hpi_ne_i : pi ≠ i := by
    intro h1
    have h2 : (i + 1) % cyc.length = i := by simpa [h1] using hpi_succ
    by_cases hlast : i + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt hlast] at h2; omega
    · have : i + 1 = cyc.length := by omega
      rw [this, Nat.mod_self] at h2; omega
  have hch_pi : (D.hedges[cyc[pi]]!).dstPt = (D.hedges[cyc[i]]!).origPt := by
    have hch := hfv.cyc_chain pi hpi_lt
    have hgi : cyc[i]! = cyc[i] := by simp [getElem!_pos, hi]
    simpa [cyc, hpi_succ, hgi] using hch
  -- If `pi = j`, then `cyc[j].origPt = cyc[i].origPt = cyc[j].dstPt`, impossible!
  have hpi_ne_j : pi ≠ j := by
    intro h1
    have hcj : cyc[pi] = cyc[j] := by congr 1
    rw [hcj] at hch_pi
    exact (hfv.edge_geom _ (List.getElem_mem hj)).1 (heq.symm.trans hch_pi.symm)
  -- Otherwise `cyc[i]`, `cyc[j]`, `cyc[pi]` are 3 distinct edges passing through `v = origPt(i)`!
  have hnd_cyc : cyc.Nodup := List.Nodup.of_map _ hfv.supp_nodup
  have h12 : cyc[i] ≠ cyc[j] := fun h ↦ hij ((List.Nodup.getElem_inj_iff hnd_cyc).1 h)
  have h23 : cyc[j] ≠ cyc[pi] := fun h ↦ hpi_ne_j ((List.Nodup.getElem_inj_iff hnd_cyc).1 h).symm
  have h13 : cyc[i] ≠ cyc[pi] := fun h ↦ hpi_ne_i ((List.Nodup.getElem_inj_iff hnd_cyc).1 h).symm
  have hv_i := (hfv.edge_geom _ (List.getElem_mem hi)).2.1
  have hv_j : ((D.hedges[cyc[j]]!).supp.toLine Ls D.xm D.ym).eval
      (D.hedges[cyc[i]]!).origPt = 0 := by
    rw [heq]; exact (hfv.edge_geom _ (List.getElem_mem hj)).2.1
  have hv_pi : ((D.hedges[cyc[pi]]!).supp.toLine Ls D.xm D.ym).eval
      (D.hedges[cyc[i]]!).origPt = 0 := by
    rw [← hch_pi]; exact (hfv.edge_geom _ (List.getElem_mem hpi_lt)).2.2.1
  rcases face_vertex_atMost_two_edges hfv _ (List.getElem_mem hi)
      (List.getElem_mem hj) (List.getElem_mem hpi_lt) hv_i hv_j hv_pi with h | h | h
  · exact h12 h
  · exact h23 h
  · exact h13 h

/-- **Strict left turn at every corner of a valid face**:
if `h_in = (u → v)` and `h_out = (v → w)` are consecutive edges of `D.faces[f]!`, then
`0 < det2 (w - v) (u - v)`. -/
theorem face_corner_det_pos {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k ≤ Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {i : ℕ} (hi : i < (D.faces[f]!).length) :
    let cyc := D.faces[f]!
    let hIn := cyc[i]
    let hOut := cyc[(i + 1) % cyc.length]!
    let u := (D.hedges[hIn]!).origPt
    let v := (D.hedges[hIn]!).dstPt
    let w := (D.hedges[hOut]!).dstPt
    0 < det2 (w - v) (u - v) := by
  intro cyc hIn hOut u v w
  have hlen2 : 2 ≤ cyc.length := face_cyc_length_ge_two hfv
  set j := (i + 1) % cyc.length
  have hj : j < cyc.length := Nat.mod_lt _ (by omega)
  have hgetj : hOut = cyc[j] := by simp [hOut, j, getElem!_pos, hj]
  have hv_eq : (D.hedges[hOut]!).origPt = v := (hfv.cyc_chain i hi).symm
  have hge : 0 ≤ det2 (w - v) (u - v) := by
    rw [← hv_eq]
    exact face_edge_ccw_closed hfv (hgetj ▸ List.getElem_mem hj)
      (hfv.edge_geom hIn (List.getElem_mem hi)).2.2.2.1
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  -- If `det2 (w - v) (u - v) = 0`, then `u`, `v`, `w` are collinear, so `supp(hIn) = supp(hOut)`!
  have hji : j ≠ i := by
    have hi' : i < cyc.length := hi
    dsimp only [j]
    by_cases hlast : i + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have : i + 1 = cyc.length := by omega
      rw [this, Nat.mod_self]; omega
  have hsupp_ne : (D.hedges[hIn]!).supp ≠ (D.hedges[hOut]!).supp := by
    rw [hgetj]; intro heq
    have h1 : (cyc.map fun x ↦ (D.hedges[x]!).supp)[i]'(by simpa using hi) =
        (cyc.map fun x ↦ (D.hedges[x]!).supp)[j]'(by simpa using hj) := by simpa [hIn] using heq
    exact hji ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1).symm
  have hgin := hfv.edge_geom hIn (List.getElem_mem hi)
  have hgout := hfv.edge_geom hOut (hgetj ▸ List.getElem_mem hj)
  have hvw : v ≠ w := hv_eq ▸ hgout.1
  have huv : u ≠ v := hgin.1
  -- Show `u` lies on `hOut.supp.toLine` (since `det2 (w - v) (u - v) = 0` and `v ≠ w`):
  have hu_on_out : ((D.hedges[hOut]!).supp.toLine Ls D.xm D.ym).eval u = 0 := by
    have hprop : ∃ c : ℝ, u - v = c • (w - v) := by
      have hvw_ne : w - v ≠ 0 := fun h ↦ hvw (sub_eq_zero.1 h).symm
      by_cases hx : (w - v) 0 ≠ 0
      · refine ⟨(u - v) 0 / (w - v) 0, pt_ext ?_ ?_⟩ <;>
          simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hx]
        simp only [det2_coords] at h0; linarith
      · push Not at hx
        have hy : (w - v) 1 ≠ 0 := fun hy0 ↦ hvw_ne (pt_ext hx hy0)
        refine ⟨(u - v) 1 / (w - v) 1, pt_ext ?_ ?_⟩ <;>
          simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hy]
        simp only [det2_coords, hx, zero_mul, zero_sub] at h0
        have h0' : (w - v) 1 * (u - v) 0 = 0 := by linarith
        have hu0 : (u - v) 0 = 0 := (mul_eq_zero.1 h0').resolve_left hy
        rw [hx, hu0]; ring
    obtain ⟨c, hc⟩ := hprop
    have hu_eq : u = (1 - c) • v + c • w := by
      apply pt_ext
      · have h0' := congrArg (fun z : Pt ↦ z 0) hc
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0'
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      · have h1' := congrArg (fun z : Pt ↦ z 1) hc
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1'
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    rw [hu_eq, Line2D.eval_affine_comb, ← hv_eq, hgout.2.1, hgout.2.2.1]; ring
  have hset_eq : ((D.hedges[hIn]!).supp.toLine Ls D.xm D.ym).toSet =
      ((D.hedges[hOut]!).supp.toLine Ls D.xm D.ym).toSet :=
    line2D_toSet_eq_of_two_pts huv hgin.2.1 hgin.2.2.1 hu_on_out (hv_eq ▸ hgout.2.1)
  exact hsupp_ne (suppLine_inj hk hnodup hB (hfv.supp_valid hIn (List.getElem_mem hi)).1
    (hfv.supp_valid hOut (hgetj ▸ List.getElem_mem hj)).1 hset_eq)

/-! ### Part 2: Entry/exit uniqueness and arc partition for a crossed face -/

/-- Exact predicate for an entry edge (left crossing of `ℓ`, transition `≤ 0 → > 0`). -/
@[expose] def isEntrySign (so sd : ℝ) : Prop :=
  (so < 0 ∧ 0 < sd) ∨ (so = 0 ∧ 0 < sd)

theorem isEntrySign_iff (so sd : ℝ) :
    isEntrySign so sd ↔ (so < 0 ∧ 0 < sd) ∨ (so = 0 ∧ 0 < sd) := Iff.rfl

/-- Exact predicate for an exit edge (right crossing of `ℓ`, transition `≥ 0 → < 0`). -/
@[expose] def isExitSign (so sd : ℝ) : Prop :=
  (0 < so ∧ sd < 0) ∨ (so = 0 ∧ sd < 0)

theorem isExitSign_iff (so sd : ℝ) :
    isExitSign so sd ↔ (0 < so ∧ sd < 0) ∨ (so = 0 ∧ sd < 0) := Iff.rfl

/-- Crossing point on `[orig, dst]` when `so ≤ 0 < sd` or `so ≥ 0 > sd`. -/
@[expose] noncomputable def edgeCrossPt (e : HalfEdge ℝ) (so sd : ℝ) : Pt :=
  if so = 0 then e.origPt
  else
    let t := so / (so - sd)
    (1 - t) • e.origPt + t • e.dstPt

@[simp] theorem edgeCrossPt_zero (e : HalfEdge ℝ) (sd : ℝ) :
    edgeCrossPt e 0 sd = e.origPt := by simp [edgeCrossPt]

theorem edgeCrossPt_of_ne_zero (e : HalfEdge ℝ) {so : ℝ} (sd : ℝ) (h : so ≠ 0) :
    edgeCrossPt e so sd = (1 - so / (so - sd)) • e.origPt + (so / (so - sd)) • e.dstPt := by
  simp [edgeCrossPt, h]

/-- No edge of a valid face of `𝒜_k` can have both endpoints on the new line `Ls[k]`. -/
theorem face_edge_not_both_zero {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {h : ℕ} (hh : h ∈ D.faces[f]!) :
    ¬((Ls[k]).toLine2D.eval (D.hedges[h]!).origPt = 0 ∧
      (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt = 0) := by
  rintro ⟨ho, hd⟩
  have hg := hfv.edge_geom h hh
  have hs := (hfv.supp_valid h hh).1
  have hset : ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).toSet =
      ((EdgeSupport.arrLine k).toLine Ls D.xm D.ym).toSet := by
    rw [EdgeSupport.toLine_arrLine, getLine_eq_getElem hk]
    exact line2D_toSet_eq_of_two_pts hg.1 hg.2.1 hg.2.2.1 ho hd
  have hseq := suppLine_inj (Nat.succ_le_of_lt hk) hnodup hB
    (by
      cases hsupp : (D.hedges[h]!).supp with
      | arrLine i => rw [hsupp] at hs; exact Nat.lt_succ_of_lt hs
      | _ => trivial)
    (show ValidSupport (k + 1) (.arrLine k) from Nat.lt_succ_self k) hset
  cases hsupp : (D.hedges[h]!).supp with
  | arrLine i =>
    rw [hsupp] at hs hseq
    simp only [validSupport_arrLine] at hs
    simp only [EdgeSupport.arrLine.injEq] at hseq
    omega
  | _ => rw [hsupp] at hseq; cases hseq

/-- A crossed face has at least one vertex strictly below `ℓ_k` (`eval > 0`) and at least one
vertex strictly above `ℓ_k` (`eval < 0`). -/
theorem crossedFace_has_pos_and_neg {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0) :
    (∃ h ∈ D.faces[f]!, 0 < (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt) ∧
    (∃ h ∈ D.faces[f]!, (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt < 0) := by
  -- Shoot a ray straight DOWN `(0, -1)` (for `> 0`) and straight UP `(0, +1)` (for `< 0`) from a
  -- perturbed point in `cellOpen f`! Even simpler: pick ANY point `r` with `s(r) > 0` (resp `< 0`)
  -- inside `cellOpen f`, shoot vertically to `y = -ym - 1` (resp `y = ym + 1`), and hit a facet!
  have hshoot : ∀ (dir : ℝ), dir = -1 ∨ dir = 1 →
      ∃ h ∈ D.faces[f]!,
        0 < (-dir) * (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt ∨
        0 < (-dir) * (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt := by
    intro dir hdir
    -- Perturb `q₀` slightly along `(0, dir)` inside `cellOpen f`? Actually `q₀` itself works if we
    -- perturb `q₀.x` slightly to avoid all pairwise intersection `x`-coords of active lines!
    have hex_q : ∃ q : Pt, cellOpen Ls k D.xm D.ym σ q ∧
        (Ls[k]).toLine2D.eval q = 0 ∧
        ∀ s₁ s₂ : EdgeSupport, ValidSupport k s₁ → ValidSupport k s₂ → s₁ ≠ s₂ →
          ∀ t : ℝ, 0 < t →
            ¬((s₁.toLine Ls D.xm D.ym).eval (q + t • mkPt 0 dir) = 0 ∧
              (s₂.toLine Ls D.xm D.ym).eval (q + t • mkPt 0 dir) = 0) := by
      -- Move `q = q₀ + ε • (1, a_k)` along `ℓ_k` for small `ε` avoiding finitely many bad `x`!
      set active : List EdgeSupport :=
        [.boxLeft, .boxRight, .boxBottom, .boxTop] ++ (List.range k).map EdgeSupport.arrLine
      have hact : ∀ s : EdgeSupport, ValidSupport k s → s ∈ active := by
        intro s hs
        cases s with
        | arrLine i => exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hs, rfl⟩)
        | _ => simp [active]
      -- Radius `δ > 0` so `q₀ + ε • (1, a_k)` stays in `cellOpen f` for `|ε| < δ`:
      have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
          cellOpen Ls k D.xm D.ym σ (q₀ + ε • mkPt 1 (Ls[k]).slope) := by
        have haux : ∀ L : List EdgeSupport, (∀ s ∈ L, ValidSupport k s) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
              ∀ s ∈ L, lineSat (suppSign σ s) (s.toLine Ls D.xm D.ym)
                (q₀ + ε • mkPt 1 (Ls[k]).slope) := by
          intro L
          induction L with
          | nil => intro _; exact ⟨1, one_pos, fun _ _ _ h ↦ by cases h⟩
          | cons s ss ih =>
            intro hall
            obtain ⟨δ₁, hδ₁, h1⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem s hx)
            have hs0 := hq₀ s (hall s List.mem_cons_self)
            set ℓ := s.toLine Ls D.xm D.ym
            set M := |ℓ.a + ℓ.b * (Ls[k]).slope| + 1
            have hM : 0 < M := by positivity
            have hpos0 : 0 < |ℓ.eval q₀| := by
              rw [abs_pos]; rw [lineSat_iff_eval] at hs0; split_ifs at hs0 <;> linarith
            set δ₂ := |ℓ.eval q₀| / (2 * M)
            have hδ₂ : 0 < δ₂ := div_pos hpos0 (by positivity)
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε x hx ↦ ?_⟩
            rcases List.mem_cons.1 hx with rfl | hmem
            · have hev : ℓ.eval (q₀ + ε • mkPt 1 (Ls[k]).slope) =
                  ℓ.eval q₀ + ε * (ℓ.a + ℓ.b * (Ls[k]).slope) := by
                simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  mkPt_zero, mkPt_one]; ring
              have hlt : |ε * (ℓ.a + ℓ.b * (Ls[k]).slope)| < |ℓ.eval q₀| := by
                rw [abs_mul]
                have hε2 : |ε| < δ₂ := lt_of_lt_of_le hε (min_le_right _ _)
                calc |ε| * |ℓ.a + ℓ.b * (Ls[k]).slope|
                    ≤ δ₂ * |ℓ.a + ℓ.b * (Ls[k]).slope| := by gcongr
                  _ < δ₂ * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hδ₂
                  _ = |ℓ.eval q₀| / 2 := by dsimp only [δ₂]; field_simp [hM.ne']
                  _ < |ℓ.eval q₀| := by linarith
              rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at hs0
              rcases abs_lt.1 hlt with ⟨hl, hu⟩
              split_ifs at hs0 ⊢
              · rw [abs_of_pos hs0] at hl; linarith
              · rw [abs_of_neg hs0] at hu; linarith
            · exact h1 ε (lt_of_lt_of_le hε (min_le_left _ _)) x hmem
        obtain ⟨δ, hδ, hall⟩ := haux active (by
          intro s hs; simp only [active, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map, List.mem_range] at hs
          rcases hs with (rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
          · trivial
          · trivial
          · trivial
          · trivial
          · exact hi)
        exact ⟨δ, hδ, fun ε hε s hs ↦ hall ε hε s (hact s hs)⟩
      obtain ⟨δ, hδ, hrad⟩ := hex_δ
      -- Each pair `(s₁, s₂)` of distinct active supports determines ≤ 1 intersection `x`-coord!
      let crossX : EdgeSupport × EdgeSupport → List ℝ := fun ⟨s₁, s₂⟩ ↦
        let ℓ₁ := s₁.toLine Ls D.xm D.ym
        let ℓ₂ := s₂.toLine Ls D.xm D.ym
        let det := ℓ₁.a * ℓ₂.b - ℓ₂.a * ℓ₁.b
        if det = 0 then [] else [(ℓ₁.c * ℓ₂.b - ℓ₂.c * ℓ₁.b) / det - q₀ 0]
      let bad : List ℝ := active.flatMap fun s₁ ↦ active.flatMap fun s₂ ↦ crossX (s₁, s₂)
      have hex_ε : ∃ ε : ℝ, |ε| < δ ∧ ε ∉ bad := by
        let g : Fin (bad.length + 1) → ℝ := fun i ↦ δ / ((i.val : ℝ) + 2)
        have hg_inj : Function.Injective g := by
          intro i j hij; dsimp only [g] at hij
          have hi : (0 : ℝ) < (i.val : ℝ) + 2 := by positivity
          have hj : (0 : ℝ) < (j.val : ℝ) + 2 := by positivity
          have h1 : (i.val : ℝ) = (j.val : ℝ) := by
            field_simp [hδ.ne', hi.ne', hj.ne'] at hij; linarith
          exact Fin.ext (by exact_mod_cast h1)
        have hex_i : ∃ i : Fin (bad.length + 1), g i ∉ bad := by
          classical
          by_contra hall; push Not at hall
          have hsub : (Finset.univ.image g) ⊆ bad.toFinset := by
            intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (hall i)
          have h1 : (Finset.univ.image g).card = bad.length + 1 := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
          have h2 : bad.toFinset.card ≤ bad.length := List.toFinset_card_le bad
          have h3 := Finset.card_le_card hsub
          omega
        obtain ⟨i, hi⟩ := hex_i
        refine ⟨g i, ?_, hi⟩
        have hip : (0 : ℝ) < (i.val : ℝ) + 2 := by positivity
        rw [abs_of_pos (div_pos hδ hip)]
        exact (div_lt_iff₀ hip).2 (by nlinarith)
      obtain ⟨ε, hε, hnot⟩ := hex_ε
      refine ⟨q₀ + ε • mkPt 1 (Ls[k]).slope, hrad ε hε, ?_,
        fun s₁ s₂ hs₁ hs₂ hne t _ ⟨he1, he2⟩ ↦ ?_⟩
      · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, mkPt_zero, mkPt_one] at hq₀_on ⊢; linarith
      · set r := q₀ + ε • mkPt 1 (Ls[k]).slope + t • mkPt 0 dir
        have hrx : r 0 = q₀ 0 + ε := by simp [r]
        set ℓ₁ := s₁.toLine Ls D.xm D.ym
        set ℓ₂ := s₂.toLine Ls D.xm D.ym
        set det := ℓ₁.a * ℓ₂.b - ℓ₂.a * ℓ₁.b
        have hdet : det ≠ 0 := by
          intro h0
          -- Parallel lines sharing a point `r` have equal point sets, contradicting `suppLine_inj`!
          have hset : ℓ₁.toSet = ℓ₂.toSet := by
            ext p; rw [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval]
            simp only [Line2D.eval_coords] at he1 he2 ⊢
            rcases ℓ₁.nondegenerate with ha1 | hb1 <;> rcases ℓ₂.nondegenerate with ha2 | hb2
            · constructor <;> intro hp
              · have : ℓ₁.a * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) =
                    ℓ₂.a * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) + det * (p 1 - r 1) +
                    ℓ₁.a * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) -
                    ℓ₂.a * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left ha1
              · have : ℓ₂.a * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) =
                    ℓ₁.a * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) - det * (p 1 - r 1) +
                    ℓ₂.a * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) -
                    ℓ₁.a * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left ha2
            · have h2a : ℓ₂.a ≠ 0 := by
                intro ha20; dsimp only [det] at h0; rw [ha20, zero_mul, sub_zero] at h0
                exact mul_ne_zero ha1 hb2 h0
              constructor <;> intro hp
              · have : ℓ₁.a * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) =
                    ℓ₂.a * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) + det * (p 1 - r 1) +
                    ℓ₁.a * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) -
                    ℓ₂.a * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left ha1
              · have : ℓ₂.a * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) =
                    ℓ₁.a * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) - det * (p 1 - r 1) +
                    ℓ₂.a * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) -
                    ℓ₁.a * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left h2a
            · have h1a : ℓ₁.a ≠ 0 := by
                intro ha10; dsimp only [det] at h0; rw [ha10, zero_mul, zero_sub, neg_eq_zero] at h0
                exact mul_ne_zero ha2 hb1 h0
              constructor <;> intro hp
              · have : ℓ₁.a * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) =
                    ℓ₂.a * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) + det * (p 1 - r 1) +
                    ℓ₁.a * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) -
                    ℓ₂.a * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left h1a
              · have : ℓ₂.a * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) =
                    ℓ₁.a * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) - det * (p 1 - r 1) +
                    ℓ₂.a * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) -
                    ℓ₁.a * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left ha2
            · constructor <;> intro hp
              · have : ℓ₁.b * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) =
                    ℓ₂.b * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) - det * (p 0 - r 0) +
                    ℓ₁.b * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) -
                    ℓ₂.b * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left hb1
              · have : ℓ₂.b * (ℓ₁.a * p 0 + ℓ₁.b * p 1 - ℓ₁.c) =
                    ℓ₁.b * (ℓ₂.a * p 0 + ℓ₂.b * p 1 - ℓ₂.c) + det * (p 0 - r 0) +
                    ℓ₂.b * (ℓ₁.a * r 0 + ℓ₁.b * r 1 - ℓ₁.c) -
                    ℓ₁.b * (ℓ₂.a * r 0 + ℓ₂.b * r 1 - ℓ₂.c) := by dsimp only [det]; ring
                rw [hp, h0, he1, he2] at this
                exact (mul_eq_zero.1 (by linarith)).resolve_left hb2
          exact hne (suppLine_inj (Nat.le_of_lt hk) hnodup hB hs₁ hs₂ hset)
        have hε_eq : ε = (ℓ₁.c * ℓ₂.b - ℓ₂.c * ℓ₁.b) / det - q₀ 0 := by
          simp only [Line2D.eval_coords] at he1 he2
          have hmul : det * r 0 = ℓ₁.c * ℓ₂.b - ℓ₂.c * ℓ₁.b := by
            dsimp only [det]; linear_combination ℓ₂.b * he1 - ℓ₁.b * he2
          field_simp [hdet]
          linear_combination hmul - det * hrx
        apply hnot
        refine List.mem_flatMap.2 ⟨s₁, hact s₁ hs₁, List.mem_flatMap.2 ⟨s₂, hact s₂ hs₂, ?_⟩⟩
        simp only [crossX, ℓ₁, ℓ₂, det, hdet, ↓reduceIte, List.mem_singleton]
        exact hε_eq
    obtain ⟨q, hq_open, hq_on, havoid⟩ := hex_q
    -- Along ray `q + t • (0, dir)` (`t > 0`), pick the FIRST hit support `sMin`!
    set active : List EdgeSupport :=
      [.boxLeft, .boxRight, .boxBottom, .boxTop] ++ (List.range k).map EdgeSupport.arrLine
    have hact_v : ∀ s ∈ active, ValidSupport k s := by
      intro s hs; simp only [active, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hs
      rcases hs with (rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
      · trivial
      · trivial
      · trivial
      · trivial
      · exact hi
    have hact_m : ∀ s : EdgeSupport, ValidSupport k s → s ∈ active := by
      intro s hs
      cases s with
      | arrLine i => exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hs, rfl⟩)
      | _ => simp [active]
    let hitT : EdgeSupport → ℝ := fun s ↦
      -(s.toLine Ls D.xm D.ym).eval q / ((s.toLine Ls D.xm D.ym).b * dir)
    let hitsRay : EdgeSupport → Prop := fun s ↦
      (s.toLine Ls D.xm D.ym).b ≠ 0 ∧ 0 < hitT s
    have hbox_hits : ∃ s ∈ active, hitsRay s := by
      rcases hdir with rfl | rfl
      · refine ⟨.boxBottom, by simp [active], by simp, ?_⟩
        have hq1 := (cellOpen_iff _ _ _ _ _ _).1 hq_open
        simp only [hitT, EdgeSupport.toLine_boxBottom, Line2D.eval_coords, Line2D.horizontal_a,
          Line2D.horizontal_b, Line2D.horizontal_c, zero_mul, one_mul, zero_add, mul_neg, mul_one,
          neg_div_neg_eq]
        linarith [hq1.1.2.2.1]
      · refine ⟨.boxTop, by simp [active], by simp, ?_⟩
        have hq1 := (cellOpen_iff _ _ _ _ _ _).1 hq_open
        simp only [hitT, EdgeSupport.toLine_boxTop, Line2D.eval_coords, Line2D.horizontal_a,
          Line2D.horizontal_b, Line2D.horizontal_c, zero_mul, one_mul, zero_add, mul_one, div_one]
        linarith [hq1.1.2.2.2]
    -- Find `sMin ∈ active` with `hitsRay sMin` minimizing `hitT`:
    have hex_min : ∃ sMin ∈ active, hitsRay sMin ∧
        ∀ s ∈ active, hitsRay s → hitT sMin ≤ hitT s := by
      have haux : ∀ L : List EdgeSupport, (∃ s ∈ L, hitsRay s) →
          ∃ sMin ∈ L, hitsRay sMin ∧ ∀ s ∈ L, hitsRay s → hitT sMin ≤ hitT s := by
        intro L; induction L with
        | nil => rintro ⟨_, h, _⟩; cases h
        | cons a as ih =>
          intro hex
          by_cases has : ∃ s ∈ as, hitsRay s
          · obtain ⟨m, hm_m, hm_h, hm_min⟩ := ih has
            by_cases ha : hitsRay a
            · rcases le_total (hitT a) (hitT m) with hle | hle
              · refine ⟨a, List.mem_cons_self, ha, fun s hs hsr ↦ ?_⟩
                rcases List.mem_cons.1 hs with rfl | hmem
                · exact le_rfl
                · exact hle.trans (hm_min s hmem hsr)
              · refine ⟨m, List.mem_cons_of_mem a hm_m, hm_h, fun s hs hsr ↦ ?_⟩
                rcases List.mem_cons.1 hs with rfl | hmem
                · exact hle
                · exact hm_min s hmem hsr
            · refine ⟨m, List.mem_cons_of_mem a hm_m, hm_h, fun s hs hsr ↦ ?_⟩
              rcases List.mem_cons.1 hs with rfl | hmem
              · exact absurd hsr ha
              · exact hm_min s hmem hsr
          · obtain ⟨x, hx, hxr⟩ := hex
            rcases List.mem_cons.1 hx with rfl | hmem
            · refine ⟨x, List.mem_cons_self, hxr, fun s hs hsr ↦ ?_⟩
              rcases List.mem_cons.1 hs with rfl | hmem'
              · exact le_rfl
              · exact absurd ⟨s, hmem', hsr⟩ has
            · exact absurd ⟨x, hmem, hxr⟩ has
      exact haux active hbox_hits
    obtain ⟨sMin, hsMin_act, ⟨hbMin, htMin⟩, hmin⟩ := hex_min
    have hsMin_v : ValidSupport k sMin := hact_v sMin hsMin_act
    set tM := hitT sMin
    set pM := q + tM • mkPt 0 dir
    have hdir_ne : dir ≠ 0 := by rcases hdir with rfl | rfl <;> norm_num
    have hpM_zero : (sMin.toLine Ls D.xm D.ym).eval pM = 0 := by
      simp only [Line2D.eval_coords, pM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero,
        mkPt_one, mul_zero, add_zero, tM, hitT]
      have hden : (sMin.toLine Ls D.xm D.ym).b * dir ≠ 0 := mul_ne_zero hbMin hdir_ne
      field_simp [hden]; ring
    have hpM_other : ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ sMin →
        lineSat (suppSign σ s') (s'.toLine Ls D.xm D.ym) pM := by
      intro s' hs' hne'
      have hq' := hq_open s' hs'
      have hev : ∀ t : ℝ, (s'.toLine Ls D.xm D.ym).eval (q + t • mkPt 0 dir) =
          (s'.toLine Ls D.xm D.ym).eval q + t * ((s'.toLine Ls D.xm D.ym).b * dir) := by
        intro t; simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mkPt_zero, mkPt_one]; ring
      rw [lineSat_iff_eval, hev tM]; rw [lineSat_iff_eval] at hq'
      by_cases hb' : (s'.toLine Ls D.xm D.ym).b = 0
      · rw [hb', zero_mul, mul_zero, add_zero]; exact hq'
      · have hden : (s'.toLine Ls D.xm D.ym).b * dir ≠ 0 := mul_ne_zero hb' hdir_ne
        have hfac : (s'.toLine Ls D.xm D.ym).eval q + tM * ((s'.toLine Ls D.xm D.ym).b * dir) =
            (1 - tM / hitT s') * (s'.toLine Ls D.xm D.ym).eval q := by
          dsimp only [hitT]
          have hqne : (s'.toLine Ls D.xm D.ym).eval q ≠ 0 := by split_ifs at hq' <;> linarith
          field_simp [hden, hqne]; ring
        by_cases hhit' : 0 < hitT s'
        · have hle := hmin s' (hact_m s' hs') ⟨hb', hhit'⟩
          have hne_t : tM ≠ hitT s' := fun heq ↦ by
            apply havoid s' sMin hs' hsMin_v hne' tM htMin
            refine ⟨?_, hpM_zero⟩
            rw [hev tM, heq]; dsimp only [hitT]; field_simp [hden]; ring
          have hlt : tM < hitT s' := lt_of_le_of_ne hle hne_t
          have h1pos : 0 < 1 - tM / hitT s' := by rw [sub_pos, div_lt_one hhit']; exact hlt
          rw [hfac]; split_ifs at hq' ⊢
          · exact mul_pos h1pos hq'
          · exact mul_neg_of_pos_of_neg h1pos hq'
        · push Not at hhit'
          have hqne : (s'.toLine Ls D.xm D.ym).eval q ≠ 0 := by split_ifs at hq' <;> linarith
          have hnonneg : 0 ≤ -(tM / hitT s') := by
            by_cases hz : hitT s' = 0
            · simp [hz]
            · have hneg : hitT s' < 0 := lt_of_le_of_ne hhit' hz
              have : tM / hitT s' < 0 := div_neg_of_pos_of_neg htMin hneg
              linarith
          have h1pos : 0 < 1 - tM / hitT s' := by linarith
          rw [hfac]; split_ifs at hq' ⊢
          · exact mul_pos h1pos hq'
          · exact mul_neg_of_pos_of_neg h1pos hq'
    obtain ⟨h, hh, hsupp⟩ := hfv.facet_covered sMin hsMin_v ⟨pM, hpM_zero, hpM_other⟩
    have hpM_cl : cellClosed Ls k D.xm D.ym σ pM := by
      intro s hs
      by_cases heq : s = sMin
      · subst heq; rw [lineSatClosed_iff_eval, hpM_zero]; split_ifs <;> rfl
      · have h1 := hpM_other s hs heq
        rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval]; split_ifs at h1 ⊢ <;> linarith
    obtain ⟨t, ht0, ht1, hpM_seg⟩ :=
      face_edge_subset_segment hfv hh hpM_cl (hsupp ▸ hpM_zero)
    -- Compute `(Ls[k]).toLine2D.eval pM = -tM * dir`!
    have hpM_val : (-dir) * (Ls[k]).toLine2D.eval pM = tM := by
      have hev : (Ls[k]).toLine2D.eval pM = -tM * dir := by
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords, pM, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkPt_zero, mkPt_one] at hq_on ⊢; linarith
      rw [hev]
      rcases hdir with rfl | rfl <;> ring
    have hcomb : (Ls[k]).toLine2D.eval pM =
        (1 - t) * (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt +
        t * (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt := by
      rw [hpM_seg, Line2D.eval_affine_comb]
    refine ⟨h, hh, ?_⟩
    by_contra hboth; push Not at hboth
    have : (-dir) * (Ls[k]).toLine2D.eval pM ≤ 0 := by
      rw [hcomb]
      have hmul : (-dir) * ((1 - t) * (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt +
          t * (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt) =
          (1 - t) * ((-dir) * (Ls[k]).toLine2D.eval (D.hedges[h]!).origPt) +
          t * ((-dir) * (Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt) := by ring
      rw [hmul]; nlinarith
    linarith
  -- Convert `(origPt ∨ dstPt)` to `origPt` using `cyc_chain`!
  have to_orig : ∀ {P : Pt → Prop},
      (∃ h ∈ D.faces[f]!, P (D.hedges[h]!).origPt ∨ P (D.hedges[h]!).dstPt) →
      ∃ h ∈ D.faces[f]!, P (D.hedges[h]!).origPt := by
    rintro P ⟨h, hh, hP | hP⟩
    · exact ⟨h, hh, hP⟩
    · rw [List.mem_iff_getElem] at hh
      obtain ⟨i, hi, rfl⟩ := hh
      set j := (i + 1) % (D.faces[f]!).length
      have hj : j < (D.faces[f]!).length := Nat.mod_lt _ (List.length_pos_iff.2 hfv.cyc_ne)
      have hch := hfv.cyc_chain i hi
      have hgj : (D.faces[f]!)[j]! = (D.faces[f]!)[j] := by simp [getElem!_pos, hj]
      refine ⟨(D.faces[f]!)[j], List.getElem_mem hj, ?_⟩
      rwa [← hgj, ← hch]
  constructor
  · obtain ⟨h, hh, h1⟩ := hshoot (-1) (Or.inl rfl)
    refine to_orig (P := fun p ↦ 0 < (Ls[k]).toLine2D.eval p) ⟨h, hh, ?_⟩
    rcases h1 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · obtain ⟨h, hh, h1⟩ := hshoot 1 (Or.inr rfl)
    refine to_orig (P := fun p ↦ (Ls[k]).toLine2D.eval p < 0) ⟨h, hh, ?_⟩
    rcases h1 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- **Unique Entry/Exit & Arc Partition Theorem for a Crossed Face**:
If `ℓ_k = Ls[k]` crosses `cellOpen f` at some `q₀`, then:
1. There is a unique `iIn < cyc.length` with `isEntrySign` and a unique `iOut < cyc.length` with
   `isExitSign` (`iIn ≠ iOut`).
2. `qIn.x < q₀.x < qOut.x`.
3. In the rotated cycle `rot = cyc.drop iIn ++ cyc.take iIn`, the exit sits at a unique index
   `0 < jOut < rot.length`; every edge `0 < j < jOut` lies in `eval ≥ 0` (`orig > 0, dst ≥ 0`),
   and every edge `jOut < j < rot.length` lies in `eval ≤ 0` (`orig ≤ 0, dst ≤ 0`). -/
theorem crossedFace_unique_entry_exit {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0) :
    let cyc := D.faces[f]!
    let s : Pt → ℝ := (Ls[k]).toLine2D.eval
    ∃ (iIn iOut : ℕ) (_ : iIn < cyc.length) (_ : iOut < cyc.length),
      iIn ≠ iOut ∧
      isEntrySign (s (D.hedges[cyc[iIn]!]!).origPt) (s (D.hedges[cyc[iIn]!]!).dstPt) ∧
      isExitSign (s (D.hedges[cyc[iOut]!]!).origPt) (s (D.hedges[cyc[iOut]!]!).dstPt) ∧
      (∀ i, i < cyc.length →
        isEntrySign (s (D.hedges[cyc[i]!]!).origPt) (s (D.hedges[cyc[i]!]!).dstPt) → i = iIn) ∧
      (∀ i, i < cyc.length →
        isExitSign (s (D.hedges[cyc[i]!]!).origPt) (s (D.hedges[cyc[i]!]!).dstPt) → i = iOut) ∧
      (edgeCrossPt (D.hedges[cyc[iIn]!]!) (s (D.hedges[cyc[iIn]!]!).origPt)
        (s (D.hedges[cyc[iIn]!]!).dstPt)) 0 < q₀ 0 ∧
      q₀ 0 < (edgeCrossPt (D.hedges[cyc[iOut]!]!) (s (D.hedges[cyc[iOut]!]!).origPt)
        (s (D.hedges[cyc[iOut]!]!).dstPt)) 0 := by
  intro cyc s
  have hlen_pos : 0 < cyc.length := List.length_pos_iff.2 hfv.cyc_ne
  -- Helper: crossing point of an entry edge has `x < q₀ 0`, and of an exit edge has `x > q₀ 0`!
  have hentry_lt : ∀ i (hi : i < cyc.length),
      isEntrySign (s (D.hedges[cyc[i]!]!).origPt) (s (D.hedges[cyc[i]!]!).dstPt) →
      let e := D.hedges[cyc[i]!]!
      let q := edgeCrossPt e (s e.origPt) (s e.dstPt)
      q 0 < q₀ 0 ∧ s q = 0 ∧ cellClosed Ls k D.xm D.ym σ q ∧
      (e.supp.toLine Ls D.xm D.ym).eval q = 0 := by
    intro i hi hent e q
    have hgi : cyc[i]! = cyc[i] := by simp [getElem!_pos, hi]
    have hmem : cyc[i]! ∈ cyc := hgi ▸ List.getElem_mem hi
    have hdet : 0 < s e.origPt * (e.dstPt 0 - q₀ 0) - s e.dstPt * (e.origPt 0 - q₀ 0) := by
      rw [← det2_line_eval_eq Ls[k] q₀ e.origPt e.dstPt hq₀_on, det2_shift_eq]
      exact hfv.edge_ccw _ hmem q₀ hq₀
    have hg := hfv.edge_geom _ hmem
    rcases hent with ⟨ho, hd⟩ | ⟨ho, hd⟩
    · have hne : s e.origPt ≠ 0 := ho.ne
      have hden : s e.origPt - s e.dstPt < 0 := by linarith
      set t := s e.origPt / (s e.origPt - s e.dstPt)
      have ht0 : 0 < t := div_pos_of_neg_of_neg ho hden
      have ht1 : t < 1 := (div_lt_one_of_neg hden).2 (by linarith)
      have hq_eq : q = (1 - t) • e.origPt + t • e.dstPt := by simp [q, edgeCrossPt, hne, t]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hmul : (s e.origPt - s e.dstPt) * (((1 - t) * e.origPt 0 + t * e.dstPt 0) - q₀ 0) =
            s e.origPt * (e.dstPt 0 - q₀ 0) - s e.dstPt * (e.origPt 0 - q₀ 0) := by
          dsimp only [t]; field_simp [hden.ne]; ring
        have : ((1 - t) * e.origPt 0 + t * e.dstPt 0) - q₀ 0 < 0 := by nlinarith
        linarith
      · rw [hq_eq]; dsimp only [s]; rw [Line2D.eval_affine_comb]
        dsimp only [t]; field_simp [hden.ne]; ring
      · intro s' hs'
        have h1 := hg.2.2.2.1 s' hs'; have h2 := hg.2.2.2.2 s' hs'
        rw [hq_eq, lineSatClosed_iff_eval, Line2D.eval_affine_comb]
        rw [lineSatClosed_iff_eval] at h1 h2; split_ifs at h1 h2 ⊢ <;> nlinarith
      · rw [hq_eq, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
    · have hq_eq : q = e.origPt := by simp only [q, edgeCrossPt, e, ho, ↓reduceIte]
      rw [hq_eq]
      rw [ho, zero_mul, zero_sub] at hdet
      refine ⟨by nlinarith, ho, hg.2.2.2.1, hg.2.1⟩
  have hexit_gt : ∀ i (hi : i < cyc.length),
      isExitSign (s (D.hedges[cyc[i]!]!).origPt) (s (D.hedges[cyc[i]!]!).dstPt) →
      let e := D.hedges[cyc[i]!]!
      let q := edgeCrossPt e (s e.origPt) (s e.dstPt)
      q₀ 0 < q 0 ∧ s q = 0 ∧ cellClosed Ls k D.xm D.ym σ q ∧
      (e.supp.toLine Ls D.xm D.ym).eval q = 0 := by
    intro i hi hexit e q
    have hgi : cyc[i]! = cyc[i] := by simp [getElem!_pos, hi]
    have hmem : cyc[i]! ∈ cyc := hgi ▸ List.getElem_mem hi
    have hdet : 0 < s e.origPt * (e.dstPt 0 - q₀ 0) - s e.dstPt * (e.origPt 0 - q₀ 0) := by
      rw [← det2_line_eval_eq Ls[k] q₀ e.origPt e.dstPt hq₀_on, det2_shift_eq]
      exact hfv.edge_ccw _ hmem q₀ hq₀
    have hg := hfv.edge_geom _ hmem
    rcases hexit with ⟨ho, hd⟩ | ⟨ho, hd⟩
    · have hne : s e.origPt ≠ 0 := ho.ne'
      have hden : 0 < s e.origPt - s e.dstPt := by linarith
      set t := s e.origPt / (s e.origPt - s e.dstPt)
      have ht0 : 0 < t := div_pos ho hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      have hq_eq : q = (1 - t) • e.origPt + t • e.dstPt := by simp [q, edgeCrossPt, hne, t]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hmul : (s e.origPt - s e.dstPt) * (((1 - t) * e.origPt 0 + t * e.dstPt 0) - q₀ 0) =
            s e.origPt * (e.dstPt 0 - q₀ 0) - s e.dstPt * (e.origPt 0 - q₀ 0) := by
          dsimp only [t]; field_simp [hden.ne']; ring
        have : 0 < ((1 - t) * e.origPt 0 + t * e.dstPt 0) - q₀ 0 := by nlinarith
        linarith
      · rw [hq_eq]; dsimp only [s]; rw [Line2D.eval_affine_comb]
        dsimp only [t]; field_simp [hden.ne']; ring
      · intro s' hs'
        have h1 := hg.2.2.2.1 s' hs'; have h2 := hg.2.2.2.2 s' hs'
        rw [hq_eq, lineSatClosed_iff_eval, Line2D.eval_affine_comb]
        rw [lineSatClosed_iff_eval] at h1 h2; split_ifs at h1 h2 ⊢ <;> nlinarith
      · rw [hq_eq, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
    · have hq_eq : q = e.origPt := by simp only [q, edgeCrossPt, e, ho, ↓reduceIte]
      rw [hq_eq]
      rw [ho, zero_mul, zero_sub] at hdet
      refine ⟨by nlinarith, ho, hg.2.2.2.1, hg.2.1⟩
  -- Uniqueness helper: two points on `∂f ∩ ℓ_k` on the SAME side of `q₀` must be EQUAL!
  have hsame_side_eq : ∀ {p₁ p₂ : Pt} {s₁ s₂ : EdgeSupport},
      ValidSupport k s₁ → ValidSupport k s₂ →
      s p₁ = 0 → s p₂ = 0 → cellClosed Ls k D.xm D.ym σ p₁ → cellClosed Ls k D.xm D.ym σ p₂ →
      (s₁.toLine Ls D.xm D.ym).eval p₁ = 0 → (s₂.toLine Ls D.xm D.ym).eval p₂ = 0 →
      (p₁ 0 < q₀ 0 ∧ p₂ 0 < q₀ 0 ∨ q₀ 0 < p₁ 0 ∧ q₀ 0 < p₂ 0) → p₁ = p₂ := by
    intro p₁ p₂ s₁ s₂ hs₁ hs₂ hp10 hp20 hcl1 hcl2 hl1 hl2 hside
    -- Both lie on `ℓ_k`, so `p₁ = p₂ ↔ p₁ 0 = p₂ 0`!
    have hpt_of_x : ∀ {a b : Pt}, s a = 0 → s b = 0 → a 0 = b 0 → a = b := by
      intro a b ha hb hx
      simp only [s, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords] at ha hb
      rw [hx] at ha
      exact pt_ext hx (by linarith)
    apply hpt_of_x hp10 hp20
    by_contra hne_x
    -- One lies strictly between the other and `q₀`, forcing it into `cellOpen f`, contradiction!
    have hbetween : ∀ {a b : Pt} {sb : EdgeSupport}, ValidSupport k sb →
        s a = 0 → s b = 0 → cellClosed Ls k D.xm D.ym σ a →
        (sb.toLine Ls D.xm D.ym).eval b = 0 →
        (a 0 < b 0 ∧ b 0 < q₀ 0 ∨ q₀ 0 < b 0 ∧ b 0 < a 0) → False := by
      intro a b sb hsb ha0 hb0 hcla hlb hord
      set t := (b 0 - a 0) / (q₀ 0 - a 0)
      have ht : 0 < t ∧ t < 1 := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hd : 0 < q₀ 0 - a 0 := by linarith
          exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
        · have hd : q₀ 0 - a 0 < 0 := by linarith
          exact ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
      have hb_eq : b = (1 - t) • a + t • q₀ := by
        apply hpt_of_x hb0 (by
          dsimp only [s] at ha0 ⊢; rw [Line2D.eval_affine_comb, ha0, hq₀_on]; ring)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        have hd : q₀ 0 - a 0 ≠ 0 := by rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        field_simp [hd]; ring
      have hb_open : lineSat (suppSign σ sb) (sb.toLine Ls D.xm D.ym) b := by
        rw [hb_eq, lineSat_iff_eval, Line2D.eval_affine_comb]
        have h1 := hcla sb hsb; have h2 := hq₀ sb hsb
        rw [lineSatClosed_iff_eval] at h1; rw [lineSat_iff_eval] at h2
        split_ifs at h1 h2 ⊢ <;> nlinarith
      rw [lineSat_iff_eval, hlb] at hb_open; split_ifs at hb_open <;> linarith
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · exact hbetween hs₂ hp10 hp20 hcl1 hl2 (Or.inl ⟨hlt, h2⟩)
      · exact hbetween hs₁ hp20 hp10 hcl2 hl1 (Or.inl ⟨hgt, h1⟩)
    · rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · exact hbetween hs₁ hp20 hp10 hcl2 hl1 (Or.inr ⟨h1, hlt⟩)
      · exact hbetween hs₂ hp10 hp20 hcl1 hl2 (Or.inr ⟨h2, hgt⟩)
  -- Helper: two indices with the SAME crossing point on entry (or exit) must be EQUAL!
  have huniq_idx : ∀ {i₁ i₂ : ℕ} (hi₁ : i₁ < cyc.length) (hi₂ : i₂ < cyc.length)
      (h1 : isEntrySign (s (D.hedges[cyc[i₁]!]!).origPt) (s (D.hedges[cyc[i₁]!]!).dstPt) ∧
            isEntrySign (s (D.hedges[cyc[i₂]!]!).origPt) (s (D.hedges[cyc[i₂]!]!).dstPt) ∨
            isExitSign (s (D.hedges[cyc[i₁]!]!).origPt) (s (D.hedges[cyc[i₁]!]!).dstPt) ∧
            isExitSign (s (D.hedges[cyc[i₂]!]!).origPt) (s (D.hedges[cyc[i₂]!]!).dstPt)),
      i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂ hcases
    have hg1 : cyc[i₁]! = cyc[i₁] := by simp [getElem!_pos, hi₁]
    have hg2 : cyc[i₂]! = cyc[i₂] := by simp [getElem!_pos, hi₂]
    set e₁ := D.hedges[cyc[i₁]!]!
    set e₂ := D.hedges[cyc[i₂]!]!
    set q₁ := edgeCrossPt e₁ (s e₁.origPt) (s e₁.dstPt)
    set q₂ := edgeCrossPt e₂ (s e₂.origPt) (s e₂.dstPt)
    have hq_eq : q₁ = q₂ := by
      rcases hcases with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · obtain ⟨hx1, hs1, hcl1, hl1⟩ := hentry_lt i₁ hi₁ he1
        obtain ⟨hx2, hs2, hcl2, hl2⟩ := hentry_lt i₂ hi₂ he2
        exact hsame_side_eq (hfv.supp_valid _ (hg1 ▸ List.getElem_mem hi₁)).1
          (hfv.supp_valid _ (hg2 ▸ List.getElem_mem hi₂)).1 hs1 hs2 hcl1 hcl2 hl1 hl2
          (Or.inl ⟨hx1, hx2⟩)
      · obtain ⟨hx1, hs1, hcl1, hl1⟩ := hexit_gt i₁ hi₁ he1
        obtain ⟨hx2, hs2, hcl2, hl2⟩ := hexit_gt i₂ hi₂ he2
        exact hsame_side_eq (hfv.supp_valid _ (hg1 ▸ List.getElem_mem hi₁)).1
          (hfv.supp_valid _ (hg2 ▸ List.getElem_mem hi₂)).1 hs1 hs2 hcl1 hcl2 hl1 hl2
          (Or.inr ⟨hx1, hx2⟩)
    -- If either has `so = 0`, `q = origPt`; if interior, `q` lies strictly off all other supports!
    by_contra hne_i
    have hsupp_ne : e₁.supp ≠ e₂.supp := by
      intro heq
      have h1 : (cyc.map fun x ↦ (D.hedges[x]!).supp)[i₁]'(by simpa using hi₁) =
          (cyc.map fun x ↦ (D.hedges[x]!).supp)[i₂]'(by simpa using hi₂) := by
        simpa [e₁, e₂, hg1, hg2] using heq
      exact hne_i ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1)
    have hinterior_off : ∀ {i : ℕ} (hi : i < cyc.length) {t : ℝ}, 0 < t → t < 1 →
        ∀ s' : EdgeSupport, ValidSupport k s' → s' ≠ (D.hedges[cyc[i]!]!).supp →
        (s'.toLine Ls D.xm D.ym).eval
          ((1 - t) • (D.hedges[cyc[i]!]!).origPt + t • (D.hedges[cyc[i]!]!).dstPt) ≠ 0 := by
      intro i hi t ht0 ht1 s' hs' hsne h0
      have hgi : cyc[i]! = cyc[i] := by simp [getElem!_pos, hi]
      have hmem := hgi ▸ List.getElem_mem hi
      have hg := hfv.edge_geom _ hmem
      have h1 := hg.2.2.2.1 s' hs'; have h2 := hg.2.2.2.2 s' hs'
      rw [Line2D.eval_affine_comb] at h0
      rw [lineSatClosed_iff_eval] at h1 h2
      have hboth0 : (s'.toLine Ls D.xm D.ym).eval (D.hedges[cyc[i]!]!).origPt = 0 ∧
          (s'.toLine Ls D.xm D.ym).eval (D.hedges[cyc[i]!]!).dstPt = 0 := by
        split_ifs at h1 h2 <;> constructor <;> nlinarith
      exact hsne (suppLine_inj (Nat.le_of_lt hk) hnodup hB hs' (hfv.supp_valid _ hmem).1
        (line2D_toSet_eq_of_two_pts hg.1 hboth0.1 hboth0.2 hg.2.1 hg.2.2.1))
    -- Check the 4 cases of `(so₁ = 0?, so₂ = 0?)`:
    by_cases hz1 : s e₁.origPt = 0 <;> by_cases hz2 : s e₂.origPt = 0
    · -- Both are vertices: `e₁.origPt = q₁ = q₂ = e₂.origPt`, contradicting `face_origPt_nodup`!
      have horig_eq : e₁.origPt = e₂.origPt := by simpa [q₁, q₂, edgeCrossPt, hz1, hz2] using hq_eq
      have hnd := face_origPt_nodup hfv
      have h1 : (cyc.map fun x ↦ (D.hedges[x]!).origPt)[i₁]'(by simpa using hi₁) =
          (cyc.map fun x ↦ (D.hedges[x]!).origPt)[i₂]'(by simpa using hi₂) := by
        simpa [e₁, e₂, hg1, hg2] using horig_eq
      exact hne_i ((List.Nodup.getElem_inj_iff hnd).1 h1)
    · -- `q₂` is strictly interior to `e₂`, yet `q₂ = q₁ = e₁.origPt` lies on `e₁.supp ≠ e₂.supp`!
      have ht2 : 0 < s e₂.origPt / (s e₂.origPt - s e₂.dstPt) ∧
          s e₂.origPt / (s e₂.origPt - s e₂.dstPt) < 1 := by
        rcases hcases with ⟨_, he2⟩ | ⟨_, he2⟩
        · rcases he2 with ⟨ho, hd⟩ | ⟨ho, _⟩
          · exact ⟨div_pos_of_neg_of_neg ho (by linarith),
              (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
          · exact absurd ho hz2
        · rcases he2 with ⟨ho, hd⟩ | ⟨ho, _⟩
          · exact ⟨div_pos ho (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
          · exact absurd ho hz2
      have hq2_on1 : (e₁.supp.toLine Ls D.xm D.ym).eval q₂ = 0 := by
        rw [← hq_eq]; simp only [q₁, edgeCrossPt, hz1, ↓reduceIte]
        exact (hfv.edge_geom _ (hg1 ▸ List.getElem_mem hi₁)).2.1
      simp only [q₂, edgeCrossPt, hz2, ↓reduceIte] at hq2_on1
      exact hinterior_off hi₂ ht2.1 ht2.2 e₁.supp (hfv.supp_valid _ (hg1 ▸ List.getElem_mem hi₁)).1
        hsupp_ne hq2_on1
    · -- `q₁` is strictly interior to `e₁`, yet `q₁ = q₂` lies on `e₂.supp ≠ e₁.supp`!
      have ht1 : 0 < s e₁.origPt / (s e₁.origPt - s e₁.dstPt) ∧
          s e₁.origPt / (s e₁.origPt - s e₁.dstPt) < 1 := by
        rcases hcases with ⟨he1, _⟩ | ⟨he1, _⟩
        · rcases he1 with ⟨ho, hd⟩ | ⟨ho, _⟩
          · exact ⟨div_pos_of_neg_of_neg ho (by linarith),
              (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
          · exact absurd ho hz1
        · rcases he1 with ⟨ho, hd⟩ | ⟨ho, _⟩
          · exact ⟨div_pos ho (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
          · exact absurd ho hz1
      have hq1_on2 : (e₂.supp.toLine Ls D.xm D.ym).eval q₁ = 0 := by
        rw [hq_eq]; simp only [q₂, edgeCrossPt, hz2, ↓reduceIte]
        exact (hfv.edge_geom _ (hg2 ▸ List.getElem_mem hi₂)).2.1
      simp only [q₁, edgeCrossPt, hz1, ↓reduceIte] at hq1_on2
      exact hinterior_off hi₁ ht1.1 ht1.2 e₂.supp (hfv.supp_valid _ (hg2 ▸ List.getElem_mem hi₂)).1
        hsupp_ne.symm hq1_on2
    · -- Both strictly interior: `q₁ = q₂` lies on `e₂.supp ≠ e₁.supp`!
      have ht1 : 0 < s e₁.origPt / (s e₁.origPt - s e₁.dstPt) ∧
          s e₁.origPt / (s e₁.origPt - s e₁.dstPt) < 1 := by
        rcases hcases with ⟨he1, _⟩ | ⟨he1, _⟩
        · rcases he1 with ⟨ho, hd⟩ | ⟨ho, _⟩
          · exact ⟨div_pos_of_neg_of_neg ho (by linarith),
              (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
          · exact absurd ho hz1
        · rcases he1 with ⟨ho, hd⟩ | ⟨ho, _⟩
          · exact ⟨div_pos ho (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
          · exact absurd ho hz1
      have hq1_on2 : (e₂.supp.toLine Ls D.xm D.ym).eval q₁ = 0 := by
        rw [hq_eq]
        rcases hcases with ⟨_, he2⟩ | ⟨_, he2⟩
        · exact (hentry_lt i₂ hi₂ he2).2.2.2
        · exact (hexit_gt i₂ hi₂ he2).2.2.2
      simp only [q₁, edgeCrossPt, hz1, ↓reduceIte] at hq1_on2
      exact hinterior_off hi₁ ht1.1 ht1.2 e₂.supp (hfv.supp_valid _ (hg2 ▸ List.getElem_mem hi₂)).1
        hsupp_ne.symm hq1_on2
  -- Existence of at least one entry and at least one exit from `crossedFace_has_pos_and_neg`!
  obtain ⟨⟨hpos, hhpos, hpos_gt⟩, ⟨hneg, hhneg, hneg_lt⟩⟩ :=
    crossedFace_has_pos_and_neg hfv hk hnodup hB hq₀ hq₀_on
  -- Helper on cyclic sign transitions: given `a` with `P a` and `b` with `¬P b`, walking forward
  -- finds `i` with `¬P i ∧ P ((i + 1) % n)`!
  have hcyc_trans : ∀ (P : ℕ → Prop), (∃ a < cyc.length, P a) → (∃ b < cyc.length, ¬P b) →
      ∃ i < cyc.length, ¬P i ∧ P ((i + 1) % cyc.length) := by
    intro P ⟨a, ha, hPa⟩ ⟨b, hb, hnb⟩
    -- Induction on `d = (a + cyc.length - b) % cyc.length` walking from `b` toward `a`:
    have hwalk : ∀ (d : ℕ) (cur : ℕ), cur < cyc.length → ¬P cur →
        P ((cur + d) % cyc.length) → ∃ i < cyc.length, ¬P i ∧ P ((i + 1) % cyc.length) := by
      intro d
      induction d with
      | zero =>
        intro cur hcur hnc hp
        rw [add_zero, Nat.mod_eq_of_lt hcur] at hp; exact absurd hp hnc
      | succ d ih =>
        intro cur hcur hnc hp
        set nxt := (cur + 1) % cyc.length
        have hnxt : nxt < cyc.length := Nat.mod_lt _ hlen_pos
        by_cases hPn : P nxt
        · exact ⟨cur, hcur, hnc, hPn⟩
        · apply ih nxt hnxt hPn
          have hmod : (nxt + d) % cyc.length = (cur + (d + 1)) % cyc.length := by
            dsimp only [nxt]; rw [Nat.mod_add_mod, add_assoc, add_comm 1 d]
          rwa [hmod]
    set d := (a + cyc.length - b) % cyc.length
    apply hwalk d b hb hnb
    dsimp only [d]
    rw [Nat.add_mod_mod]
    have : b + (a + cyc.length - b) = a + cyc.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    exact hPa
  rw [List.mem_iff_getElem] at hhpos hhneg
  obtain ⟨ip, hip, rfl⟩ := hhpos
  obtain ⟨in_, hin, rfl⟩ := hhneg
  have hgi_val : ∀ i (hi : i < cyc.length), cyc[i]! = cyc[i] :=
    fun i hi ↦ by simp [getElem!_pos, hi]
  -- Entry: `P i := 0 < s(orig i)`
  obtain ⟨iIn, hiIn, hnotIn, hposNext⟩ :=
    hcyc_trans (fun i ↦ 0 < s (D.hedges[cyc[i]!]!).origPt)
      ⟨ip, hip, by rw [hgi_val ip hip]; exact hpos_gt⟩
      ⟨in_, hin, by rw [hgi_val in_ hin]; linarith⟩
  have hIn_ent :
      isEntrySign (s (D.hedges[cyc[iIn]!]!).origPt) (s (D.hedges[cyc[iIn]!]!).dstPt) := by
    have hch := hfv.cyc_chain iIn hiIn
    rw [hgi_val iIn hiIn, hch]
    have hle : s (D.hedges[cyc[iIn]!]!).origPt ≤ 0 := le_of_not_gt hnotIn
    rw [hgi_val iIn hiIn] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hlt, hposNext⟩
    · exact Or.inr ⟨heq, hposNext⟩
  -- Exit: `P i := s(orig i) < 0`
  obtain ⟨iOut, hiOut, hnotOut, hnegNext⟩ :=
    hcyc_trans (fun i ↦ s (D.hedges[cyc[i]!]!).origPt < 0)
      ⟨in_, hin, by rw [hgi_val in_ hin]; exact hneg_lt⟩
      ⟨ip, hip, by rw [hgi_val ip hip]; linarith⟩
  have hOut_ex :
      isExitSign (s (D.hedges[cyc[iOut]!]!).origPt) (s (D.hedges[cyc[iOut]!]!).dstPt) := by
    have hch := hfv.cyc_chain iOut hiOut
    rw [hgi_val iOut hiOut, hch]
    have hge : 0 ≤ s (D.hedges[cyc[iOut]!]!).origPt := le_of_not_gt hnotOut
    rw [hgi_val iOut hiOut] at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl ⟨hlt, hnegNext⟩
    · exact Or.inr ⟨heq.symm, hnegNext⟩
  have hne_in_out : iIn ≠ iOut := by
    intro heq; subst heq
    rcases hIn_ent with ⟨_, hd1⟩ | ⟨_, hd1⟩ <;> rcases hOut_ex with ⟨_, hd2⟩ | ⟨_, hd2⟩ <;> linarith
  refine ⟨iIn, iOut, hiIn, hiOut, hne_in_out, hIn_ent, hOut_ex,
    fun i hi h ↦ huniq_idx hi hiIn (Or.inl ⟨h, hIn_ent⟩),
    fun i hi h ↦ huniq_idx hi hiOut (Or.inr ⟨h, hOut_ex⟩),
    (hentry_lt iIn hiIn hIn_ent).1, (hexit_gt iOut hiOut hOut_ex).1⟩

end Papers.arxiv_2604_23330

end
