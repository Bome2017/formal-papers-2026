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

public import Papers.arxiv_2604_23330.AlgoParamSweep
public import Papers.arxiv_2604_23330.AlgoGeneralEmit
public import Papers.arxiv_2604_23330.AlgoGeneralVertexSweep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical Point Location, Precomputed Edge Quality, and Slab Vertex Filter

This module provides the per-arrangement preprocessing (`O(k² log(n + k²))`) and per-slab seed
face location (`O(k + log(k + 2))`) for Section 4.3 (`AlgoParameterized.lean`, Theorem 4.3):

1. **Convex-Cycle Vertical-Crossing Geometry** (`ccw_cycle_exists_vert_crossings`): every interior
   point `p = (x*, y*)` of a valid DCEL face has a bottom half-edge (`origX ≤ x* < dstX`, below
   `y*`) and a top half-edge (`dstX < x* ≤ origX`, above `y*`).
2. **Vertex `x`-Coordinate Sorting & Upper-Bound Binary Search** (`collectVertexXsM`,
   `upperBoundM`): sorts all `O(k²)` DCEL vertex `x`-coordinates in `O(k² log(k + 2))` so each
   slab picks a vertical walk coordinate `xSeed` avoiding every vertex of `D`.
3. **Seed Point & Vertical Walk** (`findBottomFaceM`, `slabSeedIntervalM`, `pickAvoidYM`,
   `verticalWalkM`, `locateSeedFaceM`): locates a face `fSeed` with
   `cellOpen(fSeed) ∩ T.toOpenSet ≠ ∅` in `O(k + log(k + 2))` via the 2D Zone Theorem on the
   vertical line `x = xSeed`.
4. **Precomputed Edge Qualification & Slab Vertex Filter** (`precomputeEdgeQualM`,
   `filterVerticesInSlabsM`): precomputes `edgeQual` in `O(k²)` and filters the `O(k²)` qualifying
   hourglass vertices against sorted `BowtieSlab`s in `O(k² log(n + 2))`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Convex-cycle vertical-crossing geometry -/

private theorem cycle_exists_step_lt_to_gt {L : List ℕ} {val : ℕ → ℝ} {x : ℝ}
    (hL : 0 < L.length) (hlo : ∃ i < L.length, val L[i]! < x)
    (hhi : ∃ j < L.length, x < val L[j]!) :
    ∃ k < L.length, val L[k]! ≤ x ∧ x < val L[(k + 1) % L.length]! := by
  by_contra hnone; push Not at hnone
  obtain ⟨i, hi, hvi⟩ := hlo
  have hall : ∀ d : ℕ, val L[(i + d) % L.length]! ≤ x := by
    intro d
    induction d with
    | zero =>
      rw [add_zero, Nat.mod_eq_of_lt hi]; exact hvi.le
    | succ d ih =>
      have hidx : (i + d) % L.length < L.length := Nat.mod_lt _ hL
      have hnext := hnone ((i + d) % L.length) hidx ih
      have hmod : ((i + d) % L.length + 1) % L.length = (i + (d + 1)) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rwa [hmod] at hnext
  obtain ⟨j, hj, hvj⟩ := hhi
  have hreach : (i + (j + L.length - i)) % L.length = j := by
    have : i + (j + L.length - i) = j + L.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hle := hall (j + L.length - i)
  rw [hreach] at hle
  linarith

private theorem face_exists_x_lt_and_gt {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) {p : Pt}
    (hp : cellOpen Ls Ls.length D.xm D.ym (faceSign f) p) :
    (∃ i < (D.faces[f]!).length, (D.hedges[(D.faces[f]!)[i]!]!).origX < p 0) ∧
    (∃ j < (D.faces[f]!).length, p 0 < (D.hedges[(D.faces[f]!)[j]!]!).origX) := by
  have hfv := hV.face_valid f hf
  set cyc := D.faces[f]!
  have hlen : 0 < cyc.length := List.length_pos_iff.2 hfv.cyc_ne
  have hdet_pos : ∀ i (hi : i < cyc.length),
      let hIn := cyc[i]
      let hOut := cyc[(i + 1) % cyc.length]!
      let u := (D.hedges[hIn]!).origPt
      let v := (D.hedges[hIn]!).dstPt
      let w := (D.hedges[hOut]!).dstPt
      0 < det2 (w - v) (u - v) ∧
      0 < det2 (p - v) (u - v) ∧
      0 < det2 (w - v) (p - v) := by
    intro i hi
    have h1 := face_corner_det_pos hfv le_rfl hV.hnodup hV.hbbox hi
    have h2 := hfv.edge_ccw cyc[i] (List.getElem_mem hi) p hp
    have hnxt_lt : (i + 1) % cyc.length < cyc.length := Nat.mod_lt _ hlen
    have hOut_mem : cyc[(i + 1) % cyc.length]! ∈ cyc := by
      rw [getElem!_pos cyc _ hnxt_lt]; exact List.getElem_mem hnxt_lt
    have hv_eq : (D.hedges[cyc[(i + 1) % cyc.length]!]!).origPt = (D.hedges[cyc[i]]!).dstPt :=
      (hfv.cyc_chain i hi).symm
    have h3 := hfv.edge_ccw _ hOut_mem p hp
    rw [hv_eq] at h3
    refine ⟨h1, ?_, h3⟩
    have hid : det2 ((D.hedges[cyc[i]]!).dstPt - (D.hedges[cyc[i]]!).origPt)
        (p - (D.hedges[cyc[i]]!).origPt) =
        det2 (p - (D.hedges[cyc[i]]!).dstPt)
          ((D.hedges[cyc[i]]!).origPt - (D.hedges[cyc[i]]!).dstPt) := by
      simp only [det2_coords, PiLp.sub_apply]; ring
    linarith
  have hexMax : ∃ i < cyc.length, ∀ k < cyc.length,
      (D.hedges[cyc[k]!]!).dstX ≤ (D.hedges[cyc[i]!]!).dstX := by
    have haux : ∀ n, 0 < n → n ≤ cyc.length → ∃ i < n, ∀ k < n,
        (D.hedges[cyc[k]!]!).dstX ≤ (D.hedges[cyc[i]!]!).dstX := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hle
        cases m with
        | zero =>
          exact ⟨0, by omega, fun k hk ↦ by
            have : k = 0 := by omega
            subst this; exact le_rfl⟩
        | succ m' =>
          obtain ⟨i, hi, hmax⟩ := ih (by omega) (by omega)
          by_cases hc : (D.hedges[cyc[i]!]!).dstX ≤ (D.hedges[cyc[m' + 1]!]!).dstX
          · refine ⟨m' + 1, by omega, fun k hk ↦ ?_⟩
            by_cases hkm : k = m' + 1
            · subst hkm; exact le_rfl
            · exact (hmax k (by omega)).trans hc
          · refine ⟨i, by omega, fun k hk ↦ ?_⟩
            by_cases hkm : k = m' + 1
            · subst hkm; exact le_of_not_ge hc
            · exact hmax k (by omega)
    exact haux cyc.length hlen le_rfl
  have hexMin : ∃ i < cyc.length, ∀ k < cyc.length,
      (D.hedges[cyc[i]!]!).dstX ≤ (D.hedges[cyc[k]!]!).dstX := by
    have haux : ∀ n, 0 < n → n ≤ cyc.length → ∃ i < n, ∀ k < n,
        (D.hedges[cyc[i]!]!).dstX ≤ (D.hedges[cyc[k]!]!).dstX := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hle
        cases m with
        | zero =>
          exact ⟨0, by omega, fun k hk ↦ by
            have : k = 0 := by omega
            subst this; exact le_rfl⟩
        | succ m' =>
          obtain ⟨i, hi, hmin⟩ := ih (by omega) (by omega)
          by_cases hc : (D.hedges[cyc[m' + 1]!]!).dstX ≤ (D.hedges[cyc[i]!]!).dstX
          · refine ⟨m' + 1, by omega, fun k hk ↦ ?_⟩
            by_cases hkm : k = m' + 1
            · subst hkm; exact le_rfl
            · exact hc.trans (hmin k (by omega))
          · refine ⟨i, by omega, fun k hk ↦ ?_⟩
            by_cases hkm : k = m' + 1
            · subst hkm; exact le_of_not_ge hc
            · exact hmin k (by omega)
    exact haux cyc.length hlen le_rfl
  have hchain_x : ∀ i (hi : i < cyc.length),
      (D.hedges[cyc[i]!]!).dstX = (D.hedges[cyc[(i + 1) % cyc.length]!]!).origX := by
    intro i hi
    have hc := congrArg (fun q : Pt ↦ q 0) (hfv.cyc_chain i hi)
    rw [getElem!_pos cyc i hi]
    simpa [HalfEdge.dstPt_eq, HalfEdge.origPt_eq] using hc
  have hprev_x : ∀ i (hi : i < cyc.length),
      ∃ k < cyc.length, (D.hedges[cyc[k]!]!).dstX = (D.hedges[cyc[i]!]!).origX := by
    intro i hi
    set k := (i + cyc.length - 1) % cyc.length
    have hk : k < cyc.length := Nat.mod_lt _ hlen
    have hstep : (k + 1) % cyc.length = i := by
      dsimp only [k]
      by_cases hz : i = 0
      · subst hz
        rw [zero_add, Nat.mod_eq_of_lt (by omega : cyc.length - 1 < cyc.length),
          Nat.sub_add_cancel hlen, Nat.mod_self]
      · have h1 : i + cyc.length - 1 = cyc.length + (i - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i - 1 < cyc.length),
          Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.mod_eq_of_lt hi]
    refine ⟨k, hk, ?_⟩
    have := hchain_x k hk
    rwa [hstep] at this
  constructor
  · obtain ⟨i, hi, hmin⟩ := hexMin
    refine ⟨(i + 1) % cyc.length, Nat.mod_lt _ hlen, ?_⟩
    rw [← hchain_x i hi]
    by_contra hge; push Not at hge
    obtain ⟨h1, h2, h3⟩ := hdet_pos i hi
    have hu_x : (D.hedges[cyc[i]!]!).dstX ≤ (D.hedges[cyc[i]!]!).origX := by
      obtain ⟨k, hk, hkx⟩ := hprev_x i hi
      rw [← hkx]; exact hmin k hk
    have hw_x : (D.hedges[cyc[i]!]!).dstX ≤ (D.hedges[cyc[(i + 1) % cyc.length]!]!).dstX :=
      hmin ((i + 1) % cyc.length) (Nat.mod_lt _ hlen)
    have hid : det2 ((D.hedges[cyc[(i + 1) % cyc.length]!]!).dstPt - (D.hedges[cyc[i]]!).dstPt)
          ((D.hedges[cyc[i]]!).origPt - (D.hedges[cyc[i]]!).dstPt) *
          (p 0 - (D.hedges[cyc[i]]!).dstPt 0) =
        det2 (p - (D.hedges[cyc[i]]!).dstPt)
          ((D.hedges[cyc[i]]!).origPt - (D.hedges[cyc[i]]!).dstPt) *
          ((D.hedges[cyc[(i + 1) % cyc.length]!]!).dstPt 0 - (D.hedges[cyc[i]]!).dstPt 0) +
        det2 ((D.hedges[cyc[(i + 1) % cyc.length]!]!).dstPt - (D.hedges[cyc[i]]!).dstPt)
          (p - (D.hedges[cyc[i]]!).dstPt) *
          ((D.hedges[cyc[i]]!).origPt 0 - (D.hedges[cyc[i]]!).dstPt 0) := by
      simp only [det2_coords, PiLp.sub_apply]; ring
    rw [getElem!_pos cyc i hi] at hge hu_x hw_x
    simp only [HalfEdge.dstPt_eq, HalfEdge.origPt_eq, mkPt_zero] at hid h1 h2 h3
    have hzx : p 0 - (D.hedges[cyc[i]]!).dstX ≤ 0 := by linarith
    have hax : 0 ≤ (D.hedges[cyc[i]]!).origX - (D.hedges[cyc[i]]!).dstX := by linarith
    have hbx : 0 ≤ (D.hedges[cyc[(i + 1) % cyc.length]!]!).dstX - (D.hedges[cyc[i]]!).dstX := by
      linarith
    have hax0 : (D.hedges[cyc[i]]!).origX - (D.hedges[cyc[i]]!).dstX = 0 := by nlinarith
    have hbx0 : (D.hedges[cyc[(i + 1) % cyc.length]!]!).dstX - (D.hedges[cyc[i]]!).dstX = 0 := by
      nlinarith
    simp only [det2_coords, PiLp.sub_apply, mkPt_zero, hax0, hbx0, mul_zero, zero_mul,
      sub_self] at h1
    exact lt_irrefl _ h1
  · obtain ⟨i, hi, hmax⟩ := hexMax
    refine ⟨(i + 1) % cyc.length, Nat.mod_lt _ hlen, ?_⟩
    rw [← hchain_x i hi]
    by_contra hle; push Not at hle
    obtain ⟨h1, h2, h3⟩ := hdet_pos i hi
    have hu_x : (D.hedges[cyc[i]!]!).origX ≤ (D.hedges[cyc[i]!]!).dstX := by
      obtain ⟨k, hk, hkx⟩ := hprev_x i hi
      rw [← hkx]; exact hmax k hk
    have hw_x : (D.hedges[cyc[(i + 1) % cyc.length]!]!).dstX ≤ (D.hedges[cyc[i]!]!).dstX :=
      hmax ((i + 1) % cyc.length) (Nat.mod_lt _ hlen)
    have hid : det2 ((D.hedges[cyc[(i + 1) % cyc.length]!]!).dstPt - (D.hedges[cyc[i]]!).dstPt)
          ((D.hedges[cyc[i]]!).origPt - (D.hedges[cyc[i]]!).dstPt) *
          (p 0 - (D.hedges[cyc[i]]!).dstPt 0) =
        det2 (p - (D.hedges[cyc[i]]!).dstPt)
          ((D.hedges[cyc[i]]!).origPt - (D.hedges[cyc[i]]!).dstPt) *
          ((D.hedges[cyc[(i + 1) % cyc.length]!]!).dstPt 0 - (D.hedges[cyc[i]]!).dstPt 0) +
        det2 ((D.hedges[cyc[(i + 1) % cyc.length]!]!).dstPt - (D.hedges[cyc[i]]!).dstPt)
          (p - (D.hedges[cyc[i]]!).dstPt) *
          ((D.hedges[cyc[i]]!).origPt 0 - (D.hedges[cyc[i]]!).dstPt 0) := by
      simp only [det2_coords, PiLp.sub_apply]; ring
    rw [getElem!_pos cyc i hi] at hle hu_x hw_x
    simp only [HalfEdge.dstPt_eq, HalfEdge.origPt_eq, mkPt_zero] at hid h1 h2 h3
    have hzx : 0 ≤ p 0 - (D.hedges[cyc[i]]!).dstX := by linarith
    have hax : (D.hedges[cyc[i]]!).origX - (D.hedges[cyc[i]]!).dstX ≤ 0 := by linarith
    have hbx : (D.hedges[cyc[(i + 1) % cyc.length]!]!).dstX - (D.hedges[cyc[i]]!).dstX ≤ 0 := by
      linarith
    have hax0 : (D.hedges[cyc[i]]!).origX - (D.hedges[cyc[i]]!).dstX = 0 := by nlinarith
    have hbx0 : (D.hedges[cyc[(i + 1) % cyc.length]!]!).dstX - (D.hedges[cyc[i]]!).dstX = 0 := by
      nlinarith
    simp only [det2_coords, PiLp.sub_apply, mkPt_zero, hax0, hbx0, mul_zero, zero_mul,
      sub_self] at h1
    exact lt_irrefl _ h1

/-- Interpolated `y`-value of a non-vertical half-edge `e` at `x`. -/
@[expose] noncomputable def edgeYAt (e : HalfEdge ℝ) (x : ℝ) : ℝ :=
  e.origY + (x - e.origX) / (e.dstX - e.origX) * (e.dstY - e.origY)

theorem edgeYAt_eq (e : HalfEdge ℝ) (x : ℝ) :
    edgeYAt e x = e.origY + (x - e.origX) / (e.dstX - e.origX) * (e.dstY - e.origY) := rfl

/-- **Convex-Cycle Vertical Crossings**: for any point `p ∈ cellOpen f`, face `f` has a bottom
half-edge `hBot` (`origX ≤ p 0 < dstX`, `edgeYAt < p 1`) and a top half-edge `hTop`
(`dstX < p 0 ≤ origX`, `p 1 < edgeYAt`). -/
theorem ccw_cycle_exists_vert_crossings {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) {p : Pt}
    (hp : cellOpen Ls Ls.length D.xm D.ym (faceSign f) p) :
    (∃ h ∈ D.faces[f]!, (D.hedges[h]!).origX ≤ p 0 ∧ p 0 < (D.hedges[h]!).dstX ∧
      edgeYAt D.hedges[h]! (p 0) < p 1) ∧
    (∃ h ∈ D.faces[f]!, (D.hedges[h]!).dstX < p 0 ∧ p 0 ≤ (D.hedges[h]!).origX ∧
      p 1 < edgeYAt D.hedges[h]! (p 0)) := by
  have hfv := hV.face_valid f hf
  set cyc := D.faces[f]!
  have hlen : 0 < cyc.length := List.length_pos_iff.2 hfv.cyc_ne
  obtain ⟨hlo, hhi⟩ := face_exists_x_lt_and_gt hV hf hp
  have hchain_x : ∀ k (hk : k < cyc.length),
      (D.hedges[cyc[(k + 1) % cyc.length]!]!).origX = (D.hedges[cyc[k]!]!).dstX := by
    intro k hk
    have hc := congrArg (fun q : Pt ↦ q 0) (hfv.cyc_chain k hk)
    rw [getElem!_pos cyc k hk]
    simpa [HalfEdge.dstPt_eq, HalfEdge.origPt_eq] using hc.symm
  constructor
  · obtain ⟨k, hk, h1, h2⟩ := cycle_exists_step_lt_to_gt (L := cyc)
      (val := fun h ↦ (D.hedges[h]!).origX) (x := p 0) hlen hlo hhi
    rw [hchain_x k hk] at h2
    have hmem : cyc[k]! ∈ cyc := by rw [getElem!_pos cyc k hk]; exact List.getElem_mem hk
    have hccw := hfv.edge_ccw cyc[k]! hmem p hp
    have hdx : 0 < (D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX := by linarith
    refine ⟨cyc[k]!, hmem, h1, h2, ?_⟩
    simp only [det2_coords, PiLp.sub_apply, HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero,
      mkPt_one] at hccw
    simp only [edgeYAt]
    have hmul : (p 1 - (D.hedges[cyc[k]!]!).origY -
        (p 0 - (D.hedges[cyc[k]!]!).origX) /
          ((D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX) *
          ((D.hedges[cyc[k]!]!).dstY - (D.hedges[cyc[k]!]!).origY)) *
        ((D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX) =
        ((D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX) *
          (p 1 - (D.hedges[cyc[k]!]!).origY) -
        ((D.hedges[cyc[k]!]!).dstY - (D.hedges[cyc[k]!]!).origY) *
          (p 0 - (D.hedges[cyc[k]!]!).origX) := by
      field_simp [hdx.ne']
    nlinarith
  · obtain ⟨k, hk, h1, h2⟩ := cycle_exists_step_lt_to_gt (L := cyc)
      (val := fun h ↦ -(D.hedges[h]!).origX) (x := -p 0) hlen
      (by obtain ⟨j, hj, hv⟩ := hhi; exact ⟨j, hj, by linarith⟩)
      (by obtain ⟨i, hi, hv⟩ := hlo; exact ⟨i, hi, by linarith⟩)
    rw [hchain_x k hk] at h2
    have hmem : cyc[k]! ∈ cyc := by rw [getElem!_pos cyc k hk]; exact List.getElem_mem hk
    have hccw := hfv.edge_ccw cyc[k]! hmem p hp
    have hdx : (D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX < 0 := by linarith
    refine ⟨cyc[k]!, hmem, by linarith, by linarith, ?_⟩
    simp only [det2_coords, PiLp.sub_apply, HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero,
      mkPt_one] at hccw
    simp only [edgeYAt]
    have hmul : (p 1 - (D.hedges[cyc[k]!]!).origY -
        (p 0 - (D.hedges[cyc[k]!]!).origX) /
          ((D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX) *
          ((D.hedges[cyc[k]!]!).dstY - (D.hedges[cyc[k]!]!).origY)) *
        ((D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX) =
        ((D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX) *
          (p 1 - (D.hedges[cyc[k]!]!).origY) -
        ((D.hedges[cyc[k]!]!).dstY - (D.hedges[cyc[k]!]!).origY) *
          (p 0 - (D.hedges[cyc[k]!]!).origX) := by
      have hdx0 : (D.hedges[cyc[k]!]!).dstX - (D.hedges[cyc[k]!]!).origX ≠ 0 := by linarith
      field_simp [hdx0]
    nlinarith

/-! ### Part 2: Sorted DCEL vertex `x`-coordinates and upper-bound binary search -/

private def collectFaceXsM {R : Type} [Inhabited R] (D : LineArrDCEL R) :
    List ℕ → List R → GeomM R (List R)
  | [], acc => pure acc
  | h :: rest, acc => do
    gTick
    let e := D.hedges[h]!
    collectFaceXsM D rest (e.origX :: e.dstX :: acc)

private theorem eval_collectFaceXsM (D : LineArrDCEL ℝ) :
    ∀ (hs : List ℕ) (acc : List ℝ),
      let out := (collectFaceXsM D hs acc).eval realGeomOracle
      out.length = acc.length + 2 * hs.length ∧
      (∀ x ∈ acc, x ∈ out) ∧
      (∀ h ∈ hs, (D.hedges[h]!).origX ∈ out ∧ (D.hedges[h]!).dstX ∈ out) ∧
      (collectFaceXsM D hs acc).countQueries realGeomOracle = hs.length := by
  intro hs
  induction hs with
  | nil =>
    intro acc
    simp only [collectFaceXsM, eval_pure, countQueries_pure, List.length_nil, mul_zero, add_zero]
    exact ⟨trivial, fun _ h ↦ h, (fun _ h ↦ by cases h), trivial⟩
  | cons h rest ih =>
    intro acc
    simp only [collectFaceXsM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
    obtain ⟨hl, ha, hr, hq⟩ := ih ((D.hedges[h]!).origX :: (D.hedges[h]!).dstX :: acc)
    simp only [List.length_cons] at hl
    refine ⟨by omega, fun x hx ↦ ha x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h' hh' ↦ ?_, by omega⟩
    rcases List.mem_cons.1 hh' with rfl | hm
    · exact ⟨ha _ List.mem_cons_self, ha _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact hr h' hm

private def collectAllXsLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R) :
    List ℕ → List R → GeomM R (List R)
  | [], acc => pure acc
  | f :: rest, acc => do
    gTick
    let acc1 ← collectFaceXsM D D.faces[f]! acc
    collectAllXsLoopM D rest acc1

private theorem eval_collectAllXsLoopM (D : LineArrDCEL ℝ) :
    ∀ (fs : List ℕ) (acc : List ℝ),
      let out := (collectAllXsLoopM D fs acc).eval realGeomOracle
      out.length = acc.length + 2 * (fs.map fun f ↦ (D.faces[f]!).length).sum ∧
      (∀ x ∈ acc, x ∈ out) ∧
      (∀ f ∈ fs, ∀ h ∈ D.faces[f]!, (D.hedges[h]!).origX ∈ out ∧ (D.hedges[h]!).dstX ∈ out) ∧
      (collectAllXsLoopM D fs acc).countQueries realGeomOracle =
        fs.length + (fs.map fun f ↦ (D.faces[f]!).length).sum := by
  intro fs
  induction fs with
  | nil =>
    intro acc
    simp only [collectAllXsLoopM, eval_pure, countQueries_pure, List.length_nil, List.map_nil,
      List.sum_nil, mul_zero, add_zero]
    exact ⟨trivial, fun _ h ↦ h, (fun _ h ↦ by cases h), trivial⟩
  | cons f rest ih =>
    intro acc
    obtain ⟨hl1, ha1, hr1, hq1⟩ := eval_collectFaceXsM D D.faces[f]! acc
    set acc1 := (collectFaceXsM D D.faces[f]! acc).eval realGeomOracle
    obtain ⟨hl2, ha2, hr2, hq2⟩ := ih acc1
    simp only [collectAllXsLoopM, eval_bind, countQueries_bind, countQueries_gTick,
      List.length_cons, List.map_cons, List.sum_cons]
    dsimp only [acc1] at hl1 hl2 hq2
    refine ⟨by omega, fun x hx ↦ ha2 x (ha1 x hx), fun g hg h hh ↦ ?_, by omega⟩
    rcases List.mem_cons.1 hg with rfl | hm
    · exact ⟨ha2 _ (hr1 h hh).1, ha2 _ (hr1 h hh).2⟩
    · exact hr2 g hm h hh

/-- Collect and sort all DCEL vertex `x`-coordinates in `O(m² log(m + 2))`. -/
def collectVertexXsM {R : Type} [Inhabited R] (D : LineArrDCEL R) : GeomM R (Array R) := do
  let xs ← collectAllXsLoopM D (List.range D.faces.size) []
  let sorted ← mergeSortByKeyM id xs
  pure sorted.toArray

theorem eval_collectVertexXsM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    let vx := (collectVertexXsM D).eval realGeomOracle
    vx.size ≤ 4 * (Ls.length + 4) ^ 2 ∧
    (∀ i j, i < j → j < vx.size → vx[i]! ≤ vx[j]!) ∧
    (∀ f < D.faces.size, ∀ h ∈ D.faces[f]!,
      (∃ i < vx.size, vx[i]! = (D.hedges[h]!).origX) ∧
      (∃ j < vx.size, vx[j]! = (D.hedges[h]!).dstX)) ∧
    (collectVertexXsM D).countQueries realGeomOracle ≤
      4 * (Ls.length + 4) ^ 2 * Nat.clog 2 (4 * (Ls.length + 4) ^ 2) +
        4 * (Ls.length + 4) ^ 2 := by
  obtain ⟨hl, _, hmem, hq1⟩ := eval_collectAllXsLoopM D (List.range D.faces.size) []
  simp only [List.length_nil, zero_add, List.length_range] at hl hq1
  set xs := (collectAllXsLoopM D (List.range D.faces.size) []).eval realGeomOracle
  have hperm := eval_mergeSortByKeyM_perm (id : ℝ → ℝ) xs
  have hpw := eval_mergeSortByKeyM_pairwise (id : ℝ → ℝ) xs
  have hq2 := countQueries_mergeSortByKeyM_le (id : ℝ → ℝ) xs
  set sorted := (mergeSortByKeyM (id : ℝ → ℝ) xs).eval realGeomOracle
  have hdeg := sum_all_deg_le hV
  have hfsz := faces_size_le hV
  have hxs_le : xs.length ≤ 4 * (Ls.length + 4) ^ 2 := by omega
  have hlog : xs.length * Nat.clog 2 xs.length ≤
      4 * (Ls.length + 4) ^ 2 * Nat.clog 2 (4 * (Ls.length + 4) ^ 2) :=
    Nat.mul_le_mul hxs_le (Nat.clog_mono_right 2 hxs_le)
  simp only [collectVertexXsM, eval_bind, eval_pure, countQueries_bind, countQueries_pure]
  dsimp only [xs, sorted] at hperm hpw hq2 hxs_le hlog ⊢
  refine ⟨by rw [List.size_toArray, hperm.length_eq]; exact hxs_le, fun i j hij hj ↦ ?_,
    fun f hf h hh ↦ ?_, by omega⟩
  · rw [List.size_toArray] at hj
    have hi : i < sorted.length := hij.trans hj
    rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ j (by simpa using hj)]
    simpa using List.pairwise_iff_getElem.1 hpw i j hi hj hij
  · obtain ⟨ho, hd⟩ := hmem f (List.mem_range.2 hf) h hh
    obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 (hperm.symm.subset ho)
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 (hperm.symm.subset hd)
    refine ⟨⟨i, by simpa using hi, ?_⟩, ⟨j, by simpa using hj, ?_⟩⟩
    · rw [getElem!_pos _ i (by simpa using hi)]; simpa using hgi
    · rw [getElem!_pos _ j (by simpa using hj)]; simpa using hgj

/-- Binary search for the smallest entry in sorted array `vx` strictly greater than `a`. -/
private def upperBoundAuxM {R : Type} [Inhabited R] (vx : Array R) (a : R) :
    ℕ → ℕ → ℕ → GeomM R (Option R)
  | 0, _, hi => do
    gTick
    if hi < vx.size then pure (some vx[hi]!) else pure none
  | fuel + 1, lo, hi => do
    gTick
    if lo < hi then
      let mid := (lo + hi) / 2
      let isLt ← gLt a vx[mid]!
      if isLt then upperBoundAuxM vx a fuel lo mid
      else upperBoundAuxM vx a fuel (mid + 1) hi
    else
      if hi < vx.size then pure (some vx[hi]!) else pure none

/-- `O(log(vx.size + 1))` upper-bound binary search on a sorted array `vx`. -/
def upperBoundM {R : Type} [Inhabited R] (vx : Array R) (a : R) : GeomM R (Option R) :=
  upperBoundAuxM vx a (Nat.clog 2 (vx.size + 1) + 1) 0 vx.size

theorem eval_upperBoundM {vx : Array ℝ}
    (hsort : ∀ i j, i < j → j < vx.size → vx[i]! ≤ vx[j]!) (a : ℝ) :
    let res := (upperBoundM vx a).eval realGeomOracle
    (∀ u, res = some u → a < u ∧ ∀ i < vx.size, vx[i]! ≤ a ∨ u ≤ vx[i]!) ∧
    (res = none → ∀ i < vx.size, vx[i]! ≤ a) ∧
    (upperBoundM vx a).countQueries realGeomOracle ≤ 2 * (Nat.clog 2 (vx.size + 1) + 1) + 1 := by
  have haux : ∀ (fuel lo hi : ℕ), lo ≤ hi → hi ≤ vx.size → hi - lo < 2 ^ fuel →
      (∀ i < lo, vx[i]! ≤ a) → (∀ i, hi ≤ i → i < vx.size → a < vx[i]!) →
      let res := (upperBoundAuxM vx a fuel lo hi).eval realGeomOracle
      (∀ u, res = some u → a < u ∧ ∀ i < vx.size, vx[i]! ≤ a ∨ u ≤ vx[i]!) ∧
      (res = none → ∀ i < vx.size, vx[i]! ≤ a) ∧
      (upperBoundAuxM vx a fuel lo hi).countQueries realGeomOracle ≤ 2 * fuel + 1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hi hle hsz hpow hlo hhi
      have heq : lo = hi := by simp at hpow; omega
      subst heq
      simp only [upperBoundAuxM, eval_bind, countQueries_bind, countQueries_gTick]
      split_ifs with hlt
      · simp only [eval_pure, countQueries_pure]
        refine ⟨fun u hu ↦ ?_, (fun h ↦ by cases h), by omega⟩
        cases hu
        refine ⟨hhi lo le_rfl hlt, fun i hi' ↦ ?_⟩
        by_cases h1 : i < lo
        · exact Or.inl (hlo i h1)
        · by_cases h2 : i = lo
          · subst h2; exact Or.inr le_rfl
          · exact Or.inr (hsort lo i (by omega) hi')
      · simp only [eval_pure, countQueries_pure]
        exact ⟨(fun u hu ↦ by cases hu), fun _ i hi' ↦ hlo i (by omega), by omega⟩
    | succ f ih =>
      intro lo hi hle hsz hpow hlo hhi
      simp only [upperBoundAuxM, eval_bind, countQueries_bind, countQueries_gTick]
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceIte]
        set mid := (lo + hi) / 2
        have hmid_ge : lo ≤ mid := by omega
        have hmid_lt : mid < hi := by omega
        have hmid_sz : mid < vx.size := hmid_lt.trans_le hsz
        have hpow_l : mid - lo < 2 ^ f := by rw [pow_succ] at hpow; omega
        have hpow_r : hi - (mid + 1) < 2 ^ f := by rw [pow_succ] at hpow; omega
        simp only [eval_bind, countQueries_bind, countQueries_gLt]
        by_cases ham : a < vx[mid]!
        · have hlt_t : (gLt a vx[mid]!).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 ham
          simp only [hlt_t, ↓reduceIte]
          have hhi' : ∀ i, mid ≤ i → i < vx.size → a < vx[i]! := fun i him hisz ↦ by
            by_cases he : i = mid
            · subst he; exact ham
            · exact lt_of_lt_of_le ham (hsort mid i (by omega) hisz)
          obtain ⟨h1, h2, hq⟩ := ih lo mid hmid_ge hmid_sz.le hpow_l hlo hhi'
          exact ⟨h1, h2, by omega⟩
        · have hlt_f : (gLt a vx[mid]!).eval realGeomOracle = false :=
            (eval_gLt_eq_false _ _).2 ham
          simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
          have hle_m : vx[mid]! ≤ a := not_lt.1 ham
          have hlo' : ∀ i < mid + 1, vx[i]! ≤ a := fun i him ↦ by
            by_cases he : i = mid
            · subst he; exact hle_m
            · exact (hsort i mid (by omega) hmid_sz).trans hle_m
          obtain ⟨h1, h2, hq⟩ := ih (mid + 1) hi (by omega) hsz hpow_r hlo' hhi
          exact ⟨h1, h2, by omega⟩
      · simp only [hlt, ↓reduceIte]
        have heq : lo = hi := by omega
        subst heq
        split_ifs with hlt2
        · simp only [eval_pure, countQueries_pure]
          refine ⟨fun u hu ↦ ?_, (fun h ↦ by cases h), by omega⟩
          cases hu
          refine ⟨hhi lo le_rfl hlt2, fun i hi' ↦ ?_⟩
          by_cases h1 : i < lo
          · exact Or.inl (hlo i h1)
          · by_cases h2 : i = lo
            · subst h2; exact Or.inr le_rfl
            · exact Or.inr (hsort lo i (by omega) hi')
        · simp only [eval_pure, countQueries_pure]
          exact ⟨(fun u hu ↦ by cases hu), fun _ i hi' ↦ hlo i (by omega), by omega⟩
  have hpow : vx.size - 0 < 2 ^ (Nat.clog 2 (vx.size + 1) + 1) := by
    have h1 : vx.size + 1 ≤ 2 ^ Nat.clog 2 (vx.size + 1) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (vx.size + 1) ≤ 2 ^ (Nat.clog 2 (vx.size + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  exact haux (Nat.clog 2 (vx.size + 1) + 1) 0 vx.size (Nat.zero_le _) le_rfl hpow
    (fun _ h ↦ by omega) (fun _ h1 h2 ↦ by omega)

/-! ### Part 3: Bottom face, seed interval, and vertical walk (`O(k + log(k + 2))`) -/

private def hasBoxBottomM {R : Type} [Inhabited R] (D : LineArrDCEL R) : List ℕ → GeomM R Bool
  | [] => pure false
  | h :: rest => do
    gTick
    if (D.hedges[h]!).supp == .boxBottom then pure true
    else hasBoxBottomM D rest

private theorem eval_hasBoxBottomM (D : LineArrDCEL ℝ) :
    ∀ hs : List ℕ,
      ((hasBoxBottomM D hs).eval realGeomOracle = true ↔
        ∃ h ∈ hs, (D.hedges[h]!).supp = .boxBottom) ∧
      (hasBoxBottomM D hs).countQueries realGeomOracle ≤ hs.length := by
  intro hs
  induction hs with
  | nil => simp [hasBoxBottomM]
  | cons h rest ih =>
    simp only [hasBoxBottomM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
    by_cases hbb : (D.hedges[h]!).supp = .boxBottom
    · simp only [hbb, beq_self_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
      exact ⟨⟨fun _ ↦ ⟨h, List.mem_cons_self, hbb⟩, fun _ ↦ trivial⟩, by omega⟩
    · have hbf : ((D.hedges[h]!).supp == .boxBottom) = false := beq_false_of_ne hbb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by omega⟩
      rw [ih.1]
      exact ⟨fun ⟨x, hx, hs⟩ ↦ ⟨x, List.mem_cons_of_mem h hx, hs⟩, fun ⟨x, hx, hs⟩ ↦ by
        rcases List.mem_cons.1 hx with rfl | hm
        · exact absurd hs hbb
        · exact ⟨x, hm, hs⟩⟩

private def findBottomFaceLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R) :
    List ℕ → GeomM R ℕ
  | [] => pure 0
  | f :: rest => do
    gTick
    let ok ← hasBoxBottomM D D.faces[f]!
    if ok then pure f else findBottomFaceLoopM D rest

/-- Locate the unique bottom face of `D` touching `.boxBottom` in `O(m²)`. -/
def findBottomFaceM {R : Type} [Inhabited R] (D : LineArrDCEL R) : GeomM R ℕ :=
  findBottomFaceLoopM D (List.range D.faces.size)

theorem eval_findBottomFaceM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    let fBot := (findBottomFaceM D).eval realGeomOracle
    fBot < D.faces.size ∧
    (∀ i < Ls.length, faceSign fBot i = true) ∧
    (findBottomFaceM D).countQueries realGeomOracle ≤ 4 * (Ls.length + 4) ^ 2 := by
  -- Step 1: any face with a `.boxBottom` edge has `faceSign f i = true` for all `i`.
  have hbb_allTrue : ∀ f < D.faces.size, (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .boxBottom) →
      ∀ i < Ls.length, faceSign f i = true := by
    intro f hf ⟨h, hh, hsu⟩ i hi
    have hfv := hV.face_valid f hf
    set m := (D.hedges[h]!).midPt
    have hm_bot : (EdgeSupport.boxBottom.toLine Ls D.xm D.ym).eval m = 0 := by
      have hg := hfv.edge_geom h hh; rw [hsu] at hg
      have hmid : m = (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt +
          (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
        apply pt_ext <;> simp [m, HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
      rw [hmid, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
    have hmy : m 1 = -D.ym := by
      simp only [EdgeSupport.toLine_boxBottom, Line2D.eval_coords, Line2D.horizontal_a,
        Line2D.horizontal_b, Line2D.horizontal_c,
            zero_mul, zero_add, one_mul] at hm_bot; linarith
    have hmx : |m 0| < D.xm := by
      have hL := hfv.edge_facet h hh .boxLeft trivial (by rw [hsu]; intro h1; cases h1)
      have hR := hfv.edge_facet h hh .boxRight trivial (by rw [hsu]; intro h1; cases h1)
      simp only [lineSat_iff_eval, suppSign_boxLeft, suppSign_boxRight, EdgeSupport.toLine_boxLeft,
        EdgeSupport.toLine_boxRight,
          Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
              Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul] at hL hR
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hi_mem : getLine Ls i ∈ Ls := by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
    have hval := bbox_abs_eval_lt hV.hbbox hi_mem hmx.le
    have hsat := hfv.edge_facet h hh (.arrLine i) hi (by rw [hsu]; intro h1; cases h1)
    simp only [lineSat_iff_eval, suppSign_arrLine, EdgeSupport.toLine_arrLine,
          NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
            Line2D.eval_coords] at hsat
    cases hfi : faceSign f i with
    | true => rfl
    | false =>
      simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hsat
      have h1 := (abs_lt.1 hval).1; simp only [NonVerticalLine.eval_coords] at h1; linarith
  -- Step 2: show there exists a face `f₀ < D.faces.size` containing a `.boxBottom` edge.
  have hex_bb : ∃ f < D.faces.size, ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .boxBottom := by
    have hmin_hi : ∃ yHi : ℝ, -D.ym < yHi ∧ yHi ≤ D.ym ∧ ∀ ℓ ∈ Ls, yHi ≤ ℓ.eval 0 := by
      have haux : ∀ L : List NonVerticalLine, (∀ ℓ ∈ L, ℓ ∈ Ls) →
          ∃ yHi : ℝ, -D.ym < yHi ∧ yHi ≤ D.ym ∧ ∀ ℓ ∈ L, yHi ≤ ℓ.eval 0 := by
        intro L
        induction L with
        | nil => intro _; exact ⟨D.ym, by linarith [hV.hbbox.2.1], le_rfl, fun _ h ↦ by cases h⟩
        | cons ℓ rest ih =>
          intro hall
          obtain ⟨y, hy1, hy2, hyR⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem ℓ hx)
          have hℓy := (abs_lt.1 (bbox_abs_eval_lt hV.hbbox (hall ℓ List.mem_cons_self)
            (by rw [abs_zero]; exact hV.hbbox.1.le))).1
          refine ⟨min y (ℓ.eval 0), lt_min hy1 hℓy, (min_le_left _ _).trans hy2, fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hm
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hyR x hm)
      exact haux Ls fun _ h ↦ h
    obtain ⟨yHi, hy1, hy2, hyL⟩ := hmin_hi
    set p0 : Pt := mkPt 0 ((-D.ym + yHi) / 2)
    obtain ⟨f₀, hf₀, hp0_f⟩ := hV.faces_cover p0
      (by simp [p0, hV.hbbox.1]) (by simp [p0, hV.hbbox.1])
      (by simp only [p0, mkPt_one]; linarith) (by simp only [p0, mkPt_one]; linarith)
      (fun i hi ↦ by
        have hi_mem : getLine Ls i ∈ Ls := by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
        have hli := hyL _ hi_mem
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords, p0, mkPt_zero, mkPt_one, mul_zero,
            zero_add]
        simp only [NonVerticalLine.eval_coords, mul_zero, zero_add] at hli; linarith)
    obtain ⟨⟨h, hh, hx1, hx2, hy_lt⟩, _⟩ := ccw_cycle_exists_vert_crossings hV hf₀ hp0_f
    simp only [p0, mkPt_zero, mkPt_one] at hx1 hx2 hy_lt
    have hfv := hV.face_valid f₀ hf₀
    have hq_on : ((D.hedges[h]!).supp.toLine Ls D.xm D.ym).eval
        (mkPt 0 (edgeYAt D.hedges[h]! 0)) = 0 := by
      have hg := hfv.edge_geom h hh
      set e := D.hedges[h]!
      have hdx : e.dstX - e.origX ≠ 0 := by linarith
      set t : ℝ := (0 - e.origX) / (e.dstX - e.origX)
      have hpt : mkPt 0 (edgeYAt e 0) = (1 - t) • e.origPt + t • e.dstPt := by
        apply pt_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, HalfEdge.origPt_eq,
            HalfEdge.dstPt_eq, mkPt_zero, mkPt_one, edgeYAt, t] <;>
          field_simp [hdx] <;> ring
      rw [hpt, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
    refine ⟨f₀, hf₀, h, hh, ?_⟩
    cases hsu : (D.hedges[h]!).supp with
    | boxBottom => rfl
    | boxLeft =>
      have hg := hfv.edge_geom h hh; rw [hsu] at hg
      simp only [EdgeSupport.toLine_boxLeft, Line2D.eval_coords, Line2D.vertical_a,
        Line2D.vertical_b, Line2D.vertical_c,
            HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, zero_mul, add_zero, one_mul] at hg
      linarith
    | boxRight =>
      have hg := hfv.edge_geom h hh; rw [hsu] at hg
      simp only [EdgeSupport.toLine_boxRight,
        Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
            HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, zero_mul, add_zero, one_mul] at hg
      linarith
    | boxTop =>
      rw [hsu] at hq_on
      simp only [EdgeSupport.toLine_boxTop, Line2D.eval_coords, Line2D.horizontal_a,
        Line2D.horizontal_b, Line2D.horizontal_c,
            mkPt_zero, mkPt_one, zero_mul, zero_add, one_mul] at hq_on
      linarith
    | arrLine i =>
      have hi : i < Ls.length := by
        have := (hfv.supp_valid h hh).1; rw [hsu] at this; exact this
      rw [hsu] at hq_on
      simp only [EdgeSupport.toLine_arrLine,
          NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
            Line2D.eval_coords, mkPt_zero, mkPt_one, mul_zero, zero_add] at hq_on
      have hli := hyL (getLine Ls i) (by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi)
      simp only [NonVerticalLine.eval_coords, mul_zero, zero_add] at hli; linarith
  -- Step 3: induction on `findBottomFaceLoopM`.
  have hloop : ∀ fs : List ℕ, (∀ f ∈ fs, f < D.faces.size) →
      (∃ f ∈ fs, ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .boxBottom) →
      let fB := (findBottomFaceLoopM D fs).eval realGeomOracle
      fB < D.faces.size ∧ (∃ h ∈ D.faces[fB]!, (D.hedges[h]!).supp = .boxBottom) ∧
      (findBottomFaceLoopM D fs).countQueries realGeomOracle ≤
        fs.length + (fs.map fun f ↦ (D.faces[f]!).length).sum := by
    intro fs
    induction fs with
    | nil => rintro _ ⟨_, h, _⟩; cases h
    | cons f rest ih =>
      intro hlt hex
      obtain ⟨hiff, hq1⟩ := eval_hasBoxBottomM D D.faces[f]!
      simp only [findBottomFaceLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons, List.map_cons, List.sum_cons]
      by_cases hok : (hasBoxBottomM D D.faces[f]!).eval realGeomOracle = true
      · simp only [hok, ↓reduceIte, eval_pure, countQueries_pure]
        exact ⟨hlt f List.mem_cons_self, hiff.1 hok, by omega⟩
      · have hokf : (hasBoxBottomM D D.faces[f]!).eval realGeomOracle = false :=
          Bool.eq_false_iff.2 hok
        simp only [hokf, Bool.false_eq_true, ↓reduceIte]
        have hex' : ∃ g ∈ rest, ∃ h ∈ D.faces[g]!, (D.hedges[h]!).supp = .boxBottom := by
          obtain ⟨g, hg, hbb⟩ := hex
          rcases List.mem_cons.1 hg with rfl | hm
          · exact absurd (hiff.2 hbb) hok
          · exact ⟨g, hm, hbb⟩
        obtain ⟨h1, h2, hqR⟩ := ih (fun g hg ↦ hlt g (List.mem_cons_of_mem f hg)) hex'
        exact ⟨h1, h2, by omega⟩
  obtain ⟨f₀, hf₀, hbb₀⟩ := hex_bb
  obtain ⟨hfB, hbbB, hqB⟩ := hloop (List.range D.faces.size)
    (fun f hf ↦ List.mem_range.1 hf) ⟨f₀, List.mem_range.2 hf₀, hbb₀⟩
  rw [List.length_range] at hqB
  have hfsz := faces_size_le hV
  have hdeg := sum_all_deg_le hV
  simp only [findBottomFaceM]
  exact ⟨hfB, hbb_allTrue _ hfB hbbB, by omega⟩

/-- Compute an open subinterval `(a'', b'') ⊆ (-xm, xm) ∩ InOpenSlab T.xLo T.xHi` on which
`T.lower < T.upper`, or `none` iff `T.toOpenSet = ∅`. -/
def slabSeedIntervalM {R : Type} (xm : R) (T : BowtieSlab R) : GeomM R (Option (R × R)) := do
  let half ← gConst (1 / 2)
  let bnd ← gSub xm half
  let nbnd ← gNeg bnd
  let a' : R := T.xLo.getD nbnd
  let b' : R := T.xHi.getD bnd
  let okX ← gLt a' b'
  if !okX then pure none
  else
    let la ← gMul T.lower.a a'; let lva ← gAdd la T.lower.b
    let ua ← gMul T.upper.a a'; let uva ← gAdd ua T.upper.b
    let dA ← gSub uva lva
    let lb ← gMul T.lower.a b'; let lvb ← gAdd lb T.lower.b
    let ub ← gMul T.upper.a b'; let uvb ← gAdd ub T.upper.b
    let dB ← gSub uvb lvb
    let z ← gConst 0
    let posA ← gLt z dA
    let posB ← gLt z dB
    if posA && posB then pure (some (a', b'))
    else if posA then
      let num ← gSub T.upper.b T.lower.b
      let den ← gSub T.lower.a T.upper.a
      let xc ← gDiv num den
      pure (some (a', xc))
    else if posB then
      let num ← gSub T.upper.b T.lower.b
      let den ← gSub T.lower.a T.upper.a
      let xc ← gDiv num den
      pure (some (xc, b'))
    else pure none

theorem eval_slabSeedIntervalM {Ls : List NonVerticalLine} {slabs : List (BowtieSlab ℝ)}
    {xm ym : ℝ} (hSB : SlabBBoxValid Ls slabs xm ym) {T : BowtieSlab ℝ} (hT : T ∈ slabs) :
    let res := (slabSeedIntervalM xm T).eval realGeomOracle
    (∀ a b, res = some (a, b) → -xm < a ∧ a < b ∧ b < xm ∧
      ∀ x : ℝ, a < x → x < b → InOpenSlab T.xLo T.xHi x ∧ T.lower.eval x < T.upper.eval x) ∧
    (res = none → T.toOpenSet = ∅) ∧
    (slabSeedIntervalM xm T).countQueries realGeomOracle ≤ 25 := by
  have hxm := hSB.xm_gt_one
  set bnd : ℝ := xm - 1 / 2
  set a' : ℝ := T.xLo.getD (-bnd)
  set b' : ℝ := T.xHi.getD bnd
  have ha'_bd : -xm < a' ∧ a' ≤ xm - 1 := by
    cases hx : T.xLo with
    | none => simp only [a', hx, Option.getD_none, bnd]; constructor <;> linarith
    | some v =>
      have h1 := (hSB.slab_x T hT).1 v hx
      have h2 := abs_le.1 (show |v| ≤ xm - 1 by linarith)
      simp only [a', hx, Option.getD_some]; constructor <;> linarith
  have hb'_bd : -xm + 1 ≤ b' ∧ b' < xm := by
    cases hx : T.xHi with
    | none => simp only [b', hx, Option.getD_none, bnd]; constructor <;> linarith
    | some v =>
      have h1 := (hSB.slab_x T hT).2 v hx
      have h2 := abs_le.1 (show |v| ≤ xm - 1 by linarith)
      simp only [b', hx, Option.getD_some]; constructor <;> linarith
  have hin_slab : ∀ x : ℝ, a' < x → x < b' → InOpenSlab T.xLo T.xHi x := by
    intro x h1 h2
    constructor
    · intro u hu; simp only [a', hu, Option.getD_some] at h1; exact h1
    · intro v hv; simp only [b', hv, Option.getD_some] at h2; exact h2
  have hlin_pos : ∀ (u v x : ℝ), u < x → x < v →
      0 ≤ T.upper.eval u - T.lower.eval u → 0 ≤ T.upper.eval v - T.lower.eval v →
      (0 < T.upper.eval u - T.lower.eval u ∨ 0 < T.upper.eval v - T.lower.eval v) →
      T.lower.eval x < T.upper.eval x := by
    intro u v x hux hxv hdu hdv hpos
    set t : ℝ := (x - u) / (v - u)
    have hvu : 0 < v - u := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hvu
    have ht1 : t < 1 := (div_lt_one hvu).2 (by linarith)
    have hcomb : T.upper.eval x - T.lower.eval x =
        (1 - t) * (T.upper.eval u - T.lower.eval u) + t * (T.upper.eval v - T.lower.eval v) := by
      simp only [AffineData.eval_coords, t]; field_simp [hvu.ne']; ring
    rcases hpos with h | h <;> nlinarith
  simp only [slabSeedIntervalM, eval_bind, countQueries_bind, eval_gConst, eval_gSub, eval_gNeg,
    countQueries_gConst, countQueries_gSub, countQueries_gNeg, countQueries_gLt,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  by_cases hab : a' < b'
  · have hok : (gLt a' b').eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hab
    dsimp only [a', b', bnd] at hok
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind,
      eval_gMul, eval_gAdd, eval_gSub, eval_gConst, Rat.cast_zero, countQueries_gMul,
      countQueries_gAdd, countQueries_gSub, countQueries_gConst, countQueries_gLt]
    set dA : ℝ := T.upper.a * a' + T.upper.b - (T.lower.a * a' + T.lower.b)
    set dB : ℝ := T.upper.a * b' + T.upper.b - (T.lower.a * b' + T.lower.b)
    by_cases hA : 0 < dA
    · have hpA : (gLt (0 : ℝ) dA).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hA
      by_cases hB : 0 < dB
      · have hpB : (gLt (0 : ℝ) dB).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hB
        simp only [hpA, hpB, Bool.and_self, ↓reduceIte, eval_pure, countQueries_pure]
        refine ⟨fun a b h ↦ ?_, (fun h ↦ by cases h), by omega⟩
        cases h
        exact ⟨ha'_bd.1, hab, hb'_bd.2, fun x hx1 hx2 ↦
          ⟨hin_slab x hx1 hx2, hlin_pos a' b' x hx1 hx2 hA.le hB.le (Or.inl hA)⟩⟩
      · have hpB : (gLt (0 : ℝ) dB).eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hB
        simp only [hpA, hpB, Bool.and_false, Bool.false_eq_true, ↓reduceIte, eval_bind,
          countQueries_bind, eval_gSub, eval_gDiv, eval_pure, countQueries_gSub, countQueries_gDiv,
          countQueries_pure]
        have hne : T.lower.a ≠ T.upper.a := by
          intro heq; simp only [dA, dB, heq] at hA hB; linarith
        set xc := (T.upper.b - T.lower.b) / (T.lower.a - T.upper.a)
        have hsub : T.lower.a - T.upper.a ≠ 0 := sub_ne_zero.2 hne
        have hf_eq : ∀ x : ℝ, T.upper.eval x - T.lower.eval x =
          -(T.lower.a - T.upper.a) * (x - xc) := by
          intro x; simp only [AffineData.eval_coords, xc]; field_simp [hsub]; ring
        have hA' : 0 < -(T.lower.a - T.upper.a) * (a' - xc) := by rw [← hf_eq]; exact hA
        have hB' : -(T.lower.a - T.upper.a) * (b' - xc) ≤ 0 := by
          rw [← hf_eq]; exact not_lt.1 hB
        have hxc_gt : a' < xc := by
          by_contra hc; push Not at hc
          have hpos : 0 < T.lower.a - T.upper.a ∨ T.lower.a - T.upper.a < 0 :=
            lt_or_gt_of_ne hsub |>.symm
          rcases hpos with hp | hn <;> nlinarith
        have hxc_le : xc ≤ b' := by
          by_contra hc; push Not at hc
          have hpos : 0 < T.lower.a - T.upper.a ∨ T.lower.a - T.upper.a < 0 :=
            lt_or_gt_of_ne hsub |>.symm
          rcases hpos with hp | hn <;> nlinarith
        have hxc_zero : T.upper.eval xc - T.lower.eval xc = 0 := by rw [hf_eq]; ring
        refine ⟨fun a b h ↦ ?_, (fun h ↦ by cases h), by omega⟩
        cases h
        exact ⟨ha'_bd.1, hxc_gt, hxc_le.trans_lt hb'_bd.2, fun x hx1 hx2 ↦
          ⟨hin_slab x hx1 (hx2.trans_le hxc_le),
            hlin_pos a' xc x hx1 hx2 hA.le hxc_zero.ge (Or.inl hA)⟩⟩
    · have hpA : (gLt (0 : ℝ) dA).eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hA
      by_cases hB : 0 < dB
      · have hpB : (gLt (0 : ℝ) dB).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hB
        simp only [hpA, hpB, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval_bind,
          countQueries_bind, eval_gSub, eval_gDiv, eval_pure, countQueries_gSub, countQueries_gDiv,
          countQueries_pure]
        have hne : T.lower.a ≠ T.upper.a := by
          intro heq; simp only [dA, dB, heq] at hA hB; linarith
        set xc := (T.upper.b - T.lower.b) / (T.lower.a - T.upper.a)
        have hsub : T.lower.a - T.upper.a ≠ 0 := sub_ne_zero.2 hne
        have hf_eq : ∀ x : ℝ, T.upper.eval x - T.lower.eval x =
          -(T.lower.a - T.upper.a) * (x - xc) := by
          intro x; simp only [AffineData.eval_coords, xc]; field_simp [hsub]; ring
        have hA' : -(T.lower.a - T.upper.a) * (a' - xc) ≤ 0 := by
          rw [← hf_eq]; exact not_lt.1 hA
        have hB' : 0 < -(T.lower.a - T.upper.a) * (b' - xc) := by rw [← hf_eq]; exact hB
        have hxc_ge : a' ≤ xc := by
          by_contra hc; push Not at hc
          rcases lt_or_gt_of_ne hsub with hn | hp <;> nlinarith
        have hxc_lt : xc < b' := by
          by_contra hc; push Not at hc
          rcases lt_or_gt_of_ne hsub with hn | hp <;> nlinarith
        have hxc_zero : T.upper.eval xc - T.lower.eval xc = 0 := by rw [hf_eq]; ring
        refine ⟨fun a b h ↦ ?_, (fun h ↦ by cases h), by omega⟩
        cases h
        exact ⟨ha'_bd.1.trans_le hxc_ge, hxc_lt, hb'_bd.2, fun x hx1 hx2 ↦
          ⟨hin_slab x (hxc_ge.trans_lt hx1) hx2,
            hlin_pos xc b' x hx1 hx2 hxc_zero.ge hB.le (Or.inr hB)⟩⟩
      · have hpB : (gLt (0 : ℝ) dB).eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hB
        simp only [hpA, hpB, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval_pure,
          countQueries_pure]
        refine ⟨(fun a b h ↦ by cases h), fun _ ↦ ?_, by omega⟩
        rw [Set.eq_empty_iff_forall_notMem]
        intro p hp
        have hLU : 0 < T.upper.eval (p 0) - T.lower.eval (p 0) := by linarith [hp.2.1, hp.2.2]
        by_cases hne : T.lower.a = T.upper.a
        · simp only [AffineData.eval_coords, hne] at hLU; simp only [dA, hne] at hA; linarith
        · set xc := (T.upper.b - T.lower.b) / (T.lower.a - T.upper.a)
          have hsub : T.lower.a - T.upper.a ≠ 0 := sub_ne_zero.2 hne
          have hxc_bd := abs_le.1 (show |xc| ≤ xm - 1 by linarith [hSB.slab_lu T hT hne])
          have hf_eq : ∀ x : ℝ, T.upper.eval x - T.lower.eval x =
              -(T.lower.a - T.upper.a) * (x - xc) := by
            intro x; simp only [AffineData.eval_coords, xc]; field_simp [hsub]; ring
          have hA' : -(T.lower.a - T.upper.a) * (a' - xc) ≤ 0 := by rw [← hf_eq]; exact not_lt.1 hA
          have hB' : -(T.lower.a - T.upper.a) * (b' - xc) ≤ 0 := by rw [← hf_eq]; exact not_lt.1 hB
          have hp' : 0 < -(T.lower.a - T.upper.a) * (p 0 - xc) := by rw [← hf_eq]; exact hLU
          have hpa : a' < p 0 ∨ T.xLo = none := by
            cases hx : T.xLo with
            | none => exact Or.inr rfl
            | some u => left; simp only [a', hx, Option.getD_some]; exact hp.1.1 u hx
          have hpb : p 0 < b' ∨ T.xHi = none := by
            cases hx : T.xHi with
            | none => exact Or.inr rfl
            | some v => left; simp only [b', hx, Option.getD_some]; exact hp.1.2 v hx
          rcases lt_or_gt_of_ne hsub with hn | hp_s
          · -- `-(a_L - a_U) > 0`, so `a' ≤ xc`, `b' ≤ xc`, `xc < p 0`.
            have hb_le : b' ≤ xc := by nlinarith
            have hp_gt : xc < p 0 := by nlinarith
            rcases hpb with hlt | hnone
            · linarith
            · simp only [b', hnone, Option.getD_none, bnd] at hb_le; linarith
          · -- `-(a_L - a_U) < 0`, so `xc ≤ a'`, `xc ≤ b'`, `p 0 < xc`.
            have ha_ge : xc ≤ a' := by nlinarith
            have hp_lt : p 0 < xc := by nlinarith
            rcases hpa with hgt | hnone
            · linarith
            · simp only [a', hnone, Option.getD_none, bnd] at ha_ge; linarith
  · have hok : (gLt a' b').eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hab
    dsimp only [a', b', bnd] at hok
    simp only [hok, Bool.not_false, ↓reduceIte, eval_pure, countQueries_pure]
    refine ⟨(fun a b h ↦ by cases h), fun _ ↦ ?_, by omega⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    cases hxLo : T.xLo with
    | none =>
      simp only [a', hxLo, Option.getD_none, bnd] at hab
      linarith [hb'_bd.1]
    | some u =>
      cases hxHi : T.xHi with
      | none =>
        simp only [b', hxHi, Option.getD_none, bnd] at hab
        linarith [ha'_bd.2]
      | some v =>
        simp only [a', b', hxLo, hxHi, Option.getD_some] at hab
        linarith [hp.1.1 u hxLo, hp.1.2 v hxHi]

private def minAboveLoopM {R : Type} (yLo x : R) : List (LineData R) → R → GeomM R R
  | [], best => pure best
  | ℓ :: rest, best => do
    gTick
    let p ← gMul ℓ.slope x
    let v ← gAdd p ℓ.intercept
    let isGt ← gLt yLo v
    if isGt then
      let best' ← gMin best v
      minAboveLoopM yLo x rest best'
    else
      minAboveLoopM yLo x rest best

/-- Pick `y ∈ (yLo, yHi)` avoiding `{ℓ.eval x | ℓ ∈ Ls}` in `O(Ls.length)` operations. -/
def pickAvoidYM {R : Type} (yLo yHi x : R) (Ls : List (LineData R)) : GeomM R R := do
  let yNext ← minAboveLoopM yLo x Ls yHi
  let s ← gAdd yLo yNext
  let two ← gConst 2
  gDiv s two

theorem eval_pickAvoidYM {yLo yHi : ℝ} (hlt : yLo < yHi) (x : ℝ) (Ls : List NonVerticalLine) :
    let y := (pickAvoidYM yLo yHi x (Ls.map NonVerticalLine.toData)).eval realGeomOracle
    yLo < y ∧ y < yHi ∧ (∀ ℓ ∈ Ls, ℓ.eval x ≠ y) ∧
    (pickAvoidYM yLo yHi x (Ls.map NonVerticalLine.toData)).countQueries realGeomOracle ≤
      5 * Ls.length + 3 := by
  have hloop : ∀ (L : List NonVerticalLine) (best : ℝ), yLo < best →
      let r := (minAboveLoopM yLo x (L.map NonVerticalLine.toData) best).eval realGeomOracle
      yLo < r ∧ r ≤ best ∧ (∀ ℓ ∈ L, yLo < ℓ.eval x → r ≤ ℓ.eval x) ∧
      (minAboveLoopM yLo x (L.map NonVerticalLine.toData) best).countQueries realGeomOracle ≤
        5 * L.length := by
    intro L
    induction L with
    | nil =>
      intro best hb
      simp only [List.map_nil, minAboveLoopM, eval_pure, countQueries_pure, List.length_nil]
      exact ⟨hb, le_rfl, (fun _ h _ ↦ by cases h), by omega⟩
    | cons ℓ rest ih =>
      intro best hb
      simp only [List.map_cons, minAboveLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        eval_gMul, eval_gAdd, countQueries_gMul, countQueries_gAdd, countQueries_gLt,
          NonVerticalLine.toData_slope, NonVerticalLine.toData_intercept, List.length_cons]
      by_cases hv : yLo < ℓ.slope * x + ℓ.intercept
      · have hgt : (gLt yLo (ℓ.slope * x + ℓ.intercept)).eval realGeomOracle = true :=
          (eval_gLt_eq_true _ _).2 hv
        simp only [hgt, ↓reduceIte, eval_bind, countQueries_bind, eval_gMin, countQueries_gMin]
        obtain ⟨h1, h2, h3, hq⟩ := ih (min best (ℓ.slope * x + ℓ.intercept)) (lt_min hb hv)
        refine ⟨h1, h2.trans (min_le_left _ _), fun ℓ' hℓ' hgt' ↦ ?_, by omega⟩
        rcases List.mem_cons.1 hℓ' with rfl | hm
        · exact h2.trans (min_le_right _ _)
        · exact h3 ℓ' hm hgt'
      · have hgt : (gLt yLo (ℓ.slope * x + ℓ.intercept)).eval realGeomOracle = false :=
          (eval_gLt_eq_false _ _).2 hv
        simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, hq⟩ := ih best hb
        refine ⟨h1, h2, fun ℓ' hℓ' hgt' ↦ ?_, by omega⟩
        rcases List.mem_cons.1 hℓ' with rfl | hm
        · exact absurd hgt' hv
        · exact h3 ℓ' hm hgt'
  obtain ⟨h1, h2, h3, hq⟩ := hloop Ls yHi hlt
  simp only [pickAvoidYM, eval_bind, countQueries_bind, eval_gAdd, eval_gConst, eval_gDiv,
    countQueries_gAdd, countQueries_gConst, countQueries_gDiv, Rat.cast_ofNat]
  refine ⟨by linarith, by linarith, fun ℓ hℓ heq ↦ ?_, by omega⟩
  have hgt : yLo < ℓ.eval x := by linarith
  have hle := h3 ℓ hℓ hgt
  linarith


end Papers.arxiv_2604_23330

end
