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

public import Papers.arxiv_2604_23330.AlgoGeneralRegion

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Setting 0D Interior Vertex Sweep (`O(n²)`)

Precomputes predecessor pointers `prevHedge` and face interior points `facePt` in `O(m²)`, proves
that the `prevHedge`-twin star orbit around every interior arrangement vertex `v` hits all lines of
`Ls` passing through `v`, and runs an amortized `O(n²)` vertex-star sweep (`emitVerticesM`) using
timestamped wedge deduplication to emit all qualifying 0D intersection points and track mixed
containment at 0D vertices.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Singleton point region, `prevHedge`, and `facePt` tables -/

/-- Emit a 4-half-plane convex region equal to the singleton `{(vx, vy)}` in `5` operations. -/
def pointToRegionM {R : Type} (vx vy : R) : GeomM R (ConvexRegionData R) := do
  let z ← gConst 0
  let one ← gConst 1
  let neg1 ← gConst (-1)
  let nvx ← gNeg vx
  let nvy ← gNeg vy
  pure [⟨one, z, vx⟩, ⟨neg1, z, nvx⟩, ⟨z, one, vy⟩, ⟨z, neg1, nvy⟩]

theorem eval_pointToRegionM (vx vy : ℝ) (p : Pt) :
    p ∈ ((pointToRegionM vx vy).eval realGeomOracle).toSet ↔ p = mkPt vx vy := by
  simp only [pointToRegionM, eval_bind, eval_gConst, eval_gNeg, eval_pure, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg, mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    apply pt_ext <;> simp <;> linarith
  · rintro rfl; simp

theorem pointToRegionM_eval (vx vy : ℝ) :
    (pointToRegionM vx vy).eval realGeomOracle =
      [⟨1, 0, vx⟩, ⟨-1, 0, -vx⟩, ⟨0, 1, vy⟩, ⟨0, -1, -vy⟩] := by
  simp [pointToRegionM]

theorem countQueries_pointToRegionM (vx vy : ℝ) :
    (pointToRegionM vx vy).countQueries realGeomOracle = 5 := by
  simp [pointToRegionM]

/-- Test whether `(x, y)` lies strictly inside `(-xm, xm) × (-ym, ym)`. -/
def isInteriorPtM {R : Type} (xm ym x y : R) : GeomM R Bool := do
  let ax ← gAbs x
  let ay ← gAbs y
  let bx ← gLt ax xm
  let by_ ← gLt ay ym
  pure (bx && by_)

theorem eval_isInteriorPtM (xm ym x y : ℝ) :
    (isInteriorPtM xm ym x y).eval realGeomOracle = true ↔ |x| < xm ∧ |y| < ym := by
  simp [isInteriorPtM, eval_gLt_eq_true]

theorem countQueries_isInteriorPtM_le (xm ym x y : ℝ) :
    (isInteriorPtM xm ym x y).countQueries realGeomOracle ≤ 8 := by
  simp only [isInteriorPtM, countQueries_bind, countQueries_gLt, countQueries_pure]
  have h1 := countQueries_gAbs_le x
  have h2 := countQueries_gAbs_le y
  omega

private def fillPrevChainM {R : Type} (first : ℕ) :
    ℕ → List ℕ → Array ℕ → GeomM R (Array ℕ)
  | prev, [], arr => do
    gTick
    pure (arr.set! first prev)
  | prev, b :: rest, arr => do
    gTick
    fillPrevChainM first b rest (arr.set! b prev)

private def buildPrevHedgeLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R) :
    List ℕ → Array ℕ → GeomM R (Array ℕ)
  | [], arr => pure arr
  | f :: rest, arr => do
    gTick
    match D.faces[f]! with
    | [] => buildPrevHedgeLoopM D rest arr
    | h0 :: tl =>
      let arr' ← fillPrevChainM h0 h0 tl arr
      buildPrevHedgeLoopM D rest arr'

/-- Build `prevHedge` mapping each live half-edge `h` to its predecessor in `D.faces[h.face]!`. -/
def buildPrevHedgeM {R : Type} [Inhabited R] (D : LineArrDCEL R) : GeomM R (Array ℕ) :=
  buildPrevHedgeLoopM D (List.range D.faces.size) (Array.replicate D.hedges.size 0)

private theorem fillPrevChainM_spec (first : ℕ) :
    ∀ (prev : ℕ) (L : List ℕ) (arr : Array ℕ),
      let res := (fillPrevChainM first prev L arr).eval realGeomOracle
      res.size = arr.size ∧
      (∀ x, x ≠ first → x ∉ L → res[x]! = arr[x]!) ∧
      ((first :: L).Nodup →
        (prev < arr.size → True) ∧
        (first < arr.size → res[first]! = (prev :: L).getLast (by simp)) ∧
        ∀ i, ∀ hi : i < L.length, L[i] < arr.size →
          res[L[i]]! = if _h0 : i = 0 then prev else L[i - 1]'(by omega)) ∧
      (fillPrevChainM first prev L arr).countQueries realGeomOracle ≤ L.length + 1 := by
  intro prev L
  induction L generalizing prev with
  | nil =>
    intro arr
    simp only [fillPrevChainM, eval_bind, eval_pure, countQueries_bind, countQueries_gTick,
      countQueries_pure, List.length_nil]
    refine ⟨array_size_set! _ _ _, fun x hx _ ↦ array_getElem!_set!_ne arr hx prev,
      fun _ ↦ ⟨fun _ ↦ trivial, fun hf ↦ array_getElem!_set!_self arr hf prev,
        fun i hi ↦ by omega⟩, by omega⟩
  | cons b tl ih =>
    intro arr
    simp only [fillPrevChainM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
    obtain ⟨hsz, hother, hspec, hq⟩ := ih b (arr.set! b prev)
    refine ⟨hsz.trans (array_size_set! _ _ _), fun x hx hnot ↦ ?_, fun hnd ↦ ?_, by omega⟩
    · have ⟨hxb, hxtl⟩ : x ≠ b ∧ x ∉ tl := by
        simp only [List.mem_cons, not_or] at hnot; exact hnot
      rw [hother x hx hxtl, array_getElem!_set!_ne arr hxb prev]
    · have ⟨hf_not, hbtl_nd⟩ := List.nodup_cons.1 hnd
      have ⟨hb_not_tl, htl_nd⟩ := List.nodup_cons.1 hbtl_nd
      have hf_ne_b : first ≠ b := fun h1 ↦ hf_not (by rw [h1]; exact List.mem_cons_self)
      have hf_not_tl : first ∉ tl := fun h1 ↦ hf_not (List.mem_cons_of_mem b h1)
      obtain ⟨_, hfirst, htl_spec⟩ := hspec (List.nodup_cons.2 ⟨hf_not_tl, htl_nd⟩)
      refine ⟨fun _ ↦ trivial, fun hf_lt ↦ ?_, fun i hi hlt ↦ ?_⟩
      · have hlast : (prev :: b :: tl).getLast (by simp) = (b :: tl).getLast (by simp) := by
          simp
        rw [hlast]; exact hfirst (by simpa [array_size_set!] using hf_lt)
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, ↓reduceDIte] at hlt ⊢
          rw [hother b hf_ne_b.symm hb_not_tl, array_getElem!_set!_self arr hlt prev]
        | succ k =>
          simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel] at hlt ⊢
          have h1 := htl_spec k (by omega) (by simpa [array_size_set!] using hlt)
          cases k with
          | zero => simpa using h1
          | succ m => simpa using h1

theorem eval_buildPrevHedgeM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    let arr := (buildPrevHedgeM D).eval realGeomOracle
    arr.size = D.hedges.size ∧
    (∀ f, f < D.faces.size → ∀ idx (hi : idx < (D.faces[f]!).length),
      let cyc := D.faces[f]!
      let pIdx := (idx + cyc.length - 1) % cyc.length
      arr[cyc[idx]]! = cyc[pIdx]!) ∧
    (buildPrevHedgeM D).countQueries realGeomOracle ≤ 4 * (Ls.length + 4) ^ 2 := by
  have hcyc_nd : ∀ f, f < D.faces.size → (D.faces[f]!).Nodup := by
    intro f hf
    exact List.Nodup.of_map (fun h ↦ (D.hedges[h]!).supp) (hV.face_valid f hf).supp_nodup
  have hloop : ∀ (fs : List ℕ), (∀ f ∈ fs, f < D.faces.size) → fs.Nodup →
      ∀ (arr : Array ℕ), arr.size = D.hedges.size →
        let res := (buildPrevHedgeLoopM D fs arr).eval realGeomOracle
        res.size = D.hedges.size ∧
        (∀ x, (∀ f ∈ fs, x ∉ D.faces[f]!) → res[x]! = arr[x]!) ∧
        (∀ f ∈ fs, ∀ idx (hi : idx < (D.faces[f]!).length),
          let cyc := D.faces[f]!
          res[cyc[idx]]! = cyc[(idx + cyc.length - 1) % cyc.length]!) ∧
        (buildPrevHedgeLoopM D fs arr).countQueries realGeomOracle ≤
          fs.length + (fs.map fun f ↦ (D.faces[f]!).length).sum := by
    intro fs
    induction fs with
    | nil =>
      intro _ _ arr hsz
      simp only [buildPrevHedgeLoopM, eval_pure, countQueries_pure, List.length_nil, List.map_nil,
        List.sum_nil]
      exact ⟨hsz, fun _ _ ↦ trivial, (fun _ hm ↦ by cases hm), by omega⟩
    | cons f rest ih =>
      intro hsub hnd arr hsz
      have hf : f < D.faces.size := hsub f List.mem_cons_self
      have hrest : ∀ g ∈ rest, g < D.faces.size := fun g hg ↦ hsub g (List.mem_cons_of_mem f hg)
      have ⟨hf_not, hrest_nd⟩ := List.nodup_cons.1 hnd
      have hfv := hV.face_valid f hf
      simp only [buildPrevHedgeLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons, List.map_cons, List.sum_cons]
      cases hcyc : D.faces[f]! with
      | nil => exact absurd hcyc hfv.cyc_ne
      | cons h0 tl =>
        dsimp only
        simp only [eval_bind, countQueries_bind]
        obtain ⟨h1sz, h1oth, h1sp, h1q⟩ := fillPrevChainM_spec h0 h0 tl arr
        set arr1 := (fillPrevChainM h0 h0 tl arr).eval realGeomOracle
        obtain ⟨h2sz, h2oth, h2sp, h2q⟩ := ih hrest hrest_nd arr1 (h1sz.trans hsz)
        refine ⟨h2sz, fun x hx ↦ ?_, fun g hg idx hi ↦ ?_, ?_⟩
        · have hx_f : x ∉ h0 :: tl := by rw [← hcyc]; exact hx f List.mem_cons_self
          have ⟨hxh0, hxtl⟩ : x ≠ h0 ∧ x ∉ tl := by
            simp only [List.mem_cons, not_or] at hx_f; exact hx_f
          rw [h2oth x fun g hg ↦ hx g (List.mem_cons_of_mem f hg), h1oth x hxh0 hxtl]
        · rcases List.mem_cons.1 hg with rfl | hgm
          · have hndf : (h0 :: tl).Nodup := by rw [← hcyc]; exact hcyc_nd g hf
            obtain ⟨_, hfirst, htl_sp⟩ := h1sp hndf
            have hx_mem : (D.faces[g]!)[idx] ∈ D.faces[g]! := List.getElem_mem hi
            have hx_lt : (D.faces[g]!)[idx] < D.hedges.size := (hfv.hedges_valid _ hx_mem).1
            have hx_not_rest : ∀ g' ∈ rest, (D.faces[g]!)[idx] ∉ D.faces[g']! := by
              intro g' hg' hmem
              have hfg := (hV.face_valid g' (hrest g' hg')).hedges_valid _ hmem
              have hff := hfv.hedges_valid _ hx_mem
              have : g' = g := hfg.2.symm.trans hff.2
              subst this; exact hf_not hg'
            rw [h2oth _ hx_not_rest]
            simp only [hcyc] at hi hx_lt ⊢
            cases idx with
            | zero =>
              simp only [List.getElem_cons_zero, List.length_cons, zero_add,
                Nat.add_sub_cancel] at hx_lt ⊢
              rw [hfirst (hsz ▸ hx_lt)]
              have hlast : (h0 :: tl).getLast (by simp) = (h0 :: tl)[tl.length]! := by
                rw [List.getLast_eq_getElem, getElem!_pos _ tl.length (by simp)]
                simp
              have hmod : tl.length % (tl.length + 1) = tl.length := Nat.mod_eq_of_lt (by omega)
              rw [hmod, hlast]
            | succ k =>
              simp only [List.getElem_cons_succ, List.length_cons] at hi hx_lt ⊢
              have h1 := htl_sp k (by omega) (hsz ▸ hx_lt)
              have hmod : (k + 1 + (tl.length + 1) - 1) % (tl.length + 1) = k := by
                have : k + 1 + (tl.length + 1) - 1 = (tl.length + 1) + k := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod, h1]
              cases k with
              | zero => simp
              | succ m =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel]
                rw [getElem!_pos _ (m + 1) (by simp; omega)]; rfl
          · exact h2sp g hgm idx hi
        · change 1 + ((fillPrevChainM h0 h0 tl arr).countQueries realGeomOracle +
            (buildPrevHedgeLoopM D rest arr1).countQueries realGeomOracle) ≤ _
          simp only [List.length_cons] at *; omega
  obtain ⟨hsz, _, hsp, hq⟩ :=
    hloop (List.range D.faces.size) (fun f hf ↦ List.mem_range.1 hf) List.nodup_range
      (Array.replicate D.hedges.size 0) (by simp)
  have hfsz := faces_size_le hV
  have hdeg := sum_all_deg_le hV
  rw [List.length_range] at hq
  simp only [buildPrevHedgeM]
  exact ⟨hsz, fun f hf idx hi ↦ hsp f (List.mem_range.2 hf) idx hi, by omega⟩

private def buildFacePtsLoopM {R : Type} [Inhabited R] (D : LineArrDCEL R) :
    List ℕ → Array (R × R) → GeomM R (Array (R × R))
  | [], arr => pure arr
  | f :: rest, arr => do
    gTick
    let pt ← faceAvgMidPtM D f
    buildFacePtsLoopM D rest (arr.set! f pt)

/-- Precompute an open-cell interior witness point `(qx, qy)` for every face of `D` in `O(m²)`. -/
def buildFacePtsM {R : Type} [Inhabited R] (D : LineArrDCEL R) : GeomM R (Array (R × R)) := do
  let z ← gConst 0
  buildFacePtsLoopM D (List.range D.faces.size) (Array.replicate D.faces.size (z, z))

theorem eval_buildFacePtsM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    let arr := (buildFacePtsM D).eval realGeomOracle
    arr.size = D.faces.size ∧
    (∀ f, f < D.faces.size →
      cellOpen Ls Ls.length D.xm D.ym (faceSign f) (mkPt arr[f]!.1 arr[f]!.2)) ∧
    (buildFacePtsM D).countQueries realGeomOracle ≤ 26 * (Ls.length + 4) ^ 2 + 1 := by
  have hloop : ∀ (fs : List ℕ), (∀ f ∈ fs, f < D.faces.size) → fs.Nodup →
      ∀ (arr : Array (ℝ × ℝ)), arr.size = D.faces.size →
        let res := (buildFacePtsLoopM D fs arr).eval realGeomOracle
        res.size = D.faces.size ∧
        (∀ x, x ∉ fs → res[x]! = arr[x]!) ∧
        (∀ f ∈ fs, ∀ hf : f < D.faces.size,
          cellOpen Ls Ls.length D.xm D.ym (faceSign f) (mkPt res[f]!.1 res[f]!.2)) ∧
        (buildFacePtsLoopM D fs arr).countQueries realGeomOracle ≤
          5 * fs.length + 8 * (fs.map fun f ↦ (D.faces[f]!).length).sum := by
    intro fs
    induction fs with
    | nil =>
      intro _ _ arr hsz
      simp only [buildFacePtsLoopM, eval_pure, countQueries_pure, List.length_nil, List.map_nil,
        List.sum_nil]
      exact ⟨hsz, fun _ _ ↦ trivial, (fun _ hm ↦ by cases hm), by omega⟩
    | cons f rest ih =>
      intro hsub hnd arr hsz
      have hf : f < D.faces.size := hsub f List.mem_cons_self
      have hrest : ∀ g ∈ rest, g < D.faces.size := fun g hg ↦ hsub g (List.mem_cons_of_mem f hg)
      have ⟨hf_not, hrest_nd⟩ := List.nodup_cons.1 hnd
      simp only [buildFacePtsLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons, List.map_cons, List.sum_cons]
      set pt := (faceAvgMidPtM D f).eval realGeomOracle
      obtain ⟨h1sz, h1oth, h1sp, h1q⟩ := ih hrest hrest_nd (arr.set! f pt)
        ((array_size_set! _ _ _).trans hsz)
      have hqF := countQueries_faceAvgMidPtM_le D f
      refine ⟨h1sz, fun x hx ↦ ?_, fun g hg hg_lt ↦ ?_, ?_⟩
      · have ⟨hxf, hxr⟩ : x ≠ f ∧ x ∉ rest := by
          simp only [List.mem_cons, not_or] at hx; exact hx
        rw [h1oth x hxr, array_getElem!_set!_ne arr hxf pt]
      · rcases List.mem_cons.1 hg with rfl | hgm
        · rw [h1oth g hf_not, array_getElem!_set!_self arr (hsz ▸ hf) pt]
          exact eval_faceAvgMidPtM_mem_open (hV.face_valid g hf)
        · exact h1sp g hgm hg_lt
      · change 1 + ((faceAvgMidPtM D f).countQueries realGeomOracle +
          (buildFacePtsLoopM D rest (arr.set! f pt)).countQueries realGeomOracle) ≤ _
        omega
  obtain ⟨hsz, _, hsp, hq⟩ :=
    hloop (List.range D.faces.size) (fun f hf ↦ List.mem_range.1 hf) List.nodup_range
      (Array.replicate D.faces.size (0, 0)) (by simp)
  have hfsz := faces_size_le hV
  have hdeg := sum_all_deg_le hV
  rw [List.length_range] at hq
  simp only [buildFacePtsM, eval_bind, eval_gConst, Rat.cast_zero, countQueries_bind,
    countQueries_gConst]
  exact ⟨hsz, fun f hf ↦ hsp f (List.mem_range.2 hf) hf, by omega⟩

/-! ### Part 2: Vertex-star orbit completeness & existence of live half-edges at vertices -/

/-- Advance one step around the vertex star of `cur.origPt`: take `prevHedge[cur]` and cross its
twin to the next outgoing half-edge from the same vertex. -/
@[expose] def starNext {R : Type} [Inhabited R] (D : LineArrDCEL R) (prevHedge : Array ℕ)
    (cur : ℕ) : ℕ :=
  match (D.hedges[prevHedge[cur]!]!).twin with
  | some nxt => nxt
  | none => cur

/-- Predicate: half-edge `h` is live in `D` and its origin lies strictly inside the bounding box. -/
@[expose] def IsInteriorLive (D : LineArrDCEL ℝ) (h : ℕ) : Prop :=
  ∃ f < D.faces.size, h ∈ D.faces[f]! ∧
    |(D.hedges[h]!).origX| < D.xm ∧ |(D.hedges[h]!).origY| < D.ym

/-- Properties of a single `starNext` step from an interior live half-edge. -/
theorem starNext_spec {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) {prevHedge : Array ℕ}
    (hprev : ∀ f, f < D.faces.size → ∀ idx (hi : idx < (D.faces[f]!).length),
      prevHedge[(D.faces[f]!)[idx]]! =
        (D.faces[f]!)[(idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length]!)
    {h : ℕ} (hh : IsInteriorLive D h) :
    let nxt := starNext D prevHedge h
    IsInteriorLive D nxt ∧
    (D.hedges[nxt]!).origPt = (D.hedges[h]!).origPt ∧
    (∃ i < Ls.length, (D.hedges[h]!).supp = .arrLine i) ∧
    (∃ i < Ls.length, (D.hedges[nxt]!).supp = .arrLine i) ∧
    (∃ f < D.faces.size, h ∈ D.faces[f]! ∧ prevHedge[h]! ∈ D.faces[f]! ∧
      (D.hedges[prevHedge[h]!]!).twin = some nxt ∧
      0 < det2 ((D.hedges[h]!).dstPt - (D.hedges[h]!).origPt)
        ((D.hedges[nxt]!).dstPt - (D.hedges[h]!).origPt)) := by
  obtain ⟨f, hf, hmem, hox, hoy⟩ := hh
  have hfv := hV.face_valid f hf
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
  have hlen2 : 2 ≤ (D.faces[f]!).length := face_cyc_length_ge_two hfv
  set pIdx := (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length
  have hpIdx : pIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
  have hprev_eq : prevHedge[h]! = (D.faces[f]!)[pIdx] := by
    have := hprev f hf idx hidx
    rw [hget, getElem!_pos _ pIdx hpIdx] at this; exact this
  set hP := prevHedge[h]!
  have hP_mem : hP ∈ D.faces[f]! := hprev_eq ▸ List.getElem_mem hpIdx
  have hstep : (pIdx + 1) % (D.faces[f]!).length = idx := by
    dsimp only [pIdx]
    have : (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length + 1 =
        if idx = 0 then (D.faces[f]!).length else idx := by
      by_cases hz : idx = 0
      · subst hz
        have hlt : (D.faces[f]!).length - 1 < (D.faces[f]!).length := by omega
        simp [Nat.mod_eq_of_lt hlt]; omega
      · have h1 : idx + (D.faces[f]!).length - 1 = (D.faces[f]!).length + (idx - 1) := by omega
        have hlt1 : idx - 1 < (D.faces[f]!).length := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]; simp only [hz, ↓reduceIte]; omega
    rw [this]; split_ifs with hz
    · subst hz; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt hidx
  have hP_dst : (D.hedges[hP]!).dstPt = (D.hedges[h]!).origPt := by
    have hc := hfv.cyc_chain pIdx hpIdx
    rw [hstep, getElem!_pos _ idx hidx, hget, ← hprev_eq] at hc; exact hc
  -- Neither `h` nor `hP` can lie on a box wall since their shared point `h.origPt` is interior.
  have hsupp_arr : ∀ x ∈ D.faces[f]!,
      ((D.hedges[x]!).supp.toLine Ls D.xm D.ym).eval (D.hedges[h]!).origPt = 0 →
      ∃ i < Ls.length, (D.hedges[x]!).supp = .arrLine i := by
    intro x hx hon
    cases hsu : (D.hedges[x]!).supp with
    | arrLine i =>
      have hi : i < Ls.length := by
        have := (hfv.supp_valid x hx).1; rw [hsu] at this; exact this
      exact ⟨i, hi, rfl⟩
    | boxLeft =>
      rw [hsu] at hon
      simp [Line2D.eval_coords, HalfEdge.origPt_eq] at hon
      linarith [(abs_lt.1 hox).1]
    | boxRight =>
      rw [hsu] at hon
      simp [Line2D.eval_coords, HalfEdge.origPt_eq] at hon
      linarith [(abs_lt.1 hox).2]
    | boxBottom =>
      rw [hsu] at hon
      simp [Line2D.eval_coords, HalfEdge.origPt_eq] at hon
      linarith [(abs_lt.1 hoy).1]
    | boxTop =>
      rw [hsu] at hon
      simp [Line2D.eval_coords, HalfEdge.origPt_eq] at hon
      linarith [(abs_lt.1 hoy).2]
  have hh_arr := hsupp_arr h hmem (hfv.edge_geom h hmem).2.1
  have hP_arr := hsupp_arr hP hP_mem (hP_dst ▸ (hfv.edge_geom hP hP_mem).2.2.1)
  obtain ⟨j, hj, hP_su⟩ := hP_arr
  have hts := hV.twin_symm f hf hP hP_mem
  rw [hP_su] at hts
  obtain ⟨nxt, htw, _, hfn_lt, hnxt_mem, _, hnxt_orig, hnxt_dst, hnxt_su, _, _, _⟩ := hts
  have hstar_eq : starNext D prevHedge h = nxt := by
    dsimp only [hP] at htw; simp [starNext, htw]
  have hdet := face_corner_det_pos hfv le_rfl hV.hnodup hV.hbbox hpIdx
  dsimp only at hdet
  rw [hstep, getElem!_pos _ idx hidx, hget, ← hprev_eq, hP_dst, ← hnxt_dst] at hdet
  have hnx : (D.hedges[nxt]!).origX = (D.hedges[h]!).origX := by
    have := congrArg (fun p : Pt ↦ p 0) (hnxt_orig.trans hP_dst)
    simpa [HalfEdge.origPt_eq] using this
  have hny : (D.hedges[nxt]!).origY = (D.hedges[h]!).origY := by
    have := congrArg (fun p : Pt ↦ p 1) (hnxt_orig.trans hP_dst)
    simpa [HalfEdge.origPt_eq] using this
  rw [hstar_eq]
  exact ⟨⟨(D.hedges[nxt]!).face, hfn_lt, hnxt_mem, hnx ▸ hox, hny ▸ hoy⟩,
    hnxt_orig.trans hP_dst, hh_arr, ⟨j, hj, hnxt_su⟩,
    ⟨f, hf, hmem, hP_mem, htw, hdet⟩⟩

/-- `starNext` is injective on `IsInteriorLive D`. -/
theorem starNext_injOn {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) {prevHedge : Array ℕ}
    (hprev : ∀ f, f < D.faces.size → ∀ idx (hi : idx < (D.faces[f]!).length),
      prevHedge[(D.faces[f]!)[idx]]! =
        (D.faces[f]!)[(idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length]!)
    {h₁ h₂ : ℕ} (hh₁ : IsInteriorLive D h₁) (hh₂ : IsInteriorLive D h₂)
    (heq : starNext D prevHedge h₁ = starNext D prevHedge h₂) : h₁ = h₂ := by
  obtain ⟨_, _, _, _, f₁, hf₁, h1m, hP1m, htw1, _⟩ := starNext_spec hV hprev hh₁
  obtain ⟨_, _, _, _, f₂, hf₂, h2m, hP2m, htw2, _⟩ := starNext_spec hV hprev hh₂
  have hP1_eq_P2 : prevHedge[h₁]! = prevHedge[h₂]! := by
    -- Both twins equal `nxt := starNext h₁ = starNext h₂`, and `twin` is an involution!
    have ⟨_, _, _, ⟨j₁, _, hsu1⟩, _⟩ := starNext_spec hV hprev hh₁
    have hts1 := hV.twin_symm f₁ hf₁ prevHedge[h₁]! hP1m
    cases hP1s : (D.hedges[prevHedge[h₁]!]!).supp with
    | arrLine i₁ =>
      rw [hP1s] at hts1
      obtain ⟨n₁, hn1, _, hf1n, hn1m, hn1_tw, _, _, hn1s, _, _, _⟩ := hts1
      rw [htw1] at hn1; cases hn1
      have hts2 := hV.twin_symm f₂ hf₂ prevHedge[h₂]! hP2m
      cases hP2s : (D.hedges[prevHedge[h₂]!]!).supp with
      | arrLine i₂ =>
        rw [hP2s] at hts2
        obtain ⟨n₂, hn2, _, _, _, hn2_tw, _, _, _, _, _, _⟩ := hts2
        rw [htw2] at hn2; cases hn2
        rw [heq] at hn1_tw
        exact Option.some.inj (hn1_tw.symm.trans hn2_tw)
      | boxLeft | boxRight | boxBottom | boxTop => rw [hP2s] at hts2; rw [hts2] at htw2; cases htw2
    | boxLeft | boxRight | boxBottom | boxTop => rw [hP1s] at hts1; rw [hts1] at htw1; cases htw1
  -- Both `h₁` and `h₂` lie in the same face `f₁ = f₂` and share the same predecessor.
  have hf_eq : f₁ = f₂ := by
    have h1 := ((hV.face_valid f₁ hf₁).hedges_valid _ hP1m).2
    have h2 := ((hV.face_valid f₂ hf₂).hedges_valid _ hP2m).2
    rw [hP1_eq_P2] at h1; exact h1.symm.trans h2
  rcases hf_eq with rfl
  have hfv := hV.face_valid f₁ hf₁
  have hnd : (D.faces[f₁]!).Nodup :=
    List.Nodup.of_map (fun x ↦ (D.hedges[x]!).supp) hfv.supp_nodup
  obtain ⟨idx1, hi1, hg1⟩ := List.mem_iff_getElem.1 h1m
  obtain ⟨idx2, hi2, hg2⟩ := List.mem_iff_getElem.1 h2m
  have hp1 := hprev f₁ hf₁ idx1 hi1; rw [hg1] at hp1
  have hp2 := hprev f₁ hf₁ idx2 hi2; rw [hg2] at hp2
  have hlen : 0 < (D.faces[f₁]!).length := by omega
  have hlt1 : (idx1 + (D.faces[f₁]!).length - 1) % (D.faces[f₁]!).length < (D.faces[f₁]!).length :=
    Nat.mod_lt _ hlen
  have hlt2 : (idx2 + (D.faces[f₁]!).length - 1) % (D.faces[f₁]!).length < (D.faces[f₁]!).length :=
    Nat.mod_lt _ hlen
  rw [getElem!_pos (D.faces[f₁]!) _ hlt1] at hp1
  rw [getElem!_pos (D.faces[f₁]!) _ hlt2] at hp2
  have heq_p : (idx1 + (D.faces[f₁]!).length - 1) % (D.faces[f₁]!).length =
      (idx2 + (D.faces[f₁]!).length - 1) % (D.faces[f₁]!).length :=
    (List.Nodup.getElem_inj_iff hnd).1 (hp1.symm.trans (hP1_eq_P2.trans hp2))
  have hidx_eq : idx1 = idx2 := by
    have hstep : ∀ k, k < (D.faces[f₁]!).length →
        ((k + (D.faces[f₁]!).length - 1) % (D.faces[f₁]!).length + 1) % (D.faces[f₁]!).length =
          k := by
      intro k hk
      by_cases hz : k = 0
      · subst hz
        have hlt : (D.faces[f₁]!).length - 1 < (D.faces[f₁]!).length := by omega
        rw [zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have h1 : k + (D.faces[f₁]!).length - 1 = (D.faces[f₁]!).length + (k - 1) := by omega
        have hlt : k - 1 < (D.faces[f₁]!).length := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega),
          Nat.mod_eq_of_lt hk]
    rw [← hstep idx1 hi1, ← hstep idx2 hi2, heq_p]
  calc h₁ = (D.faces[f₁]!)[idx1] := hg1.symm
    _ = (D.faces[f₁]!)[idx2] := by congr 1
    _ = h₂ := hg2

/-- **Vertex-star orbit completeness** (algebraic `cotVal` + `face_corner_det_pos` proof):
starting from any interior live half-edge `h` with origin `v`, the `starNext` orbit of `h` visits
every arrangement line `Ls[j]` passing through `v` within `< D.hedges.size` steps! -/
theorem vertexStar_hits_all_lines {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) {prevHedge : Array ℕ}
    (hprev : ∀ f, f < D.faces.size → ∀ idx (hi : idx < (D.faces[f]!).length),
      prevHedge[(D.faces[f]!)[idx]]! =
        (D.faces[f]!)[(idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length]!)
    {h : ℕ} (hh : IsInteriorLive D h) :
    ∃ period, 1 ≤ period ∧ period ≤ D.hedges.size ∧
      (starNext D prevHedge)^[period] h = h ∧
      ((List.range period).map fun t ↦ (starNext D prevHedge)^[t] h).Nodup ∧
      (∀ t, t < period → IsInteriorLive D ((starNext D prevHedge)^[t] h)) ∧
      (∀ j < Ls.length, (getLine Ls j).toLine2D.eval (D.hedges[h]!).origPt = 0 →
        ∃ t < period, (D.hedges[(starNext D prevHedge)^[t] h]!).supp = .arrLine j) := by
  let Φ := starNext D prevHedge
  have hiter_live : ∀ t, IsInteriorLive D (Φ^[t] h) ∧
      (D.hedges[Φ^[t] h]!).origPt = (D.hedges[h]!).origPt := by
    intro t
    induction t with
    | zero => exact ⟨hh, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hsp := starNext_spec hV hprev ih.1
      exact ⟨hsp.1, hsp.2.1.trans ih.2⟩
  have hiter_lt : ∀ t, Φ^[t] h < D.hedges.size := by
    intro t; obtain ⟨f, hf, hmem, _, _⟩ := (hiter_live t).1
    exact ((hV.face_valid f hf).hedges_valid _ hmem).1
  -- Pigeonhole on `Fin (D.hedges.size + 1) → Fin D.hedges.size` gives a return `period ≥ 1`.
  have hex_ret : ∃ p, 1 ≤ p ∧ p ≤ D.hedges.size ∧ Φ^[p] h = h := by
    have hnot_inj : ¬Function.Injective (fun t : Fin (D.hedges.size + 1) ↦
        (⟨Φ^[t.val] h, hiter_lt t.val⟩ : Fin D.hedges.size)) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    have hval : Φ^[a.val] h = Φ^[b.val] h := congrArg Fin.val hab
    have hne_v : a.val ≠ b.val := fun h1 ↦ hne (Fin.ext h1)
    -- Cancel common prefix using `starNext_injOn`!
    have hcancel : ∀ m n, m < n → Φ^[m] h = Φ^[n] h → Φ^[n - m] h = h := by
      intro m
      induction m with
      | zero => intro n _ heq; simpa using heq.symm
      | succ k ih =>
        intro n hlt heq
        have h1 : Φ (Φ^[k] h) = Φ (Φ^[n - 1] h) := by
          rw [← Function.iterate_succ_apply' Φ k h, ← Function.iterate_succ_apply' Φ (n - 1) h,
            Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          exact heq
        have h2 := starNext_injOn hV hprev (hiter_live k).1 (hiter_live (n - 1)).1 h1
        have h3 := ih (n - 1) (by omega) h2
        have hsub : n - 1 - k = n - (k + 1) := by omega
        rwa [hsub] at h3
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · exact ⟨b.val - a.val, by omega, by omega, hcancel a.val b.val hlt hval⟩
    · exact ⟨a.val - b.val, by omega, by omega, hcancel b.val a.val hgt hval.symm⟩
  -- Pick the minimal `period ≥ 1` with `Φ^[period] h = h`.
  classical
  let period := Nat.find hex_ret
  have hper_spec := Nat.find_spec hex_ret
  have hper_min : ∀ k, 1 ≤ k → k < period → Φ^[k] h ≠ h := fun k hk1 hkl heq ↦
    Nat.find_min hex_ret hkl ⟨hk1, by omega, heq⟩
  have hnd : ((List.range period).map fun t ↦ Φ^[t] h).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    by_contra hne
    have hcancel : ∀ m n, m < n → Φ^[m] h = Φ^[n] h → Φ^[n - m] h = h := by
      intro m; induction m with
      | zero => intro n _ heq; simpa using heq.symm
      | succ k ih =>
        intro n hlt heq
        have h1 : Φ (Φ^[k] h) = Φ (Φ^[n - 1] h) := by
          rw [← Function.iterate_succ_apply' Φ k h, ← Function.iterate_succ_apply' Φ (n - 1) h,
            Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          exact heq
        have h2 := starNext_injOn hV hprev (hiter_live k).1 (hiter_live (n - 1)).1 h1
        have h3 := ih (n - 1) (by omega) h2
        have hsub : n - 1 - k = n - (k + 1) := by omega
        rwa [hsub] at h3
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hper_min (b - a) (by omega) (by omega) (hcancel a b hlt hab)
    · exact hper_min (a - b) (by omega) (by omega) (hcancel b a hgt hab.symm)
  refine ⟨period, hper_spec.1, hper_spec.2.1, hper_spec.2.2, hnd,
    fun t _ ↦ (hiter_live t).1, fun j hj hv_on ↦ ?_⟩
  -- Prove by contradiction using strictly decreasing `cotVal` around `Ls[j]`!
  by_contra hmiss; push Not at hmiss
  set v := (D.hedges[h]!).origPt
  set s := (getLine Ls j).slope
  -- Every face in the orbit lies on the SAME strict side of `Ls[j]`!
  have hsame_sign : ∀ t, faceSign (D.hedges[Φ^[t] h]!).face j =
      faceSign (D.hedges[h]!).face j := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨_, _, _, ⟨iN, hiN, hsuN⟩, fK, hfK, hkMem, hPkMem, htwK, _⟩ :=
        starNext_spec hV hprev (hiter_live k).1
      have hfK_eq : (D.hedges[Φ^[k] h]!).face = fK :=
        ((hV.face_valid fK hfK).hedges_valid _ hkMem).2
      have hts := hV.twin_symm fK hfK prevHedge[Φ^[k] h]! hPkMem
      cases hPsu : (D.hedges[prevHedge[Φ^[k] h]!]!).supp with
      | arrLine iP =>
        rw [hPsu] at hts
        obtain ⟨nK, hnK, _, _, _, _, _, _, hnK_su, _, _, hother⟩ := hts
        rw [htwK] at hnK; cases hnK
        have hne_j : j ≠ iP := by
          intro heq; subst heq
          have hmod : (k + 1) % period < period := Nat.mod_lt _ (by omega)
          have hmod_eq : Φ^[(k + 1) % period] h = Φ (Φ^[k] h) := by
            have hper_it : ∀ q r, Φ^[q * period + r] h = Φ^[r] h := by
              intro q
              induction q with
              | zero => intro r; simp
              | succ m ihm =>
                intro r
                have : (m + 1) * period + r = m * period + r + period := by ring
                rw [this, Function.iterate_add_apply, hper_spec.2.2, ihm r]
            have hdiv := Nat.div_add_mod (k + 1) period
            have : Φ^[k + 1] h = Φ^[(k + 1) % period] h := by
              conv_lhs => rw [← hdiv, mul_comm]
              exact hper_it ((k + 1) / period) ((k + 1) % period)
            rw [← this, Function.iterate_succ_apply']
          exact hmiss ((k + 1) % period) hmod (hmod_eq.symm ▸ hnK_su)
        rw [hother j hj hne_j, ← hfK_eq, ih]
      | boxLeft | boxRight | boxBottom | boxTop => rw [hPsu] at hts; rw [hts] at htwK; cases htwK
  -- Define `sgn ∈ {+1, -1}` from `faceSign (D.hedges[h]!).face j` so `sgn * eval_j(dst) > 0`.
  set b0 := faceSign (D.hedges[h]!).face j
  let sgn : ℝ := if b0 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hpos_j : ∀ t, 0 < sgn * (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).dstPt := by
    intro t
    obtain ⟨fT, hfT, htMem, _, _⟩ := (hiter_live t).1
    have hfvT := hV.face_valid fT hfT
    have hfT_eq : (D.hedges[Φ^[t] h]!).face = fT := (hfvT.hedges_valid _ htMem).2
    have hst : faceSign fT j = b0 := by rw [← hfT_eq]; exact hsame_sign t
    have hcl := (hfvT.edge_geom _ htMem).2.2.2.2 (.arrLine j) hj
    have hne0 : (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).dstPt ≠ 0 := by
      intro h0
      have hvt := (hiter_live t).2
      have horig_on : (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).origPt = 0 := hvt ▸ hv_on
      -- Both distinct endpoints of `Φ^[t] h` lie on `Ls[j]`, forcing `supp = .arrLine j`!
      obtain ⟨_, _, ⟨iT, hiT, hsuT⟩, _, _⟩ := starNext_spec hV hprev (hiter_live t).1
      have hT_orig := (hfvT.edge_geom _ htMem).2.1; rw [hsuT] at hT_orig
      have hT_dst := (hfvT.edge_geom _ htMem).2.2.1; rw [hsuT] at hT_dst
      have hne_pts := (hfvT.edge_geom _ htMem).1
      have hne_x : (D.hedges[Φ^[t] h]!).origPt 0 ≠ (D.hedges[Φ^[t] h]!).dstPt 0 := by
        intro hx; apply hne_pts; apply pt_ext
        · exact hx
        · simp only [EdgeSupport.toLine_arrLine,
            NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
              Line2D.eval_coords] at hT_orig hT_dst
          rw [hx] at hT_orig; linarith
      have hline_eq : getLine Ls iT = getLine Ls j := by
        simp only [EdgeSupport.toLine_arrLine,
            NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
              Line2D.eval_coords] at hT_orig hT_dst horig_on h0
        have hsl : (getLine Ls iT).slope = (getLine Ls j).slope := by
          have : ((getLine Ls iT).slope - (getLine Ls j).slope) *
              ((D.hedges[Φ^[t] h]!).origPt 0 - (D.hedges[Φ^[t] h]!).dstPt 0) = 0 := by linarith
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne_x))
        ext
        · exact hsl
        · rw [hsl] at hT_orig; linarith
      have hiT_eq : iT = j := by
        rw [getLine_eq_getElem hiT, getLine_eq_getElem hj] at hline_eq
        exact (List.Nodup.getElem_inj_iff hV.hnodup).1 hline_eq
      subst hiT_eq
      have hmod : t % period < period := Nat.mod_lt _ (by omega)
      have hmod_eq : Φ^[t % period] h = Φ^[t] h := by
        have hper_it : ∀ q r, Φ^[q * period + r] h = Φ^[r] h := by
          intro q; induction q with
          | zero => intro r; simp
          | succ m ihm =>
            intro r
            have : (m + 1) * period + r = m * period + r + period := by ring
            rw [this, Function.iterate_add_apply, hper_spec.2.2, ihm r]
        have hdiv := Nat.div_add_mod t period
        conv_rhs => rw [← hdiv, mul_comm]
        exact (hper_it (t / period) (t % period)).symm
      exact hmiss (t % period) hmod (hmod_eq.symm ▸ hsuT)
    simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
          lineSatClosed_iff_eval, hst] at hcl
    dsimp only [sgn]; cases hb0 : b0 <;> simp only [hb0, ↓reduceIte, Bool.false_eq_true] at hcl ⊢
    · have : (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).dstPt < 0 :=
        lt_of_le_of_ne hcl hne0
      linarith
    · have : 0 < (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).dstPt :=
        lt_of_le_of_ne hcl (Ne.symm hne0)
      linarith
  -- Define `cotVal t = (sgn * (dx + s * dy)) / (sgn * (s * dx - dy))`!
  -- Wait: check sign! `eval_j(v + (dx, dy)) = s * dx - dy` (since `eval_j v = 0`).
  -- Let `n = (s, -1)`, `u = (1, s)` so `u_x n_y - u_y n_x = -1 - s² < 0`; take `u = (-1, -s)` so
  -- `(u · d₁)(n · d₂) - (u · d₂)(n · d₁) = (1 + s²)(dx₁ dy₂ - dy₁ dx₂) = (1 + s²) det2 d₁ d₂`!
  let cotVal : ℕ → ℝ := fun t ↦
    let d := (D.hedges[Φ^[t] h]!).dstPt - v
    (sgn * (-d 0 - s * d 1)) / (sgn * (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).dstPt)
  have hstrict : ∀ t, cotVal (t + 1) < cotVal t := by
    intro t
    have hsp := starNext_spec hV hprev (hiter_live t).1
    obtain ⟨_, _, _, _, _, _, _, _, _, hdet⟩ := hsp
    have hvt := (hiter_live t).2
    rw [hvt] at hdet
    dsimp only [cotVal]
    rw [Function.iterate_succ_apply']
    have hpos1 := hpos_j t
    have hpos2 := hpos_j (t + 1); rw [Function.iterate_succ_apply'] at hpos2
    set d1 := (D.hedges[Φ^[t] h]!).dstPt - v
    set d2 := (D.hedges[Φ (Φ^[t] h)]!).dstPt - v
    have hev1 : (getLine Ls j).toLine2D.eval (D.hedges[Φ^[t] h]!).dstPt = s * d1 0 - d1 1 := by
      simp only [d1, PiLp.sub_apply, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hv_on ⊢; linarith
    have hev2 : (getLine Ls j).toLine2D.eval (D.hedges[Φ (Φ^[t] h)]!).dstPt = s * d2 0 - d2 1 := by
      simp only [d2, PiLp.sub_apply, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hv_on ⊢; linarith
    rw [div_lt_div_iff₀ hpos2 hpos1]
    have hident :
        sgn * (-d1 0 - s * d1 1) * (sgn * (s * d2 0 - d2 1)) -
        sgn * (-d2 0 - s * d2 1) * (sgn * (s * d1 0 - d1 1)) =
        sgn ^ 2 * (1 + s ^ 2) * det2 d1 d2 := by
      simp only [det2_coords]; ring
    rw [hev1, hev2]
    have h1s : 0 < 1 + s ^ 2 := by positivity
    have hmul : 0 < sgn ^ 2 * (1 + s ^ 2) * det2 d1 d2 := by
      rw [hsgn_sq, one_mul]; exact mul_pos h1s hdet
    linarith
  have hdec : ∀ k, 1 ≤ k → cotVal k < cotVal 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact hstrict 0
      | succ r => exact (hstrict (r + 1)).trans (ih (by omega))
  have hlt := hdec period hper_spec.1
  have heq : cotVal period = cotVal 0 := by
    dsimp only [cotVal]; rw [hper_spec.2.2]; rfl
  linarith

private theorem mid_between_endpoint_contra (xO xD xV : ℝ) (hne : xO ≠ xD)
    (hvo : xV ≠ xO) (hvd : xV ≠ xD) (hge : 0 ≤ (xO - xV) * (xD - xV))
    (hno : ¬(((xO + xD) / 2 - xO) * (xV - xO) < 0)) :
    ((xO + xD) / 2 - xD) * (xV - xD) < 0 := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rcases lt_or_gt_of_ne hvo with h2 | h2
    · exfalso; apply hno; nlinarith
    · rcases lt_or_gt_of_ne hvd with h3 | h3 <;> nlinarith
  · rcases lt_or_gt_of_ne hvo with h2 | h2
    · rcases lt_or_gt_of_ne hvd with h3 | h3 <;> nlinarith
    · exfalso; apply hno; nlinarith

/-- Every intersection point `v` of two distinct lines `Ls[i₁]`, `Ls[i₂]` is the origin of some
interior live half-edge `h ∈ D.faces[f]!`. -/
theorem exists_live_hedge_at_vertex {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < Ls.length) (hi₂ : i₂ < Ls.length) (hne : i₁ ≠ i₂)
    {v : Pt} (hv1 : (getLine Ls i₁).toLine2D.eval v = 0)
    (hv2 : (getLine Ls i₂).toLine2D.eval v = 0) :
    ∃ h, IsInteriorLive D h ∧ (D.hedges[h]!).origPt = v := by
  have hsl_ne : (getLine Ls i₁).slope ≠ (getLine Ls i₂).slope := by
    intro hseq
    have heq : getLine Ls i₁ = getLine Ls i₂ := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hv1 hv2
      ext
      · exact hseq
      · rw [hseq] at hv1; linarith
    rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi₂] at heq
    exact hne ((List.Nodup.getElem_inj_iff hV.hnodup).1 heq)
  have hvx : |v 0| < D.xm := by
    have h1 : v 0 = ((getLine Ls i₂).intercept - (getLine Ls i₁).intercept) /
        ((getLine Ls i₁).slope - (getLine Ls i₂).slope) := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hv1 hv2
      have hsub : (getLine Ls i₁).slope - (getLine Ls i₂).slope ≠ 0 := sub_ne_zero.2 hsl_ne
      field_simp [hsub]; linarith
    rw [h1]
    exact hV.hbbox.2.2.1 (getLine Ls i₁)
      (by rw [getLine_eq_getElem hi₁]; exact List.getElem_mem hi₁)
      (getLine Ls i₂) (by rw [getLine_eq_getElem hi₂]; exact List.getElem_mem hi₂) hsl_ne
  have hvy : |v 1| < D.ym := by
    have hy : v 1 = (getLine Ls i₁).eval (v 0) := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hv1
      simp only [NonVerticalLine.eval_coords]; linarith
    rw [hy]
    exact bbox_abs_eval_lt hV.hbbox
      (by rw [getLine_eq_getElem hi₁]; exact List.getElem_mem hi₁) hvx.le
  -- Choose `δ > 0` small enough that `p₀ = v + δ • (1, slope₁)` stays inside box & off lines.
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ |v 0 + δ| < D.xm ∧ |v 1 + δ * (getLine Ls i₁).slope| < D.ym ∧
      ∀ j < Ls.length, j ≠ i₁ →
        (getLine Ls j).toLine2D.eval (mkPt (v 0 + δ) (v 1 + δ * (getLine Ls i₁).slope)) ≠ 0 ∧
        ((getLine Ls j).toLine2D.eval v ≠ 0 →
          (0 < (getLine Ls j).toLine2D.eval (mkPt (v 0 + δ) (v 1 + δ * (getLine Ls i₁).slope)) ↔
            0 < (getLine Ls j).toLine2D.eval v)) := by
    set s1 := (getLine Ls i₁).slope
    have haux : ∀ L : List ℕ, (∀ j ∈ L, j < Ls.length ∧ j ≠ i₁) →
        ∃ δ : ℝ, 0 < δ ∧ |v 0 + δ| < D.xm ∧ |v 1 + δ * s1| < D.ym ∧
          ∀ j ∈ L,
            (getLine Ls j).toLine2D.eval (mkPt (v 0 + δ) (v 1 + δ * s1)) ≠ 0 ∧
            ((getLine Ls j).toLine2D.eval v ≠ 0 →
              (0 < (getLine Ls j).toLine2D.eval (mkPt (v 0 + δ) (v 1 + δ * s1)) ↔
                0 < (getLine Ls j).toLine2D.eval v)) := by
      intro L
      induction L with
      | nil =>
        intro _
        rcases abs_lt.1 hvx with ⟨hx1, hx2⟩; rcases abs_lt.1 hvy with ⟨hy1, hy2⟩
        set M := |s1| + 1
        have hM : 0 < M := by positivity
        set d1 := min (D.xm - |v 0|) ((D.ym - |v 1|) / M) / 2
        have hd1 : 0 < d1 := by
          dsimp only [d1]; apply div_pos _ two_pos
          exact lt_min (by linarith) (div_pos (by linarith) hM)
        refine ⟨d1, hd1, ?_, ?_, fun _ h1 ↦ by cases h1⟩
        · have hle : d1 ≤ (D.xm - |v 0|) / 2 := by
            dsimp only [d1]; linarith [min_le_left (D.xm - |v 0|) ((D.ym - |v 1|) / M)]
          calc |v 0 + d1| ≤ |v 0| + |d1| := abs_add_le _ _
            _ = |v 0| + d1 := by rw [abs_of_pos hd1]
            _ < D.xm := by linarith
        · have hle : d1 ≤ (D.ym - |v 1|) / (2 * M) := by
            dsimp only [d1]
            have hmin := min_le_right (D.xm - |v 0|) ((D.ym - |v 1|) / M)
            have heq : (D.ym - |v 1|) / M / 2 = (D.ym - |v 1|) / (2 * M) := by
              rw [div_div, mul_comm]
            linarith
          have hmul : |d1 * s1| < D.ym - |v 1| := by
            rw [abs_mul, abs_of_pos hd1]
            calc d1 * |s1| ≤ ((D.ym - |v 1|) / (2 * M)) * |s1| := by gcongr
              _ < ((D.ym - |v 1|) / (2 * M)) * M := by
                  apply mul_lt_mul_of_pos_left (by dsimp only [M]; linarith)
                  exact div_pos (by linarith) (by positivity)
              _ = (D.ym - |v 1|) / 2 := by field_simp [hM.ne']
              _ < D.ym - |v 1| := by linarith
          calc |v 1 + d1 * s1| ≤ |v 1| + |d1 * s1| := abs_add_le _ _
            _ < D.ym := by linarith
      | cons j js ih =>
        intro hall
        obtain ⟨δ1, hδ1, hx1, hy1, hjs⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem j hx)
        obtain ⟨hj, hjne⟩ := hall j List.mem_cons_self
        have hev_lin : ∀ k, ∀ d : ℝ,
            (getLine Ls k).toLine2D.eval (mkPt (v 0 + d) (v 1 + d * s1)) =
              (getLine Ls k).toLine2D.eval v + d * ((getLine Ls k).slope - s1) := by
          intro k d; simp [Line2D.eval_coords]; ring
        by_cases hj0 : (getLine Ls j).toLine2D.eval v = 0
        · -- `Ls[j]` passes through `v`, so its slope ≠ `s1`, hence nonzero for ALL `δ > 0`!
          have hslj : (getLine Ls j).slope ≠ s1 := by
            intro hseq; apply hjne
            have heq : getLine Ls j = getLine Ls i₁ := by
              simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hv1 hj0
              ext
              · exact hseq
              · rw [hseq] at hj0; linarith
            rw [getLine_eq_getElem hj, getLine_eq_getElem hi₁] at heq
            exact (List.Nodup.getElem_inj_iff hV.hnodup).1 heq
          refine ⟨δ1, hδ1, hx1, hy1, fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hm
          · rw [hev_lin, hj0, zero_add]
            exact ⟨mul_ne_zero hδ1.ne' (sub_ne_zero.2 hslj), fun h ↦ absurd rfl h⟩
          · exact hjs x hm
        · -- `Ls[j]` avoids `v`, shrink `δ` so `|δ * (slope_j - s1)| < |eval_j v|`.
          set Mj := |(getLine Ls j).slope - s1| + 1
          have hMj : 0 < Mj := by positivity
          set δ2 := |(getLine Ls j).toLine2D.eval v| / (2 * Mj)
          have hδ2 : 0 < δ2 := div_pos (abs_pos.2 hj0) (by positivity)
          set δ := min δ1 δ2
          have hδ : 0 < δ := lt_min hδ1 hδ2
          have hδ_le1 : δ ≤ δ1 := min_le_left _ _
          have hδ_le2 : δ ≤ δ2 := min_le_right _ _
          have hshrink : ∀ a b : ℝ, |a| < b → |a + δ1| < b → 0 < δ → δ ≤ δ1 → |a + δ| < b := by
            intro a b h1 h2 hpos hle
            rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
          refine ⟨δ, hδ, hshrink (v 0) D.xm hvx hx1 hδ hδ_le1, ?_, fun x hx ↦ ?_⟩
          · have : v 1 + δ * s1 = (1 - δ / δ1) * v 1 + (δ / δ1) * (v 1 + δ1 * s1) := by
              field_simp [hδ1.ne']; ring
            have hq0 : 0 < δ / δ1 := div_pos hδ hδ1
            have hq1 : δ / δ1 ≤ 1 := (div_le_one hδ1).2 hδ_le1
            rw [this, abs_lt]; rcases abs_lt.1 hvy with ⟨a1, a2⟩; rcases abs_lt.1 hy1 with ⟨b1, b2⟩
            constructor <;> nlinarith
          · rcases List.mem_cons.1 hx with rfl | hm
            · have hlt : |δ * ((getLine Ls x).slope - s1)| < |(getLine Ls x).toLine2D.eval v| := by
                rw [abs_mul, abs_of_pos hδ]
                calc δ * |(getLine Ls x).slope - s1|
                    ≤ δ2 * |(getLine Ls x).slope - s1| := by gcongr
                  _ < δ2 * Mj := mul_lt_mul_of_pos_left (by dsimp only [Mj]; linarith) hδ2
                  _ = |(getLine Ls x).toLine2D.eval v| / 2 := by
                      dsimp only [δ2]; field_simp [hMj.ne']
                  _ < |(getLine Ls x).toLine2D.eval v| := by linarith [abs_pos.2 hj0]
              rw [hev_lin]; rcases abs_lt.1 hlt with ⟨hl, hu⟩
              rcases lt_or_gt_of_ne hj0 with hneg | hpos
              · rw [abs_of_neg hneg] at hl hu
                exact ⟨by linarith, fun _ ↦ ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
              · rw [abs_of_pos hpos] at hl hu
                exact ⟨by linarith, fun _ ↦ ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
            · -- Check `x ∈ js`: linear interpolation between `v` and `v + δ1 • (1, s1)`!
              obtain ⟨hx_ne, hx_same⟩ := hjs x hm
              rw [hev_lin] at hx_ne hx_same ⊢
              by_cases hx0 : (getLine Ls x).toLine2D.eval v = 0
              · rw [hx0, zero_add] at hx_ne ⊢
                have hne_s := (mul_ne_zero_iff.1 hx_ne).2
                exact ⟨mul_ne_zero hδ.ne' hne_s, fun h ↦ absurd rfl h⟩
              · have hq0 : 0 < δ / δ1 := div_pos hδ hδ1
                have hq1 : δ / δ1 ≤ 1 := (div_le_one hδ1).2 hδ_le1
                have hconv : (getLine Ls x).toLine2D.eval v + δ * ((getLine Ls x).slope - s1) =
                    (1 - δ / δ1) * (getLine Ls x).toLine2D.eval v +
                    (δ / δ1) * ((getLine Ls x).toLine2D.eval v +
                      δ1 * ((getLine Ls x).slope - s1)) := by
                  field_simp [hδ1.ne']; ring
                rw [hconv]
                rcases lt_or_gt_of_ne hx0 with hneg | hpos
                · have hneg1 :
                      (getLine Ls x).toLine2D.eval v + δ1 * ((getLine Ls x).slope - s1) < 0 :=
                    lt_of_le_of_ne (not_lt.1 fun h ↦ by linarith [(hx_same hx0).1 h]) hx_ne
                  have hneg2 : (1 - δ / δ1) * (getLine Ls x).toLine2D.eval v +
                      (δ / δ1) * ((getLine Ls x).toLine2D.eval v +
                        δ1 * ((getLine Ls x).slope - s1)) < 0 := by nlinarith
                  exact ⟨hneg2.ne, fun _ ↦ ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
                · have hpos1 :
                      0 < (getLine Ls x).toLine2D.eval v + δ1 * ((getLine Ls x).slope - s1) :=
                    (hx_same hx0).2 hpos
                  have hpos2 : 0 < (1 - δ / δ1) * (getLine Ls x).toLine2D.eval v +
                      (δ / δ1) * ((getLine Ls x).toLine2D.eval v +
                        δ1 * ((getLine Ls x).slope - s1)) := by nlinarith
                  exact ⟨hpos2.ne', fun _ ↦ ⟨fun _ ↦ hpos, fun _ ↦ hpos2⟩⟩
    obtain ⟨δ, hδ, hx, hy, hall⟩ :=
      haux ((List.range Ls.length).filter (· ≠ i₁)) fun j hj ↦ by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; exact hj
    exact ⟨δ, hδ, hx, hy, fun j hj hjne ↦ hall j (by simp [hj, hjne])⟩
  obtain ⟨δ, hδ, hp0x, hp0y, hp0_all⟩ := hex_δ
  set p0 := mkPt (v 0 + δ) (v 1 + δ * (getLine Ls i₁).slope)
  have hp0_on : (getLine Ls i₁).toLine2D.eval p0 = 0 := by
    simp only [p0, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      NonVerticalLine.toLine2D_c, Line2D.eval_coords, mkPt_zero, mkPt_one] at hv1 ⊢; linarith
  -- Nudge `p0` slightly vertically by `ε > 0` into an open cell `f`!
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ |p0 1 + ε| < D.ym ∧
      ∀ j < Ls.length, j ≠ i₁ →
        (getLine Ls j).toLine2D.eval (mkPt (p0 0) (p0 1 + ε)) ≠ 0 ∧
        (0 < (getLine Ls j).toLine2D.eval (mkPt (p0 0) (p0 1 + ε)) ↔
          0 < (getLine Ls j).toLine2D.eval p0) := by
    have haux : ∀ L : List ℕ, (∀ j ∈ L, j < Ls.length ∧ j ≠ i₁) →
        ∃ ε : ℝ, 0 < ε ∧ |p0 1 + ε| < D.ym ∧
          ∀ j ∈ L, (getLine Ls j).toLine2D.eval (mkPt (p0 0) (p0 1 + ε)) ≠ 0 ∧
            (0 < (getLine Ls j).toLine2D.eval (mkPt (p0 0) (p0 1 + ε)) ↔
              0 < (getLine Ls j).toLine2D.eval p0) := by
      intro L
      induction L with
      | nil =>
        intro _; rcases abs_lt.1 hp0y with ⟨a1, a2⟩
        refine ⟨(D.ym - p0 1) / 2, by simp [p0]; linarith, ?_, fun _ h1 ↦ by cases h1⟩
        rw [abs_lt]; simp [p0] at a1 a2 ⊢; constructor <;> linarith
      | cons j js ih =>
        intro hall
        obtain ⟨ε1, hε1, hy1, hjs⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem j hx)
        obtain ⟨hj, hjne⟩ := hall j List.mem_cons_self
        have hj_ne : (getLine Ls j).toLine2D.eval p0 ≠ 0 := (hp0_all j hj hjne).1
        set ε := min ε1 (|(getLine Ls j).toLine2D.eval p0| / 2)
        have hε : 0 < ε := lt_min hε1 (div_pos (abs_pos.2 hj_ne) two_pos)
        have hε_le1 : ε ≤ ε1 := min_le_left _ _
        have hε_le2 : ε ≤ |(getLine Ls j).toLine2D.eval p0| / 2 := min_le_right _ _
        have hval : ∀ k, ∀ e : ℝ,
            (getLine Ls k).toLine2D.eval (mkPt (p0 0) (p0 1 + e)) =
              (getLine Ls k).toLine2D.eval p0 - e := by
          intro k e; simp [Line2D.eval_coords]; ring
        refine ⟨ε, hε, ?_, fun x hx ↦ ?_⟩
        · rw [abs_lt] at hy1 ⊢; rcases abs_lt.1 hp0y with ⟨a1, a2⟩
          simp only [p0, mkPt_one] at hy1 a1 a2 ⊢; constructor <;> linarith
        · rcases List.mem_cons.1 hx with rfl | hm
          · rw [hval]; rcases lt_or_gt_of_ne hj_ne with hneg | hpos
            · rw [abs_of_neg hneg] at hε_le2
              exact ⟨by linarith, ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
            · rw [abs_of_pos hpos] at hε_le2
              exact ⟨by linarith, ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
          · obtain ⟨hx_ne, hx_same⟩ := hjs x hm
            rw [hval] at hx_ne hx_same ⊢
            rcases lt_or_gt_of_ne (hp0_all x (hall x (List.mem_cons_of_mem j hm)).1
              (hall x (List.mem_cons_of_mem j hm)).2).1 with hneg | hpos
            · have h1 : (getLine Ls x).toLine2D.eval p0 - ε1 < 0 :=
                lt_of_le_of_ne (not_lt.1 fun h ↦ by linarith [hx_same.1 h]) hx_ne
              exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
            · have h1 : 0 < (getLine Ls x).toLine2D.eval p0 - ε1 := hx_same.2 hpos
              exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
    obtain ⟨ε, hε, hy, hall⟩ :=
      haux ((List.range Ls.length).filter (· ≠ i₁)) fun j hj ↦ by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; exact hj
    exact ⟨ε, hε, hy, fun j hj hjne ↦ hall j (by simp [hj, hjne])⟩
  obtain ⟨ε, hε, hqy, hq_all⟩ := hex_ε
  set q := mkPt (p0 0) (p0 1 + ε)
  have hq_off : ∀ j < Ls.length, (getLine Ls j).toLine2D.eval q ≠ 0 := by
    intro j hj
    by_cases hji : j = i₁
    · subst hji
      have : (getLine Ls j).toLine2D.eval q = (getLine Ls j).toLine2D.eval p0 - ε := by
        simp [q, Line2D.eval_coords]; ring
      rw [this, hp0_on]; linarith
    · exact (hq_all j hj hji).1
  obtain ⟨f, hf, hqF⟩ := hV.faces_cover q (abs_lt.1 hp0x).1 (abs_lt.1 hp0x).2
    (abs_lt.1 hqy).1 (abs_lt.1 hqy).2 hq_off
  have hfv := hV.face_valid f hf
  -- `p0` is a facet witness for `.arrLine i₁` of face `f`, so `f` has a half-edge `h` on `Ls[i₁]`.
  have hp0_fac : ∀ s' : EdgeSupport, ValidSupport Ls.length s' → s' ≠ .arrLine i₁ →
      lineSat (suppSign (faceSign f) s') (s'.toLine Ls D.xm D.ym) p0 := by
    intro s' hs' hsne
    rcases abs_lt.1 hp0x with ⟨x1, x2⟩; rcases abs_lt.1 hp0y with ⟨y1, y2⟩
    cases s' with
    | boxLeft =>
      simp [lineSat_iff_eval, Line2D.eval_coords, p0]; linarith
    | boxRight =>
      simp [lineSat_iff_eval, Line2D.eval_coords, p0]; linarith
    | boxBottom =>
      simp [lineSat_iff_eval, Line2D.eval_coords, p0]; linarith
    | boxTop =>
      simp [lineSat_iff_eval, Line2D.eval_coords, p0]; linarith
    | arrLine j =>
      have hjne : j ≠ i₁ := fun h1 ↦ hsne (by rw [h1])
      have hqj := hqF (.arrLine j) hs'
      have hsame := (hq_all j hs' hjne).2
      have hne0 := (hp0_all j hs' hjne).1
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at hqj ⊢
      by_cases hfj : faceSign f j = true
      · simp only [hfj, ↓reduceIte] at hqj ⊢; exact hsame.1 hqj
      · have hfj' : faceSign f j = false := Bool.eq_false_iff.2 hfj
        simp only [hfj', Bool.false_eq_true, ↓reduceIte] at hqj ⊢
        exact lt_of_le_of_ne (not_lt.1 fun h ↦ by linarith [hsame.2 h]) hne0
  obtain ⟨h, hh, hsu⟩ := hfv.facet_covered (.arrLine i₁) hi₁ ⟨p0, hp0_on, hp0_fac⟩
  -- Moreover, `v ∈ cellClosed f`!
  have hv_cl : cellClosed Ls Ls.length D.xm D.ym (faceSign f) v := by
    rw [cellClosed_iff]
    refine ⟨⟨(abs_lt.1 hvx).1.le, (abs_lt.1 hvx).2.le, (abs_lt.1 hvy).1.le, (abs_lt.1 hvy).2.le⟩,
      fun j hj ↦ ?_⟩
    by_cases hji : j = i₁
    · subst hji; simp [lineSatClosed_iff_eval, hv1]
    · by_cases hvj0 : (getLine Ls j).toLine2D.eval v = 0
      · simp [lineSatClosed_iff_eval, hvj0]
      · have hp0j := hp0_fac (.arrLine j) hj (by intro h1; cases h1; exact hji rfl)
        have hsame := (hp0_all j hj hji).2 hvj0
        simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
              lineSat_iff_eval] at hp0j
        rw [lineSatClosed_iff_eval]
        cases hb : faceSign f j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hp0j ⊢
        · exact not_lt.1 fun h ↦ by linarith [hsame.2 h]
        · exact (hsame.1 hp0j).le
  -- Now show `v = (D.hedges[h]!).origPt ∨ v = (D.hedges[h]!).dstPt`!
  set e := D.hedges[h]!
  have hO_on : (getLine Ls i₁).toLine2D.eval e.origPt = 0 := by
    have := (hfv.edge_geom h hh).2.1; rw [hsu] at this; exact this
  have hD_on : (getLine Ls i₁).toLine2D.eval e.dstPt = 0 := by
    have := (hfv.edge_geom h hh).2.2.1; rw [hsu] at this; exact this
  have hmid_on : (getLine Ls i₁).toLine2D.eval e.midPt = 0 := by
    have hmc : e.midPt = (1 - (1 / 2 : ℝ)) • e.origPt + (1 / 2 : ℝ) • e.dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hmc, Line2D.eval_affine_comb, hO_on, hD_on]; ring
  have hne_x : e.origPt 0 ≠ e.dstPt 0 := by
    intro hx; apply (hfv.edge_geom h hh).1; apply pt_ext
    · exact hx
    · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords] at hO_on hD_on
      rw [hx] at hO_on; linarith
  have hor_end : v = e.origPt ∨ v = e.dstPt := by
    by_contra hneither; push Not at hneither
    have hv_ne_ox : v 0 ≠ e.origPt 0 := fun hx ↦ hneither.1 (by
      apply pt_ext
      · exact hx
      · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hv1 hO_on
        rw [hx] at hv1; linarith)
    have hv_ne_dx : v 0 ≠ e.dstPt 0 := fun hx ↦ hneither.2 (by
      apply pt_ext
      · exact hx
      · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hv1 hD_on
        rw [hx] at hv1; linarith)
    -- Case 1: `v 0` strictly between `e.origPt 0` and `e.dstPt 0` → `Ls[i₂]` changes sign!
    by_cases hbet : (e.origPt 0 - v 0) * (e.dstPt 0 - v 0) < 0
    · have hev2 : ∀ r : Pt, (getLine Ls i₁).toLine2D.eval r = 0 →
          (getLine Ls i₂).toLine2D.eval r =
            -((getLine Ls i₁).slope - (getLine Ls i₂).slope) * (r 0 - v 0) := by
        intro r hr; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr hv1 hv2 ⊢; linarith
      have hprod : (getLine Ls i₂).toLine2D.eval e.origPt *
          (getLine Ls i₂).toLine2D.eval e.dstPt < 0 := by
        rw [hev2 e.origPt hO_on, hev2 e.dstPt hD_on]
        have hsq : 0 < ((getLine Ls i₁).slope - (getLine Ls i₂).slope) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.2 hsl_ne)
        nlinarith
      have hO2 := (hfv.edge_geom h hh).2.2.2.1 (.arrLine i₂) hi₂
      have hD2 := (hfv.edge_geom h hh).2.2.2.2 (.arrLine i₂) hi₂
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSatClosed_iff_eval] at hO2 hD2
      cases hb : faceSign f i₂ <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hO2 hD2 <;>
        nlinarith
    · -- Case 2: `v 0` lies outside `[min(origX, dstX), max(origX, dstX)]`.
      have hmid_x : e.midPt 0 = (e.origPt 0 + e.dstPt 0) / 2 := by
        simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq]
      -- An adjacent edge `hAdj` at endpoint `u` with `u 0` between `mid` and `v` is impossible.
      have hadj_contra : ∀ (u : Pt) (hAdj : ℕ), hAdj ∈ D.faces[f]! →
          (D.hedges[hAdj]!).supp ≠ .arrLine i₁ →
          ((D.hedges[hAdj]!).supp.toLine Ls D.xm D.ym).eval u = 0 →
          (getLine Ls i₁).toLine2D.eval u = 0 →
          (e.midPt 0 - u 0) * (v 0 - u 0) < 0 → False := by
        intro u hAdj hAdj_mem hsu_ne hu_adj hu_i1 hneg
        have hsA := (hfv.supp_valid hAdj hAdj_mem).1
        have hmid_sat := hfv.edge_facet h hh (D.hedges[hAdj]!).supp hsA (hsu.symm ▸ hsu_ne)
        have hv_sat := hv_cl (D.hedges[hAdj]!).supp hsA
        set ℓA := (D.hedges[hAdj]!).supp.toLine Ls D.xm D.ym
        -- `ℓA.eval` along `Ls[i₁]` is linear in `(r 0 - u 0)` with nonzero slope (since `mid` ≠ 0)!
        have hlin : ∀ r : Pt, (getLine Ls i₁).toLine2D.eval r = 0 →
            ℓA.eval r = (ℓA.a + ℓA.b * (getLine Ls i₁).slope) * (r 0 - u 0) := by
          intro r hr
          simp only [Line2D.eval_coords] at hu_adj ⊢
          simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr hu_i1
          have hy : r 1 - u 1 = (getLine Ls i₁).slope * (r 0 - u 0) := by linarith
          linear_combination hu_adj + ℓA.b * hy
        have hcoef_ne : ℓA.a + ℓA.b * (getLine Ls i₁).slope ≠ 0 := by
          intro hc0
          have hm0 := hlin e.midPt hmid_on; rw [hc0, zero_mul] at hm0
          rw [lineSat_iff_eval, hm0] at hmid_sat; split_ifs at hmid_sat <;> linarith
        have hprod : ℓA.eval e.midPt * ℓA.eval v < 0 := by
          rw [hlin e.midPt hmid_on, hlin v hv1]
          have hsq : 0 < (ℓA.a + ℓA.b * (getLine Ls i₁).slope) ^ 2 := sq_pos_of_ne_zero hcoef_ne
          nlinarith
        rw [lineSat_iff_eval] at hmid_sat; rw [lineSatClosed_iff_eval] at hv_sat
        split_ifs at hmid_sat hv_sat <;> nlinarith
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hh
      have hlen2 : 2 ≤ (D.faces[f]!).length := face_cyc_length_ge_two hfv
      -- Either `e.origPt 0` is strictly between `e.midPt 0` and `v 0`, or `e.dstPt 0` is!
      have hge : 0 ≤ (e.origPt 0 - v 0) * (e.dstPt 0 - v 0) := not_lt.1 hbet
      by_cases horig_bet : (e.midPt 0 - e.origPt 0) * (v 0 - e.origPt 0) < 0
      · set pIdx := (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length
        have hpIdx : pIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
        set hP := (D.faces[f]!)[pIdx]
        have hPm : hP ∈ D.faces[f]! := List.getElem_mem hpIdx
        have hstep : (pIdx + 1) % (D.faces[f]!).length = idx := by
          dsimp only [pIdx]
          by_cases hz : idx = 0
          · subst hz
            have hlt : (D.faces[f]!).length - 1 < (D.faces[f]!).length := by omega
            rw [zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_self]
          · have h1 : idx + (D.faces[f]!).length - 1 = (D.faces[f]!).length + (idx - 1) := by omega
            have hlt1 : idx - 1 < (D.faces[f]!).length := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1, Nat.sub_add_cancel (by omega),
              Nat.mod_eq_of_lt hidx]
        have hdst : (D.hedges[hP]!).dstPt = e.origPt := by
          have hc := hfv.cyc_chain pIdx hpIdx
          rw [hstep, getElem!_pos _ idx hidx, hget] at hc; exact hc
        have hpne : pIdx ≠ idx := by
          intro h1; have hst' : (idx + 1) % (D.faces[f]!).length = idx := h1 ▸ hstep
          by_cases hlt : idx + 1 < (D.faces[f]!).length
          · rw [Nat.mod_eq_of_lt hlt] at hst'; omega
          · have hlen_eq : idx + 1 = (D.faces[f]!).length := by omega
            rw [hlen_eq, Nat.mod_self] at hst'; omega
        have hsu_ne : (D.hedges[hP]!).supp ≠ .arrLine i₁ := fun h1 ↦ by
          have hget_su : (D.hedges[(D.faces[f]!)[idx]]!).supp = .arrLine i₁ := by
            rw [hget]; exact hsu
          exact hpne ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1
            (by simp only [List.getElem_map]; exact h1.trans hget_su.symm :
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[pIdx]'(by simp [hpIdx]) =
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simp [hidx])))
        exact hadj_contra e.origPt hP hPm hsu_ne (hdst ▸ (hfv.edge_geom hP hPm).2.2.1) hO_on
          horig_bet
      · have hdst_bet : (e.midPt 0 - e.dstPt 0) * (v 0 - e.dstPt 0) < 0 := by
          rw [hmid_x] at horig_bet ⊢
          exact mid_between_endpoint_contra (e.origPt 0) (e.dstPt 0) (v 0) hne_x hv_ne_ox hv_ne_dx
            hge horig_bet
        set nIdx := (idx + 1) % (D.faces[f]!).length
        have hnIdx : nIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
        set hN := (D.faces[f]!)[nIdx]
        have hNm : hN ∈ D.faces[f]! := List.getElem_mem hnIdx
        have horig : (D.hedges[hN]!).origPt = e.dstPt := by
          have hc := hfv.cyc_chain idx hidx
          rw [getElem!_pos _ nIdx hnIdx, hget] at hc; exact hc.symm
        have hnne : nIdx ≠ idx := by
          intro h1; dsimp only [nIdx] at h1
          by_cases hlt : idx + 1 < (D.faces[f]!).length
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · have hlen_eq : idx + 1 = (D.faces[f]!).length := by omega
            rw [hlen_eq, Nat.mod_self] at h1; omega
        have hsu_ne : (D.hedges[hN]!).supp ≠ .arrLine i₁ := fun h1 ↦ by
          have hget_su : (D.hedges[(D.faces[f]!)[idx]]!).supp = .arrLine i₁ := by
            rw [hget]; exact hsu
          exact hnne ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1
            (by simp only [List.getElem_map]; exact h1.trans hget_su.symm :
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[nIdx]'(by simp [hnIdx]) =
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simp [hidx])))
        exact hadj_contra e.dstPt hN hNm hsu_ne (horig ▸ (hfv.edge_geom hN hNm).2.1) hD_on
          hdst_bet
  rcases hor_end with hEq | hEq
  · have hox : (D.hedges[h]!).origX = v 0 := by
      have h1 := congrArg (fun p : Pt ↦ p 0) hEq.symm; simpa [HalfEdge.origPt_eq] using h1
    have hoy : (D.hedges[h]!).origY = v 1 := by
      have h1 := congrArg (fun p : Pt ↦ p 1) hEq.symm; simpa [HalfEdge.origPt_eq] using h1
    exact ⟨h, ⟨f, hf, hh, hox ▸ hvx, hoy ▸ hvy⟩, hEq.symm⟩
  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hh
    have hlen : 0 < (D.faces[f]!).length := by
      have := face_cyc_length_ge_two hfv; omega
    set nIdx := (idx + 1) % (D.faces[f]!).length
    have hnIdx : nIdx < (D.faces[f]!).length := Nat.mod_lt _ hlen
    set hN := (D.faces[f]!)[nIdx]
    have hNm : hN ∈ D.faces[f]! := List.getElem_mem hnIdx
    have horig : (D.hedges[hN]!).origPt = v := by
      have hc := hfv.cyc_chain idx hidx
      rw [getElem!_pos _ nIdx hnIdx, hget] at hc; exact hc.symm.trans hEq.symm
    have hox : (D.hedges[hN]!).origX = v 0 := by
      have h1 := congrArg (fun p : Pt ↦ p 0) horig; simpa [HalfEdge.origPt_eq] using h1
    have hoy : (D.hedges[hN]!).origY = v 1 := by
      have h1 := congrArg (fun p : Pt ↦ p 1) horig; simpa [HalfEdge.origPt_eq] using h1
    exact ⟨hN, ⟨f, hf, hNm, hox ▸ hvx, hoy ▸ hvy⟩, horig⟩

end Papers.arxiv_2604_23330

end
