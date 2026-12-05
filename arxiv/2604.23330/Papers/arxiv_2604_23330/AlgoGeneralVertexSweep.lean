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

public import Papers.arxiv_2604_23330.AlgoGeneralVertex

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Setting Amortized `O(n²)` 0D Interior Vertex Sweep

Implements `scanVertexUsersM`, `walkVertexStarM`, and `emitVerticesM`, and proves exact closed and
mixed double-wedge counts at every interior arrangement vertex in amortized `O(n²)` geometric
operations via the `StarClosed` invariant and `unvisPot` potential function.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

private def getWedgeData {R : Type} [Inhabited R] (DwArr : Array (DoubleWedgeData R)) (w : ℕ) :
    DoubleWedgeData R :=
  DwArr.getD w ⟨default, default, default, default, .bowtie⟩

private theorem getWedgeData_toArray {Dw : List DoubleWedge} {w : ℕ} (hw : w < Dw.length) :
    getWedgeData (Dw.map DoubleWedge.toData).toArray w = (Dw[w]).toData := by
  simp [getWedgeData, Array.getD, hw]

/-- Scan incident users `us` of one line passing through vertex `v`, deduplicating wedges via
`seen[w] == stamp` and evaluating each newly seen wedge at `(qx, qy)` (`∈ cellOpen f`). -/
def scanVertexUsersM {R : Type} [Inhabited R] (DwArr : Array (DoubleWedgeData R))
    (qx qy : R) (stamp : ℕ) :
    List (WedgeLineUser R) → Array ℕ → ℕ → ℕ → ℕ →
      GeomM R (Array ℕ × ℕ × ℕ × ℕ)
  | [], seen, bA, hA, hS => pure (seen, bA, hA, hS)
  | u :: rest, seen, bA, hA, hS => do
    gTick
    let w := u.wedgeIdx
    if seen[w]! == stamp then
      scanVertexUsersM DwArr qx qy stamp rest seen bA hA hS
    else
      let seen' := seen.set! w stamp
      let d := getWedgeData DwArr w
      let inF ← evalWedgeClosedM d qx qy
      match d.kind with
      | .bowtie =>
        if inF then scanVertexUsersM DwArr qx qy stamp rest seen' bA hA hS
        else scanVertexUsersM DwArr qx qy stamp rest seen' (bA + 1) hA hS
      | .hourglass =>
        if inF then scanVertexUsersM DwArr qx qy stamp rest seen' bA hA (hS + 1)
        else scanVertexUsersM DwArr qx qy stamp rest seen' bA (hA + 1) hS

/-- Walk the vertex star starting at `cur`, marking visited half-edges and accumulating
`(bA, hA, hS)` over all distinct wedges incident to `v`. -/
def walkVertexStarM {R : Type} [Inhabited R] (DwArr : Array (DoubleWedgeData R))
    (D : LineArrDCEL R) (users : Array (List (WedgeLineUser R))) (prevHedge : Array ℕ)
    (qx qy : R) (stamp : ℕ) :
    ℕ → ℕ → Array Bool → Array ℕ → ℕ → ℕ → ℕ →
      GeomM R (Array Bool × Array ℕ × ℕ × ℕ × ℕ)
  | 0, _, vis, seen, bA, hA, hS => pure (vis, seen, bA, hA, hS)
  | fuel + 1, cur, vis, seen, bA, hA, hS => do
    gTick
    if vis[cur]! then
      pure (vis, seen, bA, hA, hS)
    else
      let vis1 := vis.set! cur true
      let e := D.hedges[cur]!
      match e.supp with
      | .arrLine i =>
        let (seen1, bA1, hA1, hS1) ← scanVertexUsersM DwArr qx qy stamp users[i]! seen bA hA hS
        let nxt := starNext D prevHedge cur
        walkVertexStarM DwArr D users prevHedge qx qy stamp fuel nxt vis1 seen1 bA1 hA1 hS1
      | _ => pure (vis1, seen, bA, hA, hS)

private def emitFaceVerticesM {R : Type} [Inhabited R] (DwArr : Array (DoubleWedgeData R))
    (D : LineArrDCEL R) (users : Array (List (WedgeLineUser R))) (prevHedge : Array ℕ)
    (facePt : Array (R × R)) (bowArr hourArr : Array ℕ) (b h bMix hMix f : ℕ) :
    List ℕ → Array Bool → Array ℕ → ℕ → PlanarRegionData R → Bool →
      GeomM R (Array Bool × Array ℕ × ℕ × PlanarRegionData R × Bool)
  | [], vis, seen, stamp, acc, mixHit => pure (vis, seen, stamp, acc, mixHit)
  | he :: rest, vis, seen, stamp, acc, mixHit => do
    gTick
    if vis[he]! then
      emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f rest
        vis seen stamp acc mixHit
    else
      let e := D.hedges[he]!
      let isIn ← isInteriorPtM D.xm D.ym e.origX e.origY
      if !isIn then
        emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f rest
          (vis.set! he true) seen stamp acc mixHit
      else
        let (qx, qy) := facePt[f]!
        let (vis1, seen1, bA, hA, hS) ←
          walkVertexStarM DwArr D users prevHedge qx qy stamp (D.hedges.size + 1) he vis seen 0 0 0
        let bF := bowArr[f]!
        let hF := hourArr[f]!
        let mix1 := mixHit || (decide (bF + bA ≥ bMix) && decide (hF - hS ≥ hMix))
        if bF + bA ≥ b && hF + hA ≥ h then
          let reg ← pointToRegionM e.origX e.origY
          emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f rest
            vis1 seen1 (stamp + 1) (reg :: acc) mix1
        else
          emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f rest
            vis1 seen1 (stamp + 1) acc mix1

private def emitVerticesLoopM {R : Type} [Inhabited R] (DwArr : Array (DoubleWedgeData R))
    (D : LineArrDCEL R) (users : Array (List (WedgeLineUser R))) (prevHedge : Array ℕ)
    (facePt : Array (R × R)) (bowArr hourArr : Array ℕ) (b h bMix hMix : ℕ) :
    List ℕ → Array Bool → Array ℕ → ℕ → PlanarRegionData R → Bool →
      GeomM R (PlanarRegionData R × Bool)
  | [], _, _, _, acc, mixHit => pure (acc, mixHit)
  | f :: rest, vis, seen, stamp, acc, mixHit => do
    gTick
    let (vis1, seen1, stamp1, acc1, mix1) ←
      emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f
        D.faces[f]! vis seen stamp acc mixHit
    emitVerticesLoopM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix rest
      vis1 seen1 stamp1 acc1 mix1

/-- Full `O(n²)` 0D interior vertex pass: emits all interior arrangement vertices meeting closed
`(b, h)` and reports whether any interior vertex meets mixed `(bMix, hMix)`. -/
def emitVerticesM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R))
    (D : LineArrDCEL R) (users : Array (List (WedgeLineUser R)))
    (bowArr hourArr : Array ℕ) (b h bMix hMix : ℕ) :
    GeomM R (PlanarRegionData R × Bool) := do
  let prevHedge ← buildPrevHedgeM D
  let facePt ← buildFacePtsM D
  let DwArr := Dw.toArray
  let vis0 := Array.replicate D.hedges.size false
  let seen0 := Array.replicate DwArr.size 0
  emitVerticesLoopM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix
    (List.range D.faces.size) vis0 seen0 1 [] false

/-! ### Correctness & amortized `O(n²)` query-count proofs -/

private def hedgeVtxCost (D : LineArrDCEL ℝ) (users : Array (List (WedgeLineUser ℝ))) (h : ℕ) :
    ℕ :=
  match (D.hedges[h]!).supp with
  | .arrLine i => 14 * (users[i]!).length + 1
  | _ => 1

private def liveEdges (D : LineArrDCEL ℝ) : List ℕ :=
  (List.range D.faces.size).flatMap fun f ↦ D.faces[f]!

private def unvisPot (D : LineArrDCEL ℝ) (users : Array (List (WedgeLineUser ℝ)))
    (vis : Array Bool) : ℕ :=
  ((liveEdges D).map fun h ↦ if vis[h]! then 0 else hedgeVtxCost D users h).sum

private theorem liveEdges_nodup {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    (liveEdges D).Nodup := by
  rw [liveEdges, List.nodup_flatMap]
  refine ⟨fun f hf ↦ List.Nodup.of_map (fun h ↦ (D.hedges[h]!).supp)
      (hV.face_valid f (List.mem_range.1 hf)).supp_nodup, ?_⟩
  refine List.nodup_range.imp_of_mem ?_
  intro f₁ f₂ hf₁ hf₂ hne h h1 h2
  have he1 := ((hV.face_valid f₁ (List.mem_range.1 hf₁)).hedges_valid h h1).2
  have he2 := ((hV.face_valid f₂ (List.mem_range.1 hf₂)).hedges_valid h h2).2
  exact hne (he1.symm.trans he2)

private theorem mem_liveEdges_iff {D : LineArrDCEL ℝ} (h : ℕ) :
    h ∈ liveEdges D ↔ ∃ f < D.faces.size, h ∈ D.faces[f]! := by
  simp [liveEdges]

private theorem unvisPot_set_true_eq {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    (users : Array (List (WedgeLineUser ℝ))) (vis : Array Bool) (hsz : vis.size = D.hedges.size)
    {h : ℕ} (hh : h ∈ liveEdges D) (hfalse : vis[h]! = false) :
    unvisPot D users (vis.set! h true) + hedgeVtxCost D users h = unvisPot D users vis := by
  have hlt : h < D.hedges.size := by
    obtain ⟨f, hf, hmem⟩ := (mem_liveEdges_iff h).1 hh
    exact ((hV.face_valid f hf).hedges_valid h hmem).1
  have haux : ∀ L : List ℕ, L.Nodup → h ∈ L →
      (L.map fun x ↦ if (vis.set! h true)[x]! then 0 else hedgeVtxCost D users x).sum +
        hedgeVtxCost D users h =
      (L.map fun x ↦ if vis[x]! then 0 else hedgeVtxCost D users x).sum := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro hnd hm
      have ⟨ha_not, has_nd⟩ := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hm with rfl | hmem
      · rw [array_getElem!_set!_self vis (hsz ▸ hlt) true, hfalse]
        simp only [↓reduceIte, Bool.false_eq_true, zero_add]
        have hrest : (as.map fun x ↦ if (vis.set! h true)[x]! then 0 else hedgeVtxCost D users x) =
            as.map fun x ↦ if vis[x]! then 0 else hedgeVtxCost D users x := by
          refine List.map_congr_left fun x hx ↦ ?_
          have hne : x ≠ h := fun h1 ↦ ha_not (h1 ▸ hx)
          rw [array_getElem!_set!_ne vis hne true]
        rw [hrest]; omega
      · have hne : a ≠ h := fun h1 ↦ ha_not (h1 ▸ hmem)
        rw [array_getElem!_set!_ne vis hne true]
        have := ih has_nd hmem; omega
  exact haux (liveEdges D) (liveEdges_nodup hV) hh

private theorem unvisPot_set_true_le {D : LineArrDCEL ℝ}
    (users : Array (List (WedgeLineUser ℝ))) (vis : Array Bool) (h : ℕ) :
    unvisPot D users (vis.set! h true) ≤ unvisPot D users vis := by
  have haux : ∀ L : List ℕ,
      (L.map fun x ↦ if (vis.set! h true)[x]! then 0 else hedgeVtxCost D users x).sum ≤
      (L.map fun x ↦ if vis[x]! then 0 else hedgeVtxCost D users x).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hah : a = h
      · subst hah
        by_cases hlt : a < vis.size
        · rw [array_getElem!_set!_self vis hlt true]
          simp only [↓reduceIte, zero_add]; omega
        · have : (vis.set! a true)[a]! = vis[a]! := by simp [Array.set!, hlt]
          rw [this]; omega
      · rw [array_getElem!_set!_ne vis hah true]; omega
  exact haux (liveEdges D)

private theorem unvisPot_false_le {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) :
    unvisPot D users (Array.replicate D.hedges.size false) ≤
      24 * (Ls.length + 4) ^ 2 + 56 * (Ls.length + 3) * Dw.length := by
  have hpt : ∀ x, hedgeVtxCost D users x ≤ 2 * edgeScanCost D users x := by
    intro x; simp only [hedgeVtxCost]
    cases hs : (D.hedges[x]!).supp with
    | arrLine i => rw [edgeScanCost_of_arrLine hs]; dsimp only; omega
    | boxLeft | boxRight | boxBottom | boxTop =>
      rw [edgeScanCost_of_box (by rw [hs]; rfl)]; dsimp only; omega
  have hsum : unvisPot D users (Array.replicate D.hedges.size false) ≤
      2 * ((List.range D.faces.size).map fun f ↦
        ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := by
    have hfalse : ∀ x : ℕ, (Array.replicate D.hedges.size false)[x]! = false := fun x ↦ by
      by_cases hx : x < D.hedges.size
      · rw [getElem!_pos _ x (by simp [hx])]; simp
      · rw [getElem!_neg _ x (by simp [hx])]; rfl
    have h1 : unvisPot D users (Array.replicate D.hedges.size false) =
        ((List.range D.faces.size).map fun f ↦
          ((D.faces[f]!).map (hedgeVtxCost D users)).sum).sum := by
      have hflat : ∀ (L : List ℕ) (g : ℕ → List ℕ) (c : ℕ → ℕ),
          ((L.flatMap g).map c).sum = (L.map fun x ↦ ((g x).map c).sum).sum := fun L g c ↦ by
        induction L with | nil => simp | cons a as ih => simp [List.map_append, List.sum_append, ih]
      simp only [unvisPot, liveEdges, hfalse, Bool.false_eq_true, ↓reduceIte]; exact hflat _ _ _
    rw [h1]
    have hL : ∀ L : List ℕ,
        (L.map (hedgeVtxCost D users)).sum ≤ 2 * (L.map (edgeScanCost D users)).sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons]; have := hpt a; omega
    have haux : ∀ fs : List ℕ,
        (fs.map fun f ↦ ((D.faces[f]!).map (hedgeVtxCost D users)).sum).sum ≤
        2 * (fs.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := fun fs ↦ by
      induction fs with
      | nil => simp
      | cons f rest ih =>
        simp only [List.map_cons, List.sum_cons]; have := hL D.faces[f]!; omega
    exact haux (List.range D.faces.size)
  have hscan := sum_all_edgeScanCost_le hD hV (List.range D.faces.size) List.nodup_range
    fun f hf ↦ List.mem_range.1 hf
  have h56 : 2 * (28 * (Ls.length + 3) * Dw.length) = 56 * (Ls.length + 3) * Dw.length := by ring
  omega

/-- Specification of `scanVertexUsersM`: tracks the `Finset` of stamped wedge indices `S`, exact
incremental `(bA, hA, hS)` counts, `seen` bounds, and `≤ 14 * us.length` queries. -/
private theorem eval_scanVertexUsersM (Dw : List DoubleWedge) (qx qy : ℝ) (stamp : ℕ) :
    ∀ (us : List (WedgeLineUser ℝ)), (∀ u ∈ us, u.wedgeIdx < Dw.length) →
    ∀ (seen : Array ℕ) (S : Finset ℕ) (bA hA hS : ℕ),
      seen.size = Dw.length →
      (∀ w < Dw.length, seen[w]! ≤ stamp) →
      (∀ w, w ∈ S ↔ w < Dw.length ∧ seen[w]! = stamp) →
      let DwArr := (Dw.map DoubleWedge.toData).toArray
      let res := (scanVertexUsersM DwArr qx qy stamp us seen bA hA hS).eval realGeomOracle
      let newW := (us.map WedgeLineUser.wedgeIdx).toFinset \ S
      res.1.size = Dw.length ∧
      (∀ w < Dw.length, res.1[w]! ≤ stamp) ∧
      (∀ w, w ∈ S ∪ (us.map WedgeLineUser.wedgeIdx).toFinset ↔
        w < Dw.length ∧ res.1[w]! = stamp) ∧
      res.2.1 = bA + (@Finset.filter _ (fun w ↦ ∃ hw : w < Dw.length,
        (Dw[w]).kind = WedgeKind.bowtie ∧ mkPt qx qy ∉ (Dw[w]).toSet)
        (fun _ ↦ Classical.propDecidable _) newW).card ∧
      res.2.2.1 = hA + (@Finset.filter _ (fun w ↦ ∃ hw : w < Dw.length,
        (Dw[w]).kind = WedgeKind.hourglass ∧ mkPt qx qy ∉ (Dw[w]).toSet)
        (fun _ ↦ Classical.propDecidable _) newW).card ∧
      res.2.2.2 = hS + (@Finset.filter _ (fun w ↦ ∃ hw : w < Dw.length,
        (Dw[w]).kind = WedgeKind.hourglass ∧ mkPt qx qy ∈ (Dw[w]).toSet)
        (fun _ ↦ Classical.propDecidable _) newW).card ∧
      (scanVertexUsersM DwArr qx qy stamp us seen bA hA hS).countQueries realGeomOracle ≤
        14 * us.length := by
  classical
  intro us
  induction us with
  | nil =>
    intro _ seen S bA hA hS hsz hle hSiff
    simp only [scanVertexUsersM, eval_pure, countQueries_pure, List.map_nil, List.toFinset_nil,
      Finset.union_empty, List.length_nil]
    refine ⟨hsz, hle, hSiff, ?_, ?_, ?_, le_rfl⟩ <;> simp
  | cons u rest ih =>
    intro hlt seen S bA hA hS hsz hle hSiff
    have hu_lt : u.wedgeIdx < Dw.length := hlt u List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x.wedgeIdx < Dw.length :=
      fun x hx ↦ hlt x (List.mem_cons_of_mem u hx)
    simp only [scanVertexUsersM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
    by_cases hseen : seen[u.wedgeIdx]! = stamp
    · have hbeq : (seen[u.wedgeIdx]! == stamp) = true := by simp [hseen]
      simp only [hbeq, ↓reduceIte]
      have hu_in_S : u.wedgeIdx ∈ S := (hSiff u.wedgeIdx).2 ⟨hu_lt, hseen⟩
      have hunion : S ∪ ((u :: rest).map WedgeLineUser.wedgeIdx).toFinset =
          S ∪ (rest.map WedgeLineUser.wedgeIdx).toFinset := by
        ext x; simp only [Finset.mem_union, List.map_cons, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro (h1 | rfl | h2)
          · exact Or.inl h1
          · exact Or.inl hu_in_S
          · exact Or.inr h2
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
      have hsdiff : ((u :: rest).map WedgeLineUser.wedgeIdx).toFinset \ S =
          (rest.map WedgeLineUser.wedgeIdx).toFinset \ S := by
        ext x; simp only [Finset.mem_sdiff, List.map_cons, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h1, hnot⟩
          · exact absurd hu_in_S hnot
          · exact ⟨h1, hnot⟩
        · rintro ⟨h1, hnot⟩; exact ⟨Or.inr h1, hnot⟩
      obtain ⟨r1, r2, r3, r4, r5, r6, rq⟩ := ih hrest_lt seen S bA hA hS hsz hle hSiff
      rw [hunion, hsdiff]
      exact ⟨r1, r2, r3, r4, r5, r6, by omega⟩
    · have hbeq : (seen[u.wedgeIdx]! == stamp) = false := by simp [hseen]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind,
        getWedgeData_toArray hu_lt]
      have hu_not_S : u.wedgeIdx ∉ S := fun hm ↦ hseen ((hSiff u.wedgeIdx).1 hm).2
      set seen' := seen.set! u.wedgeIdx stamp
      set S' := insert u.wedgeIdx S
      have hsz' : seen'.size = Dw.length := (array_size_set! _ _ _).trans hsz
      have hle' : ∀ w < Dw.length, seen'[w]! ≤ stamp := by
        intro w hw; by_cases hwu : w = u.wedgeIdx
        · subst hwu; rw [array_getElem!_set!_self seen (hsz ▸ hu_lt) stamp]
        · rw [array_getElem!_set!_ne seen hwu stamp]; exact hle w hw
      have hSiff' : ∀ w, w ∈ S' ↔ w < Dw.length ∧ seen'[w]! = stamp := by
        intro w; simp only [S', Finset.mem_insert]
        by_cases hwu : w = u.wedgeIdx
        · subst hwu; rw [array_getElem!_set!_self seen (hsz ▸ hu_lt) stamp]; simp [hu_lt]
        · rw [array_getElem!_set!_ne seen hwu stamp, hSiff w]; simp [hwu]
      have hunion : S ∪ ((u :: rest).map WedgeLineUser.wedgeIdx).toFinset =
          S' ∪ (rest.map WedgeLineUser.wedgeIdx).toFinset := by
        ext x; simp only [S', Finset.mem_union, Finset.mem_insert, List.map_cons,
          List.toFinset_cons]; tauto
      have hsdiff : ((u :: rest).map WedgeLineUser.wedgeIdx).toFinset \ S =
          insert u.wedgeIdx ((rest.map WedgeLineUser.wedgeIdx).toFinset \ S') := by
        ext x; simp only [S', Finset.mem_sdiff, Finset.mem_insert, List.map_cons,
          List.toFinset_cons]
        constructor
        · rintro ⟨rfl | h1, hnot⟩
          · exact Or.inl rfl
          · by_cases hxu : x = u.wedgeIdx
            · exact Or.inl hxu
            · exact Or.inr ⟨h1, by push Not; exact ⟨hxu, hnot⟩⟩
        · rintro (rfl | ⟨h1, hnot⟩)
          · exact ⟨Or.inl rfl, hu_not_S⟩
          · push Not at hnot; exact ⟨Or.inr h1, hnot.2⟩
      have hu_not_new : u.wedgeIdx ∉ (rest.map WedgeLineUser.wedgeIdx).toFinset \ S' := by
        simp [S']
      have hqW := countQueries_evalWedgeClosedM_le (Dw[u.wedgeIdx]).toData qx qy
      have hit_iff := eval_evalWedgeClosedM Dw[u.wedgeIdx] qx qy
      have hcard_ins : ∀ (P : ℕ → Prop) [DecidablePred P],
          ((insert u.wedgeIdx ((rest.map WedgeLineUser.wedgeIdx).toFinset \ S')).filter P).card =
            (if P u.wedgeIdx then 1 else 0) +
            (((rest.map WedgeLineUser.wedgeIdx).toFinset \ S').filter P).card := by
        intro P _
        rw [Finset.filter_insert]
        by_cases hP : P u.wedgeIdx
        · simp only [hP, ↓reduceIte, Finset.card_insert_of_notMem
            (fun hm ↦ hu_not_new (Finset.mem_filter.1 hm).1)]; omega
        · simp [hP]
      cases hk : (Dw[u.wedgeIdx]).kind with
      | bowtie =>
        have hdk : (Dw[u.wedgeIdx]).toData.kind = .bowtie := hk
        rw [hdk]; dsimp only
        by_cases hin : (evalWedgeClosedM (Dw[u.wedgeIdx]).toData qx qy).eval realGeomOracle = true
        · simp only [hin, ↓reduceIte]
          have hmem : mkPt qx qy ∈ (Dw[u.wedgeIdx]).toSet := hit_iff.1 hin
          obtain ⟨r1, r2, r3, r4, r5, r6, rq⟩ := ih hrest_lt seen' S' bA hA hS hsz' hle' hSiff'
          rw [hunion, hsdiff, hcard_ins, hcard_ins, hcard_ins]
          have hc1 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .bowtie ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, _, hn⟩; exact hn hmem
          have hc2 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, h1, _⟩; rw [hk] at h1; cases h1
          have hc3 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, h1, _⟩; rw [hk] at h1; cases h1
          simp only [hc1, hc2, hc3, ↓reduceIte, zero_add]
          exact ⟨r1, r2, r3, r4, r5, r6, by omega⟩
        · have hinf :
              (evalWedgeClosedM (Dw[u.wedgeIdx]).toData qx qy).eval realGeomOracle = false :=
            Bool.eq_false_iff.2 hin
          simp only [hinf, Bool.false_eq_true, ↓reduceIte]
          have hnmem : mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := fun h1 ↦ hin (hit_iff.2 h1)
          obtain ⟨r1, r2, r3, r4, r5, r6, rq⟩ :=
            ih hrest_lt seen' S' (bA + 1) hA hS hsz' hle' hSiff'
          rw [hunion, hsdiff, hcard_ins, hcard_ins, hcard_ins]
          have hc1 : ∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .bowtie ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet :=
            ⟨hu_lt, hk, hnmem⟩
          have hc2 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, h1, _⟩; rw [hk] at h1; cases h1
          have hc3 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, h1, _⟩; rw [hk] at h1; cases h1
          simp only [hc1, hc2, hc3, ↓reduceIte, zero_add]
          exact ⟨r1, r2, r3, by omega, r5, r6, by omega⟩
      | hourglass =>
        have hdk : (Dw[u.wedgeIdx]).toData.kind = .hourglass := hk
        rw [hdk]; dsimp only
        by_cases hin : (evalWedgeClosedM (Dw[u.wedgeIdx]).toData qx qy).eval realGeomOracle = true
        · simp only [hin, ↓reduceIte]
          have hmem : mkPt qx qy ∈ (Dw[u.wedgeIdx]).toSet := hit_iff.1 hin
          obtain ⟨r1, r2, r3, r4, r5, r6, rq⟩ :=
            ih hrest_lt seen' S' bA hA (hS + 1) hsz' hle' hSiff'
          rw [hunion, hsdiff, hcard_ins, hcard_ins, hcard_ins]
          have hc1 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .bowtie ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, h1, _⟩; rw [hk] at h1; cases h1
          have hc2 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, _, hn⟩; exact hn hmem
          have hc3 : ∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[u.wedgeIdx]).toSet :=
            ⟨hu_lt, hk, hmem⟩
          simp only [hc1, hc2, hc3, ↓reduceIte, zero_add]
          exact ⟨r1, r2, r3, r4, r5, by omega, by omega⟩
        · have hinf :
              (evalWedgeClosedM (Dw[u.wedgeIdx]).toData qx qy).eval realGeomOracle = false :=
            Bool.eq_false_iff.2 hin
          simp only [hinf, Bool.false_eq_true, ↓reduceIte]
          have hnmem : mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := fun h1 ↦ hin (hit_iff.2 h1)
          obtain ⟨r1, r2, r3, r4, r5, r6, rq⟩ :=
            ih hrest_lt seen' S' bA (hA + 1) hS hsz' hle' hSiff'
          rw [hunion, hsdiff, hcard_ins, hcard_ins, hcard_ins]
          have hc1 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .bowtie ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, h1, _⟩; rw [hk] at h1; cases h1
          have hc2 : ∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∉ (Dw[u.wedgeIdx]).toSet :=
            ⟨hu_lt, hk, hnmem⟩
          have hc3 : ¬∃ hw : u.wedgeIdx < Dw.length,
              (Dw[u.wedgeIdx]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[u.wedgeIdx]).toSet := by
            rintro ⟨_, _, h1⟩; exact hnmem h1
          simp only [hc1, hc2, hc3, ↓reduceIte, zero_add]
          exact ⟨r1, r2, r3, r4, by omega, r6, by omega⟩

/-- `StarClosed` invariant on `vis`: if an interior live half-edge is marked visited, so is its
`starNext` successor. -/
private def StarClosed (D : LineArrDCEL ℝ) (prevHedge : Array ℕ) (vis : Array Bool) : Prop :=
  ∀ h, IsInteriorLive D h → vis[h]! = true → vis[starNext D prevHedge h]! = true

/-- Walking the full star orbit of an unvisited interior live half-edge `h₀` marks the entire
orbit visited, preserves `StarClosed`, computes exact `(bA, hA, hS)` for `v = h₀.origPt` relative
to `qF = mkPt qx qy`, and satisfies the `unvisPot` potential bound! -/
private theorem eval_walkVertexStarM_orbit {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {prevHedge : Array ℕ}
    (hprev : ∀ f, f < D.faces.size → ∀ idx (hi : idx < (D.faces[f]!).length),
      prevHedge[(D.faces[f]!)[idx]]! =
        (D.faces[f]!)[(idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length]!)
    {f : ℕ} (hf : f < D.faces.size) {h₀ : ℕ} (hh₀ : h₀ ∈ D.faces[f]!)
    (hInt : |(D.hedges[h₀]!).origX| < D.xm ∧ |(D.hedges[h₀]!).origY| < D.ym)
    {qx qy : ℝ} (hqF : cellOpen Ls Ls.length D.xm D.ym (faceSign f) (mkPt qx qy))
    {vis : Array Bool} (hvis_sz : vis.size = D.hedges.size)
    (hclosed : StarClosed D prevHedge vis) (hunvis : vis[h₀]! = false)
    {seen : Array ℕ} {stamp : ℕ} (hseen_sz : seen.size = Dw.length)
    (hseen_lt : ∀ w < Dw.length, seen[w]! < stamp) :
    let DwArr := (Dw.map DoubleWedge.toData).toArray
    let res := (walkVertexStarM DwArr D users prevHedge qx qy stamp (D.hedges.size + 1) h₀
      vis seen 0 0 0).eval realGeomOracle
    let v := (D.hedges[h₀]!).origPt
    res.1.size = D.hedges.size ∧
    (∀ x : ℕ, vis[x]! = true → res.1[x]! = true) ∧
    StarClosed D prevHedge res.1 ∧
    res.2.1.size = Dw.length ∧
    (∀ w < Dw.length, res.2.1[w]! ≤ stamp) ∧
    pointBowCountClosed Dw v = exactBowCount Dw D f + res.2.2.1 ∧
    pointHourCountClosed Dw v = exactHourCount Dw D f + res.2.2.2.1 ∧
    pointHourCountOpen Dw v = exactHourCount Dw D f - res.2.2.2.2 ∧
    (walkVertexStarM DwArr D users prevHedge qx qy stamp (D.hedges.size + 1) h₀
      vis seen 0 0 0).countQueries realGeomOracle + unvisPot D users res.1 ≤
      1 + unvisPot D users vis := by
  classical
  let Φ := starNext D prevHedge
  have hlive0 : IsInteriorLive D h₀ := ⟨f, hf, hh₀, hInt.1, hInt.2⟩
  obtain ⟨period, hper1, hper_le, hper_eq, hnd, hlive_all, hhits⟩ :=
    vertexStar_hits_all_lines hV hprev hlive0
  -- Because `StarClosed vis` and `vis[h₀]! = false`, every `t < period` is unvisited.
  have hall_unvis : ∀ t, t < period → vis[Φ^[t] h₀]! = false := by
    intro t ht
    by_contra hne
    have htrue : vis[Φ^[t] h₀]! = true := Bool.eq_true_of_not_eq_false hne
    have hstep : ∀ k, vis[Φ^[t + k] h₀]! = true := by
      intro k
      induction k with
      | zero => simpa using htrue
      | succ m ih =>
        have : Φ^[t + (m + 1)] h₀ = Φ (Φ^[t + m] h₀) := by
          rw [show t + (m + 1) = (t + m) + 1 by omega, Function.iterate_succ_apply']
        rw [this]
        have hlive_tm : IsInteriorLive D (Φ^[t + m] h₀) := by
          have haux : ∀ n, IsInteriorLive D (Φ^[n] h₀) := by
            intro n; induction n with
            | zero => exact hlive0
            | succ r ihr => rw [Function.iterate_succ_apply']; exact (starNext_spec hV hprev ihr).1
          exact haux (t + m)
        exact hclosed _ hlive_tm ih
    have h0t : vis[h₀]! = true := by
      have := hstep (period - t)
      rw [Nat.add_sub_cancel' ht.le, hper_eq] at this; exact this
    rw [hunvis] at h0t; cases h0t
  -- Induction over remaining orbit steps `rem ≤ period` starting at `period - rem`.
  have horb_step : ∀ (rem : ℕ) (hrem : rem ≤ period) (fuel : ℕ) (hfuel : rem < fuel)
      (vis' : Array Bool) (seen' : Array ℕ) (S : Finset ℕ) (bA hA hS : ℕ),
      vis'.size = D.hedges.size →
      (∀ t < period - rem, vis'[Φ^[t] h₀]! = true) →
      (∀ t, period - rem ≤ t → t < period → vis'[Φ^[t] h₀]! = false) →
      (∀ x, (∀ t < period, x ≠ Φ^[t] h₀) → vis'[x]! = vis[x]!) →
      seen'.size = Dw.length →
      (∀ w < Dw.length, seen'[w]! ≤ stamp) →
      (∀ w, w ∈ S ↔ w < Dw.length ∧ seen'[w]! = stamp) →
      let DwArr := (Dw.map DoubleWedge.toData).toArray
      let res := (walkVertexStarM DwArr D users prevHedge qx qy stamp fuel
        (Φ^[period - rem] h₀) vis' seen' bA hA hS).eval realGeomOracle
      let remW : Finset ℕ :=
        ((List.range rem).flatMap fun k ↦
          match (D.hedges[Φ^[period - rem + k] h₀]!).supp with
          | .arrLine i => (users[i]!).map WedgeLineUser.wedgeIdx
          | _ => []).toFinset
      res.1.size = D.hedges.size ∧
      (∀ t < period, res.1[Φ^[t] h₀]! = true) ∧
      (∀ x, (∀ t < period, x ≠ Φ^[t] h₀) → res.1[x]! = vis[x]!) ∧
      res.2.1.size = Dw.length ∧
      (∀ w < Dw.length, res.2.1[w]! ≤ stamp) ∧
      (∀ w, w ∈ S ∪ remW ↔ w < Dw.length ∧ res.2.1[w]! = stamp) ∧
      res.2.2.1 = bA + ((remW \ S).filter fun w ↦ ∃ hw : w < Dw.length,
        (Dw[w]).kind = .bowtie ∧ mkPt qx qy ∉ (Dw[w]).toSet).card ∧
      res.2.2.2.1 = hA + ((remW \ S).filter fun w ↦ ∃ hw : w < Dw.length,
        (Dw[w]).kind = .hourglass ∧ mkPt qx qy ∉ (Dw[w]).toSet).card ∧
      res.2.2.2.2 = hS + ((remW \ S).filter fun w ↦ ∃ hw : w < Dw.length,
        (Dw[w]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[w]).toSet).card ∧
      (walkVertexStarM DwArr D users prevHedge qx qy stamp fuel
        (Φ^[period - rem] h₀) vis' seen' bA hA hS).countQueries realGeomOracle +
        unvisPot D users res.1 ≤ 1 + unvisPot D users vis' := by
    intro rem
    induction rem with
    | zero =>
      intro _ fuel hfuel vis' seen' S bA hA hS hsz' hall_t _ hoth hssz hsle hSiff
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have h0t : vis'[h₀]! = true := hall_t 0 (by omega)
      rw [Nat.sub_zero, show Φ^[period] h₀ = h₀ from hper_eq]
      simp only [walkVertexStarM, eval_bind, eval_pure, countQueries_bind,
        countQueries_gTick, countQueries_pure, h0t, ↓reduceIte, List.range_zero, List.flatMap_nil,
        List.toFinset_nil, Finset.union_empty]
      refine ⟨hsz', hall_t, hoth, hssz, hsle, hSiff, ?_, ?_, ?_, by omega⟩ <;> simp
    | succ r ih =>
      intro hrem fuel hfuel vis' seen' S bA hA hS hsz' hbef haft hoth hssz hsle hSiff
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      set t₀ := period - (r + 1)
      have ht₀ : t₀ < period := by omega
      have hf_cur : vis'[Φ^[t₀] h₀]! = false := haft t₀ le_rfl ht₀
      have hlive_cur := hlive_all t₀ ht₀
      obtain ⟨_, _, ⟨i, hi, hsu⟩, _, _⟩ := starNext_spec hV hprev hlive_cur
      change (D.hedges[Φ^[t₀] h₀]!).supp = .arrLine i at hsu
      have hcur_live : Φ^[t₀] h₀ ∈ liveEdges D := by
        obtain ⟨fC, hfC, hCm, _, _⟩ := hlive_cur
        exact (mem_liveEdges_iff _).2 ⟨fC, hfC, hCm⟩
      have hcur_lt : Φ^[t₀] h₀ < D.hedges.size := by
        obtain ⟨fC, hfC, hCm, _, _⟩ := hlive_cur
        exact ((hV.face_valid fC hfC).hedges_valid _ hCm).1
      have hu_lt : ∀ u ∈ users[i]!, u.wedgeIdx < Dw.length := fun u hu ↦
        ((hD.users_iff i hi u).1 hu).2.1
      obtain ⟨s1, s2, s3, s4, s5, s6, sq⟩ :=
        eval_scanVertexUsersM Dw qx qy stamp users[i]! hu_lt seen' S bA hA hS hssz hsle hSiff
      set sRes := (scanVertexUsersM (Dw.map DoubleWedge.toData).toArray qx qy stamp users[i]!
        seen' bA hA hS).eval realGeomOracle
      set vis1 := vis'.set! (Φ^[t₀] h₀) true
      set S1 := S ∪ (users[i]!.map WedgeLineUser.wedgeIdx).toFinset
      have hnext_eq : Φ (Φ^[t₀] h₀) = Φ^[period - r] h₀ := by
        rw [← Function.iterate_succ_apply' Φ t₀ h₀, Nat.succ_eq_add_one,
          show t₀ + 1 = period - r by omega]
      have hbef1 : ∀ t < period - r, vis1[Φ^[t] h₀]! = true := by
        intro t ht
        by_cases htt : t = t₀
        · subst htt; exact array_getElem!_set!_self vis' (hsz' ▸ hcur_lt) true
        · have hne : Φ^[t] h₀ ≠ Φ^[t₀] h₀ := by
            intro heq; apply htt
            exact (List.nodup_map_iff_inj_on List.nodup_range).1 hnd
              t (List.mem_range.2 (by omega)) t₀ (List.mem_range.2 ht₀) heq
          rw [array_getElem!_set!_ne vis' hne true]; exact hbef t (by omega)
      have haft1 : ∀ t, period - r ≤ t → t < period → vis1[Φ^[t] h₀]! = false := by
        intro t ht1 ht2
        have hne : Φ^[t] h₀ ≠ Φ^[t₀] h₀ := by
          intro heq
          have := (List.nodup_map_iff_inj_on List.nodup_range).1 hnd
            t (List.mem_range.2 ht2) t₀ (List.mem_range.2 ht₀) heq
          omega
        rw [array_getElem!_set!_ne vis' hne true]; exact haft t (by omega) ht2
      have hoth1 : ∀ x, (∀ t < period, x ≠ Φ^[t] h₀) → vis1[x]! = vis[x]! := by
        intro x hx
        rw [array_getElem!_set!_ne vis' (hx t₀ ht₀) true]; exact hoth x hx
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rq⟩ :=
        ih (by omega) fuel' (by omega) vis1 sRes.1 S1 sRes.2.1 sRes.2.2.1 sRes.2.2.2
          ((array_size_set! _ _ _).trans hsz') hbef1 haft1 hoth1 s1 s2 s3
      simp only [walkVertexStarM, eval_bind, countQueries_bind, countQueries_gTick, hf_cur,
        Bool.false_eq_true, ↓reduceIte, hsu]
      -- Relate `remW (r + 1)` to `U_i ∪ remW r`!
      set U_i := (users[i]!.map WedgeLineUser.wedgeIdx).toFinset
      set remW_r : Finset ℕ :=
        ((List.range r).flatMap fun k ↦
          match (D.hedges[Φ^[period - r + k] h₀]!).supp with
          | .arrLine j => (users[j]!).map WedgeLineUser.wedgeIdx
          | _ => []).toFinset
      set remW_s : Finset ℕ :=
        ((List.range (r + 1)).flatMap fun k ↦
          match (D.hedges[Φ^[t₀ + k] h₀]!).supp with
          | .arrLine j => (users[j]!).map WedgeLineUser.wedgeIdx
          | _ => []).toFinset
      have hremW_eq : remW_s = U_i ∪ remW_r := by
        ext x
        simp only [remW_s, U_i, remW_r, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_range]
        constructor
        · rintro ⟨k, hk, hmem⟩
          cases k with
          | zero =>
            simp only [add_zero, hsu] at hmem; exact Or.inl hmem
          | succ m =>
            right; refine ⟨m, by omega, ?_⟩
            rwa [show period - r + m = t₀ + (m + 1) by omega]
        · rintro (hmem | ⟨m, hm, hmem⟩)
          · exact ⟨0, by omega, by simpa [hsu] using hmem⟩
          · refine ⟨m + 1, by omega, ?_⟩
            rwa [show t₀ + (m + 1) = period - r + m by omega]
      have hdisj_card : ∀ (P : ℕ → Prop) [DecidablePred P],
          ((remW_s \ S).filter P).card =
            ((U_i \ S).filter P).card + ((remW_r \ S1).filter P).card := by
        intro P _
        have hun : (remW_s \ S).filter P = ((U_i \ S).filter P) ∪ ((remW_r \ S1).filter P) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, hremW_eq, S1]
          tauto
        have hd : Disjoint ((U_i \ S).filter P) ((remW_r \ S1).filter P) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx1).1).1
          have h2 := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx2).1).2
          exact h2 (Finset.mem_union_right _ h1)
        rw [hun, Finset.card_union_of_disjoint hd]
      have hpot := unvisPot_set_true_eq hV users vis' hsz' hcur_live hf_cur
      change unvisPot D users vis1 + hedgeVtxCost D users (Φ^[t₀] h₀) =
        unvisPot D users vis' at hpot
      have hcost_eq : hedgeVtxCost D users (Φ^[t₀] h₀) = 14 * (users[i]!).length + 1 := by
        simp [hedgeVtxCost, hsu]
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      have hun_S : S ∪ remW_s = S1 ∪ remW_r := by
        rw [hremW_eq]; simp only [S1, U_i, Finset.union_assoc]
      rw [show starNext D prevHedge (Φ^[t₀] h₀) = Φ^[period - r] h₀ from hnext_eq]
      refine ⟨r1, r2, r3, r4, r5, by rw [hun_S]; exact r6,
        by rw [hdisj_card, r7, s4, add_assoc]; congr 3; ext x; simp [U_i],
        by rw [hdisj_card, r8, s5, add_assoc]; congr 3; ext x; simp [U_i],
        by rw [hdisj_card, r9, s6, add_assoc]; congr 3; ext x; simp [U_i], ?_⟩
      change 1 + ((scanVertexUsersM (Dw.map DoubleWedge.toData).toArray qx qy stamp users[i]!
          seen' bA hA hS).countQueries realGeomOracle +
        (walkVertexStarM (Dw.map DoubleWedge.toData).toArray D users prevHedge qx qy stamp fuel'
          (Φ^[period - r] h₀) vis1 sRes.1 sRes.2.1 sRes.2.2.1 sRes.2.2.2).countQueries
          realGeomOracle) + unvisPot D users ((walkVertexStarM (Dw.map DoubleWedge.toData).toArray
          D users prevHedge qx qy stamp fuel' (Φ^[period - r] h₀) vis1 sRes.1 sRes.2.1 sRes.2.2.1
          sRes.2.2.2).eval realGeomOracle).1 ≤ _
      omega
  -- Apply `horb_step` with `rem = period`, `fuel = D.hedges.size + 1`, `S = ∅`!
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rq⟩ :=
    horb_step period le_rfl (D.hedges.size + 1) (by omega) vis seen ∅ 0 0 0
      hvis_sz (fun _ h ↦ by omega) (fun t _ ht ↦ hall_unvis t ht) (fun _ _ ↦ rfl)
      hseen_sz (fun w hw ↦ (hseen_lt w hw).le)
      (fun w ↦ ⟨fun h ↦ absurd h (Finset.notMem_empty w),
        fun ⟨hw, heq⟩ ↦ absurd heq (hseen_lt w hw).ne⟩)
  simp only [Nat.sub_self, Function.iterate_zero_apply, zero_add, Finset.empty_union,
    Finset.sdiff_empty] at r1 r2 r3 r4 r5 r6 r7 r8 r9 rq
  set v := (D.hedges[h₀]!).origPt
  set allW : Finset ℕ :=
    ((List.range period).flatMap fun k ↦
      match (D.hedges[Φ^[k] h₀]!).supp with
      | .arrLine i => (users[i]!).map WedgeLineUser.wedgeIdx
      | _ => []).toFinset
  -- Characterize `allW`: `w ∈ allW ↔ ∃ hw : w < Dw.length, v ∈ Dw[w].line₁ ∨ v ∈ Dw[w].line₂`!
  have hallW_iff : ∀ w, w ∈ allW ↔
      ∃ hw : w < Dw.length,
        (Dw[w]).line₁.toLine2D.eval v = 0 ∨ (Dw[w]).line₂.toLine2D.eval v = 0 := by
    have hiter_orig : ∀ t, (D.hedges[Φ^[t] h₀]!).origPt = v := by
      intro t; induction t with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hlive_k : IsInteriorLive D (Φ^[k] h₀) := by
          have haux : ∀ n, IsInteriorLive D (Φ^[n] h₀) := by
            intro n; induction n with
            | zero => exact hlive0
            | succ m ihm => rw [Function.iterate_succ_apply']; exact (starNext_spec hV hprev ihm).1
          exact haux k
        exact (starNext_spec hV hprev hlive_k).2.1.trans ih
    intro w
    simp only [allW, List.mem_toFinset, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, hmem⟩
      cases hsu : (D.hedges[Φ^[k] h₀]!).supp with
      | arrLine i =>
        simp only [hsu, List.mem_map] at hmem
        obtain ⟨u, hu, rfl⟩ := hmem
        obtain ⟨fK, hfK, hKm, _, _⟩ := hlive_all k hk
        have hi : i < Ls.length := by
          have := ((hV.face_valid fK hfK).supp_valid _ hKm).1; rw [hsu] at this; exact this
        have hvon : (getLine Ls i).toLine2D.eval v = 0 := by
          have := ((hV.face_valid fK hfK).edge_geom _ hKm).2.1
          rw [hsu, hiter_orig k] at this; exact this
        obtain ⟨_, hw, _, hor⟩ := (hD.users_iff i hi u).1 hu
        refine ⟨hw, hor.elim (fun h1 ↦ Or.inl (by rw [h1.1]; exact hvon))
          (fun h2 ↦ Or.inr (by rw [h2.1]; exact hvon))⟩
      | boxLeft | boxRight | boxBottom | boxTop => simp [hsu] at hmem
    · rintro ⟨hw, hor⟩
      have hmemL : (Dw[w]).line₁ ∈ Ls ∧ (Dw[w]).line₂ ∈ Ls := hD.lines_mem w hw hw
      rcases hor with hv1 | hv2
      · obtain ⟨i, hi, hl⟩ := List.mem_iff_getElem.1 hmemL.1
        have hvon : (getLine Ls i).toLine2D.eval v = 0 := by rwa [getLine_eq_getElem hi, hl]
        obtain ⟨k, hk, hsu⟩ := hhits i hi hvon
        change (D.hedges[Φ^[k] h₀]!).supp = .arrLine i at hsu
        refine ⟨k, hk, ?_⟩; simp only [hsu, List.mem_map]
        refine ⟨⟨w, (Dw[w]).kind, (Dw[w]).line₂.toData⟩, ?_, rfl⟩
        exact (hD.users_iff i hi _).2 ⟨hw, hw, rfl, Or.inl ⟨by rw [getLine_eq_getElem hi, hl], rfl⟩⟩
      · obtain ⟨i, hi, hl⟩ := List.mem_iff_getElem.1 hmemL.2
        have hvon : (getLine Ls i).toLine2D.eval v = 0 := by rwa [getLine_eq_getElem hi, hl]
        obtain ⟨k, hk, hsu⟩ := hhits i hi hvon
        change (D.hedges[Φ^[k] h₀]!).supp = .arrLine i at hsu
        refine ⟨k, hk, ?_⟩; simp only [hsu, List.mem_map]
        refine ⟨⟨w, (Dw[w]).kind, (Dw[w]).line₁.toData⟩, ?_, rfl⟩
        exact (hD.users_iff i hi _).2 ⟨hw, hw, rfl, Or.inr ⟨by rw [getLine_eq_getElem hi, hl], rfl⟩⟩
  -- Deduce exact counts at `v` relative to `qF = mkPt qx qy` (`v ∈ cellClosed f`!)!
  have hv_cl : cellClosed Ls Ls.length D.xm D.ym (faceSign f) v :=
    ((hV.face_valid f hf).edge_geom h₀ hh₀).2.2.2.1
  have hmemL_all : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls := fun d hd ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_iff_getElem.1 hd
    exact hD.lines_mem w hw hw
  have hcntF := exactCounts_eq_any_open hV rfl hmemL_all hf hqF
  have hfilter_card : ∀ (P : DoubleWedge → Prop),
      (Dw.filter fun d ↦ @decide (P d) (Classical.propDecidable _)).length =
        ((Finset.range Dw.length).filter fun w ↦ ∃ hw : w < Dw.length, P Dw[w]).card := by
    intro P
    have hfin : (Finset.univ.filter fun w : Fin Dw.length ↦ P Dw[w.val]).card =
        ((Finset.range Dw.length).filter fun w ↦ ∃ hw : w < Dw.length, P Dw[w]).card :=
      Finset.card_bij (fun (w : Fin Dw.length) _ ↦ w.val)
        (fun w hw ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 w.isLt, w.isLt,
          (Finset.mem_filter.1 hw).2⟩) (fun _ _ _ _ h1 ↦ Fin.ext h1) fun w hw ↦ by
        obtain ⟨_, hwlt, hp'⟩ := Finset.mem_filter.1 hw
        exact ⟨⟨w, hwlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩, rfl⟩
    rw [← hfin]
    suffices hL : ∀ L : List DoubleWedge,
        (L.filter fun d ↦ @decide (P d) (Classical.propDecidable _)).length =
          (Finset.univ.filter fun w : Fin L.length ↦ P L[w.val]).card from hL Dw
    intro L; induction L with
    | nil => simp
    | cons x xs ihL =>
      simp only [List.length_cons, List.filter_cons, Fin.card_filter_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      by_cases hx : P x <;> simp [hx, ihL]
  -- Non-incident wedges (`w ∉ allW`) have identical closed & open membership at `v` and `qF`.
  have hnoninc : ∀ w (hw : w < Dw.length), w ∉ allW →
      (v ∈ (Dw[w]).toSet ↔ mkPt qx qy ∈ (Dw[w]).toSet) ∧
      (v ∈ (Dw[w]).toOpenSet ↔ mkPt qx qy ∈ (Dw[w]).toSet) := by
    intro w hw hnot
    have hne0 : (Dw[w]).line₁.toLine2D.eval v ≠ 0 ∧ (Dw[w]).line₂.toLine2D.eval v ≠ 0 := by
      have := (hallW_iff w).not.1 hnot; push Not at this; exact this hw
    obtain ⟨i₁, hi₁, hl1⟩ := List.mem_iff_getElem.1 (hD.lines_mem w hw hw).1
    obtain ⟨i₂, hi₂, hl2⟩ := List.mem_iff_getElem.1 (hD.lines_mem w hw hw).2
    have hq1 : lineSat (faceSign f i₁) (Dw[w]).line₁.toLine2D (mkPt qx qy) := by
      have := hqF (.arrLine i₁) hi₁
      rwa [EdgeSupport.toLine_arrLine, getLine_eq_getElem hi₁, hl1] at this
    have hq2 : lineSat (faceSign f i₂) (Dw[w]).line₂.toLine2D (mkPt qx qy) := by
      have := hqF (.arrLine i₂) hi₂
      rwa [EdgeSupport.toLine_arrLine, getLine_eq_getElem hi₂, hl2] at this
    have hv1 : lineSat (faceSign f i₁) (Dw[w]).line₁.toLine2D v := by
      have hc := hv_cl (.arrLine i₁) hi₁
      rw [suppSign_arrLine, EdgeSupport.toLine_arrLine, getLine_eq_getElem hi₁, hl1,
        lineSatClosed_iff_eval] at hc
      rw [lineSat_iff_eval]; split_ifs at hc ⊢
      · exact lt_of_le_of_ne hc (Ne.symm hne0.1)
      · exact lt_of_le_of_ne hc hne0.1
    have hv2 : lineSat (faceSign f i₂) (Dw[w]).line₂.toLine2D v := by
      have hc := hv_cl (.arrLine i₂) hi₂
      rw [suppSign_arrLine, EdgeSupport.toLine_arrLine, getLine_eq_getElem hi₂, hl2,
        lineSatClosed_iff_eval] at hc
      rw [lineSat_iff_eval]; split_ifs at hc ⊢
      · exact lt_of_le_of_ne hc (Ne.symm hne0.2)
      · exact lt_of_le_of_ne hc hne0.2
    have hcl : v ∈ (Dw[w]).toSet ↔ mkPt qx qy ∈ (Dw[w]).toSet :=
      (mem_doubleWedge_of_lineSat hv1 hv2).trans (mem_doubleWedge_of_lineSat hq1 hq2).symm
    exact ⟨hcl, (mem_doubleWedge_open_iff_closed_of_ne hne0.1 hne0.2).trans hcl⟩
  have hcl_card : ∀ kd : WedgeKind,
      ((Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ v ∈ (Dw[w]).toSet).card =
      ((Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ mkPt qx qy ∈ (Dw[w]).toSet).card +
      (allW.filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ mkPt qx qy ∉ (Dw[w]).toSet).card := by
    intro kd
    set SF := (Finset.range Dw.length).filter fun w ↦
      ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ mkPt qx qy ∈ (Dw[w]).toSet
    set SV := (Finset.range Dw.length).filter fun w ↦
      ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ v ∈ (Dw[w]).toSet
    set A := allW.filter fun w ↦
      ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ mkPt qx qy ∉ (Dw[w]).toSet
    have hsub : SF ⊆ SV := by
      intro w hw; obtain ⟨hwr, hwlt, hk, hqw⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨hwr, hwlt, hk, ?_⟩
      by_cases hwa : w ∈ allW
      · obtain ⟨_, hor⟩ := (hallW_iff w).1 hwa
        exact (mem_doubleWedge_on_line Dw[w] v hor).1
      · exact (hnoninc w hwlt hwa).1.2 hqw
    have hsdiff : SV \ SF = A := by
      ext w
      simp only [SV, SF, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hw, _, hk, hvw⟩, hnot⟩
        have hnq : mkPt qx qy ∉ (Dw[w]).toSet := fun h1 ↦ hnot ⟨hw, hw, hk, h1⟩
        refine ⟨?_, hw, hk, hnq⟩
        by_contra hna; exact hnq ((hnoninc w hw hna).1.1 hvw)
      · rintro ⟨hwa, hw, hk, hnq⟩
        obtain ⟨_, hor⟩ := (hallW_iff w).1 hwa
        exact ⟨⟨hw, hw, hk, (mem_doubleWedge_on_line Dw[w] v hor).1⟩, fun ⟨_, _, _, h1⟩ ↦ hnq h1⟩
    have := Finset.card_sdiff_add_card_eq_card hsub; rw [hsdiff] at this; omega
  have hop_card :
      ((Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ v ∈ (Dw[w]).toOpenSet).card =
      ((Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[w]).toSet).card -
      (allW.filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[w]).toSet).card := by
    set SF := (Finset.range Dw.length).filter fun w ↦
      ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[w]).toSet
    set SV := (Finset.range Dw.length).filter fun w ↦
      ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ v ∈ (Dw[w]).toOpenSet
    set Sub := allW.filter fun w ↦
      ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ mkPt qx qy ∈ (Dw[w]).toSet
    have hsub : SV ⊆ SF := by
      intro w hw; obtain ⟨hwr, hwlt, hk, hvw⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨hwr, hwlt, hk, ?_⟩
      by_cases hwa : w ∈ allW
      · obtain ⟨_, hor⟩ := (hallW_iff w).1 hwa
        exact absurd hvw (mem_doubleWedge_on_line Dw[w] v hor).2
      · exact (hnoninc w hwlt hwa).2.1 hvw
    have hsdiff : SF \ SV = Sub := by
      ext w
      simp only [SF, SV, Sub, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hw, _, hk, hqw⟩, hnot⟩
        have hnv : v ∉ (Dw[w]).toOpenSet := fun h1 ↦ hnot ⟨hw, hw, hk, h1⟩
        refine ⟨?_, hw, hk, hqw⟩
        by_contra hna; exact hnv ((hnoninc w hw hna).2.2 hqw)
      · rintro ⟨hwa, hw, hk, hqw⟩
        obtain ⟨_, hor⟩ := (hallW_iff w).1 hwa
        exact ⟨⟨hw, hw, hk, hqw⟩, fun ⟨_, _, _, h1⟩ ↦ (mem_doubleWedge_on_line Dw[w] v hor).2 h1⟩
    have := Finset.card_sdiff_add_card_eq_card hsub; rw [hsdiff] at this; omega
  -- Check `StarClosed` and monotonicity of `vis`!
  have hvis_mono : ∀ x : ℕ, vis[x]! = true →
      ((walkVertexStarM (Dw.map DoubleWedge.toData).toArray D users prevHedge qx qy stamp
        (D.hedges.size + 1) h₀ vis seen 0 0 0).eval realGeomOracle).1[x]! = true := by
    intro x hx
    by_cases hin : ∃ t < period, x = Φ^[t] h₀
    · obtain ⟨t, ht, rfl⟩ := hin; exact r2 t ht
    · push Not at hin; rw [r3 x hin]; exact hx
  have hclosed' : StarClosed D prevHedge
      ((walkVertexStarM (Dw.map DoubleWedge.toData).toArray D users prevHedge qx qy stamp
        (D.hedges.size + 1) h₀ vis seen 0 0 0).eval realGeomOracle).1 := by
    intro x hx hxt
    by_cases hin : ∃ t < period, x = Φ^[t] h₀
    · obtain ⟨t, ht, rfl⟩ := hin
      by_cases hlast : t + 1 < period
      · rw [show starNext D prevHedge (Φ^[t] h₀) = Φ^[t + 1] h₀ from
          (Function.iterate_succ_apply' Φ t h₀).symm]
        exact r2 (t + 1) hlast
      · have hteq : t + 1 = period := by omega
        rw [show starNext D prevHedge (Φ^[t] h₀) = Φ^[period] h₀ by
          rw [← hteq, Function.iterate_succ_apply'], hper_eq]
        exact r2 0 (by omega)
    · push Not at hin
      rw [r3 x hin] at hxt
      exact hvis_mono _ (hclosed x hx hxt)
  refine ⟨r1, hvis_mono, hclosed', r4, r5, ?_, ?_, ?_, rq⟩
  · rw [pointBowCountClosed_eq_filter, hcntF.1, hfilter_card, hfilter_card, r7]
    convert hcl_card .bowtie
  · rw [pointHourCountClosed_eq_filter, hcntF.2, hfilter_card, hfilter_card, r8]
    convert hcl_card .hourglass
  · rw [pointHourCountOpen_eq_filter, hcntF.2, hfilter_card, hfilter_card, r9]; convert hop_card

/-- Every half-edge newly marked visited by `walkVertexStarM` shares the starting `origPt`. -/
private theorem walkVertexStarM_marked_same_orig {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) {prevHedge : Array ℕ}
    (hprev : ∀ f, f < D.faces.size → ∀ idx (hi : idx < (D.faces[f]!).length),
      prevHedge[(D.faces[f]!)[idx]]! =
        (D.faces[f]!)[(idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length]!)
    (DwArr : Array (DoubleWedgeData ℝ)) (users : Array (List (WedgeLineUser ℝ)))
    (qx qy : ℝ) (stamp : ℕ) (v : Pt) (x : ℕ) :
    ∀ (fl cur : ℕ) (va : Array Bool) (sa : Array ℕ) (a1 a2 a3 : ℕ),
      IsInteriorLive D cur → (D.hedges[cur]!).origPt = v → va[x]! = false →
      ((walkVertexStarM DwArr D users prevHedge qx qy stamp fl cur va sa a1 a2 a3).eval
        realGeomOracle).1[x]! = true →
      (D.hedges[x]!).origPt = v := by
  intro fl
  induction fl with
  | zero =>
    intro _ _ _ _ _ _ _ _ h1 h2
    simp only [walkVertexStarM, eval_pure] at h2; rw [h1] at h2; cases h2
  | succ fl' ihS =>
    intro cur va sa a1 a2 a3 hlc hco hxf hxt
    simp only [walkVertexStarM, eval_bind] at hxt
    split_ifs at hxt
    · simp only [eval_pure] at hxt; rw [hxf] at hxt; cases hxt
    · cases hsuC : (D.hedges[cur]!).supp with
      | arrLine j =>
        simp only [hsuC, eval_bind] at hxt
        by_cases hxc : x = cur
        · subst hxc; exact hco
        · have hsp := starNext_spec hV hprev hlc
          exact ihS _ _ _ _ _ _ hsp.1 (hsp.2.1.trans hco)
            (by rw [array_getElem!_set!_ne va hxc true]; exact hxf) hxt
      | boxLeft | boxRight | boxBottom | boxTop =>
        simp only [hsuC, eval_pure] at hxt
        by_cases hxc : x = cur
        · subst hxc; exact hco
        · rw [array_getElem!_set!_ne va hxc true, hxf] at hxt; cases hxt

/-- **Complete specification of `emitVerticesM`**: in amortized `O(n²)` geometric operations,
emits singleton regions for all interior arrangement vertices meeting closed `(b, h)` (all emitted
points satisfy `(b, h)`), and sets the mixed flag `true` iff some interior vertex meets mixed
`(bMix, hMix)`. -/
theorem eval_emitVerticesM {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {bowArr hourArr : Array ℕ}
    (hcnt : ∀ f, f < D.faces.size →
      bowArr[f]! = exactBowCount Dw D f ∧ hourArr[f]! = exactHourCount Dw D f)
    (b h bMix hMix : ℕ) :
    let res := (emitVerticesM (Dw.map DoubleWedge.toData) D users bowArr hourArr b h bMix hMix).eval
      realGeomOracle
    (∀ P ∈ res.1, P.toSet.Nonempty) ∧
    (∀ p ∈ res.1.toSet, pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h) ∧
    (∀ i₁ < Ls.length, ∀ i₂ < Ls.length, i₁ ≠ i₂ →
      ∀ v : Pt, (getLine Ls i₁).toLine2D.eval v = 0 → (getLine Ls i₂).toLine2D.eval v = 0 →
        (pointBowCountClosed Dw v ≥ b ∧ pointHourCountClosed Dw v ≥ h → v ∈ res.1.toSet) ∧
        (pointBowCountClosed Dw v ≥ bMix ∧ pointHourCountOpen Dw v ≥ hMix → res.2 = true)) ∧
    (res.2 = true → ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
    (emitVerticesM (Dw.map DoubleWedge.toData) D users bowArr hourArr b h bMix hMix).countQueries
      realGeomOracle ≤ 86 * (Ls.length + 4) ^ 2 + 56 * (Ls.length + 3) * Dw.length + 1 := by
  obtain ⟨_, hprev, hqPrev⟩ := eval_buildPrevHedgeM hV
  obtain ⟨_, hfp, hqFP⟩ := eval_buildFacePtsM hV
  set prevHedge := (buildPrevHedgeM D).eval realGeomOracle
  set facePt := (buildFacePtsM D).eval realGeomOracle
  set DwArr := (Dw.map DoubleWedge.toData).toArray
  -- Step 1: induction on `emitFaceVerticesM`.
  have hface : ∀ (f : ℕ) (hf : f < D.faces.size) (hs : List ℕ) (hsub : ∀ he ∈ hs, he ∈ D.faces[f]!)
      (vis : Array Bool) (seen : Array ℕ) (stamp : ℕ) (acc : PlanarRegionData ℝ) (mixHit : Bool),
      vis.size = D.hedges.size → StarClosed D prevHedge vis →
      seen.size = Dw.length → (∀ w < Dw.length, seen[w]! < stamp) →
      let res := (emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f
        hs vis seen stamp acc mixHit).eval realGeomOracle
      res.1.size = D.hedges.size ∧
      (∀ x : ℕ, vis[x]! = true → res.1[x]! = true) ∧
      StarClosed D prevHedge res.1 ∧
      res.2.1.size = Dw.length ∧
      (∀ w < Dw.length, res.2.1[w]! < res.2.2.1) ∧
      (∀ p ∈ acc.toSet, p ∈ res.2.2.2.1.toSet) ∧
      (∀ P ∈ res.2.2.2.1, P ∈ acc ∨ P.toSet.Nonempty) ∧
      (∀ p ∈ res.2.2.2.1.toSet, p ∈ acc.toSet ∨
        (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h)) ∧
      (mixHit = true → res.2.2.2.2 = true) ∧
      (res.2.2.2.2 = true → mixHit = true ∨
        ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
      (∀ he ∈ hs, res.1[he]! = true ∧
        (vis[he]! = false → |(D.hedges[he]!).origX| < D.xm → |(D.hedges[he]!).origY| < D.ym →
          (pointBowCountClosed Dw (D.hedges[he]!).origPt ≥ b ∧
            pointHourCountClosed Dw (D.hedges[he]!).origPt ≥ h →
            (D.hedges[he]!).origPt ∈ res.2.2.2.1.toSet) ∧
          (pointBowCountClosed Dw (D.hedges[he]!).origPt ≥ bMix ∧
            pointHourCountOpen Dw (D.hedges[he]!).origPt ≥ hMix → res.2.2.2.2 = true))) ∧
      (emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f
        hs vis seen stamp acc mixHit).countQueries realGeomOracle + unvisPot D users res.1 ≤
        15 * hs.length + unvisPot D users vis := by
    intro f hf hs
    induction hs with
    | nil =>
      intro _ vis seen stamp acc mixHit hvs hcl hss hlt
      simp only [emitFaceVerticesM, eval_pure, countQueries_pure, List.length_nil]
      exact ⟨hvs, fun _ h ↦ h, hcl, hss, hlt, fun _ hp ↦ hp, fun _ hP ↦ Or.inl hP,
        fun _ hp ↦ Or.inl hp, fun hm ↦ hm, fun hm ↦ Or.inl hm, (fun _ h ↦ by cases h), by omega⟩
    | cons he rest ih =>
      intro hsub vis seen stamp acc mixHit hvs hcl hss hlt
      have hhe : he ∈ D.faces[f]! := hsub he List.mem_cons_self
      have hrest : ∀ x ∈ rest, x ∈ D.faces[f]! := fun x hx ↦ hsub x (List.mem_cons_of_mem he hx)
      have hhe_lt : he < D.hedges.size := ((hV.face_valid f hf).hedges_valid he hhe).1
      simp only [emitFaceVerticesM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons]
      by_cases hvh : vis[he]! = true
      · simp only [hvh, ↓reduceIte]
        obtain ⟨r1, r2, r3, r4, r5, r6, r6ne, r7, r8, r9, r10, rq⟩ :=
          ih hrest vis seen stamp acc mixHit hvs hcl hss hlt
        refine ⟨r1, r2, r3, r4, r5, r6, r6ne, r7, r8, r9, fun x hx ↦ ?_, by omega⟩
        rcases List.mem_cons.1 hx with rfl | hm
        · exact ⟨r2 x hvh, fun hf' ↦ by rw [hvh] at hf'; cases hf'⟩
        · exact r10 x hm
      · have hvhf : vis[he]! = false := Bool.eq_false_iff.2 hvh
        simp only [hvhf, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind]
        have hqInt := countQueries_isInteriorPtM_le D.xm D.ym (D.hedges[he]!).origX
          (D.hedges[he]!).origY
        by_cases hInt : (isInteriorPtM D.xm D.ym (D.hedges[he]!).origX
            (D.hedges[he]!).origY).eval realGeomOracle = true
        · have hIntP : |(D.hedges[he]!).origX| < D.xm ∧ |(D.hedges[he]!).origY| < D.ym :=
            (eval_isInteriorPtM _ _ _ _).1 hInt
          simp only [hInt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_bind,
            countQueries_bind]
          have ⟨hbF, hhF⟩ := hcnt f hf
          obtain ⟨w1, w2, w3, w4, w5, wB, wH, wO, wq⟩ :=
            eval_walkVertexStarM_orbit hD hV hprev hf hhe hIntP (hfp f hf) hvs hcl hvhf hss hlt
          set wRes := (walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
            (D.hedges.size + 1) he vis seen 0 0 0).eval realGeomOracle
          have hhe_vis1 : wRes.1[he]! = true := by
            -- `walkVertexStarM` sets `vis[he] := true` on step 0!
            obtain ⟨_, _, _, _, _, _, _⟩ := vertexStar_hits_all_lines hV hprev
              ⟨f, hf, hhe, hIntP.1, hIntP.2⟩
            -- `walkVertexStarM` marks `he` visited on step 0.
            have h1 : ∀ (fuel : ℕ) (cur : ℕ) (v0 : Array Bool) (s0 : Array ℕ) (a b c : ℕ),
                v0.size = D.hedges.size → cur < D.hedges.size → v0[cur]! = false →
                ((walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
                  (fuel + 1) cur v0 s0 a b c).eval realGeomOracle).1[cur]! = true := by
              intro fuel cur v0 s0 a b c hv0 hclt hv0f
              have hmonoW : ∀ (fl c0 : ℕ) (va : Array Bool) (sa : Array ℕ) (x y z k : ℕ),
                  va[k]! = true →
                  ((walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
                    fl c0 va sa x y z).eval realGeomOracle).1[k]! = true := by
                intro fl; induction fl with
                | zero => intro _ _ _ _ _ _ _ h; exact h
                | succ fl' ihF =>
                  intro c0 va sa x y z k hk
                  simp only [walkVertexStarM, eval_bind]
                  split_ifs
                  · exact hk
                  · cases (D.hedges[c0]!).supp with
                    | arrLine j =>
                      dsimp only; simp only [eval_bind]
                      apply ihF
                      by_cases hkc : k = c0
                      · subst hkc
                        by_cases hlt' : k < va.size
                        · exact array_getElem!_set!_self va hlt' true
                        · have hsz' : (va.set! k true).size = va.size := array_size_set! _ _ _
                          rw [getElem!_neg _ _ (by omega), ← getElem!_neg va k hlt']; exact hk
                      · rw [array_getElem!_set!_ne va hkc true]; exact hk
                    | boxLeft | boxRight | boxBottom | boxTop =>
                      dsimp only; simp only [eval_pure]
                      by_cases hkc : k = c0
                      · subst hkc
                        by_cases hlt' : k < va.size
                        · exact array_getElem!_set!_self va hlt' true
                        · have hsz' : (va.set! k true).size = va.size := array_size_set! _ _ _
                          rw [getElem!_neg _ _ (by omega), ← getElem!_neg va k hlt']; exact hk
                      · rw [array_getElem!_set!_ne va hkc true]; exact hk
              simp only [walkVertexStarM, eval_bind, hv0f, Bool.false_eq_true, ↓reduceIte]
              cases (D.hedges[cur]!).supp with
              | arrLine j =>
                dsimp only; simp only [eval_bind]
                exact hmonoW fuel _ _ _ _ _ _ cur (array_getElem!_set!_self v0 (hv0 ▸ hclt) true)
              | boxLeft | boxRight | boxBottom | boxTop =>
                dsimp only; simp only [eval_pure]
                exact array_getElem!_set!_self v0 (hv0 ▸ hclt) true
            exact h1 D.hedges.size he vis seen 0 0 0 hvs hhe_lt hvhf
          set mix1 := mixHit || (decide (bowArr[f]! + wRes.2.2.1 ≥ bMix) &&
            decide (hourArr[f]! - wRes.2.2.2.2 ≥ hMix))
          have hmix1_ok : mix1 = true → mixHit = true ∨
              ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix := by
            intro hm1
            simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm1
            rcases hm1 with h1 | ⟨h1, h2⟩
            · exact Or.inl h1
            · right; exact ⟨(D.hedges[he]!).origPt, by rw [wB, ← hbF]; exact h1,
                by rw [wO, ← hhF]; exact h2⟩
          have hseen_lt1 : ∀ w < Dw.length, wRes.2.1[w]! < stamp + 1 := fun w hw ↦
            Nat.lt_succ_of_le (w5 w hw)
          by_cases hcond : bowArr[f]! + wRes.2.2.1 ≥ b ∧ hourArr[f]! + wRes.2.2.2.1 ≥ h
          · have hbc : (decide (bowArr[f]! + wRes.2.2.1 ≥ b) &&
                decide (hourArr[f]! + wRes.2.2.2.1 ≥ h)) = true := by simp [hcond]
            simp only [hbc, ↓reduceIte, eval_bind, countQueries_bind]
            set reg := (pointToRegionM (D.hedges[he]!).origX (D.hedges[he]!).origY).eval
              realGeomOracle
            have hqPt := countQueries_pointToRegionM (D.hedges[he]!).origX (D.hedges[he]!).origY
            have hreg_ne : reg.toSet.Nonempty :=
              ⟨(D.hedges[he]!).origPt, (eval_pointToRegionM _ _ _).2 rfl⟩
            obtain ⟨r1, r2, r3, r4, r5, r6, r6ne, r7, r8, r9, r10, rq⟩ :=
              ih hrest wRes.1 wRes.2.1 (stamp + 1) (reg :: acc) mix1 w1 w3 w4 hseen_lt1
            refine ⟨r1, fun x hx ↦ r2 x (w2 x hx), r3, r4, r5,
              fun p hp ↦ r6 p (let ⟨P, hP, hpP⟩ := Set.mem_iUnion₂.1 hp;
                Set.mem_iUnion₂.2 ⟨P, List.mem_cons_of_mem reg hP, hpP⟩),
              fun P hP ↦ (r6ne P hP).elim (fun h1 ↦ (List.mem_cons.1 h1).elim
                (fun h2 ↦ Or.inr (h2 ▸ hreg_ne)) Or.inl) Or.inr,
              fun p hp ↦ ?_, fun hm ↦ r8 (by simp only [mix1, hm, Bool.true_or]),
              fun hm ↦ (r9 hm).elim hmix1_ok Or.inr, fun x hx ↦ ?_, ?_⟩
            · rcases r7 p hp with h1 | h2
              · simp only [mem_planarRegionData_toSet, List.mem_cons] at h1
                obtain ⟨P, rfl | hP, hpP⟩ := h1
                · have hp_eq : p = (D.hedges[he]!).origPt :=
                    (eval_pointToRegionM _ _ p).1 hpP
                  rw [hp_eq, wB, wH, ← hbF, ← hhF]; exact Or.inr hcond
                · exact Or.inl (mem_planarRegionData_toSet.2 ⟨P, hP, hpP⟩)
              · exact Or.inr h2
            · rcases List.mem_cons.1 hx with rfl | hm
              · refine ⟨r2 x hhe_vis1, fun _ _ _ ↦ ⟨fun _ ↦ r6 _ (Set.mem_iUnion₂.2
                    ⟨reg, List.mem_cons_self, (eval_pointToRegionM _ _ _).2 rfl⟩),
                  fun ⟨hbM, hhM⟩ ↦ r8 (by
                    simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                    right; rw [hbF, ← wB, hhF, ← wO]; exact ⟨hbM, hhM⟩)⟩⟩
              · obtain ⟨hv_x, hspec_x⟩ := r10 x hm
                refine ⟨hv_x, fun hvf_x hx1 hx2 ↦ ?_⟩
                by_cases hwx : wRes.1[x]! = true
                · -- `x` was ALREADY visited during `he`'s star walk, so `x.origPt = he.origPt`!
                  have hx_in_orb : (D.hedges[x]!).origPt = (D.hedges[he]!).origPt :=
                    walkVertexStarM_marked_same_orig hV hprev DwArr users facePt[f]!.1 facePt[f]!.2
                      stamp (D.hedges[he]!).origPt x (D.hedges.size + 1) he vis seen 0 0 0
                      ⟨f, hf, hhe, hIntP.1, hIntP.2⟩ rfl hvf_x hwx
                  rw [hx_in_orb]
                  exact ⟨fun _ ↦ r6 _ (Set.mem_iUnion₂.2
                      ⟨reg, List.mem_cons_self, (eval_pointToRegionM _ _ _).2 rfl⟩),
                    fun ⟨hbM, hhM⟩ ↦ r8 (by
                      simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      right; rw [hbF, ← wB, hhF, ← wO]; exact ⟨hbM, hhM⟩)⟩
                · exact hspec_x (Bool.eq_false_iff.2 hwx) hx1 hx2
            · change 1 + ((isInteriorPtM D.xm D.ym (D.hedges[he]!).origX
                  (D.hedges[he]!).origY).countQueries realGeomOracle +
                ((walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
                    (D.hedges.size + 1) he vis seen 0 0 0).countQueries realGeomOracle +
                  ((pointToRegionM (D.hedges[he]!).origX (D.hedges[he]!).origY).countQueries
                      realGeomOracle +
                    (emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix
                      f rest wRes.1 wRes.2.1 (stamp + 1) (reg :: acc) mix1).countQueries
                      realGeomOracle))) + unvisPot D users ((emitFaceVerticesM DwArr D users
                  prevHedge facePt bowArr hourArr b h bMix hMix f rest wRes.1 wRes.2.1
                  (stamp + 1) (reg :: acc) mix1).eval realGeomOracle).1 ≤ _
              have hqW : (walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
                  (D.hedges.size + 1) he vis seen 0 0 0).countQueries realGeomOracle +
                  unvisPot D users wRes.1 ≤ 1 + unvisPot D users vis := wq
              omega
          · have hbf : (decide (bowArr[f]! + wRes.2.2.1 ≥ b) &&
                decide (hourArr[f]! + wRes.2.2.2.1 ≥ h)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
              by_cases h1 : bowArr[f]! + wRes.2.2.1 ≥ b
              · exact Or.inr fun h2 ↦ hcond ⟨h1, h2⟩
              · exact Or.inl h1
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨r1, r2, r3, r4, r5, r6, r6ne, r7, r8, r9, r10, rq⟩ :=
              ih hrest wRes.1 wRes.2.1 (stamp + 1) acc mix1 w1 w3 w4 hseen_lt1
            refine ⟨r1, fun x hx ↦ r2 x (w2 x hx), r3, r4, r5, r6, r6ne, r7,
              fun hm ↦ r8 (by simp only [mix1, hm, Bool.true_or]),
              fun hm ↦ (r9 hm).elim hmix1_ok Or.inr, fun x hx ↦ ?_, ?_⟩
            · rcases List.mem_cons.1 hx with rfl | hm
              · refine ⟨r2 x hhe_vis1, fun _ _ _ ↦ ⟨fun ⟨hbP, hhP⟩ ↦
                    absurd ⟨by rw [hbF, ← wB]; exact hbP, by rw [hhF, ← wH]; exact hhP⟩ hcond,
                  fun ⟨hbM, hhM⟩ ↦ r8 (by
                    simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                    right; rw [hbF, ← wB, hhF, ← wO]; exact ⟨hbM, hhM⟩)⟩⟩
              · obtain ⟨hv_x, hspec_x⟩ := r10 x hm
                refine ⟨hv_x, fun hvf_x hx1 hx2 ↦ ?_⟩
                by_cases hwx : wRes.1[x]! = true
                · have hx_in_orb : (D.hedges[x]!).origPt = (D.hedges[he]!).origPt :=
                    walkVertexStarM_marked_same_orig hV hprev DwArr users facePt[f]!.1 facePt[f]!.2
                      stamp (D.hedges[he]!).origPt x (D.hedges.size + 1) he vis seen 0 0 0
                      ⟨f, hf, hhe, hIntP.1, hIntP.2⟩ rfl hvf_x hwx
                  rw [hx_in_orb]
                  exact ⟨fun ⟨hbP, hhP⟩ ↦
                      absurd ⟨by rw [hbF, ← wB]; exact hbP, by rw [hhF, ← wH]; exact hhP⟩ hcond,
                    fun ⟨hbM, hhM⟩ ↦ r8 (by
                      simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      right; rw [hbF, ← wB, hhF, ← wO]; exact ⟨hbM, hhM⟩)⟩
                · exact hspec_x (Bool.eq_false_iff.2 hwx) hx1 hx2
            · change 1 + ((isInteriorPtM D.xm D.ym (D.hedges[he]!).origX
                  (D.hedges[he]!).origY).countQueries realGeomOracle +
                ((walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
                    (D.hedges.size + 1) he vis seen 0 0 0).countQueries realGeomOracle +
                  (emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix
                    f rest wRes.1 wRes.2.1 (stamp + 1) acc mix1).countQueries
                    realGeomOracle)) + unvisPot D users ((emitFaceVerticesM DwArr D users
                  prevHedge facePt bowArr hourArr b h bMix hMix f rest wRes.1 wRes.2.1
                  (stamp + 1) acc mix1).eval realGeomOracle).1 ≤ _
              have hqW : (walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 stamp
                  (D.hedges.size + 1) he vis seen 0 0 0).countQueries realGeomOracle +
                  unvisPot D users wRes.1 ≤ 1 + unvisPot D users vis := wq
              omega
        · have hIntF : (isInteriorPtM D.xm D.ym (D.hedges[he]!).origX
              (D.hedges[he]!).origY).eval realGeomOracle = false := Bool.eq_false_iff.2 hInt
          have hNotInt : ¬(|(D.hedges[he]!).origX| < D.xm ∧ |(D.hedges[he]!).origY| < D.ym) :=
            fun h1 ↦ hInt ((eval_isInteriorPtM _ _ _ _).2 h1)
          simp only [hIntF, Bool.not_false, ↓reduceIte]
          have hcl' : StarClosed D prevHedge (vis.set! he true) := by
            intro x hx hxt
            have hxne : x ≠ he := by
              rintro rfl; obtain ⟨_, _, _, hx1, hx2⟩ := hx; exact hNotInt ⟨hx1, hx2⟩
            rw [array_getElem!_set!_ne vis hxne true] at hxt
            have hnext_ne : starNext D prevHedge x ≠ he := by
              intro h1; have hsp := starNext_spec hV hprev hx
              rw [h1] at hsp; obtain ⟨_, _, _, hx1, hx2⟩ := hsp.1; exact hNotInt ⟨hx1, hx2⟩
            rw [array_getElem!_set!_ne vis hnext_ne true]
            exact hcl x hx hxt
          obtain ⟨r1, r2, r3, r4, r5, r6, r6ne, r7, r8, r9, r10, rq⟩ :=
            ih hrest (vis.set! he true) seen stamp acc mixHit
              ((array_size_set! _ _ _).trans hvs) hcl' hss hlt
          have hpot_le := unvisPot_set_true_le (D := D) users vis he
          refine ⟨r1, fun x hx ↦ r2 x (by
              by_cases hxe : x = he
              · subst hxe; exact array_getElem!_set!_self vis (hvs ▸ hhe_lt) true
              · rw [array_getElem!_set!_ne vis hxe true]; exact hx),
            r3, r4, r5, r6, r6ne, r7, r8, r9, fun x hx ↦ ?_, ?_⟩
          · rcases List.mem_cons.1 hx with rfl | hm
            · exact ⟨r2 x (array_getElem!_set!_self vis (hvs ▸ hhe_lt) true),
                fun _ hx1 hx2 ↦ absurd ⟨hx1, hx2⟩ hNotInt⟩
            · obtain ⟨hv_x, hspec_x⟩ := r10 x hm
              refine ⟨hv_x, fun hvf_x hx1 hx2 ↦ ?_⟩
              have hxe : x ≠ he := by rintro rfl; exact hNotInt ⟨hx1, hx2⟩
              exact hspec_x (by rw [array_getElem!_set!_ne vis hxe true]; exact hvf_x) hx1 hx2
          · change 1 + ((isInteriorPtM D.xm D.ym (D.hedges[he]!).origX
                (D.hedges[he]!).origY).countQueries realGeomOracle +
              (emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f rest
                (vis.set! he true) seen stamp acc mixHit).countQueries realGeomOracle) +
              unvisPot D users _ ≤ _
            omega
  -- Step 2: induction on `emitVerticesLoopM`.
  have hloop : ∀ (fs : List ℕ) (hsub : ∀ f ∈ fs, f < D.faces.size)
      (vis : Array Bool) (seen : Array ℕ) (stamp : ℕ) (acc : PlanarRegionData ℝ) (mixHit : Bool),
      vis.size = D.hedges.size → StarClosed D prevHedge vis →
      seen.size = Dw.length → (∀ w < Dw.length, seen[w]! < stamp) →
      let res := (emitVerticesLoopM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix
        fs vis seen stamp acc mixHit).eval realGeomOracle
      (∀ p ∈ acc.toSet, p ∈ res.1.toSet) ∧
      (∀ P ∈ res.1, P ∈ acc ∨ P.toSet.Nonempty) ∧
      (∀ p ∈ res.1.toSet, p ∈ acc.toSet ∨
        (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h)) ∧
      (mixHit = true → res.2 = true) ∧
      (res.2 = true → mixHit = true ∨
        ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
      (∀ f ∈ fs, ∀ he ∈ D.faces[f]!, vis[he]! = false →
        |(D.hedges[he]!).origX| < D.xm → |(D.hedges[he]!).origY| < D.ym →
        (pointBowCountClosed Dw (D.hedges[he]!).origPt ≥ b ∧
          pointHourCountClosed Dw (D.hedges[he]!).origPt ≥ h →
          (D.hedges[he]!).origPt ∈ res.1.toSet) ∧
        (pointBowCountClosed Dw (D.hedges[he]!).origPt ≥ bMix ∧
          pointHourCountOpen Dw (D.hedges[he]!).origPt ≥ hMix → res.2 = true)) ∧
      (emitVerticesLoopM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix
        fs vis seen stamp acc mixHit).countQueries realGeomOracle ≤
        fs.length + 15 * (fs.map fun f ↦ (D.faces[f]!).length).sum + unvisPot D users vis := by
    intro fs
    induction fs with
    | nil =>
      intro _ vis _ _ acc mixHit _ _ _ _
      simp only [emitVerticesLoopM, eval_pure, countQueries_pure, List.length_nil, List.map_nil,
        List.sum_nil]
      exact ⟨fun _ hp ↦ hp, fun _ hP ↦ Or.inl hP, fun _ hp ↦ Or.inl hp, fun hm ↦ hm,
        fun hm ↦ Or.inl hm, (fun _ h ↦ by cases h), by omega⟩
    | cons f rest ih =>
      intro hsub vis seen stamp acc mixHit hvs hcl hss hlt
      have hf : f < D.faces.size := hsub f List.mem_cons_self
      have hrest : ∀ g ∈ rest, g < D.faces.size := fun g hg ↦ hsub g (List.mem_cons_of_mem f hg)
      simp only [emitVerticesLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons, List.map_cons, List.sum_cons]
      obtain ⟨f1, f2, f3, f4, f5, f6, f6ne, f7, f8, f9, f10, fq⟩ :=
        hface f hf D.faces[f]! (fun _ h1 ↦ h1) vis seen stamp acc mixHit hvs hcl hss hlt
      set fRes := (emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f
        D.faces[f]! vis seen stamp acc mixHit).eval realGeomOracle
      obtain ⟨r1, r1ne, r2, r3, r4, r5, rq⟩ :=
        ih hrest fRes.1 fRes.2.1 fRes.2.2.1 fRes.2.2.2.1 fRes.2.2.2.2 f1 f3 f4 f5
      -- If `vis[he]! = false` and `fRes.1[he]! = true` for interior `he`, `he` was visited in `f`.
      have hvis_diff_cov : ∀ (hs : List ℕ) (hhs : ∀ x ∈ hs, x ∈ D.faces[f]!)
          (v0 : Array Bool) (s0 : Array ℕ) (st0 : ℕ) (a0 : PlanarRegionData ℝ) (m0 : Bool),
          v0.size = D.hedges.size → StarClosed D prevHedge v0 →
          s0.size = Dw.length → (∀ w < Dw.length, s0[w]! < st0) →
          ∀ (he : ℕ), IsInteriorLive D he → v0[he]! = false →
          ((emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f
            hs v0 s0 st0 a0 m0).eval realGeomOracle).1[he]! = true →
          (pointBowCountClosed Dw (D.hedges[he]!).origPt ≥ b ∧
            pointHourCountClosed Dw (D.hedges[he]!).origPt ≥ h →
            (D.hedges[he]!).origPt ∈ ((emitFaceVerticesM DwArr D users prevHedge facePt bowArr
              hourArr b h bMix hMix f hs v0 s0 st0 a0 m0).eval realGeomOracle).2.2.2.1.toSet) ∧
          (pointBowCountClosed Dw (D.hedges[he]!).origPt ≥ bMix ∧
            pointHourCountOpen Dw (D.hedges[he]!).origPt ≥ hMix →
            ((emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix f
              hs v0 s0 st0 a0 m0).eval realGeomOracle).2.2.2.2 = true) := by
        intro hs
        induction hs with
        | nil =>
          intro _ v0 _ _ _ _ _ _ _ _ he _ hvf hvt
          simp only [emitFaceVerticesM, eval_pure] at hvt; rw [hvf] at hvt; cases hvt
        | cons x xs ihD =>
          intro hhs v0 s0 st0 a0 m0 hv0 hcl0 hs0 hlt0 he hlive_he hvf hvt
          have hx : x ∈ D.faces[f]! := hhs x List.mem_cons_self
          have hxs : ∀ y ∈ xs, y ∈ D.faces[f]! := fun y hy ↦ hhs y (List.mem_cons_of_mem x hy)
          simp only [emitFaceVerticesM, eval_bind] at hvt ⊢
          by_cases hvx : v0[x]! = true
          · simp only [hvx, ↓reduceIte] at hvt ⊢
            exact ihD hxs v0 s0 st0 a0 m0 hv0 hcl0 hs0 hlt0 he hlive_he hvf hvt
          · have hvxf : v0[x]! = false := Bool.eq_false_iff.2 hvx
            simp only [hvxf, Bool.false_eq_true, ↓reduceIte, eval_bind] at hvt ⊢
            by_cases hIntX : (isInteriorPtM D.xm D.ym (D.hedges[x]!).origX
                (D.hedges[x]!).origY).eval realGeomOracle = true
            · have hIntXP := (eval_isInteriorPtM _ _ _ _).1 hIntX
              simp only [hIntX, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_bind] at hvt ⊢
              have ⟨hbF, hhF⟩ := hcnt f hf
              obtain ⟨w1, _, w3, w4, w5, wB, wH, wO, _⟩ :=
                eval_walkVertexStarM_orbit hD hV hprev hf hx hIntXP (hfp f hf) hv0 hcl0 hvxf
                  hs0 hlt0
              set wR := (walkVertexStarM DwArr D users prevHedge facePt[f]!.1 facePt[f]!.2 st0
                (D.hedges.size + 1) x v0 s0 0 0 0).eval realGeomOracle
              set m1 := m0 || (decide (bowArr[f]! + wR.2.2.1 ≥ bMix) &&
                decide (hourArr[f]! - wR.2.2.2.2 ≥ hMix))
              have hst1 : ∀ w < Dw.length, wR.2.1[w]! < st0 + 1 :=
                fun w hw ↦ Nat.lt_succ_of_le (w5 w hw)
              by_cases hwhe : wR.1[he]! = true
              · -- `he` was marked by `x`'s walk → `(D.hedges[he]!).origPt = (D.hedges[x]!).origPt`!
                have hsame : (D.hedges[he]!).origPt = (D.hedges[x]!).origPt :=
                  walkVertexStarM_marked_same_orig hV hprev DwArr users facePt[f]!.1 facePt[f]!.2
                    st0 (D.hedges[x]!).origPt he (D.hedges.size + 1) x v0 s0 0 0 0
                    ⟨f, hf, hx, hIntXP.1, hIntXP.2⟩ rfl hvf hwhe
                rw [hsame]
                by_cases hcond : bowArr[f]! + wR.2.2.1 ≥ b ∧ hourArr[f]! + wR.2.2.2.1 ≥ h
                · have hbc : (decide (bowArr[f]! + wR.2.2.1 ≥ b) &&
                      decide (hourArr[f]! + wR.2.2.2.1 ≥ h)) = true := by simp [hcond]
                  simp only [hbc, ↓reduceIte, eval_bind]
                  set reg := (pointToRegionM (D.hedges[x]!).origX (D.hedges[x]!).origY).eval
                    realGeomOracle
                  obtain ⟨_, _, _, _, _, r6', _, _, r8', _, _, _⟩ :=
                    hface f hf xs hxs wR.1 wR.2.1 (st0 + 1) (reg :: a0) m1 w1 w3 w4 hst1
                  exact ⟨fun _ ↦ r6' _ (Set.mem_iUnion₂.2
                      ⟨reg, List.mem_cons_self, (eval_pointToRegionM _ _ _).2 rfl⟩),
                    fun ⟨hbM, hhM⟩ ↦ r8' (by
                      simp only [m1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      right; rw [hbF, ← wB, hhF, ← wO]; exact ⟨hbM, hhM⟩)⟩
                · have hbf : (decide (bowArr[f]! + wR.2.2.1 ≥ b) &&
                      decide (hourArr[f]! + wR.2.2.2.1 ≥ h)) = false := by
                    rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
                    by_cases h1 : bowArr[f]! + wR.2.2.1 ≥ b
                    · exact Or.inr fun h2 ↦ hcond ⟨h1, h2⟩
                    · exact Or.inl h1
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨_, _, _, _, _, _, _, _, r8', _, _, _⟩ :=
                    hface f hf xs hxs wR.1 wR.2.1 (st0 + 1) a0 m1 w1 w3 w4 hst1
                  exact ⟨fun ⟨hbP, hhP⟩ ↦
                      absurd ⟨by rw [hbF, ← wB]; exact hbP, by rw [hhF, ← wH]; exact hhP⟩ hcond,
                    fun ⟨hbM, hhM⟩ ↦ r8' (by
                      simp only [m1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      right; rw [hbF, ← wB, hhF, ← wO]; exact ⟨hbM, hhM⟩)⟩
              · have hwhef : wR.1[he]! = false := Bool.eq_false_iff.2 hwhe
                by_cases hcond : bowArr[f]! + wR.2.2.1 ≥ b ∧ hourArr[f]! + wR.2.2.2.1 ≥ h
                · have hbc : (decide (bowArr[f]! + wR.2.2.1 ≥ b) &&
                      decide (hourArr[f]! + wR.2.2.2.1 ≥ h)) = true := by simp [hcond]
                  simp only [hbc, ↓reduceIte, eval_bind] at hvt ⊢
                  exact ihD hxs wR.1 wR.2.1 (st0 + 1) _ m1 w1 w3 w4 hst1 he hlive_he hwhef hvt
                · have hbf : (decide (bowArr[f]! + wR.2.2.1 ≥ b) &&
                      decide (hourArr[f]! + wR.2.2.2.1 ≥ h)) = false := by
                    rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
                    by_cases h1 : bowArr[f]! + wR.2.2.1 ≥ b
                    · exact Or.inr fun h2 ↦ hcond ⟨h1, h2⟩
                    · exact Or.inl h1
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hvt ⊢
                  exact ihD hxs wR.1 wR.2.1 (st0 + 1) a0 m1 w1 w3 w4 hst1 he hlive_he hwhef hvt
            · have hIntXF : (isInteriorPtM D.xm D.ym (D.hedges[x]!).origX
                  (D.hedges[x]!).origY).eval realGeomOracle = false := Bool.eq_false_iff.2 hIntX
              have hNotX : ¬(|(D.hedges[x]!).origX| < D.xm ∧ |(D.hedges[x]!).origY| < D.ym) :=
                fun h1 ↦ hIntX ((eval_isInteriorPtM _ _ _ _).2 h1)
              simp only [hIntXF, Bool.not_false, ↓reduceIte] at hvt ⊢
              have hcl1 : StarClosed D prevHedge (v0.set! x true) := by
                intro y hy hyt
                have hyx : y ≠ x := by
                  rintro rfl; obtain ⟨_, _, _, y1, y2⟩ := hy; exact hNotX ⟨y1, y2⟩
                rw [array_getElem!_set!_ne v0 hyx true] at hyt
                have hnyx : starNext D prevHedge y ≠ x := by
                  intro h1; have hsp := starNext_spec hV hprev hy
                  rw [h1] at hsp; obtain ⟨_, _, _, y1, y2⟩ := hsp.1; exact hNotX ⟨y1, y2⟩
                rw [array_getElem!_set!_ne v0 hnyx true]; exact hcl0 y hy hyt
              have hne_hex : he ≠ x := by
                rintro rfl; obtain ⟨_, _, _, y1, y2⟩ := hlive_he; exact hNotX ⟨y1, y2⟩
              exact ihD hxs (v0.set! x true) s0 st0 a0 m0
                ((array_size_set! _ _ _).trans hv0) hcl1 hs0 hlt0 he hlive_he
                (by rw [array_getElem!_set!_ne v0 hne_hex true]; exact hvf) hvt
      refine ⟨fun p hp ↦ r1 p (f6 p hp),
        fun P hP ↦ (r1ne P hP).elim (f6ne P) Or.inr,
        fun p hp ↦ (r2 p hp).elim (f7 p) Or.inr,
        fun hm ↦ r3 (f8 hm),
        fun hm ↦ (r4 hm).elim f9 Or.inr,
        fun g hg he hhe hv_he hx1 hx2 ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hgm
        · have hp := (f10 he hhe).2 hv_he hx1 hx2
          exact ⟨fun h1 ↦ r1 _ (hp.1 h1), fun h2 ↦ r3 (hp.2 h2)⟩
        · by_cases hvf1 : fRes.1[he]! = true
          · have hpair := hvis_diff_cov D.faces[f]! (fun _ h1 ↦ h1) vis seen stamp acc mixHit
              hvs hcl hss hlt he ⟨g, hrest g hgm, hhe, hx1, hx2⟩ hv_he hvf1
            exact ⟨fun h1 ↦ r1 _ (hpair.1 h1), fun h2 ↦ r3 (hpair.2 h2)⟩
          · exact r5 g hgm he hhe (Bool.eq_false_iff.2 hvf1) hx1 hx2
      · change 1 + ((emitFaceVerticesM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix
            f D.faces[f]! vis seen stamp acc mixHit).countQueries realGeomOracle +
          (emitVerticesLoopM DwArr D users prevHedge facePt bowArr hourArr b h bMix hMix rest
            fRes.1 fRes.2.1 fRes.2.2.1 fRes.2.2.2.1 fRes.2.2.2.2).countQueries realGeomOracle) ≤ _
        omega
  have hvis0_false : ∀ x : ℕ, (Array.replicate D.hedges.size false)[x]! = false := fun x ↦ by
    by_cases hx : x < D.hedges.size
    · rw [getElem!_pos _ x (by simp [hx])]; simp
    · rw [getElem!_neg _ x (by simp [hx])]; rfl
  have hseen0_lt : ∀ w < Dw.length, (Array.replicate DwArr.size 0)[w]! < 1 := fun w hw ↦ by
    rw [getElem!_pos _ w (by simp [DwArr, hw])]; simp
  obtain ⟨_, hne_all, hsound, _, hmix, hcov, hqLoop⟩ :=
    hloop (List.range D.faces.size) (fun f hf ↦ List.mem_range.1 hf)
      (Array.replicate D.hedges.size false) (Array.replicate DwArr.size 0) 1 [] false
      (by simp) (fun _ _ h1 ↦ by rw [hvis0_false] at h1; cases h1) (by simp [DwArr]) hseen0_lt
  have hpot0 := unvisPot_false_le hD hV; have hfsz := faces_size_le hV
  have hdeg := sum_all_deg_le hV
  rw [List.length_range] at hqLoop
  simp only [emitVerticesM, eval_bind, countQueries_bind]
  refine ⟨fun P hP ↦ (hne_all P hP).elim (by simp) id,
    fun p hp ↦ (hsound p hp).elim (by simp) id,
    fun i₁ hi₁ i₂ hi₂ hne v hv1 hv2 ↦ ?_, fun hm ↦ (hmix hm).elim (by simp) id, ?_⟩
  · obtain ⟨he, ⟨f, hf, hhe, hx1, hx2⟩, horig⟩ :=
      exists_live_hedge_at_vertex hV hi₁ hi₂ hne hv1 hv2
    simpa only [horig] using hcov f (List.mem_range.2 hf) he hhe (hvis0_false he) hx1 hx2
  · dsimp only [prevHedge, facePt, DwArr] at hqLoop; omega

/-- Every region emitted by `emitVerticesM` is a 4-half-plane singleton point region, and the
count of emitted regions is at most the sum of face degrees of `D`. -/
theorem emitVerticesM_point_form (Dw : List (DoubleWedgeData ℝ)) (D : LineArrDCEL ℝ)
    (users : Array (List (WedgeLineUser ℝ))) (bowArr hourArr : Array ℕ) (b h bMix hMix : ℕ) :
    let regs := (emitVerticesM Dw D users bowArr hourArr b h bMix hMix).eval realGeomOracle |>.1
    (∀ P ∈ regs, ∃ vx vy : ℝ, P = [⟨1, 0, vx⟩, ⟨-1, 0, -vx⟩, ⟨0, 1, vy⟩, ⟨0, -1, -vy⟩]) ∧
    regs.length ≤ ((List.range D.faces.size).map fun f ↦ (D.faces[f]!).length).sum := by
  let isPt : ConvexRegionData ℝ → Prop := fun P ↦
    ∃ vx vy : ℝ, P = [⟨1, 0, vx⟩, ⟨-1, 0, -vx⟩, ⟨0, 1, vy⟩, ⟨0, -1, -vy⟩]
  have hface : ∀ DwArr pH fP f hs vis seen st acc mH, (∀ P ∈ acc, isPt P) →
      let out := (emitFaceVerticesM DwArr D users pH fP bowArr hourArr b h bMix hMix
        f hs vis seen st acc mH).eval realGeomOracle |>.2.2.2.1
      (∀ P ∈ out, isPt P) ∧ out.length ≤ acc.length + hs.length := by
    intro DwArr pH fP f hs; induction hs with
    | nil => intro _ _ _ acc _ hacc; exact ⟨hacc, by simp [emitFaceVerticesM]⟩
    | cons he rest ih =>
      intro vis seen st acc mH hacc
      simp only [emitFaceVerticesM, eval_bind, List.length_cons]
      split_ifs
      · obtain ⟨h1, h2⟩ := ih vis seen st acc mH hacc; exact ⟨h1, by omega⟩
      · simp only [eval_bind]; split_ifs
        · obtain ⟨h1, h2⟩ := ih (vis.set! he true) seen st acc mH hacc; exact ⟨h1, by omega⟩
        · simp only [eval_bind]; split_ifs
          · simp only [eval_bind]
            obtain ⟨h1, h2⟩ := ih _ _ _ _ _ fun P hP ↦ (List.mem_cons.1 hP).elim (fun hEq ↦ hEq ▸
              ⟨(D.hedges[he]!).origX, (D.hedges[he]!).origY, pointToRegionM_eval _ _⟩) (hacc P)
            simp only [List.length_cons] at h2; exact ⟨h1, by omega⟩
          · obtain ⟨h1, h2⟩ := ih _ _ _ acc _ hacc; exact ⟨h1, by omega⟩
  have hloop : ∀ DwArr pH fP fs vis seen st acc mH, (∀ P ∈ acc, isPt P) →
      let out := (emitVerticesLoopM DwArr D users pH fP bowArr hourArr b h bMix hMix
        fs vis seen st acc mH).eval realGeomOracle |>.1
      (∀ P ∈ out, isPt P) ∧
        out.length ≤ acc.length + (fs.map fun f ↦ (D.faces[f]!).length).sum := by
    intro DwArr pH fP fs; induction fs with
    | nil => intro _ _ _ acc _ hacc; exact ⟨hacc, by simp [emitVerticesLoopM]⟩
    | cons f rest ih =>
      intro vis seen st acc mH hacc
      obtain ⟨h1, h2⟩ := hface DwArr pH fP f D.faces[f]! vis seen st acc mH hacc
      obtain ⟨h3, h4⟩ := ih _ _ _ _ _ h1
      simp only [emitVerticesLoopM, eval_bind, List.map_cons, List.sum_cons]
      exact ⟨h3, le_trans h4 (by omega)⟩
  simpa [emitVerticesM, eval_bind] using
    hloop Dw.toArray _ _ (List.range D.faces.size) _ _ 1 [] false (fun _ h ↦ by cases h)

end Papers.arxiv_2604_23330

end
