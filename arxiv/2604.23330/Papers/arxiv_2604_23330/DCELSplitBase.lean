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

public import Papers.arxiv_2604_23330.DCELGeom

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DCEL Face-Splitting Primitives, Crossing Geometry, and Arc Signs

This module provides the `GeomM R` primitives, pure core specification, query-count bound, and
rotated-cycle crossing lemmas underlying `splitFaceM` in Section 4.2 (`sec:algoHourglass`,
`main.tex:423-451`) of `arXiv:2604.23330`.

## Main definitions

* `Sign3`, `evalLineM`, `signCodeM`, `intersectEdgeM`, `classifyCycleM`, `findIdxM`,
  `setFaceLoopM`: `GeomM R` primitives with exact real semantics and linear query bounds.
* `SplitResult`, `splitFaceCore`, `splitFaceM`: face-splitting operation in `GeomM R`.
* `updateSign`: sign-vector extension for the newly inserted line `Ls[k]`.

## Main results

* `countQueries_splitFaceM_le`: splitting face `f` takes at most `16 * (D.faces[f]!).length + 25`
  operations.
* `array_size_set!`, `array_getElem!_set!_self`: array-update helpers shared across DCEL mutations.
* `edgeCrossPt_spec`, `rotated_cycle_signs`: exact crossing-point and arc-sign partition on the
  rotated boundary cycle of a crossed face.
* `cellOpen_updateSign_nonempty`: both child open cells of a crossed face are nonempty.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Small `Array` and `List` helper lemmas -/

theorem array_size_set! {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!]

theorem array_getElem!_set!_self {α : Type*} [Inhabited α] (a : Array α) {i : ℕ}
    (hi : i < a.size) (v : α) : (a.set! i v)[i]! = v := by
  have hi' : i < (a.set! i v).size := by simpa [Array.set!] using hi
  rw [getElem!_pos (a.set! i v) i hi']
  simp [Array.setIfInBounds, hi]

theorem array_getElem!_set!_ne {α : Type*} [Inhabited α] (a : Array α) {i j : ℕ}
    (hne : j ≠ i) (v : α) : (a.set! i v)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simpa [Array.set!] using hj
    rw [getElem!_pos (a.set! i v) j hj', getElem!_pos a j hj]
    simp only [Array.set!, Array.setIfInBounds]
    split_ifs with hi
    · rw [Array.getElem_set_ne hi (by omega) hne.symm]
    · rfl
  · have hj' : ¬ j < (a.set! i v).size := by simpa [Array.set!] using hj
    rw [getElem!_neg (a.set! i v) j hj', getElem!_neg a j hj]

theorem array_getElem!_push_lt {α : Type*} [Inhabited α] (a : Array α) (v : α) {j : ℕ}
    (hj : j < a.size) : (a.push v)[j]! = a[j]! := by
  have hj' : j < (a.push v).size := by simp; omega
  rw [getElem!_pos (a.push v) j hj', getElem!_pos a j hj, Array.getElem_push_lt hj]

theorem array_getElem!_push_eq {α : Type*} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  have h : a.size < (a.push v).size := by simp
  rw [getElem!_pos (a.push v) a.size h, Array.getElem_push_eq]

/-- Pure helper: update `.face := fNew` on all half-edge IDs in `ids`. -/
def setFacePure {R : Type} [Inhabited R] (hs : Array (HalfEdge R)) :
    List ℕ → ℕ → Array (HalfEdge R)
  | [], _ => hs
  | h :: tl, fNew => setFacePure (hs.set! h { hs[h]! with face := fNew }) tl fNew

theorem setFacePure_nil {R : Type} [Inhabited R] (hs : Array (HalfEdge R)) (fNew : ℕ) :
    setFacePure hs [] fNew = hs := by rfl

theorem setFacePure_cons {R : Type} [Inhabited R] (hs : Array (HalfEdge R)) (h : ℕ)
    (tl : List ℕ) (fNew : ℕ) :
    setFacePure hs (h :: tl) fNew =
      setFacePure (hs.set! h { hs[h]! with face := fNew }) tl fNew := by rfl

theorem size_setFacePure {R : Type} [Inhabited R] (hs : Array (HalfEdge R)) (ids : List ℕ)
    (fNew : ℕ) : (setFacePure hs ids fNew).size = hs.size := by
  induction ids generalizing hs with
  | nil => rfl
  | cons h tl ih => rw [setFacePure_cons, ih, array_size_set!]

theorem getElem!_setFacePure_not_mem {R : Type} [Inhabited R] (hs : Array (HalfEdge R))
    (ids : List ℕ) (fNew j : ℕ) (hj : j ∉ ids) :
    (setFacePure hs ids fNew)[j]! = hs[j]! := by
  induction ids generalizing hs with
  | nil => rfl
  | cons h tl ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [setFacePure_cons, ih _ hj.2, array_getElem!_set!_ne hs hj.1]

theorem getElem!_setFacePure_mem {R : Type} [Inhabited R] (hs : Array (HalfEdge R))
    (ids : List ℕ) (fNew j : ℕ) (hj : j ∈ ids) (hlt : j < hs.size) :
    (setFacePure hs ids fNew)[j]! = { hs[j]! with face := fNew } := by
  induction ids generalizing hs with
  | nil => cases hj
  | cons h tl ih =>
    rw [setFacePure_cons]
    by_cases hmem : j ∈ tl
    · have hsz : j < (hs.set! h { hs[h]! with face := fNew }).size := by
        simpa [array_size_set!] using hlt
      rw [ih _ hmem hsz]
      by_cases heq : j = h
      · subst heq; rw [array_getElem!_set!_self hs hlt]
      · rw [array_getElem!_set!_ne hs heq]
    · have heq : j = h := (List.mem_cons.1 hj).resolve_right hmem
      subst heq
      rw [getElem!_setFacePure_not_mem _ tl fNew j hmem, array_getElem!_set!_self hs hlt]

/-! ### Part 2: `GeomM R` line evaluation, sign classification, and crossing primitives -/

/-- Three-way sign classification of a scalar `v` relative to `0`. -/
inductive Sign3 where
  | neg
  | zero
  | pos
  deriving DecidableEq, Inhabited

/-- Evaluate `ld.slope * x - y + ld.intercept` (`= ℓ.toLine2D.eval (mkPt x y)`). -/
def evalLineM {R : Type} (ld : LineData R) (x y : R) : GeomM R R := do
  let ax ← gMul ld.slope x
  let d ← gSub ax y
  gAdd d ld.intercept

theorem eval_evalLineM (ℓ : NonVerticalLine) (x y : ℝ) :
    (evalLineM ℓ.toData x y).eval realGeomOracle = ℓ.toLine2D.eval (mkPt x y) := by
  simp only [evalLineM, NonVerticalLine.toData_slope, NonVerticalLine.toData_intercept,
    NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, eval_bind, eval_gMul, eval_gSub, eval_gAdd, mkPt_zero, mkPt_one]
  ring

theorem countQueries_evalLineM_le (ld : LineData ℝ) (x y : ℝ) :
    (evalLineM ld x y).countQueries realGeomOracle ≤ 3 := by
  simp only [evalLineM, countQueries_bind, countQueries_gMul, countQueries_gSub,
    countQueries_gAdd]; omega

/-- Classify scalar `v` as `.neg` (`< 0`), `.pos` (`> 0`), or `.zero` (`= 0`). -/
def signCodeM {R : Type} (v : R) : GeomM R Sign3 := do
  let z ← gConst 0
  let hlt ← gLt v z
  if hlt then pure .neg
  else
    let hgt ← gLt z v
    if hgt then pure .pos else pure .zero

theorem eval_signCodeM_neg (v : ℝ) :
    (signCodeM v).eval realGeomOracle = .neg ↔ v < 0 := by
  simp only [signCodeM, eval_bind, eval_gConst, Rat.cast_zero]
  by_cases h : v < 0
  · have ht : (gLt v 0).eval realGeomOracle = true := (eval_gLt_eq_true v 0).2 h
    simp [ht, h]
  · have hf : (gLt v 0).eval realGeomOracle = false := by
      cases hb : (gLt v 0).eval realGeomOracle
      · rfl
      · exact absurd ((eval_gLt_eq_true v 0).1 hb) h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, eval_bind]
    split_ifs <;> simp [h]

theorem eval_signCodeM_pos (v : ℝ) :
    (signCodeM v).eval realGeomOracle = .pos ↔ 0 < v := by
  simp only [signCodeM, eval_bind, eval_gConst, Rat.cast_zero]
  by_cases h1 : v < 0
  · have ht : (gLt v 0).eval realGeomOracle = true := (eval_gLt_eq_true v 0).2 h1
    simp only [ht, ↓reduceIte, eval_pure, reduceCtorEq, false_iff]; linarith
  · have hf : (gLt v 0).eval realGeomOracle = false := by
      cases hb : (gLt v 0).eval realGeomOracle
      · rfl
      · exact absurd ((eval_gLt_eq_true v 0).1 hb) h1
    simp only [hf, Bool.false_eq_true, ↓reduceIte, eval_bind]
    by_cases h2 : 0 < v
    · have ht2 : (gLt 0 v).eval realGeomOracle = true := (eval_gLt_eq_true 0 v).2 h2
      simp [ht2, h2]
    · have hf2 : (gLt 0 v).eval realGeomOracle = false := by
        cases hb : (gLt 0 v).eval realGeomOracle
        · rfl
        · exact absurd ((eval_gLt_eq_true 0 v).1 hb) h2
      simp [hf2, h2]

theorem eval_signCodeM_zero (v : ℝ) :
    (signCodeM v).eval realGeomOracle = .zero ↔ v = 0 := by
  constructor
  · intro hz
    have h1 : ¬ v < 0 := fun h ↦ by
      have := (eval_signCodeM_neg v).2 h; rw [hz] at this; cases this
    have h2 : ¬ 0 < v := fun h ↦ by
      have := (eval_signCodeM_pos v).2 h; rw [hz] at this; cases this
    linarith
  · intro hv
    cases hc : (signCodeM v).eval realGeomOracle
    · linarith [(eval_signCodeM_neg v).1 hc]
    · rfl
    · linarith [(eval_signCodeM_pos v).1 hc]

theorem countQueries_signCodeM_le (v : ℝ) :
    (signCodeM v).countQueries realGeomOracle ≤ 3 := by
  simp only [signCodeM, countQueries_bind, countQueries_gConst, countQueries_gLt]
  split_ifs
  · simp only [countQueries_pure]; omega
  · simp only [countQueries_bind, countQueries_gLt]
    split_ifs <;> simp only [countQueries_pure] <;> omega

/-- Compute crossing point `edgeCrossPt e so sd` of half-edge `e` with `ℓ` in `O(1)` queries. -/
def intersectEdgeM {R : Type} (e : HalfEdge R) (so sd : R) : GeomM R (R × R) := do
  let z ← gConst 0
  let hz ← gEq so z
  if hz then pure (e.origX, e.origY)
  else
    let den ← gSub so sd
    let t ← gDiv so den
    let one ← gConst 1
    let omt ← gSub one t
    let tx1 ← gMul omt e.origX
    let tx2 ← gMul t e.dstX
    let qx ← gAdd tx1 tx2
    let ty1 ← gMul omt e.origY
    let ty2 ← gMul t e.dstY
    let qy ← gAdd ty1 ty2
    pure (qx, qy)

theorem eval_intersectEdgeM (e : HalfEdge ℝ) (so sd : ℝ) :
    let q := (intersectEdgeM e so sd).eval realGeomOracle
    mkPt q.1 q.2 = edgeCrossPt e so sd := by
  simp only [intersectEdgeM, eval_bind, eval_gConst, Rat.cast_zero]
  by_cases h0 : so = 0
  · simp [h0, edgeCrossPt_zero, HalfEdge.origPt_eq]
  · have hf : (gEq so 0).eval realGeomOracle = false := by
      cases hb : (gEq so 0).eval realGeomOracle
      · rfl
      · exact absurd ((eval_gEq_eq_true so 0).1 hb) h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte, eval_bind, eval_gConst, Rat.cast_one,
      eval_gSub, eval_gDiv, eval_gMul, eval_gAdd, eval_pure, edgeCrossPt_of_ne_zero e sd h0]
    apply pt_ext <;> simp [HalfEdge.origPt_eq, HalfEdge.dstPt_eq]

theorem countQueries_intersectEdgeM_le (e : HalfEdge ℝ) (so sd : ℝ) :
    (intersectEdgeM e so sd).countQueries realGeomOracle ≤ 12 := by
  simp only [intersectEdgeM, countQueries_bind, countQueries_gConst, countQueries_gEq]
  split_ifs <;> simp [countQueries_bind, countQueries_pure]

/-- Annotated boundary half-edge entry: `(hedgeId, evalOrig, evalDst, signOrig, signDst)`. -/
abbrev EdgeAnnot (R : Type) := ℕ × R × R × Sign3 × Sign3

/-- Evaluate `ld` at both endpoints of every half-edge in `cyc`. -/
def classifyCycleM {R : Type} [Inhabited R] (D : LineArrDCEL R) (ld : LineData R) :
    List ℕ → GeomM R (List (EdgeAnnot R))
  | [] => pure []
  | h :: tl => do
    gTick
    let e := D.hedges[h]!
    let so ← evalLineM ld e.origX e.origY
    let sd ← evalLineM ld e.dstX e.dstY
    let co ← signCodeM so
    let cd ← signCodeM sd
    let rest ← classifyCycleM D ld tl
    pure ((h, so, sd, co, cd) :: rest)

theorem countQueries_classifyCycleM_le (D : LineArrDCEL ℝ) (ld : LineData ℝ) (cyc : List ℕ) :
    (classifyCycleM D ld cyc).countQueries realGeomOracle ≤ 13 * cyc.length := by
  induction cyc with
  | nil => simp [classifyCycleM]
  | cons h tl ih =>
    simp only [classifyCycleM, countQueries_bind, countQueries_gTick, countQueries_pure,
      List.length_cons]
    have h1 := countQueries_evalLineM_le ld (D.hedges[h]!).origX (D.hedges[h]!).origY
    have h2 := countQueries_evalLineM_le ld (D.hedges[h]!).dstX (D.hedges[h]!).dstY
    have h3 := countQueries_signCodeM_le ((evalLineM ld (D.hedges[h]!).origX
      (D.hedges[h]!).origY).eval realGeomOracle)
    have h4 := countQueries_signCodeM_le ((evalLineM ld (D.hedges[h]!).dstX
      (D.hedges[h]!).dstY).eval realGeomOracle)
    omega

/-- Pure specification of `classifyCycleM` over `ℝ`. -/
@[expose] noncomputable def classifyEdgePure (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (h : ℕ) :
    EdgeAnnot ℝ :=
  let e := D.hedges[h]!
  let so := ℓ.toLine2D.eval e.origPt
  let sd := ℓ.toLine2D.eval e.dstPt
  (h, so, sd, (signCodeM so).eval realGeomOracle, (signCodeM sd).eval realGeomOracle)

@[simp] theorem classifyEdgePure_fst (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (h : ℕ) :
    (classifyEdgePure D ℓ h).1 = h := rfl
@[simp] theorem classifyEdgePure_evalOrig (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (h : ℕ) :
    (classifyEdgePure D ℓ h).2.1 = ℓ.toLine2D.eval (D.hedges[h]!).origPt := rfl
@[simp] theorem classifyEdgePure_evalDst (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (h : ℕ) :
    (classifyEdgePure D ℓ h).2.2.1 = ℓ.toLine2D.eval (D.hedges[h]!).dstPt := rfl
@[simp] theorem classifyEdgePure_signOrig (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (h : ℕ) :
    (classifyEdgePure D ℓ h).2.2.2.1 =
      (signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).origPt)).eval realGeomOracle := rfl
@[simp] theorem classifyEdgePure_signDst (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (h : ℕ) :
    (classifyEdgePure D ℓ h).2.2.2.2 =
      (signCodeM (ℓ.toLine2D.eval (D.hedges[h]!).dstPt)).eval realGeomOracle := rfl

theorem eval_classifyCycleM (D : LineArrDCEL ℝ) (ℓ : NonVerticalLine) (cyc : List ℕ) :
    (classifyCycleM D ℓ.toData cyc).eval realGeomOracle =
      cyc.map (classifyEdgePure D ℓ) := by
  induction cyc with
  | nil => rfl
  | cons h tl ih =>
    simp only [classifyCycleM, eval_bind, eval_evalLineM, eval_pure, ih, List.map_cons,
      classifyEdgePure, HalfEdge.origPt_eq, HalfEdge.dstPt_eq]

/-- Pure first-index search on a list. -/
def findIdxPure {α : Type*} (p : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => if p x then 0 else 1 + findIdxPure p xs

/-- Monadic first-index search charging one `gTick` per examined element. -/
def findIdxM {R α : Type} (p : α → Bool) : List α → GeomM R ℕ
  | [] => pure 0
  | x :: xs => do
    gTick
    if p x then pure 0
    else
      let r ← findIdxM p xs
      pure (1 + r)

theorem eval_findIdxM {α : Type} (p : α → Bool) (xs : List α) :
    (findIdxM (R := ℝ) p xs).eval realGeomOracle = findIdxPure p xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [findIdxM, findIdxPure, eval_bind]
    split_ifs <;> simp [eval_pure, ih]

theorem countQueries_findIdxM_le {α : Type} (p : α → Bool) (xs : List α) :
    (findIdxM (R := ℝ) p xs).countQueries realGeomOracle ≤ xs.length := by
  induction xs with
  | nil => simp [findIdxM]
  | cons x tl ih =>
    simp only [findIdxM, countQueries_bind, countQueries_gTick, List.length_cons]
    split_ifs
    · simp only [countQueries_pure]; omega
    · simp only [countQueries_bind, countQueries_pure]; omega

theorem findIdxPure_eq_of_unique {α : Type*} {p : α → Bool} {xs : List α} {idx : ℕ}
    (hidx : idx < xs.length) (hp : p xs[idx] = true)
    (huniq : ∀ j (hj : j < xs.length), p xs[j] = true → j = idx) :
    findIdxPure p xs = idx := by
  induction xs generalizing idx with
  | nil => cases hidx
  | cons x tl ih =>
    simp only [findIdxPure]
    by_cases hx : p x = true
    · have h0 := huniq 0 (by simp) (by simpa using hx)
      simp [hx, h0]
    · have hne0 : idx ≠ 0 := fun h0 ↦ hx (by simpa [h0] using hp)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      have hm : m < tl.length := by simp at hidx; omega
      have hpm : p tl[m] = true := by simpa using hp
      have hm_u : ∀ j (hj : j < tl.length), p tl[j] = true → j = m := by
        intro j hj hpj
        have := huniq (j + 1) (by simp; omega) (by simpa using hpj)
        omega
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rw [ih hm hpm hm_u]; omega

/-- Monadic `.face := fNew` update charging one `gTick` per element of `ids`. -/
def setFaceLoopM {R : Type} [Inhabited R] (hs : Array (HalfEdge R)) :
    List ℕ → ℕ → GeomM R (Array (HalfEdge R))
  | [], _ => pure hs
  | h :: tl, fNew => do
    gTick
    let hs' := hs.set! h { hs[h]! with face := fNew }
    setFaceLoopM hs' tl fNew

theorem eval_setFaceLoopM (hs : Array (HalfEdge ℝ)) (ids : List ℕ) (fNew : ℕ) :
    (setFaceLoopM hs ids fNew).eval realGeomOracle = setFacePure hs ids fNew := by
  induction ids generalizing hs with
  | nil => rfl
  | cons h tl ih => simp [setFaceLoopM, setFacePure_cons, eval_bind, ih]

theorem countQueries_setFaceLoopM_le (hs : Array (HalfEdge ℝ)) (ids : List ℕ) (fNew : ℕ) :
    (setFaceLoopM hs ids fNew).countQueries realGeomOracle ≤ ids.length := by
  induction ids generalizing hs with
  | nil => simp [setFaceLoopM]
  | cons h tl ih =>
    simp only [setFaceLoopM, countQueries_bind, countQueries_gTick, List.length_cons]
    have h1 := ih (hs.set! h { hs[h]! with face := fNew })
    dsimp only at h1 ⊢
    omega

/-- Entry-edge Boolean test on `(Sign3, Sign3)`: `(co = .neg ∨ co = .zero) ∧ cd = .pos`. -/
@[expose] def isEntryCode (co cd : Sign3) : Bool :=
  (co != .pos) && (cd == .pos)

/-- Exit-edge Boolean test on `(Sign3, Sign3)`: `(co = .pos ∨ co = .zero) ∧ cd = .neg`. -/
@[expose] def isExitCode (co cd : Sign3) : Bool :=
  (co != .neg) && (cd == .neg)

theorem isEntryCode_iff (so sd : ℝ) :
    isEntryCode ((signCodeM so).eval realGeomOracle) ((signCodeM sd).eval realGeomOracle) = true ↔
      isEntrySign so sd := by
  simp only [isEntryCode, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, eval_signCodeM_pos,
    isEntrySign_iff]
  constructor
  · rintro ⟨hne, hd⟩
    cases hc : (signCodeM so).eval realGeomOracle
    · exact Or.inl ⟨(eval_signCodeM_neg so).1 hc, hd⟩
    · exact Or.inr ⟨(eval_signCodeM_zero so).1 hc, hd⟩
    · exact absurd hc hne
  · rintro (⟨ho, hd⟩ | ⟨ho, hd⟩)
    · exact ⟨by rw [(eval_signCodeM_neg so).2 ho]; decide, hd⟩
    · exact ⟨by rw [(eval_signCodeM_zero so).2 ho]; decide, hd⟩

theorem isExitCode_iff (so sd : ℝ) :
    isExitCode ((signCodeM so).eval realGeomOracle) ((signCodeM sd).eval realGeomOracle) = true ↔
      isExitSign so sd := by
  simp only [isExitCode, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, eval_signCodeM_neg,
    isExitSign_iff]
  constructor
  · rintro ⟨hne, hd⟩
    cases hc : (signCodeM so).eval realGeomOracle
    · exact absurd hc hne
    · exact Or.inr ⟨(eval_signCodeM_zero so).1 hc, hd⟩
    · exact Or.inl ⟨(eval_signCodeM_pos so).1 hc, hd⟩
  · rintro (⟨ho, hd⟩ | ⟨ho, hd⟩)
    · exact ⟨by rw [(eval_signCodeM_pos so).2 ho]; decide, hd⟩
    · exact ⟨by rw [(eval_signCodeM_zero so).2 ho]; decide, hd⟩

/-! ### Part 3: `SplitResult`, `splitFaceCore`, and `splitFaceM` -/

/-- Result of splitting a single crossed face `f` along line `k`. -/
structure SplitResult (R : Type) where
  /-- Updated DCEL after splitting face `f`. -/
  dcel : LineArrDCEL R
  /-- Index of the newly created half-face. -/
  fNew : ℕ
  /-- Optional pair of half-edge IDs replacing the entry edge when split. -/
  inSplit : Option (ℕ × ℕ)
  /-- Original ID of the exit half-edge where line `k` leaves face `f`. -/
  outHedgeOrig : ℕ
  /-- Optional pair of half-edge IDs replacing the exit edge when split. -/
  outSplit : Option (ℕ × ℕ)
  /-- Original twin half-edge ID across the exit edge (`none` on box boundary). -/
  outTwinOrig : Option ℕ

/-- Pure pre-update assembly shared by `splitFaceCore` and `splitFaceM`. -/
@[expose] def splitFaceBuild {R : Type} [Inhabited R] (D : LineArrDCEL R) (k f : ℕ)
    (prevTwinPair : Option (ℕ × ℕ)) (rot : List (EdgeAnnot R)) (jOut : ℕ)
    (qIn qOut : R × R) :
    Array (HalfEdge R) × List ℕ × List ℕ × List ℕ ×
      Option (ℕ × ℕ) × Option (ℕ × ℕ) × Option ℕ :=
  let hIn := rot[0]!.1
  let coIn := rot[0]!.2.2.2.1
  let hOut := rot[jOut]!.1
  let coOut := rot[jOut]!.2.2.2.1
  let loMid := ((rot.take jOut).drop 1).map Prod.fst
  let hiMid := (rot.drop (jOut + 1)).map Prod.fst
  let eIn := D.hedges[hIn]!
  let eOut := D.hedges[hOut]!
  let fNew := D.faces.size
  let hs0 := D.hedges
  let (hs1, inLoList, inHiList, inSplit) :=
    if coIn == .neg then
      let (twHi, twLo) := match prevTwinPair with
        | some (th, tl) => (some th, some tl)
        | none => (none, none)
      let hInHi := hs0.size
      let hs_a := hs0.push { eIn with dstX := qIn.1, dstY := qIn.2, twin := twHi, face := fNew }
      let hInLo := hs_a.size
      let hs_b := hs_a.push { eIn with origX := qIn.1, origY := qIn.2, twin := twLo, face := f }
      let hs_c := match prevTwinPair with
        | some (th, tl) =>
          let hs_t := hs_b.set! th { hs_b[th]! with twin := some hInHi }
          hs_t.set! tl { hs_t[tl]! with twin := some hInLo }
        | none => hs_b
      (hs_c, [hInLo], [hInHi], some (hInHi, hInLo))
    else
      (hs0, [hIn], [], none)
  let (hs2, outLoList, outHiList, outSplit) :=
    if coOut == .pos then
      let hOutLo := hs1.size
      let hs_a := hs1.push { eOut with dstX := qOut.1, dstY := qOut.2, twin := none, face := f }
      let hOutHi := hs_a.size
      let hs_b := hs_a.push
        { eOut with origX := qOut.1, origY := qOut.2, twin := none, face := fNew }
      (hs_b, [hOutLo], [hOutHi], some (hOutHi, hOutLo))
    else
      (hs1, [], [hOut], none)
  let hChordLo := hs2.size
  let hChordHi := hs2.size + 1
  let hs3 := (hs2.push
    { origX := qOut.1, origY := qOut.2, dstX := qIn.1, dstY := qIn.2,
      supp := .arrLine k, sign := true, twin := some hChordHi, face := f }).push
    { origX := qIn.1, origY := qIn.2, dstX := qOut.1, dstY := qOut.2,
      supp := .arrLine k, sign := false, twin := some hChordLo, face := fNew }
  let cycLo := inLoList ++ loMid ++ outLoList ++ [hChordLo]
  let cycHi := [hChordHi] ++ outHiList ++ hiMid ++ inHiList
  (hs3, cycLo, cycHi, outHiList ++ hiMid, inSplit, outSplit, eOut.twin)

theorem splitFaceBuild_hiUpd_length_le {R : Type} [Inhabited R] (D : LineArrDCEL R) (k f : ℕ)
    (prevTwinPair : Option (ℕ × ℕ)) (rot : List (EdgeAnnot R)) (jOut : ℕ) (qIn qOut : R × R) :
    (splitFaceBuild D k f prevTwinPair rot jOut qIn qOut).2.2.2.1.length ≤ rot.length + 1 := by
  dsimp only [splitFaceBuild]
  split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_map,
    List.length_drop] <;> omega

/-- Explicit specification of `splitFaceBuild` given concrete entry/exit edge indices and middle
edge lists. -/
theorem splitFaceBuild_eq {R : Type} [Inhabited R] (D : LineArrDCEL R) (k f : ℕ)
    (prevTwinPair : Option (ℕ × ℕ)) (rot : List (EdgeAnnot R)) (jOut : ℕ) (qIn qOut : R × R)
    {hIn hOut : ℕ} {loMid hiMid : List ℕ}
    (hr0 : rot[0]!.1 = hIn) (hrOut : rot[jOut]!.1 = hOut)
    (hlo : ((rot.take jOut).drop 1).map Prod.fst = loMid)
    (hhi : (rot.drop (jOut + 1)).map Prod.fst = hiMid) :
    splitFaceBuild D k f prevTwinPair rot jOut qIn qOut =
      let coIn := rot[0]!.2.2.2.1
      let coOut := rot[jOut]!.2.2.2.1
      let eIn := D.hedges[hIn]!
      let eOut := D.hedges[hOut]!
      let fNew := D.faces.size
      let hs0 := D.hedges
      let step1 :=
        if coIn == .neg then
          let (twHi, twLo) := match prevTwinPair with
            | some (th, tl) => (some th, some tl)
            | none => (none, none)
          let hInHi := hs0.size
          let hs_a := hs0.push
            { eIn with dstX := qIn.1, dstY := qIn.2, twin := twHi, face := fNew }
          let hInLo := hs_a.size
          let hs_b := hs_a.push
            { eIn with origX := qIn.1, origY := qIn.2, twin := twLo, face := f }
          let hs_c := match prevTwinPair with
            | some (th, tl) =>
              let hs_t := hs_b.set! th { hs_b[th]! with twin := some hInHi }
              hs_t.set! tl { hs_t[tl]! with twin := some hInLo }
            | none => hs_b
          (hs_c, [hInLo], [hInHi], some (hInHi, hInLo))
        else (hs0, [hIn], [], none)
      let step2 :=
        if coOut == .pos then
          let hOutLo := step1.1.size
          let hs_a := step1.1.push
            { eOut with dstX := qOut.1, dstY := qOut.2, twin := none, face := f }
          let hOutHi := hs_a.size
          let hs_b := hs_a.push
            { eOut with origX := qOut.1, origY := qOut.2, twin := none, face := fNew }
          (hs_b, [hOutLo], [hOutHi], some (hOutHi, hOutLo))
        else (step1.1, [], [hOut], none)
      let hChordLo := step2.1.size
      let hChordHi := step2.1.size + 1
      let hs3 := (step2.1.push
        { origX := qOut.1, origY := qOut.2, dstX := qIn.1, dstY := qIn.2,
          supp := .arrLine k, sign := true, twin := some hChordHi, face := f }).push
        { origX := qIn.1, origY := qIn.2, dstX := qOut.1, dstY := qOut.2,
          supp := .arrLine k, sign := false, twin := some hChordLo, face := fNew }
      let cycLo := step1.2.1 ++ loMid ++ step2.2.1 ++ [hChordLo]
      let cycHi := [hChordHi] ++ step2.2.2.1 ++ hiMid ++ step1.2.2.1
      (hs3, cycLo, cycHi, step2.2.2.1 ++ hiMid, step1.2.2.2, step2.2.2.2, eOut.twin) := by
  dsimp only [splitFaceBuild]
  rw [hr0, hrOut, hlo, hhi]

/-- Pure half-edge/face update performed by `splitFaceM` once `(rot, jOut, qIn, qOut)` are known. -/
@[expose] def splitFaceCore {R : Type} [Inhabited R] (D : LineArrDCEL R) (k f : ℕ)
    (prevTwinPair : Option (ℕ × ℕ)) (rot : List (EdgeAnnot R)) (jOut : ℕ)
    (qIn qOut : R × R) : SplitResult R :=
  let bld := splitFaceBuild D k f prevTwinPair rot jOut qIn qOut
  let hs4 := setFacePure bld.1 bld.2.2.2.1 D.faces.size
  let faces' := (D.faces.set! f bld.2.1).push bld.2.2.1
  { dcel := { D with hedges := hs4, faces := faces' }
    fNew := D.faces.size
    inSplit := bld.2.2.2.2.1
    outHedgeOrig := rot[jOut]!.1
    outSplit := bld.2.2.2.2.2.1
    outTwinOrig := bld.2.2.2.2.2.2 }

/-- Field-level characterization of `splitFaceCore` given `splitFaceBuild`. -/
theorem splitFaceCore_eq {R : Type} [Inhabited R] (D : LineArrDCEL R) (k f : ℕ)
    (prevTwinPair : Option (ℕ × ℕ)) (rot : List (EdgeAnnot R)) (jOut : ℕ) (qIn qOut : R × R)
    {hs3 : Array (HalfEdge R)} {cycLo cycHi hiUpd : List ℕ}
    {inSplit outSplit : Option (ℕ × ℕ)} {outTwin : Option ℕ} {hOut : ℕ}
    (hbld : splitFaceBuild D k f prevTwinPair rot jOut qIn qOut =
      (hs3, cycLo, cycHi, hiUpd, inSplit, outSplit, outTwin))
    (hrOut : rot[jOut]!.1 = hOut) :
    splitFaceCore D k f prevTwinPair rot jOut qIn qOut =
      { dcel := { D with
          hedges := setFacePure hs3 hiUpd D.faces.size
          faces := (D.faces.set! f cycLo).push cycHi }
        fNew := D.faces.size
        inSplit := inSplit
        outHedgeOrig := hOut
        outSplit := outSplit
        outTwinOrig := outTwin } := by
  dsimp only [splitFaceCore]
  rw [hbld, hrOut]

/-- Split crossed face `f` of `D` along line `k` (`ld = Ls[k].toData`) in `O(deg(f))` queries. -/
def splitFaceM {R : Type} [Inhabited R] (D : LineArrDCEL R) (k : ℕ) (ld : LineData R)
    (f : ℕ) (prevTwinPair : Option (ℕ × ℕ)) : GeomM R (SplitResult R) := do
  let cyc := D.faces[f]!
  let ann ← classifyCycleM D ld cyc
  let iIn ← findIdxM (fun a : EdgeAnnot R ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  let rot := ann.drop iIn ++ ann.take iIn
  let jOut ← findIdxM (fun a : EdgeAnnot R ↦ isExitCode a.2.2.2.1 a.2.2.2.2) rot
  let qIn ← intersectEdgeM (D.hedges[rot[0]!.1]!) rot[0]!.2.1 rot[0]!.2.2.1
  let qOut ← intersectEdgeM (D.hedges[rot[jOut]!.1]!) rot[jOut]!.2.1 rot[jOut]!.2.2.1
  let bld := splitFaceBuild D k f prevTwinPair rot jOut qIn qOut
  let hs4 ← setFaceLoopM bld.1 bld.2.2.2.1 D.faces.size
  let faces' := (D.faces.set! f bld.2.1).push bld.2.2.1
  pure
    { dcel := { D with hedges := hs4, faces := faces' }
      fNew := D.faces.size
      inSplit := bld.2.2.2.2.1
      outHedgeOrig := rot[jOut]!.1
      outSplit := bld.2.2.2.2.2.1
      outTwinOrig := bld.2.2.2.2.2.2 }

theorem countQueries_splitFaceM_le (D : LineArrDCEL ℝ) (k : ℕ) (ld : LineData ℝ)
    (f : ℕ) (prevTwinPair : Option (ℕ × ℕ)) :
    (splitFaceM D k ld f prevTwinPair).countQueries realGeomOracle ≤
      16 * (D.faces[f]!).length + 25 := by
  simp only [splitFaceM, countQueries_bind, countQueries_pure]
  set cyc := D.faces[f]!
  set ann := (classifyCycleM D ld cyc).eval realGeomOracle
  have hann_len : ann.length = cyc.length := by
    have hlen : ∀ (L : List ℕ),
        ((classifyCycleM D ld L).eval realGeomOracle).length = L.length := by
      intro L; induction L with
      | nil => rfl
      | cons h tl ih => simp [classifyCycleM, eval_bind, ih]
    exact hlen cyc
  have hc1 := countQueries_classifyCycleM_le D ld cyc
  have hc2 := countQueries_findIdxM_le
    (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  set iIn := (findIdxM (R := ℝ) (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2)
    ann).eval realGeomOracle
  set rot := ann.drop iIn ++ ann.take iIn
  have hrot_len : rot.length = cyc.length := by
    simp only [rot, List.length_append, List.length_drop, List.length_take]
    omega
  have hc3 := countQueries_findIdxM_le
    (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2) rot
  set jOut := (findIdxM (R := ℝ) (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
    rot).eval realGeomOracle
  have hc4 := countQueries_intersectEdgeM_le (D.hedges[rot[0]!.1]!) rot[0]!.2.1 rot[0]!.2.2.1
  have hc5 := countQueries_intersectEdgeM_le (D.hedges[rot[jOut]!.1]!)
    rot[jOut]!.2.1 rot[jOut]!.2.2.1
  set qIn := (intersectEdgeM (D.hedges[rot[0]!.1]!) rot[0]!.2.1 rot[0]!.2.2.1).eval realGeomOracle
  set qOut := (intersectEdgeM (D.hedges[rot[jOut]!.1]!) rot[jOut]!.2.1 rot[jOut]!.2.2.1).eval
    realGeomOracle
  have hc6 := countQueries_setFaceLoopM_le
    (splitFaceBuild D k f prevTwinPair rot jOut qIn qOut).1
    (splitFaceBuild D k f prevTwinPair rot jOut qIn qOut).2.2.2.1 D.faces.size
  have hlen6 := splitFaceBuild_hiUpd_length_le D k f prevTwinPair rot jOut qIn qOut
  omega

/-- Pure wrapper linking `splitFaceM.eval` to `splitFaceCore`. -/
theorem eval_splitFaceM_eq_core (D : LineArrDCEL ℝ) (k : ℕ) (ℓ : NonVerticalLine)
    (f : ℕ) (prevTwinPair : Option (ℕ × ℕ)) :
    let ann := (D.faces[f]!).map (classifyEdgePure D ℓ)
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let rot := ann.drop iIn ++ ann.take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2) rot
    let qIn := (intersectEdgeM (D.hedges[rot[0]!.1]!) rot[0]!.2.1 rot[0]!.2.2.1).eval
      realGeomOracle
    let qOut := (intersectEdgeM (D.hedges[rot[jOut]!.1]!) rot[jOut]!.2.1 rot[jOut]!.2.2.1).eval
      realGeomOracle
    (splitFaceM D k ℓ.toData f prevTwinPair).eval realGeomOracle =
      splitFaceCore D k f prevTwinPair rot jOut qIn qOut := by
  simp only [splitFaceM, splitFaceCore, eval_bind, eval_classifyCycleM, eval_findIdxM,
    eval_setFaceLoopM, eval_pure]

/-! ### Part 4: Crossing-point, arc-sign, and rotated-cycle geometric lemmas -/

/-- Exact crossing-point properties for any entry or exit edge of a valid face. -/
theorem edgeCrossPt_spec {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) {h : ℕ} (hh : h ∈ D.faces[f]!)
    (hcross : isEntrySign ((Ls[k]).toLine2D.eval (D.hedges[h]!).origPt)
                ((Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt) ∨
              isExitSign ((Ls[k]).toLine2D.eval (D.hedges[h]!).origPt)
                ((Ls[k]).toLine2D.eval (D.hedges[h]!).dstPt)) :
    let e := D.hedges[h]!
    let s := (Ls[k]).toLine2D.eval
    let q := edgeCrossPt e (s e.origPt) (s e.dstPt)
    s q = 0 ∧ cellClosed Ls k D.xm D.ym σ q ∧ (e.supp.toLine Ls D.xm D.ym).eval q = 0 ∧
    (s e.origPt ≠ 0 →
      let t := s e.origPt / (s e.origPt - s e.dstPt)
      0 < t ∧ t < 1 ∧ q = (1 - t) • e.origPt + t • e.dstPt) := by
  intro e s q
  have hg := hfv.edge_geom h hh
  by_cases hz : s e.origPt = 0
  · have hq : q = e.origPt := by simp only [q, hz, edgeCrossPt_zero]
    rw [hq]
    exact ⟨hz, hg.2.2.2.1, hg.2.1, fun hne ↦ absurd hz hne⟩
  · have hden_ne : s e.origPt - s e.dstPt ≠ 0 := by
      rcases hcross with (⟨ho, hd⟩ | ⟨ho, _⟩) | (⟨ho, hd⟩ | ⟨ho, _⟩)
      · linarith
      · exact absurd ho hz
      · linarith
      · exact absurd ho hz
    set t := s e.origPt / (s e.origPt - s e.dstPt)
    have ht : 0 < t ∧ t < 1 := by
      rcases hcross with (⟨ho, hd⟩ | ⟨ho, _⟩) | (⟨ho, hd⟩ | ⟨ho, _⟩)
      · exact ⟨div_pos_of_neg_of_neg ho (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
      · exact absurd ho hz
      · exact ⟨div_pos ho (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · exact absurd ho hz
    have hq : q = (1 - t) • e.origPt + t • e.dstPt := edgeCrossPt_of_ne_zero e (s e.dstPt) hz
    refine ⟨?_, ?_, ?_, fun _ ↦ ⟨ht.1, ht.2, hq⟩⟩
    · rw [hq]; dsimp only [s]; rw [Line2D.eval_affine_comb]
      dsimp only [t]; field_simp [hden_ne]; ring
    · intro s' hs'
      have h1 := hg.2.2.2.1 s' hs'; have h2 := hg.2.2.2.2 s' hs'
      rw [hq, lineSatClosed_iff_eval, Line2D.eval_affine_comb]
      rw [lineSatClosed_iff_eval] at h1 h2; split_ifs at h1 h2 ⊢ <;> nlinarith
    · rw [hq, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring

/-- **Exact arc-sign partition on the rotated cycle of a crossed face**:
After rotating `cyc` to start at the unique entry edge `iIn`, the unique exit edge sits at
`0 < jOut < cyc.length`, every edge at `0 < j < jOut` has `s(orig) > 0` and `s(dst) ≥ 0`,
and every edge at `jOut < j < cyc.length` has `s(orig) < 0` and `s(dst) ≤ 0`. -/
theorem rotated_cycle_signs {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0) :
    let cyc := D.faces[f]!
    let s : Pt → ℝ := (Ls[k]).toLine2D.eval
    let ann := cyc.map (classifyEdgePure D Ls[k])
    let iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
    let rot := ann.drop iIn ++ ann.take iIn
    let jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2) rot
    let cycRot := cyc.drop iIn ++ cyc.take iIn
    iIn < cyc.length ∧ 0 < jOut ∧ jOut < cyc.length ∧
    rot = cycRot.map (classifyEdgePure D Ls[k]) ∧
    (∀ j, j < cyc.length →
      (D.hedges[cycRot[j]!]!).dstPt = (D.hedges[cycRot[(j + 1) % cyc.length]!]!).origPt) ∧
    isEntrySign (s (D.hedges[cycRot[0]!]!).origPt) (s (D.hedges[cycRot[0]!]!).dstPt) ∧
    isExitSign (s (D.hedges[cycRot[jOut]!]!).origPt) (s (D.hedges[cycRot[jOut]!]!).dstPt) ∧
    (edgeCrossPt (D.hedges[cycRot[0]!]!) (s (D.hedges[cycRot[0]!]!).origPt)
      (s (D.hedges[cycRot[0]!]!).dstPt)) 0 < q₀ 0 ∧
    q₀ 0 < (edgeCrossPt (D.hedges[cycRot[jOut]!]!) (s (D.hedges[cycRot[jOut]!]!).origPt)
      (s (D.hedges[cycRot[jOut]!]!).dstPt)) 0 ∧
    (∀ j, 0 < j → j < jOut →
      0 < s (D.hedges[cycRot[j]!]!).origPt ∧ 0 ≤ s (D.hedges[cycRot[j]!]!).dstPt) ∧
    (∀ j, jOut < j → j < cyc.length →
      s (D.hedges[cycRot[j]!]!).origPt < 0 ∧ s (D.hedges[cycRot[j]!]!).dstPt ≤ 0) := by
  intro cyc s ann iIn rot jOut cycRot
  obtain ⟨iIn₀, iOut₀, hiIn₀, hiOut₀, hne_io, hIn_ent, hOut_ex, hIn_uniq, hOut_uniq,
    hqIn_lt, hqOut_gt⟩ := crossedFace_unique_entry_exit hfv hk hnodup hB hq₀ hq₀_on
  have hgi : ∀ i (hi : i < cyc.length), cyc[i]! = cyc[i] := fun i hi ↦ by simp [getElem!_pos, hi]
  have hann_len : ann.length = cyc.length := List.length_map _
  have hiIn_eq : iIn = iIn₀ := by
    apply findIdxPure_eq_of_unique (by rw [hann_len]; exact hiIn₀)
    · simp only [ann, List.getElem_map, classifyEdgePure, isEntryCode_iff]
      rw [← hgi iIn₀ hiIn₀]; exact hIn_ent
    · intro j hj hpj
      have hj' : j < cyc.length := hann_len ▸ hj
      simp only [ann, List.getElem_map, classifyEdgePure, isEntryCode_iff] at hpj
      rw [← hgi j hj'] at hpj
      exact hIn_uniq j hj' hpj
  have hiIn_lt : iIn < cyc.length := hiIn_eq ▸ hiIn₀
  have hrot_eq : rot = cycRot.map (classifyEdgePure D Ls[k]) := by
    simp only [rot, cycRot, ann, List.map_append, List.map_drop, List.map_take]
  have hcycRot_len : cycRot.length = cyc.length := by
    simp only [cycRot, List.length_append, List.length_drop, List.length_take]; omega
  have hcycRot_get! : ∀ j, j < cyc.length → cycRot[j]! = cyc[(iIn + j) % cyc.length]! := by
    intro j hj
    have hlt1 : j < cycRot.length := hcycRot_len ▸ hj
    have hlt2 : (iIn + j) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    rw [getElem!_pos cycRot j hlt1, getElem!_pos cyc _ hlt2]
    dsimp only [cycRot]
    by_cases h1 : j < cyc.length - iIn
    · rw [List.getElem_append_left (by simp [List.length_drop]; omega), List.getElem_drop]
      congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [List.getElem_append_right (by simp [List.length_drop]; omega), List.getElem_take]
      congr 1
      have hsub : iIn + j = cyc.length + (j - (cyc.length - iIn)) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), List.length_drop]
  have hcycRot_chain : ∀ j, j < cyc.length →
      (D.hedges[cycRot[j]!]!).dstPt = (D.hedges[cycRot[(j + 1) % cyc.length]!]!).origPt := by
    intro j hj
    have hnxt : (j + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    rw [hcycRot_get! j hj, hcycRot_get! ((j + 1) % cyc.length) hnxt]
    have hmod1 : (iIn + (j + 1) % cyc.length) % cyc.length =
        ((iIn + j) % cyc.length + 1) % cyc.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod, add_assoc]
    rw [hmod1]
    have hcur : (iIn + j) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    rw [hgi _ hcur]
    exact hfv.cyc_chain ((iIn + j) % cyc.length) hcur
  set jOut₀ := (iOut₀ + cyc.length - iIn₀) % cyc.length
  have hjOut₀_lt : jOut₀ < cyc.length := Nat.mod_lt _ (by omega)
  have hiIn₀_c : iIn₀ < cyc.length := hiIn₀
  have hiOut₀_c : iOut₀ < cyc.length := hiOut₀
  have hjOut₀_pos : 0 < jOut₀ := by
    by_contra h0
    have hz : jOut₀ = 0 := by omega
    dsimp only [jOut₀] at hz
    by_cases hle : iIn₀ ≤ iOut₀
    · have : iOut₀ + cyc.length - iIn₀ = cyc.length + (iOut₀ - iIn₀) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
  have hjOut₀_idx : (iIn + jOut₀) % cyc.length = iOut₀ := by
    rw [hiIn_eq]; dsimp only [jOut₀]
    rw [Nat.add_mod_mod]
    have : iIn₀ + (iOut₀ + cyc.length - iIn₀) = iOut₀ + cyc.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiOut₀]
  have hjOut_eq : jOut = jOut₀ := by
    have hrot_len : rot.length = cyc.length := by rw [hrot_eq, List.length_map, hcycRot_len]
    apply findIdxPure_eq_of_unique (by rw [hrot_len]; exact hjOut₀_lt)
    · have hg_rot : rot[jOut₀]'(by rw [hrot_len]; exact hjOut₀_lt) =
          classifyEdgePure D Ls[k] cycRot[jOut₀]! := by
        rw [getElem!_pos cycRot jOut₀ (hcycRot_len ▸ hjOut₀_lt)]
        simp only [hrot_eq, List.getElem_map]
      rw [hg_rot, classifyEdgePure, isExitCode_iff, hcycRot_get! jOut₀ hjOut₀_lt, hjOut₀_idx]
      exact hOut_ex
    · intro j hj hpj
      have hj' : j < cyc.length := hrot_len ▸ hj
      have hg_rot : rot[j] = classifyEdgePure D Ls[k] cycRot[j]! := by
        rw [getElem!_pos cycRot j (hcycRot_len ▸ hj')]
        simp only [hrot_eq, List.getElem_map]
      rw [hg_rot, classifyEdgePure, isExitCode_iff, hcycRot_get! j hj'] at hpj
      have hidx_eq := hOut_uniq ((iIn + j) % cyc.length) (Nat.mod_lt _ (by omega)) hpj
      rw [hiIn_eq] at hidx_eq
      by_cases h1 : iIn₀ + j < cyc.length
      · rw [Nat.mod_eq_of_lt h1] at hidx_eq
        dsimp only [jOut₀]
        have : iOut₀ + cyc.length - iIn₀ = j + cyc.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
      · have h2 : iIn₀ + j = cyc.length + (iIn₀ + j - cyc.length) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hidx_eq
        dsimp only [jOut₀]
        have : iOut₀ + cyc.length - iIn₀ = j := by omega
        rw [this, Nat.mod_eq_of_lt hj']
  have hjOut_pos : 0 < jOut := hjOut_eq ▸ hjOut₀_pos
  have hjOut_lt : jOut < cyc.length := hjOut_eq ▸ hjOut₀_lt
  have hcycRot0 : cycRot[0]! = cyc[iIn₀]! := by
    rw [hcycRot_get! 0 (by omega), hiIn_eq, add_zero, Nat.mod_eq_of_lt hiIn₀]
  have hcycRotOut : cycRot[jOut]! = cyc[iOut₀]! := by
    rw [hjOut_eq, hcycRot_get! jOut₀ hjOut₀_lt, hjOut₀_idx]
  have hrot_no_entry : ∀ j, 0 < j → j < cyc.length →
      ¬isEntrySign (s (D.hedges[cycRot[j]!]!).origPt) (s (D.hedges[cycRot[j]!]!).dstPt) := by
    intro j hj0 hj hen
    rw [hcycRot_get! j hj] at hen
    have hidx := hIn_uniq ((iIn + j) % cyc.length) (Nat.mod_lt _ (by omega)) hen
    rw [hiIn_eq] at hidx
    by_cases h1 : iIn₀ + j < cyc.length
    · rw [Nat.mod_eq_of_lt h1] at hidx; omega
    · have h2 : iIn₀ + j = cyc.length + (iIn₀ + j - cyc.length) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hidx; omega
  have hrot_no_exit : ∀ j, j < cyc.length → j ≠ jOut →
      ¬isExitSign (s (D.hedges[cycRot[j]!]!).origPt) (s (D.hedges[cycRot[j]!]!).dstPt) := by
    intro j hj hjne hex
    rw [hcycRot_get! j hj] at hex
    have hidx := hOut_uniq ((iIn + j) % cyc.length) (Nat.mod_lt _ (by omega)) hex
    apply hjne; rw [hjOut_eq]; rw [hiIn_eq] at hidx
    by_cases h1 : iIn₀ + j < cyc.length
    · rw [Nat.mod_eq_of_lt h1] at hidx; dsimp only [jOut₀]
      have : iOut₀ + cyc.length - iIn₀ = j + cyc.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h2 : iIn₀ + j = cyc.length + (iIn₀ + j - cyc.length) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hidx; dsimp only [jOut₀]
      have : iOut₀ + cyc.length - iIn₀ = j := by omega
      rw [this, Nat.mod_eq_of_lt hj]
  have hrot_mem : ∀ j, j < cyc.length → cycRot[j]! ∈ cyc := by
    intro j hj
    rw [hcycRot_get! j hj, hgi _ (Nat.mod_lt _ (by omega))]
    exact List.getElem_mem _
  have hlo_orig : ∀ j, 0 < j → j < jOut → 0 < s (D.hedges[cycRot[j]!]!).origPt := by
    intro j hj0 hjj
    induction j with
    | zero => omega
    | succ m ih =>
      have hm_lt : m < cyc.length := by omega
      have hch := hcycRot_chain m hm_lt
      rw [Nat.mod_eq_of_lt (by omega)] at hch
      rw [← hch]
      by_cases hm0 : m = 0
      · subst hm0; rw [hcycRot0]
        rcases hIn_ent with ⟨_, hd⟩ | ⟨_, hd⟩ <;> exact hd
      · have hmo : 0 < s (D.hedges[cycRot[m]!]!).origPt := ih (by omega) (by omega)
        have hnot_neg : ¬ s (D.hedges[cycRot[m]!]!).dstPt < 0 := fun hlt ↦
          hrot_no_exit m hm_lt (by omega) (Or.inl ⟨hmo, hlt⟩)
        have hnot_zero : s (D.hedges[cycRot[m]!]!).dstPt ≠ 0 := by
          intro hz
          have h1 : s (D.hedges[cycRot[m + 1]!]!).origPt = 0 := by rw [← hch]; exact hz
          have h2 := face_edge_not_both_zero hfv hk hnodup hB (hrot_mem (m + 1) (by omega))
          have hne0 : s (D.hedges[cycRot[m + 1]!]!).dstPt ≠ 0 := fun hd0 ↦ h2 ⟨h1, hd0⟩
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · exact hrot_no_exit (m + 1) (by omega) (by omega) (Or.inr ⟨h1, hlt⟩)
          · exact hrot_no_entry (m + 1) (by omega) (by omega) (Or.inr ⟨h1, hgt⟩)
        have hge : 0 ≤ s (D.hedges[cycRot[m]!]!).dstPt := le_of_not_gt hnot_neg
        exact lt_of_le_of_ne hge hnot_zero.symm
  have hhi_orig : ∀ j, jOut < j → j < cyc.length → s (D.hedges[cycRot[j]!]!).origPt < 0 := by
    intro j hjj hjlt
    induction j with
    | zero => omega
    | succ m ih =>
      have hm_lt : m < cyc.length := by omega
      have hch := hcycRot_chain m hm_lt
      rw [Nat.mod_eq_of_lt (by omega)] at hch
      rw [← hch]
      by_cases hmj : m = jOut
      · subst hmj; rw [hcycRotOut]
        rcases hOut_ex with ⟨_, hd⟩ | ⟨_, hd⟩ <;> exact hd
      · have hmo : s (D.hedges[cycRot[m]!]!).origPt < 0 := ih (by omega) (by omega)
        have hnot_pos : ¬ 0 < s (D.hedges[cycRot[m]!]!).dstPt := fun hgt ↦
          hrot_no_entry m (by omega) hm_lt (Or.inl ⟨hmo, hgt⟩)
        have hnot_zero : s (D.hedges[cycRot[m]!]!).dstPt ≠ 0 := by
          intro hz
          have h1 : s (D.hedges[cycRot[m + 1]!]!).origPt = 0 := by rw [← hch]; exact hz
          have h2 := face_edge_not_both_zero hfv hk hnodup hB (hrot_mem (m + 1) (by omega))
          have hne0 : s (D.hedges[cycRot[m + 1]!]!).dstPt ≠ 0 := fun hd0 ↦ h2 ⟨h1, hd0⟩
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · exact hrot_no_exit (m + 1) (by omega) (by omega) (Or.inr ⟨h1, hlt⟩)
          · exact hrot_no_entry (m + 1) (by omega) (by omega) (Or.inr ⟨h1, hgt⟩)
        have hle : s (D.hedges[cycRot[m]!]!).dstPt ≤ 0 := le_of_not_gt hnot_pos
        exact lt_of_le_of_ne hle hnot_zero
  refine ⟨hiIn_lt, hjOut_pos, hjOut_lt, hrot_eq, hcycRot_chain,
    by rw [hcycRot0]; exact hIn_ent, by rw [hcycRotOut]; exact hOut_ex,
    by rw [hcycRot0]; exact hqIn_lt, by rw [hcycRotOut]; exact hqOut_gt, ?_, ?_⟩
  · intro j hj0 hjj
    have ho := hlo_orig j hj0 hjj
    refine ⟨ho, ?_⟩
    by_contra hlt; push Not at hlt
    exact hrot_no_exit j (by omega) (by omega) (Or.inl ⟨ho, hlt⟩)
  · intro j hjj hjlt
    have ho := hhi_orig j hjj hjlt
    refine ⟨ho, ?_⟩
    by_contra hgt; push Not at hgt
    exact hrot_no_entry j (by omega) hjlt (Or.inl ⟨ho, hgt⟩)

/-- Updated face sign vector assigning `b` on line `k` and keeping `σ` on all lines `≠ k`. -/
@[expose] def updateSign (σ : ℕ → Bool) (k : ℕ) (b : Bool) : ℕ → Bool :=
  fun i ↦ if i = k then b else σ i

@[simp] theorem updateSign_self (σ : ℕ → Bool) (k : ℕ) (b : Bool) :
    updateSign σ k b k = b := by simp [updateSign]

@[simp] theorem updateSign_of_ne (σ : ℕ → Bool) {k i : ℕ} (b : Bool) (h : i ≠ k) :
    updateSign σ k b i = σ i := by simp [updateSign, h]

theorem cellOpen_updateSign_nonempty {Ls : List NonVerticalLine} {k : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} {q₀ : Pt} (hk : k < Ls.length)
    (hq₀ : cellOpen Ls k xm ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0) (b : Bool) :
    ∃ q : Pt, cellOpen Ls (k + 1) xm ym (updateSign σ k b) q := by
  set dir : ℝ := if b = true then -1 else 1
  set active : List EdgeSupport :=
    [.boxLeft, .boxRight, .boxBottom, .boxTop] ++ (List.range k).map EdgeSupport.arrLine
  have hact_m : ∀ s : EdgeSupport, ValidSupport k s → s ∈ active := by
    intro s hs; cases s with
    | arrLine i => exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hs, rfl⟩)
    | _ => simp [active]
  have haux : ∀ L : List EdgeSupport, (∀ s ∈ L, ValidSupport k s) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ s ∈ L, lineSat (suppSign σ s) (s.toLine Ls xm ym) (q₀ + δ • mkPt 0 dir) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨1, one_pos, fun _ h ↦ by cases h⟩
    | cons s tl ih =>
      intro hall
      obtain ⟨δ₁, hδ₁, h1⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem s hx)
      have hs0 := hq₀ s (hall s List.mem_cons_self)
      set ℓ := s.toLine Ls xm ym
      have hpos : 0 < |ℓ.eval q₀| := by
        rw [lineSat_iff_eval] at hs0; split_ifs at hs0 <;> simp [abs_pos, ne_of_gt, ne_of_lt, hs0]
      set c := |ℓ.b| + 1
      have hc : 0 < c := by positivity
      set δ₂ : ℝ := min δ₁ (|ℓ.eval q₀| / (2 * c))
      have hδ₂ : 0 < δ₂ := lt_min hδ₁ (div_pos hpos (by positivity))
      refine ⟨δ₂, hδ₂, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hmem
      · have hev : ℓ.eval (q₀ + δ₂ • mkPt 0 dir) = ℓ.eval q₀ + δ₂ * (ℓ.b * dir) := by
          simp only [Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero,
            mkPt_one]; ring
        have hdir_abs : |dir| = 1 := by dsimp only [dir]; split_ifs <;> simp
        have hlt : |δ₂ * (ℓ.b * dir)| < |ℓ.eval q₀| := by
          rw [abs_mul, abs_mul, hdir_abs, mul_one, abs_of_pos hδ₂]
          calc δ₂ * |ℓ.b| ≤ (|ℓ.eval q₀| / (2 * c)) * |ℓ.b| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ ≤ (|ℓ.eval q₀| / (2 * c)) * c :=
                mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) (by positivity)
            _ = |ℓ.eval q₀| / 2 := by field_simp [hc.ne']
            _ < |ℓ.eval q₀| := by linarith
        rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at hs0
        rcases abs_lt.1 hlt with ⟨hl, hu⟩
        split_ifs at hs0 ⊢
        · rw [abs_of_pos hs0] at hl; linarith
        · rw [abs_of_neg hs0] at hu; linarith
      · have h2 := h1 x hmem
        have h0 := hq₀ x (hall x (List.mem_cons_of_mem s hmem))
        set t := δ₂ / δ₁
        have ht0 : 0 < t := div_pos hδ₂ hδ₁
        have ht1 : t ≤ 1 := (div_le_one hδ₁).2 (min_le_left _ _)
        have hpt : q₀ + δ₂ • mkPt 0 dir = (1 - t) • q₀ + t • (q₀ + δ₁ • mkPt 0 dir) := by
          apply pt_ext <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t];
             field_simp [hδ₁.ne']; ring)
        rw [hpt, lineSat_iff_eval, Line2D.eval_affine_comb]
        rw [lineSat_iff_eval] at h0 h2; split_ifs at h0 h2 ⊢ <;> nlinarith
  obtain ⟨δ, hδ, hall⟩ := haux active (by
    intro s hs; simp only [active, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hs
    rcases hs with (rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hi)
  refine ⟨q₀ + δ • mkPt 0 dir, fun s hs ↦ ?_⟩
  cases s with
  | arrLine i =>
    simp only [validSupport_arrLine] at hs
    by_cases hik : i = k
    · subst hik
      simp only [suppSign_arrLine, updateSign, ↓reduceIte, EdgeSupport.toLine_arrLine,
        getLine_eq_getElem hk, lineSat_iff_eval]
      have hev : (Ls[i]).toLine2D.eval (q₀ + δ • mkPt 0 dir) = -δ * dir := by
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkPt_zero, mkPt_one] at hq₀_on ⊢; linarith
      rw [hev]; dsimp only [dir]; cases b <;> simp <;> linarith
    · have hik' : i < k := by omega
      have hss : suppSign (updateSign σ k b) (.arrLine i) = suppSign σ (.arrLine i) := by
        simp [updateSign, hik]
      rw [hss]; exact hall (.arrLine i) (hact_m (.arrLine i) hik')
  | boxLeft => exact hall .boxLeft (hact_m .boxLeft trivial)
  | boxRight => exact hall .boxRight (hact_m .boxRight trivial)
  | boxBottom => exact hall .boxBottom (hact_m .boxBottom trivial)
  | boxTop => exact hall .boxTop (hact_m .boxTop trivial)

end Papers.arxiv_2604_23330

end
