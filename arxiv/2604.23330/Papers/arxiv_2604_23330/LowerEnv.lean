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

public import Papers.arxiv_2604_23330.GeomAlgoBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(m log m)` Lower Envelope of Left-Infinite Rays

This module implements the divide-and-conquer lower envelope of `m` left-infinite rays
`x ↦ a * x + b` defined on `(-∞, xEnd]`, used by the `O(n log n)` intersection algorithm
in Section 4.1 (`AlgoNoAllSlopes.lean`) and the parameterized algorithm in Section 4.3
(`AlgoParameterized.lean`).

## Main definitions

* `AffineData`, `LeftRay`, `EnvPiece`: exact algebraic representations parameterized by scalar `R`.
* `lowerEnvLeftRaysM`: divide-and-conquer `GeomM R` algorithm computing the exact lower envelope.

## Main results

* `eval_lowerEnvLeftRaysM`: the output envelope is valid (`ValidEnv`), has no adjacent duplicate
  winning rays, and has at most `2 * S.length + 1` pieces (via Davenport–Schinzel `ds2_length_le`).
* `countQueries_lowerEnvLeftRaysM_le`: query complexity is `O(m log m)`.
-/

namespace Papers.arxiv_2604_23330

open Cslib.FreeM

public section

/-- An affine function `x ↦ a * x + b` parameterized over scalar type `R`. -/
structure AffineData (R : Type) where
  /-- Linear slope coefficient `a`. -/
  a : R
  /-- Constant intercept `b`. -/
  b : R
  deriving DecidableEq

/-- Exact real evaluation of an `AffineData ℝ`. -/
@[expose] noncomputable def AffineData.eval (f : AffineData ℝ) (x : ℝ) : ℝ :=
  f.a * x + f.b

theorem AffineData.eval_coords (f : AffineData ℝ) (x : ℝ) : f.eval x = f.a * x + f.b := rfl
@[simp] theorem AffineData.eval_mk (a b x : ℝ) : (AffineData.mk a b).eval x = a * x + b := rfl

/-- A left-infinite ray `x ↦ a * x + b` defined on `(-∞, xEnd]` with unique identifier `id`. -/
structure LeftRay (R : Type) where
  /-- Unique integer identifier of this ray. -/
  id : ℕ
  /-- Slope `a` of the ray. -/
  a : R
  /-- Intercept `b` of the ray. -/
  b : R
  /-- Right domain endpoint `xEnd` of the ray `(-∞, xEnd]`. -/
  xEnd : R
  deriving DecidableEq

/-- A single interval piece of a 1D piecewise-linear envelope ending at `xHi` (`none` = `+∞`). -/
structure EnvPiece (R : Type) where
  /-- Right x-boundary of this envelope piece (`none` represents `+∞`). -/
  xHi : Option R
  /-- Winning ray on this piece (`none` represents `+∞`, i.e., no active ray). -/
  ray : Option (LeftRay R)

/-- Exact evaluation of a left-infinite ray in `WithTop ℝ`. -/
@[expose] noncomputable def LeftRay.eval (r : LeftRay ℝ) (x : ℝ) : WithTop ℝ :=
  if x ≤ r.xEnd then ((r.a * x + r.b : ℝ) : WithTop ℝ) else ⊤

theorem LeftRay.eval_of_le {r : LeftRay ℝ} {x : ℝ} (h : x ≤ r.xEnd) :
    r.eval x = ((r.a * x + r.b : ℝ) : WithTop ℝ) := by simp [LeftRay.eval, h]

theorem LeftRay.eval_of_gt {r : LeftRay ℝ} {x : ℝ} (h : r.xEnd < x) :
    r.eval x = ⊤ := by simp [LeftRay.eval, not_le.2 h]

theorem LeftRay.eval_eq (r : LeftRay ℝ) (x : ℝ) :
    r.eval x = if x ≤ r.xEnd then ((r.a * x + r.b : ℝ) : WithTop ℝ) else ⊤ := rfl

/-- Exact evaluation of an optional ray (`none` = `+∞`). -/
@[expose] noncomputable def optRayEval (o : Option (LeftRay ℝ)) (x : ℝ) : WithTop ℝ :=
  match o with
  | none => ⊤
  | some r => r.eval x

@[simp] theorem optRayEval_none (x : ℝ) : optRayEval none x = ⊤ := rfl
@[simp] theorem optRayEval_some (r : LeftRay ℝ) (x : ℝ) : optRayEval (some r) x = r.eval x := rfl

/-- Exact pointwise minimum of a list of left-infinite rays. -/
@[expose] noncomputable def raysMin (S : List (LeftRay ℝ)) (x : ℝ) : WithTop ℝ :=
  S.foldr (fun r acc ↦ min (r.eval x) acc) ⊤

theorem raysMin_nil (x : ℝ) : raysMin [] x = ⊤ := rfl

theorem raysMin_cons (r : LeftRay ℝ) (rs : List (LeftRay ℝ)) (x : ℝ) :
    raysMin (r :: rs) x = min (r.eval x) (raysMin rs x) := rfl

theorem raysMin_append (S₁ S₂ : List (LeftRay ℝ)) (x : ℝ) :
    raysMin (S₁ ++ S₂) x = min (raysMin S₁ x) (raysMin S₂ x) := by
  induction S₁ with
  | nil => simp [raysMin]
  | cons r rs ih =>
    simp only [List.cons_append, raysMin, List.foldr_cons] at ih ⊢
    rw [ih, min_assoc]

theorem raysMin_le_of_mem {S : List (LeftRay ℝ)} {r : LeftRay ℝ} (hr : r ∈ S) (x : ℝ) :
    raysMin S x ≤ r.eval x := by
  induction S with
  | nil => cases hr
  | cons s ss ih =>
    simp only [raysMin, List.foldr_cons]
    rcases List.mem_cons.1 hr with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

theorem le_raysMin_iff {S : List (LeftRay ℝ)} {x : ℝ} {v : WithTop ℝ} :
    v ≤ raysMin S x ↔ ∀ r ∈ S, v ≤ r.eval x := by
  induction S with
  | nil => simp [raysMin]
  | cons s ss ih =>
    rw [raysMin_cons, le_min_iff, ih]
    simp

/-- Open interval `(xLo, xHi)` with optional `±∞` endpoints. -/
@[expose] def InOpenSlab (xLo xHi : Option ℝ) (x : ℝ) : Prop :=
  (∀ a, xLo = some a → a < x) ∧ (∀ b, xHi = some b → x < b)

theorem inOpenSlab_iff (xLo xHi : Option ℝ) (x : ℝ) :
    InOpenSlab xLo xHi x ↔ (∀ a, xLo = some a → a < x) ∧ (∀ b, xHi = some b → x < b) := Iff.rfl

/-- Half-open interval `(xLo, xHi]` with optional `±∞` endpoints. -/
@[expose] def InHalfOpenSlab (xLo xHi : Option ℝ) (x : ℝ) : Prop :=
  (∀ a, xLo = some a → a < x) ∧ (∀ b, xHi = some b → x ≤ b)

/-- Closed interval `[xLo, xHi]` with optional `±∞` endpoints. -/
@[expose] def InClosedSlab (xLo xHi : Option ℝ) (x : ℝ) : Prop :=
  (∀ a, xLo = some a → a ≤ x) ∧ (∀ b, xHi = some b → x ≤ b)

theorem inClosedSlab_iff (xLo xHi : Option ℝ) (x : ℝ) :
    InClosedSlab xLo xHi x ↔ (∀ a, xLo = some a → a ≤ x) ∧ (∀ b, xHi = some b → x ≤ b) := Iff.rfl

/-- Strict lower-order on optional endpoints (`none < _`, `some _ < none`, `some a < some b`). -/
@[expose] def OptLt (xLo xHi : Option ℝ) : Prop :=
  match xLo, xHi with
  | none, _ => True
  | some _, none => True
  | some a, some b => a < b

@[simp] theorem optLt_none (xHi : Option ℝ) : OptLt none xHi := trivial
@[simp] theorem optLt_some_none (a : ℝ) : OptLt (some a) none := trivial
@[simp] theorem optLt_some_some (a b : ℝ) : OptLt (some a) (some b) ↔ a < b := Iff.rfl

theorem inHalfOpenSlab_of_inOpenSlab {xLo xHi : Option ℝ} {x : ℝ}
    (hx : InOpenSlab xLo xHi x) : InHalfOpenSlab xLo xHi x :=
  ⟨hx.1, fun b hb ↦ (hx.2 b hb).le⟩

theorem exists_inOpenSlab {xLo xHi : Option ℝ} (hlt : OptLt xLo xHi) :
    ∃ x : ℝ, InOpenSlab xLo xHi x := by
  cases xLo with
  | none =>
    cases xHi with
    | none => exact ⟨0, by simp [InOpenSlab]⟩
    | some b => exact ⟨b - 1, by simp [InOpenSlab]⟩
  | some a =>
    cases xHi with
    | none => exact ⟨a + 1, by simp [InOpenSlab]⟩
    | some b =>
      dsimp [OptLt] at hlt
      exact ⟨(a + b) / 2, by
        refine ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_⟩
        · cases ha'; linarith
        · cases hb'; linarith⟩

/-- Decide `xLo < some x` in `GeomM R` (`none` represents `-∞`). -/
def optLtRightM {R : Type} (xLo : Option R) (x : R) : GeomM R Bool :=
  match xLo with
  | none => pure true
  | some lo => gLt lo x

/-- Decide `some x < xHi` in `GeomM R` (`none` represents `+∞`). -/
def optLtLeftM {R : Type} (x : R) (xHi : Option R) : GeomM R Bool :=
  match xHi with
  | none => pure true
  | some hi => gLt x hi

theorem countQueries_optLtRightM_le (xLo : Option ℝ) (x : ℝ) :
    (optLtRightM xLo x).countQueries realGeomOracle ≤ 1 := by
  cases xLo <;> simp [optLtRightM]

theorem countQueries_optLtLeftM_le (x : ℝ) (xHi : Option ℝ) :
    (optLtLeftM x xHi).countQueries realGeomOracle ≤ 1 := by
  cases xHi <;> simp [optLtLeftM]

theorem eval_optLtRightM_eq_true (xLo : Option ℝ) (x : ℝ) :
    (optLtRightM xLo x).eval realGeomOracle = true ↔ OptLt xLo (some x) := by
  cases xLo <;> simp [optLtRightM, OptLt]

theorem eval_optLtLeftM_eq_true (x : ℝ) (xHi : Option ℝ) :
    (optLtLeftM x xHi).eval realGeomOracle = true ↔ OptLt (some x) xHi := by
  cases xHi <;> simp [optLtLeftM, OptLt]

/-- Merge two rays on a single half-open subinterval `(xLo, xHi]`, returning 1 or 2 pieces. -/
private def mergeSubintervalM {R : Type} (xLo xHi : Option R)
    (o₁ o₂ : Option (LeftRay R)) : GeomM R (List (EnvPiece R)) := do
  let _ ← gTick
  match o₁, o₂ with
  | none, _ => pure [⟨xHi, o₂⟩]
  | _, none => pure [⟨xHi, o₁⟩]
  | some u, some v =>
    let sameSlope ← gEq u.a v.a
    if sameSlope then
      let uLt ← gLt u.b v.b
      if uLt then pure [⟨xHi, some u⟩]
      else
        let sameB ← gEq u.b v.b
        if sameB then
          pure [⟨xHi, some (if u.id ≤ v.id then u else v)⟩]
        else
          pure [⟨xHi, some v⟩]
    else
      let num ← gSub v.b u.b
      let den ← gSub u.a v.a
      let xc ← gDiv num den
      let uSlopeLt ← gLt u.a v.a
      let leftWin := if uSlopeLt then v else u
      let rightWin := if uSlopeLt then u else v
      let gtLo ← optLtRightM xLo xc
      let ltHi ← optLtLeftM xc xHi
      if gtLo && ltHi then
        pure [⟨some xc, some leftWin⟩, ⟨xHi, some rightWin⟩]
      else if !gtLo then
        pure [⟨xHi, some rightWin⟩]
      else
        pure [⟨xHi, some leftWin⟩]

private theorem countQueries_mergeSubintervalM_le (xLo xHi : Option ℝ)
    (o₁ o₂ : Option (LeftRay ℝ)) :
    (mergeSubintervalM xLo xHi o₁ o₂).countQueries realGeomOracle ≤ 10 := by
  simp only [mergeSubintervalM, countQueries_bind, countQueries_gTick]
  cases o₁ with
  | none => cases o₂ <;> simp
  | some u =>
    cases o₂ with
    | none => simp
    | some v =>
      simp only [countQueries_bind, countQueries_gEq]
      cases (gEq u.a v.a).eval realGeomOracle
      · simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_gSub,
          countQueries_gDiv, countQueries_gLt, eval_gSub, eval_gDiv]
        have h1 := countQueries_optLtRightM_le xLo ((v.b - u.b) / (u.a - v.a))
        have h2 := countQueries_optLtLeftM_le ((v.b - u.b) / (u.a - v.a)) xHi
        split_ifs <;> simp only [countQueries_pure] <;> omega
      · simp only [↓reduceIte, countQueries_bind, countQueries_gLt]
        cases (gLt u.b v.b).eval realGeomOracle
        · simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_gEq]
          cases (gEq u.b v.b).eval realGeomOracle <;> simp
        · simp

private theorem length_mergeSubintervalM_le (xLo xHi : Option ℝ)
    (o₁ o₂ : Option (LeftRay ℝ)) :
    ((mergeSubintervalM xLo xHi o₁ o₂).eval realGeomOracle).length ≤ 2 := by
  simp only [mergeSubintervalM, eval_bind]
  cases o₁ <;> cases o₂
  · simp
  · simp
  · simp
  · simp only [eval_bind]
    cases (gEq _ _).eval realGeomOracle
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
      split_ifs <;> simp
    · simp only [↓reduceIte, eval_bind]
      cases (gLt _ _).eval realGeomOracle
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
        cases (gEq _ _).eval realGeomOracle <;> simp
      · simp

/-- Linear merge of two sorted envelopes. -/
private def mergeEnvAuxM {R : Type} (xLo : Option R) :
    List (EnvPiece R) → List (EnvPiece R) → GeomM R (List (EnvPiece R))
  | [], _ => pure []
  | _, [] => pure []
  | p :: ps, q :: qs => do
    let _ ← gTick
    match p.xHi, q.xHi with
    | none, none => mergeSubintervalM xLo none p.ray q.ray
    | some xp, none =>
      let sub ← mergeSubintervalM xLo (some xp) p.ray q.ray
      let rest ← mergeEnvAuxM (some xp) ps (q :: qs)
      pure (sub ++ rest)
    | none, some xq =>
      let sub ← mergeSubintervalM xLo (some xq) p.ray q.ray
      let rest ← mergeEnvAuxM (some xq) (p :: ps) qs
      pure (sub ++ rest)
    | some xp, some xq =>
      let ltPQ ← gLt xp xq
      if ltPQ then
        let sub ← mergeSubintervalM xLo (some xp) p.ray q.ray
        let rest ← mergeEnvAuxM (some xp) ps (q :: qs)
        pure (sub ++ rest)
      else
        let eqPQ ← gEq xp xq
        if eqPQ then
          let sub ← mergeSubintervalM xLo (some xp) p.ray q.ray
          let rest ← mergeEnvAuxM (some xp) ps qs
          pure (sub ++ rest)
        else
          let sub ← mergeSubintervalM xLo (some xq) p.ray q.ray
          let rest ← mergeEnvAuxM (some xq) (p :: ps) qs
          pure (sub ++ rest)
termination_by E₁ E₂ => E₁.length + E₂.length

private theorem countQueries_mergeEnvAuxM_le (xLo : Option ℝ)
    (E₁ E₂ : List (EnvPiece ℝ)) :
    (mergeEnvAuxM xLo E₁ E₂).countQueries realGeomOracle ≤ 13 * (E₁.length + E₂.length) := by
  induction hn : E₁.length + E₂.length using Nat.strong_induction_on generalizing xLo E₁ E₂ with
  | _ n ih =>
    subst hn
    cases E₁ with
    | nil => simp [mergeEnvAuxM]
    | cons p ps =>
      cases E₂ with
      | nil => simp [mergeEnvAuxM]
      | cons q qs =>
        rw [mergeEnvAuxM]
        simp only [countQueries_bind, countQueries_gTick, List.length_cons]
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have := countQueries_mergeSubintervalM_le xLo none p.ray q.ray; omega
          | some xq =>
            dsimp only
            simp only [countQueries_bind, countQueries_pure]
            have h1 := countQueries_mergeSubintervalM_le xLo (some xq) p.ray q.ray
            have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
            simp only [List.length_cons] at h2; omega
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            simp only [countQueries_bind, countQueries_pure]
            have h1 := countQueries_mergeSubintervalM_le xLo (some xp) p.ray q.ray
            have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
            simp only [List.length_cons] at h2; omega
          | some xq =>
            dsimp only
            simp only [countQueries_bind, countQueries_gLt]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]
              simp only [↓reduceIte, countQueries_bind, countQueries_pure]
              have h1 := countQueries_mergeSubintervalM_le xLo (some xp) p.ray q.ray
              have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
              simp only [List.length_cons] at h2; omega
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_gEq]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]
                simp only [↓reduceIte, countQueries_bind, countQueries_pure]
                have h1 := countQueries_mergeSubintervalM_le xLo (some xp) p.ray q.ray
                have h2 := ih _ (by simp; omega) (some xp) ps qs rfl
                omega
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_pure]
                have h1 := countQueries_mergeSubintervalM_le xLo (some xq) p.ray q.ray
                have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
                simp only [List.length_cons] at h2; omega

private theorem length_mergeEnvAuxM_le (xLo : Option ℝ) (E₁ E₂ : List (EnvPiece ℝ)) :
    ((mergeEnvAuxM xLo E₁ E₂).eval realGeomOracle).length ≤ 2 * (E₁.length + E₂.length) := by
  induction hn : E₁.length + E₂.length using Nat.strong_induction_on generalizing xLo E₁ E₂ with
  | _ n ih =>
    subst hn
    cases E₁ with
    | nil => simp [mergeEnvAuxM]
    | cons p ps =>
      cases E₂ with
      | nil => simp [mergeEnvAuxM]
      | cons q qs =>
        rw [mergeEnvAuxM]
        simp only [eval_bind, List.length_cons]
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have := length_mergeSubintervalM_le xLo none p.ray q.ray; omega
          | some xq =>
            dsimp only
            simp only [eval_bind, eval_pure, List.length_append]
            have h1 := length_mergeSubintervalM_le xLo (some xq) p.ray q.ray
            have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
            simp only [List.length_cons] at h2; omega
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            simp only [eval_bind, eval_pure, List.length_append]
            have h1 := length_mergeSubintervalM_le xLo (some xp) p.ray q.ray
            have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
            simp only [List.length_cons] at h2; omega
          | some xq =>
            dsimp only
            simp only [eval_bind]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]
              simp only [↓reduceIte, eval_bind, eval_pure, List.length_append]
              have h1 := length_mergeSubintervalM_le xLo (some xp) p.ray q.ray
              have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
              simp only [List.length_cons] at h2; omega
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]
                simp only [↓reduceIte, eval_bind, eval_pure, List.length_append]
                have h1 := length_mergeSubintervalM_le xLo (some xp) p.ray q.ray
                have h2 := ih _ (by simp; omega) (some xp) ps qs rfl
                omega
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure, List.length_append]
                have h1 := length_mergeSubintervalM_le xLo (some xq) p.ray q.ray
                have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
                simp only [List.length_cons] at h2; omega

private def sameRayId {R : Type} (o₁ o₂ : Option (LeftRay R)) : Bool :=
  match o₁, o₂ with
  | none, none => true
  | some u, some v => decide (u.id = v.id)
  | _, _ => false

/-- Linear pass coalescing adjacent pieces with identical winning ray IDs (or both `none`). -/
private def coalesceEnvM {R : Type} : List (EnvPiece R) → GeomM R (List (EnvPiece R))
  | [] => pure []
  | [p] => pure [p]
  | p :: q :: rest => do
    let _ ← gTick
    if sameRayId p.ray q.ray then
      coalesceEnvM (⟨q.xHi, q.ray⟩ :: rest)
    else
      let tl ← coalesceEnvM (q :: rest)
      pure (p :: tl)
termination_by E => E.length

private theorem countQueries_coalesceEnvM_le (E : List (EnvPiece ℝ)) :
    (coalesceEnvM E).countQueries realGeomOracle ≤ E.length := by
  induction hn : E.length using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    cases E with
    | nil => simp [coalesceEnvM]
    | cons p rest =>
      cases rest with
      | nil => simp [coalesceEnvM]
      | cons q qs =>
        rw [coalesceEnvM]
        simp only [countQueries_bind, countQueries_gTick, List.length_cons]
        split_ifs with h
        · have := ih _ (by simp) (⟨q.xHi, q.ray⟩ :: qs) rfl
          simp only [List.length_cons] at this; omega
        · simp only [countQueries_bind, countQueries_pure]
          have := ih _ (by simp) (q :: qs) rfl
          simp only [List.length_cons] at this; omega

/-- Divide-and-conquer `O(m log m)` lower envelope of left-infinite rays. -/
def lowerEnvLeftRaysM {R : Type} (S : List (LeftRay R)) : GeomM R (List (EnvPiece R)) :=
  if h : S.length ≤ 1 then
    match S with
    | [] => do let _ ← gTick; pure [⟨none, none⟩]
    | [r] => do let _ ← gTick; pure [⟨some r.xEnd, some r⟩, ⟨none, none⟩]
    | _ :: _ :: _ => by simp at h
  else
    let mid := S.length / 2
    do
      let E₁ ← lowerEnvLeftRaysM (S.take mid)
      let E₂ ← lowerEnvLeftRaysM (S.drop mid)
      let merged ← mergeEnvAuxM none E₁ E₂
      coalesceEnvM merged
termination_by S.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-! ### Invariants, `DS(m, 2)` piece bound, and `O(m log m)` cost of `lowerEnvLeftRaysM` -/

/-- Piece-level validity on `(xLo, xHi]` against ray set `S`:
every `some r` ray lies in `S`, is finite throughout `(xLo, xHi]`, achieves `raysMin S`,
and breaks affine ties on `(xLo, xHi)` in favor of smaller `id`. -/
@[expose] def PieceValid (S : List (LeftRay ℝ)) (xLo xHi : Option ℝ)
    (o : Option (LeftRay ℝ)) : Prop :=
  (∀ r, o = some r → r ∈ S) ∧
  (∀ r, o = some r → ∀ x, InHalfOpenSlab xLo xHi x → x ≤ r.xEnd) ∧
  (∀ x, InHalfOpenSlab xLo xHi x → optRayEval o x = raysMin S x) ∧
  (∀ r, o = some r → ∀ r' ∈ S, ∀ x, InOpenSlab xLo xHi x → x ≤ r'.xEnd →
    r.a * x + r.b ≤ r'.a * x + r'.b ∧ (r.a = r'.a ∧ r.b = r'.b → r.id ≤ r'.id))

/-- Structural and semantic validity of a 1D lower envelope `E` of left-infinite rays `S`
on `(xLo, +∞)`. -/
@[expose] def ValidEnv (S : List (LeftRay ℝ)) : Option ℝ → List (EnvPiece ℝ) → Prop
  | _, [] => False
  | xLo, [p] => p.xHi = none ∧ PieceValid S xLo none p.ray
  | xLo, p :: q :: rest =>
    ∃ b : ℝ, p.xHi = some b ∧ OptLt xLo (some b) ∧
      PieceValid S xLo (some b) p.ray ∧ ValidEnv S (some b) (q :: rest)

private theorem validEnv_head (S : List (LeftRay ℝ)) (xLo : Option ℝ)
    (p : EnvPiece ℝ) (ps : List (EnvPiece ℝ)) (hV : ValidEnv S xLo (p :: ps)) :
    (ps = [] ↔ p.xHi = none) ∧
    (∀ b, p.xHi = some b → OptLt xLo (some b)) ∧
    PieceValid S xLo p.xHi p.ray := by
  cases ps with
  | nil =>
    obtain ⟨hnone, hP⟩ := hV
    refine ⟨by simp [hnone], fun b hb ↦ (by rw [hnone] at hb; cases hb), ?_⟩
    rw [hnone]; exact hP
  | cons q qs =>
    obtain ⟨b, hb, hlt, hP, -⟩ := hV
    refine ⟨by simp [hb], fun b' hb' ↦ (by rw [hb] at hb'; cases hb'; exact hlt), ?_⟩
    rw [hb]; exact hP

private theorem validEnv_tail (S : List (LeftRay ℝ)) (xLo : Option ℝ)
    (p q : EnvPiece ℝ) (qs : List (EnvPiece ℝ)) (b : ℝ) (hb : p.xHi = some b)
    (hV : ValidEnv S xLo (p :: q :: qs)) :
    ValidEnv S (some b) (q :: qs) := by
  obtain ⟨b', hb', -, -, htail⟩ := hV
  rw [hb] at hb'; cases hb'; exact htail

private theorem validEnv_prepend_one (S : List (LeftRay ℝ)) (xLo : Option ℝ) (b : ℝ)
    (p : EnvPiece ℝ) (rest : List (EnvPiece ℝ)) (hp : p.xHi = some b) (hlt : OptLt xLo (some b))
    (hP : PieceValid S xLo (some b) p.ray) (hrest : ValidEnv S (some b) rest) :
    ValidEnv S xLo (p :: rest) := by
  cases rest with
  | nil => exact False.elim hrest
  | cons q qs => exact ⟨b, hp, hlt, hP, hrest⟩

private theorem pieceValid_mono_sub {S : List (LeftRay ℝ)} {xLo xHi xLo' xHi' : Option ℝ}
    {o : Option (LeftRay ℝ)} (hP : PieceValid S xLo xHi o)
    (hsubH : ∀ x, InHalfOpenSlab xLo' xHi' x → InHalfOpenSlab xLo xHi x)
    (hsubO : ∀ x, InOpenSlab xLo' xHi' x → InOpenSlab xLo xHi x) :
    PieceValid S xLo' xHi' o :=
  ⟨hP.1, fun r hr x hx ↦ hP.2.1 r hr x (hsubH x hx),
    fun x hx ↦ hP.2.2.1 x (hsubH x hx),
    fun r hr r' hr' x hx hxe ↦ hP.2.2.2 r hr r' hr' x (hsubO x hx) hxe⟩

private theorem validEnv_restrict_some {S : List (LeftRay ℝ)} {xLo : Option ℝ} {a' : ℝ}
    {p : EnvPiece ℝ} {ps : List (EnvPiece ℝ)} (hV : ValidEnv S xLo (p :: ps))
    (hle : ∀ a, xLo = some a → a ≤ a')
    (hlt' : ∀ b, p.xHi = some b → a' < b) :
    ValidEnv S (some a') (p :: ps) := by
  have hsubH : ∀ x, InHalfOpenSlab (some a') p.xHi x → InHalfOpenSlab xLo p.xHi x :=
    fun x ⟨hlo, hhi⟩ ↦ ⟨fun a ha ↦ lt_of_le_of_lt (hle a ha) (hlo a' rfl), hhi⟩
  have hsubO : ∀ x, InOpenSlab (some a') p.xHi x → InOpenSlab xLo p.xHi x :=
    fun x ⟨hlo, hhi⟩ ↦ ⟨fun a ha ↦ lt_of_le_of_lt (hle a ha) (hlo a' rfl), hhi⟩
  cases ps with
  | nil =>
    obtain ⟨hnone, hP⟩ := hV
    refine ⟨hnone, pieceValid_mono_sub hP (by rwa [← hnone]) (by rwa [← hnone])⟩
  | cons q qs =>
    obtain ⟨b, hb, -, hP, htail⟩ := hV
    refine ⟨b, hb, hlt' b hb, pieceValid_mono_sub hP (by rwa [← hb]) (by rwa [← hb]), htail⟩

private theorem eval_mergeSubintervalM_valid (S₁ S₂ : List (LeftRay ℝ)) (xLo xHi : Option ℝ)
    (o₁ o₂ : Option (LeftRay ℝ)) (hlt_slab : OptLt xLo xHi)
    (hP1 : PieceValid S₁ xLo xHi o₁) (hP2 : PieceValid S₂ xLo xHi o₂)
    (rest : List (EnvPiece ℝ))
    (hrest : (xHi = none ∧ rest = []) ∨ (∃ b, xHi = some b ∧ ValidEnv (S₁ ++ S₂) (some b) rest)) :
    ValidEnv (S₁ ++ S₂) xLo (((mergeSubintervalM xLo xHi o₁ o₂).eval realGeomOracle) ++ rest) := by
  have mkOne : ∀ (w : Option (LeftRay ℝ)), PieceValid (S₁ ++ S₂) xLo xHi w →
      ValidEnv (S₁ ++ S₂) xLo (⟨xHi, w⟩ :: rest) := by
    intro w hPw
    rcases hrest with ⟨rfl, rfl⟩ | ⟨b, rfl, hVrest⟩
    · exact ⟨rfl, hPw⟩
    · exact validEnv_prepend_one (S₁ ++ S₂) xLo b ⟨some b, w⟩ rest rfl hlt_slab hPw hVrest
  have mkTwo : ∀ (xc : ℝ) (wL wR : Option (LeftRay ℝ)),
      OptLt xLo (some xc) → OptLt (some xc) xHi →
      PieceValid (S₁ ++ S₂) xLo (some xc) wL →
      PieceValid (S₁ ++ S₂) (some xc) xHi wR →
      ValidEnv (S₁ ++ S₂) xLo (⟨some xc, wL⟩ :: ⟨xHi, wR⟩ :: rest) := by
    intro xc wL wR hltL hltR hPL hPR
    have hV2 : ValidEnv (S₁ ++ S₂) (some xc) (⟨xHi, wR⟩ :: rest) := by
      rcases hrest with ⟨rfl, rfl⟩ | ⟨b, rfl, hVrest⟩
      · exact ⟨rfl, hPR⟩
      · exact validEnv_prepend_one (S₁ ++ S₂) (some xc) b ⟨some b, wR⟩ rest rfl hltR hPR hVrest
    exact validEnv_prepend_one (S₁ ++ S₂) xLo xc ⟨some xc, wL⟩ (⟨xHi, wR⟩ :: rest) rfl hltL hPL hV2
  have mkWinL : ∀ (u v : LeftRay ℝ) (lo hi : Option ℝ),
      o₁ = some u → o₂ = some v →
      (∀ x, InHalfOpenSlab lo hi x → InHalfOpenSlab xLo xHi x) →
      (∀ x, InOpenSlab lo hi x → InOpenSlab xLo xHi x) →
      (∀ x, InHalfOpenSlab lo hi x → u.a * x + u.b ≤ v.a * x + v.b) →
      (∀ x, InOpenSlab lo hi x →
        u.a * x + u.b < v.a * x + v.b ∨ (u.a = v.a ∧ u.b = v.b ∧ u.id ≤ v.id)) →
      PieceValid (S₁ ++ S₂) lo hi (some u) := by
    intro u v lo hi ho1 ho2 hsubH hsubO hle hstrict
    have hdu : ∀ x, InHalfOpenSlab xLo xHi x → x ≤ u.xEnd := hP1.2.1 u ho1
    have hdv : ∀ x, InHalfOpenSlab xLo xHi x → x ≤ v.xEnd := hP2.2.1 v ho2
    have hu_ev : ∀ x, InHalfOpenSlab xLo xHi x →
        raysMin S₁ x = ((u.a * x + u.b : ℝ) : WithTop ℝ) := by
      intro x hx
      rw [← hP1.2.2.1 x hx, ho1, optRayEval, LeftRay.eval]
      simp only [hdu x hx, ↓reduceIte]
    have hv_ev : ∀ x, InHalfOpenSlab xLo xHi x →
        raysMin S₂ x = ((v.a * x + v.b : ℝ) : WithTop ℝ) := by
      intro x hx
      rw [← hP2.2.2.1 x hx, ho2, optRayEval, LeftRay.eval]
      simp only [hdv x hx, ↓reduceIte]
    refine ⟨fun r hr ↦ by cases hr; exact List.mem_append_left _ (hP1.1 u ho1),
      fun r hr x hx ↦ by cases hr; exact hdu x (hsubH x hx),
      fun x hx ↦ ?_, fun r hr r' hr' x hx hxe ↦ ?_⟩
    · have hx' := hsubH x hx
      rw [optRayEval, LeftRay.eval]
      simp only [hdu x hx', ↓reduceIte]
      rw [raysMin_append, hu_ev x hx', hv_ev x hx', ← WithTop.coe_min, min_eq_left (hle x hx)]
    · cases hr
      rcases List.mem_append.1 hr' with hr1 | hr2
      · exact hP1.2.2.2 u ho1 r' hr1 x (hsubO x hx) hxe
      · obtain ⟨hvle, hvid⟩ := hP2.2.2.2 v ho2 r' hr2 x (hsubO x hx) hxe
        rcases hstrict x hx with hlt | ⟨ha, hb, hid⟩
        · exact ⟨by linarith, fun ⟨h1, h2⟩ ↦ by rw [h1, h2] at hlt; linarith⟩
        · refine ⟨by rw [ha, hb]; exact hvle, fun ⟨h1, h2⟩ ↦ ?_⟩
          exact hid.trans (hvid ⟨ha.symm.trans h1, hb.symm.trans h2⟩)
  have mkWinR : ∀ (u v : LeftRay ℝ) (lo hi : Option ℝ),
      o₁ = some u → o₂ = some v →
      (∀ x, InHalfOpenSlab lo hi x → InHalfOpenSlab xLo xHi x) →
      (∀ x, InOpenSlab lo hi x → InOpenSlab xLo xHi x) →
      (∀ x, InHalfOpenSlab lo hi x → v.a * x + v.b ≤ u.a * x + u.b) →
      (∀ x, InOpenSlab lo hi x →
        v.a * x + v.b < u.a * x + u.b ∨ (v.a = u.a ∧ v.b = u.b ∧ v.id ≤ u.id)) →
      PieceValid (S₁ ++ S₂) lo hi (some v) := by
    intro u v lo hi ho1 ho2 hsubH hsubO hle hstrict
    have hdu : ∀ x, InHalfOpenSlab xLo xHi x → x ≤ u.xEnd := hP1.2.1 u ho1
    have hdv : ∀ x, InHalfOpenSlab xLo xHi x → x ≤ v.xEnd := hP2.2.1 v ho2
    have hu_ev : ∀ x, InHalfOpenSlab xLo xHi x →
        raysMin S₁ x = ((u.a * x + u.b : ℝ) : WithTop ℝ) := by
      intro x hx
      rw [← hP1.2.2.1 x hx, ho1, optRayEval, LeftRay.eval]
      simp only [hdu x hx, ↓reduceIte]
    have hv_ev : ∀ x, InHalfOpenSlab xLo xHi x →
        raysMin S₂ x = ((v.a * x + v.b : ℝ) : WithTop ℝ) := by
      intro x hx
      rw [← hP2.2.2.1 x hx, ho2, optRayEval, LeftRay.eval]
      simp only [hdv x hx, ↓reduceIte]
    refine ⟨fun r hr ↦ by cases hr; exact List.mem_append_right _ (hP2.1 v ho2),
      fun r hr x hx ↦ by cases hr; exact hdv x (hsubH x hx),
      fun x hx ↦ ?_, fun r hr r' hr' x hx hxe ↦ ?_⟩
    · have hx' := hsubH x hx
      rw [optRayEval, LeftRay.eval]
      simp only [hdv x hx', ↓reduceIte]
      rw [raysMin_append, hu_ev x hx', hv_ev x hx', ← WithTop.coe_min, min_eq_right (hle x hx)]
    · cases hr
      rcases List.mem_append.1 hr' with hr1 | hr2
      · obtain ⟨hule, huid⟩ := hP1.2.2.2 u ho1 r' hr1 x (hsubO x hx) hxe
        rcases hstrict x hx with hlt | ⟨ha, hb, hid⟩
        · exact ⟨by linarith, fun ⟨h1, h2⟩ ↦ by rw [h1, h2] at hlt; linarith⟩
        · refine ⟨by rw [ha, hb]; exact hule, fun ⟨h1, h2⟩ ↦ ?_⟩
          exact hid.trans (huid ⟨ha.symm.trans h1, hb.symm.trans h2⟩)
      · exact hP2.2.2.2 v ho2 r' hr2 x (hsubO x hx) hxe
  simp only [mergeSubintervalM, eval_bind]
  cases ho1 : o₁ with
  | none =>
    simp only [eval_pure, List.singleton_append]
    apply mkOne o₂
    refine ⟨fun r hr ↦ List.mem_append_right _ (hP2.1 r hr), hP2.2.1, fun x hx ↦ ?_,
      fun r hr r' hr' x hx hxe ↦ ?_⟩
    · rw [raysMin_append, ← hP1.2.2.1 x hx, ← hP2.2.2.1 x hx, ho1, optRayEval, min_eq_right le_top]
    · rcases List.mem_append.1 hr' with hr1 | hr2
      · have htop : raysMin S₁ x = ⊤ := by
          rw [← hP1.2.2.1 x (inHalfOpenSlab_of_inOpenSlab hx), ho1, optRayEval]
        have hle := raysMin_le_of_mem hr1 x
        rw [htop, top_le_iff, LeftRay.eval] at hle
        simp only [hxe, ↓reduceIte] at hle
        exact absurd hle WithTop.coe_ne_top
      · exact hP2.2.2.2 r hr r' hr2 x hx hxe
  | some u =>
    cases ho2 : o₂ with
    | none =>
      simp only [eval_pure, List.singleton_append]
      apply mkOne (some u)
      refine ⟨fun r hr ↦ List.mem_append_left _ (hP1.1 r (ho1.trans hr)),
        fun r hr ↦ hP1.2.1 r (ho1.trans hr), fun x hx ↦ ?_,
        fun r hr r' hr' x hx hxe ↦ ?_⟩
      · rw [raysMin_append, ← hP1.2.2.1 x hx, ← hP2.2.2.1 x hx, ho1, ho2, optRayEval,
          min_eq_left le_top]
      · rcases List.mem_append.1 hr' with hr1 | hr2
        · exact hP1.2.2.2 r (ho1.trans hr) r' hr1 x hx hxe
        · have htop : raysMin S₂ x = ⊤ := by
            rw [← hP2.2.2.1 x (inHalfOpenSlab_of_inOpenSlab hx), ho2, optRayEval]
          have hle := raysMin_le_of_mem hr2 x
          rw [htop, top_le_iff, LeftRay.eval] at hle
          simp only [hxe, ↓reduceIte] at hle
          exact absurd hle WithTop.coe_ne_top
    | some v =>
      simp only [eval_bind]
      by_cases hsa : u.a = v.a
      · rw [(eval_gEq_eq_true _ _).2 hsa]; simp only [↓reduceIte, eval_bind]
        by_cases hltb : u.b < v.b
        · rw [(eval_gLt_eq_true _ _).2 hltb]
          simp only [↓reduceIte, eval_pure, List.singleton_append]
          exact mkOne (some u) (mkWinL u v xLo xHi ho1 ho2 (fun _ h ↦ h) (fun _ h ↦ h)
            (fun x _ ↦ by rw [hsa]; linarith) (fun x _ ↦ Or.inl (by rw [hsa]; linarith)))
        · rw [(eval_gLt_eq_false _ _).2 hltb]
          simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
          by_cases hsb : u.b = v.b
          · rw [(eval_gEq_eq_true _ _).2 hsb]
            simp only [↓reduceIte, eval_pure, List.singleton_append]
            by_cases hid : u.id ≤ v.id
            · simp only [hid, ↓reduceIte]
              exact mkOne (some u) (mkWinL u v xLo xHi ho1 ho2 (fun _ h ↦ h) (fun _ h ↦ h)
                (fun x _ ↦ by rw [hsa, hsb]) (fun x _ ↦ Or.inr ⟨hsa, hsb, hid⟩))
            · simp only [hid, ↓reduceIte]
              exact mkOne (some v) (mkWinR u v xLo xHi ho1 ho2 (fun _ h ↦ h) (fun _ h ↦ h)
                (fun x _ ↦ by rw [hsa, hsb])
                (fun x _ ↦ Or.inr ⟨hsa.symm, hsb.symm, Nat.le_of_not_le hid⟩))
          · rw [(eval_gEq_eq_false _ _).2 hsb]
            simp only [Bool.false_eq_true, ↓reduceIte, eval_pure, List.singleton_append]
            have hvlt : v.b < u.b := lt_of_le_of_ne (not_lt.1 hltb) (Ne.symm hsb)
            exact mkOne (some v) (mkWinR u v xLo xHi ho1 ho2 (fun _ h ↦ h) (fun _ h ↦ h)
              (fun x _ ↦ by rw [hsa]; linarith) (fun x _ ↦ Or.inl (by rw [hsa]; linarith)))
      · rw [(eval_gEq_eq_false _ _).2 hsa]
        simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_gSub, eval_gDiv]
        set xc : ℝ := (v.b - u.b) / (u.a - v.a)
        have hden : u.a - v.a ≠ 0 := sub_ne_zero.2 hsa
        have hcross : u.a * xc + u.b = v.a * xc + v.b := by
          have : (u.a - v.a) * xc = v.b - u.b := mul_div_cancel₀ _ hden
          linarith
        have hgtLo_iff : (optLtRightM xLo xc).eval realGeomOracle = true ↔ OptLt xLo (some xc) :=
          eval_optLtRightM_eq_true xLo xc
        have hltHi_iff : (optLtLeftM xc xHi).eval realGeomOracle = true ↔ OptLt (some xc) xHi :=
          eval_optLtLeftM_eq_true xc xHi
        have hcmp_both :
            let uLt : Bool := decide (u.a < v.a)
            let wL := if uLt then v else u
            let wR := if uLt then u else v
            (∀ x, x ≤ xc → wL.a * x + wL.b ≤ wR.a * x + wR.b) ∧
            (∀ x, x < xc → wL.a * x + wL.b < wR.a * x + wR.b) ∧
            (∀ x, xc ≤ x → wR.a * x + wR.b ≤ wL.a * x + wL.b) ∧
            (∀ x, xc < x → wR.a * x + wR.b < wL.a * x + wL.b) := by
          by_cases hlt : u.a < v.a
          · simp only [hlt, decide_true, ↓reduceIte]
            refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> nlinarith
          · have hgt : v.a < u.a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hsa)
            simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> nlinarith
        obtain ⟨hL_le, hL_lt, hR_le, hR_lt⟩ := hcmp_both
        have huLt_eq : (gLt u.a v.a).eval realGeomOracle = decide (u.a < v.a) := by
          by_cases h : u.a < v.a
          · simp [(eval_gLt_eq_true _ _).2 h, h]
          · simp [(eval_gLt_eq_false _ _).2 h, h]
        rw [huLt_eq]
        set bLo := (optLtRightM xLo xc).eval realGeomOracle
        set bHi := (optLtLeftM xc xHi).eval realGeomOracle
        have hmkL : ∀ (lo hi : Option ℝ),
            (∀ x, InHalfOpenSlab lo hi x → InHalfOpenSlab xLo xHi x) →
            (∀ x, InOpenSlab lo hi x → InOpenSlab xLo xHi x) →
            (∀ x, InHalfOpenSlab lo hi x → x ≤ xc) →
            (∀ x, InOpenSlab lo hi x → x < xc) →
            PieceValid (S₁ ++ S₂) lo hi (some (if decide (u.a < v.a) then v else u)) := by
          intro lo hi hH hO hle_xc hlt_xc
          by_cases hlt : u.a < v.a
          · simp only [hlt, decide_true, ↓reduceIte] at hL_le hL_lt ⊢
            exact mkWinR u v lo hi ho1 ho2 hH hO
              (fun x hx ↦ hL_le x (hle_xc x hx)) (fun x hx ↦ Or.inl (hL_lt x (hlt_xc x hx)))
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hL_le hL_lt ⊢
            exact mkWinL u v lo hi ho1 ho2 hH hO
              (fun x hx ↦ hL_le x (hle_xc x hx)) (fun x hx ↦ Or.inl (hL_lt x (hlt_xc x hx)))
        have hmkR : ∀ (lo hi : Option ℝ),
            (∀ x, InHalfOpenSlab lo hi x → InHalfOpenSlab xLo xHi x) →
            (∀ x, InOpenSlab lo hi x → InOpenSlab xLo xHi x) →
            (∀ x, InHalfOpenSlab lo hi x → xc ≤ x) →
            (∀ x, InOpenSlab lo hi x → xc < x) →
            PieceValid (S₁ ++ S₂) lo hi (some (if decide (u.a < v.a) then u else v)) := by
          intro lo hi hH hO hge_xc hgt_xc
          by_cases hlt : u.a < v.a
          · simp only [hlt, decide_true, ↓reduceIte] at hR_le hR_lt ⊢
            exact mkWinL u v lo hi ho1 ho2 hH hO
              (fun x hx ↦ hR_le x (hge_xc x hx)) (fun x hx ↦ Or.inl (hR_lt x (hgt_xc x hx)))
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hR_le hR_lt ⊢
            exact mkWinR u v lo hi ho1 ho2 hH hO
              (fun x hx ↦ hR_le x (hge_xc x hx)) (fun x hx ↦ Or.inl (hR_lt x (hgt_xc x hx)))
        cases hbLo : bLo <;> cases hbHi : bHi
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, eval_pure,
            List.singleton_append]
          have hnotLo : ¬OptLt xLo (some xc) := by rw [← hgtLo_iff, hbLo]; simp
          have hxc_le : ∀ x, InHalfOpenSlab xLo xHi x → xc < x := by
            cases xLo with
            | none => exact absurd trivial hnotLo
            | some lo =>
              dsimp [OptLt] at hnotLo
              intro x hx; exact lt_of_le_of_lt (not_lt.1 hnotLo) (hx.1 lo rfl)
          exact mkOne _ (hmkR xLo xHi (fun _ h ↦ h) (fun _ h ↦ h)
            (fun x hx ↦ (hxc_le x hx).le) (fun x hx ↦ hxc_le x (inHalfOpenSlab_of_inOpenSlab hx)))
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, eval_pure,
            List.singleton_append]
          have hnotLo : ¬OptLt xLo (some xc) := by rw [← hgtLo_iff, hbLo]; simp
          have hxc_le : ∀ x, InHalfOpenSlab xLo xHi x → xc < x := by
            cases xLo with
            | none => exact absurd trivial hnotLo
            | some lo =>
              dsimp [OptLt] at hnotLo
              intro x hx; exact lt_of_le_of_lt (not_lt.1 hnotLo) (hx.1 lo rfl)
          exact mkOne _ (hmkR xLo xHi (fun _ h ↦ h) (fun _ h ↦ h)
            (fun x hx ↦ (hxc_le x hx).le) (fun x hx ↦ hxc_le x (inHalfOpenSlab_of_inOpenSlab hx)))
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true, eval_pure,
            List.singleton_append]
          have hnotHi : ¬OptLt (some xc) xHi := by rw [← hltHi_iff, hbHi]; simp
          have hle_xc : ∀ x, InHalfOpenSlab xLo xHi x → x ≤ xc := by
            cases xHi with
            | none => exact absurd trivial hnotHi
            | some hi =>
              dsimp [OptLt] at hnotHi
              intro x hx; exact (hx.2 hi rfl).trans (not_lt.1 hnotHi)
          have hlt_xc : ∀ x, InOpenSlab xLo xHi x → x < xc := by
            cases xHi with
            | none => exact absurd trivial hnotHi
            | some hi =>
              dsimp [OptLt] at hnotHi
              intro x hx; exact lt_of_lt_of_le (hx.2 hi rfl) (not_lt.1 hnotHi)
          exact mkOne _ (hmkL xLo xHi (fun _ h ↦ h) (fun _ h ↦ h) hle_xc hlt_xc)
        · simp only [Bool.and_self, ↓reduceIte, eval_pure, List.cons_append, List.nil_append]
          have hltL : OptLt xLo (some xc) := hgtLo_iff.1 hbLo
          have hltR : OptLt (some xc) xHi := hltHi_iff.1 hbHi
          have hsubLH : ∀ x, InHalfOpenSlab xLo (some xc) x → InHalfOpenSlab xLo xHi x := by
            intro x ⟨h1, h2⟩; refine ⟨h1, fun b hb ↦ ?_⟩
            rw [hb] at hltR; dsimp [OptLt] at hltR; exact (h2 xc rfl).trans hltR.le
          have hsubLO : ∀ x, InOpenSlab xLo (some xc) x → InOpenSlab xLo xHi x := by
            intro x ⟨h1, h2⟩; refine ⟨h1, fun b hb ↦ ?_⟩
            rw [hb] at hltR; dsimp [OptLt] at hltR; exact (h2 xc rfl).trans hltR
          have hsubRH : ∀ x, InHalfOpenSlab (some xc) xHi x → InHalfOpenSlab xLo xHi x := by
            intro x ⟨h1, h2⟩; refine ⟨fun a ha ↦ ?_, h2⟩
            rw [ha] at hltL; dsimp [OptLt] at hltL; exact hltL.trans (h1 xc rfl)
          have hsubRO : ∀ x, InOpenSlab (some xc) xHi x → InOpenSlab xLo xHi x := by
            intro x ⟨h1, h2⟩; refine ⟨fun a ha ↦ ?_, h2⟩
            rw [ha] at hltL; dsimp [OptLt] at hltL; exact hltL.trans (h1 xc rfl)
          exact mkTwo xc _ _ hltL hltR
            (hmkL xLo (some xc) hsubLH hsubLO (fun x hx ↦ hx.2 xc rfl) (fun x hx ↦ hx.2 xc rfl))
            (hmkR (some xc) xHi hsubRH hsubRO (fun x hx ↦ (hx.1 xc rfl).le)
              (fun x hx ↦ hx.1 xc rfl))

private theorem eval_mergeEnvAuxM_valid (S₁ S₂ : List (LeftRay ℝ)) (xLo : Option ℝ)
    (E₁ E₂ : List (EnvPiece ℝ)) (hV1 : ValidEnv S₁ xLo E₁) (hV2 : ValidEnv S₂ xLo E₂) :
    ValidEnv (S₁ ++ S₂) xLo ((mergeEnvAuxM xLo E₁ E₂).eval realGeomOracle) := by
  induction hn : E₁.length + E₂.length using Nat.strong_induction_on generalizing xLo E₁ E₂ with
  | _ n ih =>
    subst hn
    cases E₁ with
    | nil => exact False.elim hV1
    | cons p ps =>
      cases E₂ with
      | nil => exact False.elim hV2
      | cons q qs =>
        rw [mergeEnvAuxM]
        simp only [eval_bind]
        obtain ⟨hps, hlt1, hP1⟩ := validEnv_head S₁ xLo p ps hV1
        obtain ⟨hqs, hlt2, hP2⟩ := validEnv_head S₂ xLo q qs hV2
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have := eval_mergeSubintervalM_valid S₁ S₂ xLo none p.ray q.ray
              (by cases xLo <;> trivial) (hp ▸ hP1) (hq ▸ hP2) [] (Or.inl ⟨rfl, rfl⟩)
            simpa only [List.append_nil] using this
          | some xq =>
            dsimp only
            have hqs_ne : qs ≠ [] := fun h ↦ by rw [hqs.1 h] at hq; cases hq
            rcases qs with _ | ⟨q', qs'⟩; · exact absurd rfl hqs_ne
            have hlt_xq : OptLt xLo (some xq) := hlt2 xq hq
            have htail1 : ValidEnv S₁ (some xq) (p :: ps) :=
              validEnv_restrict_some hV1
                (fun a ha ↦ by rw [ha] at hlt_xq; exact le_of_lt hlt_xq)
                (fun b hb ↦ by rw [hp] at hb; cases hb)
            have htail2 := validEnv_tail S₂ xLo q q' qs' xq hq hV2
            have hsubH : ∀ x, InHalfOpenSlab xLo (some xq) x → InHalfOpenSlab xLo none x :=
              fun x hx ↦ ⟨hx.1, fun _ h ↦ by cases h⟩
            have hsubO : ∀ x, InOpenSlab xLo (some xq) x → InOpenSlab xLo none x :=
              fun x hx ↦ ⟨hx.1, fun _ h ↦ by cases h⟩
            simp only [eval_bind, eval_pure]
            exact eval_mergeSubintervalM_valid S₁ S₂ xLo (some xq) p.ray q.ray hlt_xq
              (pieceValid_mono_sub (hp ▸ hP1) hsubH hsubO) (hq ▸ hP2) _
              (Or.inr ⟨xq, rfl, ih _ (by simp) (some xq) (p :: ps) (q' :: qs') htail1 htail2
                rfl⟩)
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have hps_ne : ps ≠ [] := fun h ↦ by rw [hps.1 h] at hp; cases hp
            rcases ps with _ | ⟨p', ps'⟩; · exact absurd rfl hps_ne
            have hlt_xp : OptLt xLo (some xp) := hlt1 xp hp
            have htail1 := validEnv_tail S₁ xLo p p' ps' xp hp hV1
            have htail2 : ValidEnv S₂ (some xp) (q :: qs) :=
              validEnv_restrict_some hV2
                (fun a ha ↦ by rw [ha] at hlt_xp; exact le_of_lt hlt_xp)
                (fun b hb ↦ by rw [hq] at hb; cases hb)
            have hsubH : ∀ x, InHalfOpenSlab xLo (some xp) x → InHalfOpenSlab xLo none x :=
              fun x hx ↦ ⟨hx.1, fun _ h ↦ by cases h⟩
            have hsubO : ∀ x, InOpenSlab xLo (some xp) x → InOpenSlab xLo none x :=
              fun x hx ↦ ⟨hx.1, fun _ h ↦ by cases h⟩
            simp only [eval_bind, eval_pure]
            exact eval_mergeSubintervalM_valid S₁ S₂ xLo (some xp) p.ray q.ray hlt_xp
              (hp ▸ hP1) (pieceValid_mono_sub (hq ▸ hP2) hsubH hsubO) _
              (Or.inr ⟨xp, rfl, ih _ (by simp) (some xp) (p' :: ps') (q :: qs) htail1 htail2
                rfl⟩)
          | some xq =>
            dsimp only
            have hps_ne : ps ≠ [] := fun h ↦ by rw [hps.1 h] at hp; cases hp
            have hqs_ne : qs ≠ [] := fun h ↦ by rw [hqs.1 h] at hq; cases hq
            rcases ps with _ | ⟨p', ps'⟩; · exact absurd rfl hps_ne
            rcases qs with _ | ⟨q', qs'⟩; · exact absurd rfl hqs_ne
            simp only [eval_bind]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]; simp only [↓reduceIte, eval_bind, eval_pure]
              have hlt_xp : OptLt xLo (some xp) := hlt1 xp hp
              have htail1 := validEnv_tail S₁ xLo p p' ps' xp hp hV1
              have htail2 : ValidEnv S₂ (some xp) (q :: q' :: qs') :=
                validEnv_restrict_some hV2
                  (fun a ha ↦ by rw [ha] at hlt_xp; exact le_of_lt hlt_xp)
                  (fun b hb ↦ by rw [hq] at hb; cases hb; exact hlt)
              have hsubH : ∀ x, InHalfOpenSlab xLo (some xp) x → InHalfOpenSlab xLo (some xq) x :=
                fun x hx ↦ ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xp rfl).trans hlt.le⟩
              have hsubO : ∀ x, InOpenSlab xLo (some xp) x → InOpenSlab xLo (some xq) x :=
                fun x hx ↦ ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xp rfl).trans hlt⟩
              exact eval_mergeSubintervalM_valid S₁ S₂ xLo (some xp) p.ray q.ray hlt_xp
                (hp ▸ hP1) (pieceValid_mono_sub (hq ▸ hP2) hsubH hsubO) _
                (Or.inr ⟨xp, rfl, ih _ (by simp) (some xp) (p' :: ps') (q :: q' :: qs')
                  htail1 htail2 rfl⟩)
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]; simp only [↓reduceIte, eval_bind, eval_pure]
                have hlt_xp : OptLt xLo (some xp) := hlt1 xp hp
                have htail1 := validEnv_tail S₁ xLo p p' ps' xp hp hV1
                have htail2 := validEnv_tail S₂ xLo q q' qs' xp (heq ▸ hq) hV2
                exact eval_mergeSubintervalM_valid S₁ S₂ xLo (some xp) p.ray q.ray hlt_xp
                  (hp ▸ hP1) ((heq ▸ hq) ▸ hP2) _
                  (Or.inr ⟨xp, rfl, ih _ (by simp; omega) (some xp) (p' :: ps') (q' :: qs')
                    htail1 htail2 rfl⟩)
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure]
                have hgt : xq < xp := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
                have hlt_xq : OptLt xLo (some xq) := hlt2 xq hq
                have htail1 : ValidEnv S₁ (some xq) (p :: p' :: ps') :=
                  validEnv_restrict_some hV1
                    (fun a ha ↦ by rw [ha] at hlt_xq; exact le_of_lt hlt_xq)
                    (fun b hb ↦ by rw [hp] at hb; cases hb; exact hgt)
                have htail2 := validEnv_tail S₂ xLo q q' qs' xq hq hV2
                have hsubH : ∀ x, InHalfOpenSlab xLo (some xq) x → InHalfOpenSlab xLo (some xp) x :=
                  fun x hx ↦ ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xq rfl).trans hgt.le⟩
                have hsubO : ∀ x, InOpenSlab xLo (some xq) x → InOpenSlab xLo (some xp) x :=
                  fun x hx ↦ ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xq rfl).trans hgt⟩
                exact eval_mergeSubintervalM_valid S₁ S₂ xLo (some xq) p.ray q.ray hlt_xq
                  (pieceValid_mono_sub (hp ▸ hP1) hsubH hsubO) (hq ▸ hP2) _
                  (Or.inr ⟨xq, rfl, ih _ (by simp) (some xq) (p :: p' :: ps') (q' :: qs')
                    htail1 htail2 rfl⟩)

private theorem unique_ray_of_nodup {S : List (LeftRay ℝ)} (hnodup : (S.map (·.id)).Nodup)
    {u v : LeftRay ℝ} (hu : u ∈ S) (hv : v ∈ S) (hid : u.id = v.id) : u = v := by
  induction S with
  | nil => cases hu
  | cons s ss ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
    · rfl
    · exact absurd (List.mem_map.2 ⟨v, hv', hid.symm⟩) hnodup.1
    · exact absurd (List.mem_map.2 ⟨u, hu', hid⟩) hnodup.1
    · exact ih hnodup.2 hu' hv'

private theorem coalesceEnvM_head_ray (E : List (EnvPiece ℝ)) (hE : E ≠ []) :
    ∃ hd tl, (coalesceEnvM E).eval realGeomOracle = hd :: tl ∧
      sameRayId hd.ray (E.head hE).ray = true := by
  induction hn : E.length using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    cases E with
    | nil => exact absurd rfl hE
    | cons p rest =>
      cases rest with
      | nil =>
        refine ⟨p, [], by simp [coalesceEnvM], ?_⟩
        simp only [List.head_cons]; cases p.ray <;> simp [sameRayId]
      | cons q qs =>
        rw [coalesceEnvM]
        simp only [eval_bind]
        split_ifs with hsame
        · obtain ⟨hd, tl, heq, hhd⟩ :=
            ih _ (by simp) (⟨q.xHi, q.ray⟩ :: qs) (List.cons_ne_nil _ _) rfl
          refine ⟨hd, tl, heq, ?_⟩
          simp only [List.head_cons] at hhd ⊢
          cases h1 : p.ray <;> cases h2 : q.ray <;> cases h3 : hd.ray <;>
            simp_all [sameRayId]
        · simp only [eval_bind, eval_pure]
          refine ⟨p, (coalesceEnvM (q :: qs)).eval realGeomOracle, rfl, ?_⟩
          simp only [List.head_cons]; cases p.ray <;> simp [sameRayId]

private theorem eval_coalesceEnvM_spec (S : List (LeftRay ℝ)) (hnodup : (S.map (·.id)).Nodup)
    (xLo : Option ℝ) (E : List (EnvPiece ℝ)) (hV : ValidEnv S xLo E) :
    ValidEnv S xLo ((coalesceEnvM E).eval realGeomOracle) ∧
    NoAdjDup (((coalesceEnvM E).eval realGeomOracle).map fun p ↦ p.ray.map (·.id)) := by
  induction hn : E.length using Nat.strong_induction_on generalizing xLo E with
  | _ n ih =>
    subst hn
    cases E with
    | nil => exact False.elim hV
    | cons p rest =>
      cases rest with
      | nil =>
        exact ⟨by simpa [coalesceEnvM] using hV,
          by simpa [coalesceEnvM] using noAdjDup_singleton _⟩
      | cons q qs =>
        rw [coalesceEnvM]
        simp only [eval_bind]
        obtain ⟨b, hb, hlt, hPp, hVtail⟩ := hV
        obtain ⟨hrest_iff, hlt_q, hPq⟩ := validEnv_head S (some b) q qs hVtail
        by_cases hsame : sameRayId p.ray q.ray = true
        · rw [hsame]; simp only [↓reduceIte]
          have hray_eq : p.ray = q.ray := by
            cases h1 : p.ray <;> cases h2 : q.ray <;>
              simp only [sameRayId, h1, h2, decide_eq_true_eq, Bool.false_eq_true] at hsame
            · rfl
            · congr 1
              exact unique_ray_of_nodup hnodup (hPp.1 _ h1) (hPq.1 _ h2) hsame
          have hPmerge : PieceValid S xLo q.xHi q.ray := by
            refine ⟨hPq.1, fun r hr x hx ↦ ?_, fun x hx ↦ ?_, fun r hr r' hr' x hx hxe ↦ ?_⟩
            · by_cases hxb : x ≤ b
              · exact hPp.2.1 r (hray_eq.trans hr) x ⟨hx.1, fun b' hb' ↦ by cases hb'; exact hxb⟩
              · exact hPq.2.1 r hr x ⟨fun a ha ↦ by cases ha; exact not_le.1 hxb, hx.2⟩
            · by_cases hxb : x ≤ b
              · rw [← hray_eq]
                exact hPp.2.2.1 x ⟨hx.1, fun b' hb' ↦ by cases hb'; exact hxb⟩
              · exact hPq.2.2.1 x ⟨fun a ha ↦ by cases ha; exact not_le.1 hxb, hx.2⟩
            · by_cases hxb : x < b
              · exact hPp.2.2.2 r (hray_eq.trans hr) r' hr' x
                  ⟨hx.1, fun b' hb' ↦ by cases hb'; exact hxb⟩ hxe
              · by_cases hbx : b < x
                · exact hPq.2.2.2 r hr r' hr' x ⟨fun a ha ↦ by cases ha; exact hbx, hx.2⟩ hxe
                · have heqb : x = b := le_antisymm (not_lt.1 hbx) (not_lt.1 hxb)
                  subst heqb
                  have hb_in : InHalfOpenSlab xLo (some x) x :=
                    ⟨hx.1, fun b' hb' ↦ by cases hb'; exact le_rfl⟩
                  have hev_b : optRayEval (some r) x = raysMin S x := by
                    rw [← hr, ← hray_eq]; exact hPp.2.2.1 x hb_in
                  have hle_b : ((r.a * x + r.b : ℝ) : WithTop ℝ) ≤
                      ((r'.a * x + r'.b : ℝ) : WithTop ℝ) := by
                    have h1 : x ≤ r.xEnd := hPp.2.1 r (hray_eq.trans hr) x hb_in
                    have h2 := raysMin_le_of_mem hr' x
                    rw [← hev_b, optRayEval, LeftRay.eval, LeftRay.eval] at h2
                    simp only [h1, hxe, ↓reduceIte] at h2
                    exact h2
                  refine ⟨WithTop.coe_le_coe.1 hle_b, fun hsame_ab ↦ ?_⟩
                  obtain ⟨x₀, hx₀⟩ := exists_inOpenSlab hlt
                  have hx₀_le : x₀ ≤ r'.xEnd := (hx₀.2 x rfl).le.trans hxe
                  exact (hPp.2.2.2 r (hray_eq.trans hr) r' hr' x₀ hx₀ hx₀_le).2 hsame_ab
          have hVmerged : ValidEnv S xLo (⟨q.xHi, q.ray⟩ :: qs) := by
            cases qs with
            | nil =>
              have hqnone : q.xHi = none := hrest_iff.1 rfl
              exact ⟨hqnone, by rwa [← hqnone]⟩
            | cons r' rs' =>
              have hqsome : ∃ c, q.xHi = some c := by
                cases hc : q.xHi with
                | none => exact absurd (hrest_iff.2 hc) (List.cons_ne_nil _ _)
                | some c => exact ⟨c, rfl⟩
              obtain ⟨c, hc⟩ := hqsome
              have hbc : b < c := hlt_q c hc
              have hlt_c : OptLt xLo (some c) := by
                cases xLo with
                | none => trivial
                | some a => dsimp [OptLt] at hlt ⊢; exact hlt.trans hbc
              exact ⟨c, hc, hlt_c, by rwa [← hc], validEnv_tail S (some b) q r' rs' c hc hVtail⟩
          exact ih _ (by simp) xLo (⟨q.xHi, q.ray⟩ :: qs) hVmerged rfl
        · have hfalse : sameRayId p.ray q.ray = false := Bool.eq_false_iff.2 hsame
          rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure]
          obtain ⟨hVrec, hNrec⟩ := ih _ (by simp) (some b) (q :: qs) hVtail rfl
          refine ⟨validEnv_prepend_one S xLo b p _ hb hlt hPp hVrec, ?_⟩
          obtain ⟨hd, tl, heq, hhd⟩ := coalesceEnvM_head_ray (q :: qs) (List.cons_ne_nil _ _)
          rw [heq] at hNrec ⊢
          simp only [List.map_cons] at hNrec ⊢
          rw [noAdjDup_cons_cons_iff]
          refine ⟨?_, hNrec⟩
          intro hpeq
          apply hsame
          simp only [List.head_cons] at hhd
          cases h1 : p.ray <;> cases h2 : q.ray <;> cases h3 : hd.ray <;>
            simp_all [sameRayId]

/-! ### Davenport–Schinzel `DS(m, 2)` piece-count bound -/

/-- In a valid envelope of left-infinite rays, once `none` appears, every subsequent piece
must also be `none`. -/
private theorem validEnv_none_suffix {S : List (LeftRay ℝ)} {xLo : Option ℝ}
    {E : List (EnvPiece ℝ)} (hV : ValidEnv S xLo E) :
    ∀ {p : EnvPiece ℝ} {ps : List (EnvPiece ℝ)}, E = p :: ps → p.ray = none →
      ∀ q ∈ ps, q.ray = none := by
  induction E generalizing xLo with
  | nil => exact False.elim hV
  | cons p ps ih =>
    intro p' ps' heq hnone q hq
    cases heq
    cases ps with
    | nil => cases hq
    | cons r rs =>
      obtain ⟨b, hb, hlt, hPp, hVtail⟩ := hV
      have hr_none : r.ray = none := by
        cases hrr : r.ray with
        | none => rfl
        | some ray =>
          exfalso
          obtain ⟨x₀, hx₀⟩ := exists_inOpenSlab hlt
          obtain ⟨-, hlt_r, hPr⟩ := validEnv_head S (some b) r rs hVtail
          have hr_in : ray ∈ S := hPr.1 ray hrr
          have htop : raysMin S x₀ = ⊤ := by
            rw [← hPp.2.2.1 x₀ (inHalfOpenSlab_of_inOpenSlab hx₀), hnone, optRayEval]
          have hle := raysMin_le_of_mem hr_in x₀
          rw [htop, top_le_iff, LeftRay.eval] at hle
          have hlt_end : ray.xEnd < x₀ := by
            by_contra hge
            have hge' : x₀ ≤ ray.xEnd := not_lt.1 hge
            simp only [hge', ↓reduceIte] at hle
            exact WithTop.coe_ne_top hle
          have hlt_slab_r : OptLt (some b) r.xHi := by
            cases hrx : r.xHi with
            | none => trivial
            | some c => exact hlt_r c hrx
          obtain ⟨x₁, hx₁⟩ := exists_inOpenSlab hlt_slab_r
          have hx₁_le : x₁ ≤ ray.xEnd := hPr.2.1 ray hrr x₁ (inHalfOpenSlab_of_inOpenSlab hx₁)
          have hx₀_lt_b : x₀ < b := hx₀.2 b rfl
          have hb_lt_x₁ : b < x₁ := hx₁.1 b rfl
          linarith
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hr_none
      · exact ih hVtail rfl hr_none q hq'

/-- Extract an interior point from every piece of a valid envelope, strictly increasing in index. -/
private theorem validEnv_witness_pts {S : List (LeftRay ℝ)} {xLo : Option ℝ}
    {E : List (EnvPiece ℝ)} (hV : ValidEnv S xLo E) :
    ∃ xs : Fin E.length → ℝ,
      StrictMono xs ∧
      (∀ i : Fin E.length, ∀ a, xLo = some a → a < xs i) ∧
      (∀ i : Fin E.length, ∀ r, E[i].ray = some r →
        r ∈ S ∧ xs i ≤ r.xEnd ∧
        (∀ r' ∈ S, xs i ≤ r'.xEnd →
          r.a * xs i + r.b ≤ r'.a * xs i + r'.b ∧
          (r.a = r'.a ∧ r.b = r'.b → r.id ≤ r'.id))) := by
  induction E generalizing xLo with
  | nil => exact False.elim hV
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨hnone, hPp⟩ := hV
      obtain ⟨x₀, hx₀⟩ := exists_inOpenSlab (xLo := xLo) (xHi := none) (by cases xLo <;> trivial)
      refine ⟨fun _ ↦ x₀, fun i j hij ↦ ?_, fun _ a ha ↦ hx₀.1 a ha, fun i r hr ↦ ?_⟩
      · exact absurd (Fin.ext ((Nat.lt_one_iff.1 i.isLt).trans (Nat.lt_one_iff.1 j.isLt).symm))
          (ne_of_lt hij)
      · have hi : i.val = 0 := Nat.lt_one_iff.1 i.isLt
        have hget : ([p] : List (EnvPiece ℝ))[i] = p := by
          rcases i with ⟨v, hv⟩; simp only [Nat.lt_one_iff.1 hv]; rfl
        rw [hget] at hr
        exact ⟨hPp.1 r hr, hPp.2.1 r hr x₀ (inHalfOpenSlab_of_inOpenSlab hx₀),
          fun r' hr' hxe ↦ hPp.2.2.2 r hr r' hr' x₀ hx₀ hxe⟩
    | cons q qs =>
      obtain ⟨b, hb, hlt, hPp, hVtail⟩ := hV
      obtain ⟨x₀, hx₀⟩ := exists_inOpenSlab hlt
      obtain ⟨xs', hmono', hgt', hprop'⟩ := ih hVtail
      let xs : Fin (p :: q :: qs).length → ℝ := fun i ↦
        if h : i.val = 0 then x₀ else xs' ⟨i.val - 1, by have := i.isLt; simp at this ⊢; omega⟩
      refine ⟨xs, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [xs]
        split_ifs with hi hj
        · exact absurd (Fin.ext (hi.trans hj.symm)) (ne_of_lt hij)
        · exact (hx₀.2 b rfl).trans (hgt' ⟨j.val - 1, _⟩ b rfl)
        · omega
        · exact hmono' (Fin.mk_lt_mk.2 (by omega))
      · intro i a ha
        dsimp only [xs]
        split_ifs with hi
        · exact hx₀.1 a ha
        · dsimp [OptLt] at hlt; rw [ha] at hlt
          exact hlt.trans (hgt' ⟨i.val - 1, _⟩ b rfl)
      · intro i r hr
        dsimp only [xs]
        rcases i with ⟨_ | k, hik⟩
        · simp only [↓reduceDIte]
          have hget : (p :: q :: qs)[(⟨0, hik⟩ : Fin (p :: q :: qs).length)] = p := rfl
          rw [hget] at hr
          exact ⟨hPp.1 r hr, hPp.2.1 r hr x₀ (inHalfOpenSlab_of_inOpenSlab hx₀),
            fun r' hr'' hxe ↦ hPp.2.2.2 r hr r' hr'' x₀ hx₀ hxe⟩
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          have hlt' : k < (q :: qs).length := by simp only [List.length_cons] at hik ⊢; omega
          have hget : (p :: q :: qs)[(⟨k + 1, hik⟩ : Fin (p :: q :: qs).length)] =
              (q :: qs)[(⟨k, hlt'⟩ : Fin (q :: qs).length)] := rfl
          rw [hget] at hr
          exact hprop' ⟨k, hlt'⟩ r hr

/-- Any valid coalesced envelope of `S` (with distinct ray IDs) has at most `2 * S.length + 1`
pieces, proved via the Davenport–Schinzel `DS(m, 2)` bound `ds2_length_le`. -/
theorem validEnv_length_le {S : List (LeftRay ℝ)} (hnodup : (S.map (·.id)).Nodup)
    {E : List (EnvPiece ℝ)} (hV : ValidEnv S none E)
    (hN : NoAdjDup (E.map fun p ↦ p.ray.map (·.id))) :
    E.length ≤ 2 * S.length + 1 := by
  have hnone_last : ∀ (i : ℕ) (hi : i < E.length), E[i].ray = none → i + 1 = E.length := by
    intro i hi hri
    by_contra hne
    have hi1 : i + 1 < E.length := by omega
    have hnext : E[i + 1].ray = none := by
      have hgen : ∀ (xLo : Option ℝ) (L : List (EnvPiece ℝ)), ValidEnv S xLo L →
          ∀ (k : ℕ) (hk : k + 1 < L.length), L[k].ray = none → L[k + 1].ray = none := by
        intro xLo L hVL
        induction L generalizing xLo with
        | nil => exact False.elim hVL
        | cons p ps ih =>
          intro k hk hpk
          cases k with
          | zero =>
            have hq : ps[0]'(by simp at hk; omega) ∈ ps := List.getElem_mem _
            exact validEnv_none_suffix hVL rfl hpk _ hq
          | succ k' =>
            cases ps with
            | nil => simp at hk
            | cons q qs =>
              obtain ⟨b, hb, -, -, hVt⟩ := hVL
              exact ih (some b) hVt k' (by simp at hk ⊢; omega) hpk
      exact hgen none E hV i hi1 hri
    have hneq := hN i (by simp [hi1])
    simp only [List.getElem_map, hri, hnext, Option.map_none] at hneq
    exact hneq rfl
  let L : List ℕ := E.filterMap fun p ↦ p.ray.map (·.id)
  have hprefix : (E.map fun p ↦ p.ray.map (·.id)) = L.map some ∨
      (E.map fun p ↦ p.ray.map (·.id)) = L.map some ++ [none] := by
    have hgen : ∀ (M : List (EnvPiece ℝ)),
        (∀ (i : ℕ) (hi : i < M.length), M[i].ray = none → i + 1 = M.length) →
        (M.map fun p ↦ p.ray.map (·.id)) = (M.filterMap fun p ↦ p.ray.map (·.id)).map some ∨
        (M.map fun p ↦ p.ray.map (·.id)) =
          (M.filterMap fun p ↦ p.ray.map (·.id)).map some ++ [none] := by
      intro M hlast
      induction M with
      | nil => left; rfl
      | cons p ps ih =>
        cases hpr : p.ray with
        | none =>
          have hlen : 0 + 1 = (p :: ps).length := hlast 0 (by simp) hpr
          have hps : ps = [] := List.eq_nil_of_length_eq_zero
            (by simp only [List.length_cons] at hlen; omega)
          subst hps
          right; simp [hpr]
        | some r =>
          have hlast' : ∀ (i : ℕ) (hi : i < ps.length), ps[i].ray = none → i + 1 = ps.length := by
            intro i hi hri
            have := hlast (i + 1) (by simp [hi]) (by simpa using hri)
            simp at this; omega
          rcases ih hlast' with hl | hr
          · left; simp [hpr, hl]
          · right; simp [hpr, hr]
    exact hgen E hnone_last
  have hE_le : E.length ≤ L.length + 1 := by
    rcases hprefix with h | h
    · have := congrArg List.length h; simp at this; omega
    · have := congrArg List.length h; simp at this; omega
  have hL_len : L.length ≤ E.length := by
    rcases hprefix with h | h
    · have := congrArg List.length h; simp at this; omega
    · have := congrArg List.length h; simp at this; omega
  by_cases hLnil : L = []
  · simp [hLnil] at hE_le; omega
  have hL_nodup : NoAdjDup L := by
    intro i hi hEq
    have hneq := hN i (by simp; omega)
    have hmap_k : ∀ k (hk : k < L.length),
        (E.map fun p ↦ p.ray.map (·.id))[k]'(by simp; omega) = some L[k] := by
      intro k hk
      rcases hprefix with h | h
      · simp [h]
      · simp only [h]
        rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
    rw [hmap_k i (by omega), hmap_k (i + 1) hi, hEq] at hneq
    exact hneq rfl
  have hL_sub : L.toFinset ⊆ (S.map (·.id)).toFinset := by
    intro a ha
    rw [List.mem_toFinset] at ha ⊢
    obtain ⟨p, hpE, hpr⟩ := List.mem_filterMap.1 ha
    cases hray : p.ray with
    | none => simp [hray] at hpr
    | some r =>
      simp only [hray, Option.map_some, Option.some.injEq] at hpr
      subst hpr
      obtain ⟨xs, -, -, hprop⟩ := validEnv_witness_pts hV
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpE
      exact List.mem_map.2 ⟨r, (hprop ⟨i, hi⟩ r hray).1, rfl⟩
  have hcard_le : L.toFinset.card ≤ S.length :=
    (Finset.card_le_card hL_sub).trans ((List.toFinset_card_le _).trans (by simp))
  have hL_noABAB : NoABAB L := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 h13 h24
    have hget_some : ∀ (k : ℕ) (hk : k < L.length),
        (E[k]'(lt_of_lt_of_le hk hL_len)).ray.map (·.id) = some L[k] := by
      intro k hk
      have hmap_k : (E.map fun p ↦ p.ray.map (·.id))[k]'(by simp; omega) =
          (E[k]'(lt_of_lt_of_le hk hL_len)).ray.map (·.id) := List.getElem_map ..
      rw [← hmap_k]
      rcases hprefix with h | h
      · simp [h]
      · simp only [h]
        rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
    obtain ⟨xs, hmono, -, hprop⟩ := validEnv_witness_pts hV
    let j₁ : Fin E.length := ⟨i₁.val, lt_of_lt_of_le i₁.isLt hL_len⟩
    let j₂ : Fin E.length := ⟨i₂.val, lt_of_lt_of_le i₂.isLt hL_len⟩
    let j₃ : Fin E.length := ⟨i₃.val, lt_of_lt_of_le i₃.isLt hL_len⟩
    let j₄ : Fin E.length := ⟨i₄.val, lt_of_lt_of_le i₄.isLt hL_len⟩
    have extract : ∀ (i : Fin L.length),
        ∃ r : LeftRay ℝ, (E[i.val]'(lt_of_lt_of_le i.isLt hL_len)).ray = some r ∧ r.id = L[i] := by
      intro i
      have h := hget_some i.val i.isLt
      cases hray : (E[i.val]'(lt_of_lt_of_le i.isLt hL_len)).ray with
      | none => simp [hray] at h
      | some r => exact ⟨r, rfl, by simpa [hray] using h⟩
    obtain ⟨r₁, hr₁, hid₁⟩ := extract i₁
    obtain ⟨r₂, hr₂, hid₂⟩ := extract i₂
    obtain ⟨r₃, hr₃, hid₃⟩ := extract i₃
    obtain ⟨r₄, hr₄, hid₄⟩ := extract i₄
    obtain ⟨hr₁S, hxe₁, htie₁⟩ := hprop j₁ r₁ hr₁
    obtain ⟨hr₂S, hxe₂, htie₂⟩ := hprop j₂ r₂ hr₂
    obtain ⟨hr₃S, hxe₃, htie₃⟩ := hprop j₃ r₃ hr₃
    obtain ⟨hr₄S, hxe₄, -⟩ := hprop j₄ r₄ hr₄
    have h13_r : r₁ = r₃ := unique_ray_of_nodup hnodup hr₁S hr₃S (hid₁.trans (h13.trans hid₃.symm))
    have h24_r : r₂ = r₄ := unique_ray_of_nodup hnodup hr₂S hr₄S (hid₂.trans (h24.trans hid₄.symm))
    subst h13_r; subst h24_r
    have hx12 : xs j₁ < xs j₂ := hmono h12
    have hx23 : xs j₂ < xs j₃ := hmono h23
    have hx34 : xs j₃ < xs j₄ := hmono h34
    have h1_at_2 : xs j₂ ≤ r₁.xEnd := hx23.le.trans hxe₃
    have h2_at_1 : xs j₁ ≤ r₂.xEnd := (hx12.trans (hx23.trans hx34)).le.trans hxe₄
    have h2_at_3 : xs j₃ ≤ r₂.xEnd := hx34.le.trans hxe₄
    obtain ⟨hle1, hid12⟩ := htie₁ r₂ hr₂S h2_at_1
    obtain ⟨hle2, hid21⟩ := htie₂ r₁ hr₁S h1_at_2
    obtain ⟨hle3, -⟩ := htie₃ r₂ hr₂S h2_at_3
    have hlin : (xs j₃ - xs j₁) * ((r₁.a - r₂.a) * xs j₂ + (r₁.b - r₂.b)) =
        (xs j₃ - xs j₂) * ((r₁.a - r₂.a) * xs j₁ + (r₁.b - r₂.b)) +
        (xs j₂ - xs j₁) * ((r₁.a - r₂.a) * xs j₃ + (r₁.b - r₂.b)) := by ring
    have hf1 : (r₁.a - r₂.a) * xs j₁ + (r₁.b - r₂.b) ≤ 0 := by linarith
    have hf2 : 0 ≤ (r₁.a - r₂.a) * xs j₂ + (r₁.b - r₂.b) := by linarith
    have hf3 : (r₁.a - r₂.a) * xs j₃ + (r₁.b - r₂.b) ≤ 0 := by linarith
    have hf1_eq : (r₁.a - r₂.a) * xs j₁ + (r₁.b - r₂.b) = 0 := by nlinarith
    have hf3_eq : (r₁.a - r₂.a) * xs j₃ + (r₁.b - r₂.b) = 0 := by nlinarith
    have ha_eq : r₁.a = r₂.a := by nlinarith
    have hb_eq : r₁.b = r₂.b := by rw [ha_eq] at hf1_eq; linarith
    have hle_id1 : r₁.id ≤ r₂.id := hid12 ⟨ha_eq, hb_eq⟩
    have hle_id2 : r₂.id ≤ r₁.id := hid21 ⟨ha_eq.symm, hb_eq.symm⟩
    exact hid₁.symm.trans ((le_antisymm hle_id1 hle_id2).trans hid₂)
  have hds := ds2_length_le L hL_nodup hL_noABAB
  have hpos_card : 1 ≤ L.toFinset.card := by
    cases hL : L with
    | nil => exact absurd hL hLnil
    | cons x xs => exact Finset.card_pos.2 ⟨x, List.mem_toFinset.2 List.mem_cons_self⟩
  omega

/-- Correctness and piece-count bound for `lowerEnvLeftRaysM`. -/
theorem eval_lowerEnvLeftRaysM (S : List (LeftRay ℝ)) (hnodup : (S.map (·.id)).Nodup) :
    let E := (lowerEnvLeftRaysM S).eval realGeomOracle
    ValidEnv S none E ∧
    NoAdjDup (E.map fun p ↦ p.ray.map (·.id)) ∧
    E.length ≤ 2 * S.length + 1 := by
  induction hn : S.length using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rw [lowerEnvLeftRaysM]
    split_ifs with hle1
    · cases S with
      | nil =>
        refine ⟨?_, by simpa using noAdjDup_singleton (none : Option ℕ), by simp⟩
        simp only [eval_bind, eval_pure, ValidEnv, PieceValid]
        exact ⟨trivial, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h),
          fun _ _ ↦ rfl, fun _ h ↦ (by cases h)⟩
      | cons r rs =>
        cases rs with
        | nil =>
          have hV : ValidEnv [r] none [⟨some r.xEnd, some r⟩, ⟨none, none⟩] := by
            refine ⟨r.xEnd, rfl, trivial, ?_, rfl, ?_⟩
            · refine ⟨fun r' hr' ↦ (by cases hr'; exact List.mem_cons_self),
                fun r' hr' x hx ↦ (by cases hr'; exact hx.2 r.xEnd rfl),
                fun x hx ↦ (by simp [optRayEval, LeftRay.eval, raysMin, hx.2 r.xEnd rfl]),
                fun r' hr' r'' hr'' x _ _ ↦ ?_⟩
              cases hr'; simp only [List.mem_singleton] at hr''; subst hr''
              exact ⟨le_rfl, fun _ ↦ le_rfl⟩
            · refine ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun x hx ↦ ?_,
                fun _ h ↦ (by cases h)⟩
              have hgt : ¬(x ≤ r.xEnd) := not_le.2 (hx.1 r.xEnd rfl)
              simp [optRayEval, LeftRay.eval, raysMin, hgt]
          refine ⟨by simpa only [eval_bind, eval_pure] using hV, ?_, by simp⟩
          simp only [eval_bind, eval_pure, List.map_cons, List.map_nil, Option.map_some,
            Option.map_none]
          rw [noAdjDup_cons_cons_iff]
          exact ⟨by simp, noAdjDup_singleton _⟩
        | cons _ _ => simp at hle1
    · set mid := S.length / 2
      have htake_lt : (S.take mid).length < S.length := by simp [mid]; omega
      have hdrop_lt : (S.drop mid).length < S.length := by simp [mid]; omega
      have hsplit : S.take mid ++ S.drop mid = S := List.take_append_drop mid S
      have hnodup_split : ((S.take mid).map (·.id) ++ (S.drop mid).map (·.id)).Nodup := by
        rw [← List.map_append, hsplit]; exact hnodup
      have hnodup1 : ((S.take mid).map (·.id)).Nodup := (List.nodup_append.1 hnodup_split).1
      have hnodup2 : ((S.drop mid).map (·.id)).Nodup := (List.nodup_append.1 hnodup_split).2.1
      obtain ⟨hV1, -, -⟩ := ih _ htake_lt (S.take mid) hnodup1 rfl
      obtain ⟨hV2, -, -⟩ := ih _ hdrop_lt (S.drop mid) hnodup2 rfl
      have hVm : ValidEnv S none
          ((mergeEnvAuxM none ((lowerEnvLeftRaysM (S.take mid)).eval realGeomOracle)
            ((lowerEnvLeftRaysM (S.drop mid)).eval realGeomOracle)).eval realGeomOracle) := by
        simpa only [hsplit] using eval_mergeEnvAuxM_valid (S.take mid) (S.drop mid) none _ _ hV1 hV2
      obtain ⟨hVc, hNc⟩ := eval_coalesceEnvM_spec S hnodup none _ hVm
      refine ⟨?_, ?_, ?_⟩
      · simpa only [eval_bind] using hVc
      · simpa only [eval_bind] using hNc
      · simpa only [eval_bind] using validEnv_length_le hnodup hVc hNc

/-- Exact `O(m log m)` query complexity of `lowerEnvLeftRaysM`. -/
theorem countQueries_lowerEnvLeftRaysM_le (S : List (LeftRay ℝ))
    (hnodup : (S.map (·.id)).Nodup) :
    (lowerEnvLeftRaysM S).countQueries realGeomOracle ≤
      90 * (S.length * Nat.clog 2 S.length) + S.length + 1 := by
  let B : ℕ → ℕ := fun n ↦ 90 * (n * Nat.clog 2 n) + n + 1
  have hstep : ∀ (L : List (LeftRay ℝ)), (L.map (·.id)).Nodup →
      (lowerEnvLeftRaysM L).countQueries realGeomOracle ≤ B L.length := by
    intro L
    induction hn : L.length using Nat.strong_induction_on generalizing L with
    | _ n ih =>
      intro hnd
      subst hn
      rw [lowerEnvLeftRaysM]
      split_ifs with hle1
      · cases L with
        | nil => simp [B]
        | cons r rs =>
          cases rs with
          | nil => simp [B]
          | cons _ _ => simp at hle1
      · set mid := L.length / 2
        have hlen1 : (L.take mid).length = L.length / 2 := by simp [mid]; omega
        have hlen2 : (L.drop mid).length = (L.length + 1) / 2 := by simp [mid]; omega
        have hsplit : L.take mid ++ L.drop mid = L := List.take_append_drop mid L
        have hnd_sp : ((L.take mid).map (·.id) ++ (L.drop mid).map (·.id)).Nodup := by
          rw [← List.map_append, hsplit]; exact hnd
        have hnd1 := (List.nodup_append.1 hnd_sp).1
        have hnd2 := (List.nodup_append.1 hnd_sp).2.1
        have hc1 := ih _ (by omega : (L.take mid).length < L.length) (L.take mid) rfl hnd1
        have hc2 := ih _ (by omega : (L.drop mid).length < L.length) (L.drop mid) rfl hnd2
        obtain ⟨-, -, hE1⟩ := eval_lowerEnvLeftRaysM (L.take mid) hnd1
        obtain ⟨-, -, hE2⟩ := eval_lowerEnvLeftRaysM (L.drop mid) hnd2
        have hm := countQueries_mergeEnvAuxM_le none
          ((lowerEnvLeftRaysM (L.take mid)).eval realGeomOracle)
          ((lowerEnvLeftRaysM (L.drop mid)).eval realGeomOracle)
        have hmlen := length_mergeEnvAuxM_le none
          ((lowerEnvLeftRaysM (L.take mid)).eval realGeomOracle)
          ((lowerEnvLeftRaysM (L.drop mid)).eval realGeomOracle)
        have hco := countQueries_coalesceEnvM_le
          ((mergeEnvAuxM none ((lowerEnvLeftRaysM (L.take mid)).eval realGeomOracle)
            ((lowerEnvLeftRaysM (L.drop mid)).eval realGeomOracle)).eval realGeomOracle)
        have hn2 : 2 ≤ L.length := by omega
        have hceil : Nat.clog 2 ((L.length + 1) / 2) + 1 ≤ Nat.clog 2 L.length :=
          (Nat.clog_of_one_lt Nat.one_lt_two hn2).symm.le
        have hlog1 : Nat.clog 2 (L.length / 2) + 1 ≤ Nat.clog 2 L.length :=
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans hceil
        have hm1 : (L.length / 2) * Nat.clog 2 (L.length / 2) + L.length / 2 ≤
            (L.length / 2) * Nat.clog 2 L.length := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlog1
        have hm2 : ((L.length + 1) / 2) * Nat.clog 2 ((L.length + 1) / 2) + (L.length + 1) / 2 ≤
            ((L.length + 1) / 2) * Nat.clog 2 L.length := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hceil
        have hsum_half : L.length / 2 + (L.length + 1) / 2 = L.length := by omega
        have hmul_sum : (L.length / 2) * Nat.clog 2 L.length +
            ((L.length + 1) / 2) * Nat.clog 2 L.length = L.length * Nat.clog 2 L.length := by
          rw [← Nat.add_mul, hsum_half]
        have hstep1 : (L.length / 2) * Nat.clog 2 (L.length / 2) +
            ((L.length + 1) / 2) * Nat.clog 2 ((L.length + 1) / 2) + L.length ≤
            L.length * Nat.clog 2 L.length := by omega
        have h90 : 90 * ((L.length / 2) * Nat.clog 2 (L.length / 2)) +
            90 * (((L.length + 1) / 2) * Nat.clog 2 ((L.length + 1) / 2)) + 90 * L.length ≤
            90 * (L.length * Nat.clog 2 L.length) := by
          calc 90 * ((L.length / 2) * Nat.clog 2 (L.length / 2)) +
                90 * (((L.length + 1) / 2) * Nat.clog 2 ((L.length + 1) / 2)) + 90 * L.length
              = 90 * ((L.length / 2) * Nat.clog 2 (L.length / 2) +
                  ((L.length + 1) / 2) * Nat.clog 2 ((L.length + 1) / 2) + L.length) := by ring
            _ ≤ 90 * (L.length * Nat.clog 2 L.length) := Nat.mul_le_mul_left _ hstep1
        simp only [countQueries_bind]
        simp only [B, hlen1, hlen2] at hc1 hc2 hE1 hE2 ⊢
        omega
  exact hstep S hnodup

end

end Papers.arxiv_2604_23330
