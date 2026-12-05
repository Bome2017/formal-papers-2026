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

public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.GeomAlgoBase
public import Papers.arxiv_2604_23330.LowerEnv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Affine Slab Operations for `O(n log n)` Envelopes

Open-slab piecewise-affine function operations (`envToSlabFuns`, `reflectSlabFunsM`,
`negSlabFunsM`, `minSlabFunsAuxM`) used by `BowtieSlabs.lean`.
-/

namespace Papers.arxiv_2604_23330

open Cslib.FreeM

public section

/-! ### Piecewise-affine functions over open slabs -/

/-- A piecewise-affine slab entry ending at `xHi` (`none` = `+∞`) with optional affine formula. -/
structure SlabFun (R : Type) where
  /-- Right x-boundary of this slab (`none` represents `+∞`). -/
  xHi : Option R
  /-- Optional affine formula on this slab (`none` represents `+∞`). -/
  fn : Option (AffineData R)

/-- Exact evaluation of an optional `AffineData ℝ` in `WithTop ℝ` (`none` = `+∞`). -/
@[expose] noncomputable def optAffineEval (o : Option (AffineData ℝ)) (x : ℝ) : WithTop ℝ :=
  match o with
  | none => ⊤
  | some f => ((f.a * x + f.b : ℝ) : WithTop ℝ)

/-- Validity of a `SlabFun ℝ` list representing `F : ℝ → WithTop ℝ` on `(xLo, +∞)`. -/
@[expose] def ValidSlabFun (F : ℝ → WithTop ℝ) : Option ℝ → List (SlabFun ℝ) → Prop
  | _, [] => False
  | xLo, [p] =>
    p.xHi = none ∧ ∀ x, InOpenSlab xLo none x → optAffineEval p.fn x = F x
  | xLo, p :: q :: rest =>
    ∃ b : ℝ, p.xHi = some b ∧ OptLt xLo (some b) ∧
      (∀ x, InOpenSlab xLo (some b) x → optAffineEval p.fn x = F x) ∧
      ValidSlabFun F (some b) (q :: rest)

theorem validSlabFun_head {F : ℝ → WithTop ℝ} {xLo : Option ℝ}
    {p : SlabFun ℝ} {ps : List (SlabFun ℝ)} (hV : ValidSlabFun F xLo (p :: ps)) :
    (ps = [] ↔ p.xHi = none) ∧
    (∀ b, p.xHi = some b → OptLt xLo (some b)) ∧
    (∀ x, InOpenSlab xLo p.xHi x → optAffineEval p.fn x = F x) := by
  cases ps with
  | nil =>
    obtain ⟨hnone, hev⟩ := hV
    refine ⟨by simp [hnone], fun b hb ↦ (by rw [hnone] at hb; cases hb), ?_⟩
    rw [hnone]; exact hev
  | cons q qs =>
    obtain ⟨b, hb, hlt, hev, -⟩ := hV
    refine ⟨by simp [hb], fun b' hb' ↦ (by rw [hb] at hb'; cases hb'; exact hlt), ?_⟩
    rw [hb]; exact hev

theorem validSlabFun_tail {F : ℝ → WithTop ℝ} {xLo : Option ℝ}
    {p q : SlabFun ℝ} {qs : List (SlabFun ℝ)} {b : ℝ} (hb : p.xHi = some b)
    (hV : ValidSlabFun F xLo (p :: q :: qs)) :
    ValidSlabFun F (some b) (q :: qs) := by
  obtain ⟨b', hb', -, -, ht⟩ := hV; rw [hb] at hb'; cases hb'; exact ht

private theorem validSlabFun_prepend {F : ℝ → WithTop ℝ} {xLo : Option ℝ} {b : ℝ}
    (p : SlabFun ℝ) (rest : List (SlabFun ℝ)) (hp : p.xHi = some b) (hlt : OptLt xLo (some b))
    (hev : ∀ x, InOpenSlab xLo (some b) x → optAffineEval p.fn x = F x)
    (hrest : ValidSlabFun F (some b) rest) :
    ValidSlabFun F xLo (p :: rest) := by
  cases rest with
  | nil => exact False.elim hrest
  | cons q qs => exact ⟨b, hp, hlt, hev, hrest⟩

theorem validSlabFun_restrict_some {F : ℝ → WithTop ℝ} {xLo : Option ℝ} {a' : ℝ}
    {p : SlabFun ℝ} {ps : List (SlabFun ℝ)} (hV : ValidSlabFun F xLo (p :: ps))
    (hle : ∀ a, xLo = some a → a ≤ a') (hlt' : ∀ b, p.xHi = some b → a' < b) :
    ValidSlabFun F (some a') (p :: ps) := by
  have hsub : ∀ x, InOpenSlab (some a') p.xHi x → InOpenSlab xLo p.xHi x :=
    fun x ⟨h1, h2⟩ ↦ ⟨fun a ha ↦ lt_of_le_of_lt (hle a ha) (h1 a' rfl), h2⟩
  cases ps with
  | nil =>
    obtain ⟨hnone, hev⟩ := hV
    exact ⟨hnone, fun x hx ↦ hev x (by rw [← hnone]; exact hsub x (by rwa [hnone]))⟩
  | cons q qs =>
    obtain ⟨b, hb, -, hev, ht⟩ := hV
    exact ⟨b, hb, hlt' b hb, fun x hx ↦ hev x (by rw [← hb]; exact hsub x (by rwa [hb])), ht⟩

/-- Drop ray IDs and endpoints from a `LowerEnv` output (zero queries). -/
def envToSlabFuns {R : Type} (E : List (EnvPiece R)) : List (SlabFun R) :=
  E.map fun p ↦ ⟨p.xHi, p.ray.map fun r ↦ ⟨r.a, r.b⟩⟩

theorem length_envToSlabFuns {R : Type} (E : List (EnvPiece R)) :
    (envToSlabFuns E).length = E.length := List.length_map ..

theorem validSlabFun_envToSlabFuns {S : List (LeftRay ℝ)} {xLo : Option ℝ}
    {E : List (EnvPiece ℝ)} (hV : ValidEnv S xLo E) :
    ValidSlabFun (raysMin S) xLo (envToSlabFuns E) := by
  induction E generalizing xLo with
  | nil => exact False.elim hV
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨hnone, hP⟩ := hV
      refine ⟨hnone, fun x hx ↦ ?_⟩
      have h1 := hP.2.2.1 x (inHalfOpenSlab_of_inOpenSlab hx)
      cases hr : p.ray with
      | none => simpa [optAffineEval, hr] using h1
      | some r =>
        have hdom := hP.2.1 r hr x (inHalfOpenSlab_of_inOpenSlab hx)
        simp only [hr, Option.map_some, optAffineEval]
        simp only [hr, optRayEval_some, LeftRay.eval_of_le hdom] at h1
        exact h1
    | cons q qs =>
      obtain ⟨b, hb, hlt, hP, hVt⟩ := hV
      refine ⟨b, hb, hlt, fun x hx ↦ ?_, ih hVt⟩
      have h1 := hP.2.2.1 x (inHalfOpenSlab_of_inOpenSlab hx)
      cases hr : p.ray with
      | none => simpa [optAffineEval, hr] using h1
      | some r =>
        have hdom := hP.2.1 r hr x (inHalfOpenSlab_of_inOpenSlab hx)
        simp only [hr, Option.map_some, optAffineEval]
        simp only [hr, optRayEval_some, LeftRay.eval_of_le hdom] at h1
        exact h1

/-! ### Reflection (`x ↦ -x`), negation (`y ↦ -y`), and pointwise minimum of `SlabFun`s -/

private def negSlopeOptM {R : Type} : Option (AffineData R) → GeomM R (Option (AffineData R))
  | none => pure none
  | some f => do let na ← gNeg f.a; pure (some ⟨na, f.b⟩)

private def negOptM {R : Type} : Option R → GeomM R (Option R)
  | none => pure none
  | some x => do let nx ← gNeg x; pure (some nx)

private def reflectSlabFunsAuxM {R : Type} (prevHi : Option R) (acc : List (SlabFun R)) :
    List (SlabFun R) → GeomM R (List (SlabFun R))
  | [] => pure acc
  | [p] => do
    let f' ← negSlopeOptM p.fn
    pure (⟨prevHi, f'⟩ :: acc)
  | p :: q :: rest => do
    let f' ← negSlopeOptM p.fn
    let nx ← negOptM p.xHi
    reflectSlabFunsAuxM nx (⟨prevHi, f'⟩ :: acc) (q :: rest)

/-- Horizontally reflect a `SlabFun` list via `x ↦ -x` in `O(|E|)` geometric queries. -/
def reflectSlabFunsM {R : Type} (E : List (SlabFun R)) : GeomM R (List (SlabFun R)) :=
  reflectSlabFunsAuxM none [] E

private theorem countQueries_reflectSlabFunsAuxM_le (prevHi : Option ℝ)
    (acc E : List (SlabFun ℝ)) :
    (reflectSlabFunsAuxM prevHi acc E).countQueries realGeomOracle ≤ 2 * E.length := by
  induction E generalizing prevHi acc with
  | nil => simp [reflectSlabFunsAuxM]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [reflectSlabFunsAuxM, countQueries_bind, countQueries_pure, List.length_singleton]
      cases p.fn <;> simp [negSlopeOptM]
    | cons q qs =>
      simp only [reflectSlabFunsAuxM, countQueries_bind, List.length_cons]
      have h1 : (negSlopeOptM p.fn).countQueries realGeomOracle ≤ 1 := by
        cases p.fn <;> simp [negSlopeOptM]
      have h2 : (negOptM p.xHi).countQueries realGeomOracle ≤ 1 := by
        cases p.xHi <;> simp [negOptM]
      have h3 := ih ((negOptM p.xHi).eval realGeomOracle)
        (⟨prevHi, (negSlopeOptM p.fn).eval realGeomOracle⟩ :: acc)
      simp only [List.length_cons] at h3
      omega

private theorem length_reflectSlabFunsAuxM (prevHi : Option ℝ) (acc E : List (SlabFun ℝ)) :
    ((reflectSlabFunsAuxM prevHi acc E).eval realGeomOracle).length = acc.length + E.length := by
  induction E generalizing prevHi acc with
  | nil => simp [reflectSlabFunsAuxM]
  | cons p ps ih =>
    cases ps with
    | nil => simp [reflectSlabFunsAuxM]
    | cons q qs =>
      simp only [reflectSlabFunsAuxM, eval_bind]
      rw [ih]
      simp only [List.length_cons]
      omega

private theorem eval_reflectSlabFunsAuxM {F : ℝ → WithTop ℝ} {xLo : Option ℝ}
    {acc E : List (SlabFun ℝ)} (hV : ValidSlabFun F xLo E)
    (hacc : (xLo = none ∧ acc = []) ∨
      (∃ a, xLo = some a ∧ ValidSlabFun (fun x ↦ F (-x)) (some (-a)) acc)) :
    ValidSlabFun (fun x ↦ F (-x)) none
      ((reflectSlabFunsAuxM (xLo.map (-·)) acc E).eval realGeomOracle) := by
  have evalNegSlope : ∀ (o : Option (AffineData ℝ)) (x : ℝ),
      optAffineEval ((negSlopeOptM o).eval realGeomOracle) x = optAffineEval o (-x) := by
    intro o x
    cases o with
    | none => rfl
    | some f =>
      simp only [negSlopeOptM, eval_bind, eval_gNeg, eval_pure, optAffineEval]
      congr 1; ring
  induction E generalizing xLo acc with
  | nil => exact False.elim hV
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨hnone, hev⟩ := hV
      simp only [reflectSlabFunsAuxM, eval_bind, eval_pure]
      have hagree : ∀ x, InOpenSlab none (xLo.map (-·)) x →
          optAffineEval ((negSlopeOptM p.fn).eval realGeomOracle) x = F (-x) := by
        intro x hx
        rw [evalNegSlope]
        apply hev (-x)
        refine ⟨fun a ha ↦ ?_, fun _ h ↦ by cases h⟩
        have := hx.2 (-a) (by simp [ha]); linarith
      rcases hacc with ⟨rfl, rfl⟩ | ⟨a, rfl, hVacc⟩
      · exact ⟨rfl, hagree⟩
      · exact validSlabFun_prepend _ acc rfl trivial hagree hVacc
    | cons q qs =>
      obtain ⟨b, hb, hlt, hev, hVt⟩ := hV
      simp only [reflectSlabFunsAuxM, eval_bind, hb, negOptM, eval_gNeg, eval_pure]
      have hagree : ∀ x, InOpenSlab (some (-b)) (xLo.map (-·)) x →
          optAffineEval ((negSlopeOptM p.fn).eval realGeomOracle) x = F (-x) := by
        intro x hx
        rw [evalNegSlope]
        apply hev (-x)
        refine ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩
        · have := hx.2 (-a) (by simp [ha]); linarith
        · cases hb'; have := hx.1 (-b) rfl; linarith
      have hVacc' : ValidSlabFun (fun x ↦ F (-x)) (some (-b))
          (⟨xLo.map (-·), (negSlopeOptM p.fn).eval realGeomOracle⟩ :: acc) := by
        rcases hacc with ⟨rfl, rfl⟩ | ⟨a, rfl, hVacc⟩
        · exact ⟨rfl, hagree⟩
        · rw [optLt_some_some] at hlt
          exact validSlabFun_prepend _ acc rfl (by change -b < -a; linarith) hagree hVacc
      exact ih hVt (Or.inr ⟨b, rfl, hVacc'⟩)

theorem countQueries_reflectSlabFunsM_le (E : List (SlabFun ℝ)) :
    (reflectSlabFunsM E).countQueries realGeomOracle ≤ 2 * E.length :=
  countQueries_reflectSlabFunsAuxM_le none [] E

theorem length_reflectSlabFunsM (E : List (SlabFun ℝ)) :
    ((reflectSlabFunsM E).eval realGeomOracle).length = E.length := by
  simpa [reflectSlabFunsM] using length_reflectSlabFunsAuxM none [] E

theorem eval_reflectSlabFunsM {F : ℝ → WithTop ℝ} {E : List (SlabFun ℝ)}
    (hV : ValidSlabFun F none E) :
    ValidSlabFun (fun x ↦ F (-x)) none ((reflectSlabFunsM E).eval realGeomOracle) :=
  eval_reflectSlabFunsAuxM hV (Or.inl ⟨rfl, rfl⟩)

private def negAffineOptM {R : Type} : Option (AffineData R) → GeomM R (Option (AffineData R))
  | none => pure none
  | some f => do
    let na ← gNeg f.a
    let nb ← gNeg f.b
    pure (some ⟨na, nb⟩)

/-- Pointwise negation `f ↦ -f` of a `SlabFun` list (`a ↦ -a, b ↦ -b`). -/
def negSlabFunsM {R : Type} : List (SlabFun R) → GeomM R (List (SlabFun R))
  | [] => pure []
  | p :: ps => do
    let f' ← negAffineOptM p.fn
    let ps' ← negSlabFunsM ps
    pure (⟨p.xHi, f'⟩ :: ps')

theorem countQueries_negSlabFunsM_le (E : List (SlabFun ℝ)) :
    (negSlabFunsM E).countQueries realGeomOracle ≤ 2 * E.length := by
  induction E with
  | nil => simp [negSlabFunsM]
  | cons p ps ih =>
    simp only [negSlabFunsM, countQueries_bind, countQueries_pure, List.length_cons]
    have h1 : (negAffineOptM p.fn).countQueries realGeomOracle ≤ 2 := by
      cases p.fn <;> simp [negAffineOptM]
    omega

theorem length_negSlabFunsM (E : List (SlabFun ℝ)) :
    ((negSlabFunsM E).eval realGeomOracle).length = E.length := by
  induction E with
  | nil => simp [negSlabFunsM]
  | cons p ps ih => simp [negSlabFunsM, ih]

theorem eval_negSlabFunsM {G : ℝ → ℝ} {xLo : Option ℝ} {E : List (SlabFun ℝ)}
    (hV : ValidSlabFun (fun x ↦ ((-G x : ℝ) : WithTop ℝ)) xLo E) :
    ValidSlabFun (fun x ↦ ((G x : ℝ) : WithTop ℝ)) xLo
      ((negSlabFunsM E).eval realGeomOracle) := by
  have step : ∀ (o : Option (AffineData ℝ)) (x : ℝ),
      optAffineEval o x = ((-G x : ℝ) : WithTop ℝ) →
      optAffineEval ((negAffineOptM o).eval realGeomOracle) x = ((G x : ℝ) : WithTop ℝ) := by
    intro o x h
    cases o with
    | none => exact absurd h WithTop.top_ne_coe
    | some f =>
      simp only [optAffineEval, WithTop.coe_eq_coe] at h
      simp only [negAffineOptM, eval_bind, eval_gNeg, eval_pure, optAffineEval, WithTop.coe_eq_coe]
      linarith
  induction E generalizing xLo with
  | nil => exact False.elim hV
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨hnone, hev⟩ := hV
      simp only [negSlabFunsM, eval_bind, eval_pure]
      exact ⟨hnone, fun x hx ↦ step p.fn x (hev x hx)⟩
    | cons q qs =>
      obtain ⟨b, hb, hlt, hev, hVt⟩ := hV
      have htail : ValidSlabFun (fun x ↦ ((G x : ℝ) : WithTop ℝ)) (some b)
          ((negSlabFunsM (q :: qs)).eval realGeomOracle) := ih hVt
      rw [negSlabFunsM]
      simp only [eval_bind, eval_pure]
      exact validSlabFun_prepend _ _ hb hlt (fun x hx ↦ step p.fn x (hev x hx)) htail

/-- Merge two `SlabFun` pieces on a single open subinterval `(xLo, xHi)`. -/
private def minSlabSubM {R : Type} (xLo xHi : Option R)
    (o₁ o₂ : Option (AffineData R)) : GeomM R (List (SlabFun R)) := do
  let _ ← gTick
  match o₁, o₂ with
  | none, _ => pure [⟨xHi, o₂⟩]
  | _, none => pure [⟨xHi, o₁⟩]
  | some u, some v =>
    let sameSlope ← gEq u.a v.a
    if sameSlope then
      let uLt ← gLt u.b v.b
      pure [⟨xHi, some (if uLt then u else v)⟩]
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

private theorem countQueries_minSlabSubM_le (xLo xHi : Option ℝ)
    (o₁ o₂ : Option (AffineData ℝ)) :
    (minSlabSubM xLo xHi o₁ o₂).countQueries realGeomOracle ≤ 10 := by
  simp only [minSlabSubM, countQueries_bind, countQueries_gTick]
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
      · simp only [↓reduceIte, countQueries_bind, countQueries_gLt, countQueries_pure]; omega

private theorem length_minSlabSubM_le (xLo xHi : Option ℝ)
    (o₁ o₂ : Option (AffineData ℝ)) :
    ((minSlabSubM xLo xHi o₁ o₂).eval realGeomOracle).length ≤ 2 := by
  simp only [minSlabSubM, eval_bind]
  cases o₁ with
  | none => cases o₂ <;> simp
  | some u =>
    cases o₂ with
    | none => simp
    | some v =>
      simp only [eval_bind]
      cases (gEq u.a v.a).eval realGeomOracle
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
        split_ifs <;> simp
      · simp

/-- Linear merge computing pointwise `min` of two valid `SlabFun` lists. -/
def minSlabFunsAuxM {R : Type} (xLo : Option R) :
    List (SlabFun R) → List (SlabFun R) → GeomM R (List (SlabFun R))
  | [], _ => pure []
  | _, [] => pure []
  | p :: ps, q :: qs => do
    let _ ← gTick
    match p.xHi, q.xHi with
    | none, none => minSlabSubM xLo none p.fn q.fn
    | some xp, none =>
      let sub ← minSlabSubM xLo (some xp) p.fn q.fn
      let rest ← minSlabFunsAuxM (some xp) ps (q :: qs)
      pure (sub ++ rest)
    | none, some xq =>
      let sub ← minSlabSubM xLo (some xq) p.fn q.fn
      let rest ← minSlabFunsAuxM (some xq) (p :: ps) qs
      pure (sub ++ rest)
    | some xp, some xq =>
      let ltPQ ← gLt xp xq
      if ltPQ then
        let sub ← minSlabSubM xLo (some xp) p.fn q.fn
        let rest ← minSlabFunsAuxM (some xp) ps (q :: qs)
        pure (sub ++ rest)
      else
        let eqPQ ← gEq xp xq
        if eqPQ then
          let sub ← minSlabSubM xLo (some xp) p.fn q.fn
          let rest ← minSlabFunsAuxM (some xp) ps qs
          pure (sub ++ rest)
        else
          let sub ← minSlabSubM xLo (some xq) p.fn q.fn
          let rest ← minSlabFunsAuxM (some xq) (p :: ps) qs
          pure (sub ++ rest)
termination_by E₁ E₂ => E₁.length + E₂.length

theorem countQueries_minSlabFunsAuxM_le (xLo : Option ℝ)
    (E₁ E₂ : List (SlabFun ℝ)) :
    (minSlabFunsAuxM xLo E₁ E₂).countQueries realGeomOracle ≤ 13 * (E₁.length + E₂.length) := by
  induction hn : E₁.length + E₂.length using Nat.strong_induction_on generalizing xLo E₁ E₂ with
  | _ n ih =>
    subst hn
    cases E₁ with
    | nil => simp [minSlabFunsAuxM]
    | cons p ps =>
      cases E₂ with
      | nil => simp [minSlabFunsAuxM]
      | cons q qs =>
        rw [minSlabFunsAuxM]
        simp only [countQueries_bind, countQueries_gTick, List.length_cons]
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have := countQueries_minSlabSubM_le xLo none p.fn q.fn; omega
          | some xq =>
            dsimp only
            simp only [countQueries_bind, countQueries_pure]
            have h1 := countQueries_minSlabSubM_le xLo (some xq) p.fn q.fn
            have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
            simp only [List.length_cons] at h2; omega
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            simp only [countQueries_bind, countQueries_pure]
            have h1 := countQueries_minSlabSubM_le xLo (some xp) p.fn q.fn
            have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
            simp only [List.length_cons] at h2; omega
          | some xq =>
            dsimp only
            simp only [countQueries_bind, countQueries_gLt]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]
              simp only [↓reduceIte, countQueries_bind, countQueries_pure]
              have h1 := countQueries_minSlabSubM_le xLo (some xp) p.fn q.fn
              have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
              simp only [List.length_cons] at h2; omega
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_gEq]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]
                simp only [↓reduceIte, countQueries_bind, countQueries_pure]
                have h1 := countQueries_minSlabSubM_le xLo (some xp) p.fn q.fn
                have h2 := ih _ (by simp; omega) (some xp) ps qs rfl
                omega
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_pure]
                have h1 := countQueries_minSlabSubM_le xLo (some xq) p.fn q.fn
                have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
                simp only [List.length_cons] at h2; omega

theorem length_minSlabFunsAuxM_le (xLo : Option ℝ) (E₁ E₂ : List (SlabFun ℝ)) :
    ((minSlabFunsAuxM xLo E₁ E₂).eval realGeomOracle).length ≤ 2 * (E₁.length + E₂.length) := by
  induction hn : E₁.length + E₂.length using Nat.strong_induction_on generalizing xLo E₁ E₂ with
  | _ n ih =>
    subst hn
    cases E₁ with
    | nil => simp [minSlabFunsAuxM]
    | cons p ps =>
      cases E₂ with
      | nil => simp [minSlabFunsAuxM]
      | cons q qs =>
        rw [minSlabFunsAuxM]
        simp only [eval_bind, List.length_cons]
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have := length_minSlabSubM_le xLo none p.fn q.fn; omega
          | some xq =>
            dsimp only
            simp only [eval_bind, eval_pure, List.length_append]
            have h1 := length_minSlabSubM_le xLo (some xq) p.fn q.fn
            have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
            simp only [List.length_cons] at h2; omega
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            simp only [eval_bind, eval_pure, List.length_append]
            have h1 := length_minSlabSubM_le xLo (some xp) p.fn q.fn
            have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
            simp only [List.length_cons] at h2; omega
          | some xq =>
            dsimp only
            simp only [eval_bind]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]
              simp only [↓reduceIte, eval_bind, eval_pure, List.length_append]
              have h1 := length_minSlabSubM_le xLo (some xp) p.fn q.fn
              have h2 := ih _ (by simp) (some xp) ps (q :: qs) rfl
              simp only [List.length_cons] at h2; omega
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]
                simp only [↓reduceIte, eval_bind, eval_pure, List.length_append]
                have h1 := length_minSlabSubM_le xLo (some xp) p.fn q.fn
                have h2 := ih _ (by simp; omega) (some xp) ps qs rfl
                omega
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure, List.length_append]
                have h1 := length_minSlabSubM_le xLo (some xq) p.fn q.fn
                have h2 := ih _ (by simp) (some xq) (p :: ps) qs rfl
                simp only [List.length_cons] at h2; omega

private theorem eval_minSlabSubM_valid (F₁ F₂ : ℝ → WithTop ℝ) (xLo xHi : Option ℝ)
    (o₁ o₂ : Option (AffineData ℝ)) (hlt_slab : OptLt xLo xHi)
    (hev1 : ∀ x, InOpenSlab xLo xHi x → optAffineEval o₁ x = F₁ x)
    (hev2 : ∀ x, InOpenSlab xLo xHi x → optAffineEval o₂ x = F₂ x)
    (rest : List (SlabFun ℝ))
    (hrest : (xHi = none ∧ rest = []) ∨
      (∃ b, xHi = some b ∧ ValidSlabFun (fun x ↦ min (F₁ x) (F₂ x)) (some b) rest)) :
    ValidSlabFun (fun x ↦ min (F₁ x) (F₂ x)) xLo
      (((minSlabSubM xLo xHi o₁ o₂).eval realGeomOracle) ++ rest) := by
  have mkOne : ∀ (w : Option (AffineData ℝ)),
      (∀ x, InOpenSlab xLo xHi x →
        optAffineEval w x = min (optAffineEval o₁ x) (optAffineEval o₂ x)) →
      ValidSlabFun (fun x ↦ min (F₁ x) (F₂ x)) xLo (⟨xHi, w⟩ :: rest) := by
    intro w hw
    have hw' : ∀ x, InOpenSlab xLo xHi x → optAffineEval w x = min (F₁ x) (F₂ x) :=
      fun x hx ↦ by rw [hw x hx, hev1 x hx, hev2 x hx]
    rcases hrest with ⟨rfl, rfl⟩ | ⟨b, rfl, hVr⟩
    · exact ⟨rfl, hw'⟩
    · exact validSlabFun_prepend ⟨some b, w⟩ rest rfl hlt_slab hw' hVr
  have mkTwo : ∀ (xc : ℝ) (wL wR : Option (AffineData ℝ)),
      OptLt xLo (some xc) → OptLt (some xc) xHi →
      (∀ x, InOpenSlab xLo (some xc) x → optAffineEval wL x = min (F₁ x) (F₂ x)) →
      (∀ x, InOpenSlab (some xc) xHi x → optAffineEval wR x = min (F₁ x) (F₂ x)) →
      ValidSlabFun (fun x ↦ min (F₁ x) (F₂ x)) xLo (⟨some xc, wL⟩ :: ⟨xHi, wR⟩ :: rest) := by
    intro xc wL wR hltL hltR hL hR
    have hV2 : ValidSlabFun (fun x ↦ min (F₁ x) (F₂ x)) (some xc) (⟨xHi, wR⟩ :: rest) := by
      rcases hrest with ⟨rfl, rfl⟩ | ⟨b, rfl, hVr⟩
      · exact ⟨rfl, hR⟩
      · exact validSlabFun_prepend ⟨some b, wR⟩ rest rfl hltR hR hVr
    exact validSlabFun_prepend ⟨some xc, wL⟩ _ rfl hltL hL hV2
  simp only [minSlabSubM, eval_bind]
  cases ho1 : o₁ with
  | none =>
    simp only [eval_pure, List.singleton_append]
    exact mkOne o₂ (fun x _ ↦ by rw [ho1]; simp [optAffineEval])
  | some u =>
    cases ho2 : o₂ with
    | none =>
      simp only [eval_pure, List.singleton_append]
      exact mkOne (some u) (fun x _ ↦ by rw [ho1, ho2]; simp [optAffineEval])
    | some v =>
      simp only [eval_bind]
      by_cases hsa : u.a = v.a
      · rw [(eval_gEq_eq_true _ _).2 hsa]; simp only [↓reduceIte, eval_bind, eval_pure,
          List.singleton_append]
        by_cases hltb : u.b < v.b
        · rw [(eval_gLt_eq_true _ _).2 hltb]; simp only [↓reduceIte]
          exact mkOne (some u) (fun x _ ↦ by
            rw [ho1, ho2]; simp only [optAffineEval, ← WithTop.coe_min, WithTop.coe_eq_coe]
            rw [min_eq_left (by rw [hsa]; linarith)])
        · rw [(eval_gLt_eq_false _ _).2 hltb]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact mkOne (some v) (fun x _ ↦ by
            rw [ho1, ho2]; simp only [optAffineEval, ← WithTop.coe_min, WithTop.coe_eq_coe]
            rw [min_eq_right (by rw [hsa]; linarith)])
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
        have huLt_eq : (gLt u.a v.a).eval realGeomOracle = decide (u.a < v.a) := by
          by_cases h : u.a < v.a
          · simp [(eval_gLt_eq_true _ _).2 h, h]
          · simp [(eval_gLt_eq_false _ _).2 h, h]
        rw [huLt_eq]
        set wL : AffineData ℝ := if decide (u.a < v.a) then v else u
        set wR : AffineData ℝ := if decide (u.a < v.a) then u else v
        have hwL_min : ∀ x, x ≤ xc → optAffineEval (some wL) x =
            min (optAffineEval (some u) x) (optAffineEval (some v) x) := by
          intro x hx
          simp only [optAffineEval, ← WithTop.coe_min, WithTop.coe_eq_coe, wL]
          by_cases hlt : u.a < v.a
          · simp only [hlt, decide_true, ↓reduceIte]
            exact (min_eq_right (by nlinarith)).symm
          · have hgt : v.a < u.a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hsa)
            simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact (min_eq_left (by nlinarith)).symm
        have hwR_min : ∀ x, xc ≤ x → optAffineEval (some wR) x =
            min (optAffineEval (some u) x) (optAffineEval (some v) x) := by
          intro x hx
          simp only [optAffineEval, ← WithTop.coe_min, WithTop.coe_eq_coe, wR]
          by_cases hlt : u.a < v.a
          · simp only [hlt, decide_true, ↓reduceIte]
            exact (min_eq_left (by nlinarith)).symm
          · have hgt : v.a < u.a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hsa)
            simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact (min_eq_right (by nlinarith)).symm
        set bLo := (optLtRightM xLo xc).eval realGeomOracle
        set bHi := (optLtLeftM xc xHi).eval realGeomOracle
        cases hbLo : bLo <;> cases hbHi : bHi
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, eval_pure,
            List.singleton_append]
          have hnotLo : ¬OptLt xLo (some xc) := by rw [← hgtLo_iff, hbLo]; simp
          refine mkOne (some wR) (fun x hx ↦ ?_)
          rw [ho1, ho2]; apply hwR_min x
          cases xLo with
          | none => exact absurd trivial hnotLo
          | some lo =>
            rw [optLt_some_some] at hnotLo; exact (not_lt.1 hnotLo).trans (hx.1 lo rfl).le
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, eval_pure,
            List.singleton_append]
          have hnotLo : ¬OptLt xLo (some xc) := by rw [← hgtLo_iff, hbLo]; simp
          refine mkOne (some wR) (fun x hx ↦ ?_)
          rw [ho1, ho2]; apply hwR_min x
          cases xLo with
          | none => exact absurd trivial hnotLo
          | some lo =>
            rw [optLt_some_some] at hnotLo; exact (not_lt.1 hnotLo).trans (hx.1 lo rfl).le
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true, eval_pure,
            List.singleton_append]
          have hnotHi : ¬OptLt (some xc) xHi := by rw [← hltHi_iff, hbHi]; simp
          refine mkOne (some wL) (fun x hx ↦ ?_)
          rw [ho1, ho2]; apply hwL_min x
          cases xHi with
          | none => exact absurd trivial hnotHi
          | some hi =>
            rw [optLt_some_some] at hnotHi; exact (hx.2 hi rfl).le.trans (not_lt.1 hnotHi)
        · simp only [Bool.and_self, ↓reduceIte, eval_pure, List.cons_append, List.nil_append]
          have hltL : OptLt xLo (some xc) := hgtLo_iff.1 hbLo
          have hltR : OptLt (some xc) xHi := hltHi_iff.1 hbHi
          refine mkTwo xc (some wL) (some wR) hltL hltR (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          · have hx' : InOpenSlab xLo xHi x := ⟨hx.1, fun b hb ↦ by
              rw [hb, optLt_some_some] at hltR; exact (hx.2 xc rfl).trans hltR⟩
            rw [hwL_min x (hx.2 xc rfl).le, ← ho1, ← ho2, hev1 x hx', hev2 x hx']
          · have hx' : InOpenSlab xLo xHi x := ⟨fun a ha ↦ by
              rw [ha, optLt_some_some] at hltL; exact hltL.trans (hx.1 xc rfl), hx.2⟩
            rw [hwR_min x (hx.1 xc rfl).le, ← ho1, ← ho2, hev1 x hx', hev2 x hx']

theorem eval_minSlabFunsAuxM_valid (F₁ F₂ : ℝ → WithTop ℝ) (xLo : Option ℝ)
    (E₁ E₂ : List (SlabFun ℝ)) (hV1 : ValidSlabFun F₁ xLo E₁) (hV2 : ValidSlabFun F₂ xLo E₂) :
    ValidSlabFun (fun x ↦ min (F₁ x) (F₂ x)) xLo
      ((minSlabFunsAuxM xLo E₁ E₂).eval realGeomOracle) := by
  induction hn : E₁.length + E₂.length using Nat.strong_induction_on generalizing xLo E₁ E₂ with
  | _ n ih =>
    subst hn
    cases E₁ with
    | nil => exact False.elim hV1
    | cons p ps =>
      cases E₂ with
      | nil => exact False.elim hV2
      | cons q qs =>
        rw [minSlabFunsAuxM]
        simp only [eval_bind]
        obtain ⟨hps, hlt1, hev1⟩ := validSlabFun_head hV1
        obtain ⟨hqs, hlt2, hev2⟩ := validSlabFun_head hV2
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have := eval_minSlabSubM_valid F₁ F₂ xLo none p.fn q.fn (by cases xLo <;> trivial)
              (hp ▸ hev1) (hq ▸ hev2) [] (Or.inl ⟨rfl, rfl⟩)
            simpa only [List.append_nil] using this
          | some xq =>
            dsimp only
            have hqs_ne : qs ≠ [] := fun h ↦ by rw [hqs.1 h] at hq; cases hq
            rcases qs with _ | ⟨q', qs'⟩; · exact absurd rfl hqs_ne
            have hlt_xq := hlt2 xq hq
            have htail1 := validSlabFun_restrict_some hV1
              (fun a ha ↦ by rw [ha] at hlt_xq; exact le_of_lt hlt_xq)
              (fun b hb ↦ by rw [hp] at hb; cases hb)
            have htail2 := validSlabFun_tail hq hV2
            simp only [eval_bind, eval_pure]
            exact eval_minSlabSubM_valid F₁ F₂ xLo (some xq) p.fn q.fn hlt_xq
              (fun x hx ↦ (hp ▸ hev1) x ⟨hx.1, fun _ h ↦ by cases h⟩) (hq ▸ hev2) _
              (Or.inr ⟨xq, rfl, ih _ (by simp) (some xq) (p :: ps) (q' :: qs') htail1 htail2 rfl⟩)
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only
            have hps_ne : ps ≠ [] := fun h ↦ by rw [hps.1 h] at hp; cases hp
            rcases ps with _ | ⟨p', ps'⟩; · exact absurd rfl hps_ne
            have hlt_xp := hlt1 xp hp
            have htail1 := validSlabFun_tail hp hV1
            have htail2 := validSlabFun_restrict_some hV2
              (fun a ha ↦ by rw [ha] at hlt_xp; exact le_of_lt hlt_xp)
              (fun b hb ↦ by rw [hq] at hb; cases hb)
            simp only [eval_bind, eval_pure]
            exact eval_minSlabSubM_valid F₁ F₂ xLo (some xp) p.fn q.fn hlt_xp
              (hp ▸ hev1) (fun x hx ↦ (hq ▸ hev2) x ⟨hx.1, fun _ h ↦ by cases h⟩) _
              (Or.inr ⟨xp, rfl, ih _ (by simp) (some xp) (p' :: ps') (q :: qs) htail1 htail2 rfl⟩)
          | some xq =>
            dsimp only
            have hps_ne : ps ≠ [] := fun h ↦ by rw [hps.1 h] at hp; cases hp
            have hqs_ne : qs ≠ [] := fun h ↦ by rw [hqs.1 h] at hq; cases hq
            rcases ps with _ | ⟨p', ps'⟩; · exact absurd rfl hps_ne
            rcases qs with _ | ⟨q', qs'⟩; · exact absurd rfl hqs_ne
            simp only [eval_bind]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]; simp only [↓reduceIte, eval_bind, eval_pure]
              have hlt_xp := hlt1 xp hp
              have htail1 := validSlabFun_tail hp hV1
              have htail2 := validSlabFun_restrict_some hV2
                (fun a ha ↦ by rw [ha] at hlt_xp; exact le_of_lt hlt_xp)
                (fun b hb ↦ by rw [hq] at hb; cases hb; exact hlt)
              exact eval_minSlabSubM_valid F₁ F₂ xLo (some xp) p.fn q.fn hlt_xp
                (hp ▸ hev1)
                (fun x hx ↦ (hq ▸ hev2) x
                  ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xp rfl).trans hlt⟩)
                _ (Or.inr ⟨xp, rfl, ih _ (by simp) (some xp) (p' :: ps') (q :: q' :: qs')
                  htail1 htail2 rfl⟩)
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]; simp only [↓reduceIte, eval_bind, eval_pure]
                have hlt_xp := hlt1 xp hp
                have htail1 := validSlabFun_tail hp hV1
                have htail2 := validSlabFun_tail (heq ▸ hq) hV2
                exact eval_minSlabSubM_valid F₁ F₂ xLo (some xp) p.fn q.fn hlt_xp
                  (hp ▸ hev1) ((heq ▸ hq) ▸ hev2) _
                  (Or.inr ⟨xp, rfl, ih _ (by simp; omega) (some xp) (p' :: ps') (q' :: qs')
                    htail1 htail2 rfl⟩)
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure]
                have hgt : xq < xp := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
                have hlt_xq := hlt2 xq hq
                have htail1 := validSlabFun_restrict_some hV1
                  (fun a ha ↦ by rw [ha] at hlt_xq; exact le_of_lt hlt_xq)
                  (fun b hb ↦ by rw [hp] at hb; cases hb; exact hgt)
                have htail2 := validSlabFun_tail hq hV2
                exact eval_minSlabSubM_valid F₁ F₂ xLo (some xq) p.fn q.fn hlt_xq
                  (fun x hx ↦ (hp ▸ hev1) x
                    ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xq rfl).trans hgt⟩)
                  (hq ▸ hev2) _
                  (Or.inr ⟨xq, rfl, ih _ (by simp) (some xq) (p :: p' :: ps') (q' :: qs')
                    htail1 htail2 rfl⟩)


end

end Papers.arxiv_2604_23330
