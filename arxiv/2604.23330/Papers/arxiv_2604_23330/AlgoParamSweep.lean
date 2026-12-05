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

public import Papers.arxiv_2604_23330.AlgoParamPrep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Boundary-Line Sweep for Parameterized Double-Wedge Intersection

This module implements and verifies the `O(k log k)` 1D boundary-line intersection sweep used by
Section 4.3 (`AlgoParameterized.lean`, Theorem 4.3) to intersect each of the `≤ 4` boundary lines
of a `BowtieSlab` with all `k` hourglasses.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Parameterized lines and quadratic/linear open gaps -/

/-- A 1D parameterized line in `ℝ²`: either vertical `x = x₀` (`t ↦ (x₀, t)`) or non-vertical
`y = a * x + b` (`t ↦ (t, a * t + b)`). -/
inductive ParamLine (R : Type) where
  | vertical (x₀ : R)
  | nonVert (a b : R)
  deriving DecidableEq

/-- Point at parameter `t : ℝ` along a `ParamLine ℝ`. -/
@[expose] def ParamLine.pt : ParamLine ℝ → ℝ → Pt
  | .vertical x₀, t => mkPt x₀ t
  | .nonVert a b, t => mkPt t (a * t + b)

/-- An open forbidden interval `(lo, hi)` on the parameter line `ℝ` (`none` = `±∞`). -/
structure OpenGap (R : Type) where
  /-- Lower endpoint (`none` represents `-∞`). -/
  lo : Option R
  /-- Upper endpoint (`none` represents `+∞`). -/
  hi : Option R
  deriving DecidableEq

/-- Exact open set `{t | InOpenSlab g.lo g.hi t}` of an `OpenGap ℝ`. -/
@[expose] def OpenGap.contains (g : OpenGap ℝ) (t : ℝ) : Prop :=
  InOpenSlab g.lo g.hi t

private theorem planarRegionData_append_toSet (A B : PlanarRegionData ℝ) :
    (A ++ B).toSet = A.toSet ∪ B.toSet := by
  ext q; simp only [mem_planarRegionData_toSet, List.mem_append, Set.mem_union]
  exact ⟨fun ⟨P, hP, hq⟩ ↦ hP.elim (fun h ↦ Or.inl ⟨P, h, hq⟩) (fun h ↦ Or.inr ⟨P, h, hq⟩),
    fun h ↦ h.elim (fun ⟨P, hP, hq⟩ ↦ ⟨P, Or.inl hP, hq⟩)
      (fun ⟨P, hP, hq⟩ ↦ ⟨P, Or.inr hP, hq⟩)⟩

/-- Emit `≤ 2` open gaps covering `{t : ℝ | (d₁ * t + e₁) * (d₂ * t + e₂) < 0}` in `O(1)`. -/
def quadNegGapsM {R : Type} (d₁ e₁ d₂ e₂ : R) : GeomM R (List (OpenGap R)) := do
  let z ← gConst 0
  let z1 ← gEq d₁ z
  let z2 ← gEq d₂ z
  if z1 && z2 then
    let prod ← gMul e₁ e₂
    let isNeg ← gLt prod z
    if isNeg then pure [⟨none, none⟩] else pure []
  else if z1 then
    let ne2 ← gNeg e₂
    let r ← gDiv ne2 d₂
    let prod ← gMul e₁ d₂
    let isPos ← gLt z prod
    if isPos then pure [⟨none, some r⟩]
    else
      let isNeg ← gLt prod z
      if isNeg then pure [⟨some r, none⟩] else pure []
  else if z2 then
    let ne1 ← gNeg e₁
    let r ← gDiv ne1 d₁
    let prod ← gMul e₂ d₁
    let isPos ← gLt z prod
    if isPos then pure [⟨none, some r⟩]
    else
      let isNeg ← gLt prod z
      if isNeg then pure [⟨some r, none⟩] else pure []
  else
    let ne1 ← gNeg e₁
    let r₁ ← gDiv ne1 d₁
    let ne2 ← gNeg e₂
    let r₂ ← gDiv ne2 d₂
    let lo ← gMin r₁ r₂
    let hi ← gMax r₁ r₂
    let prod ← gMul d₁ d₂
    let isPos ← gLt z prod
    if isPos then pure [⟨some lo, some hi⟩]
    else pure [⟨none, some lo⟩, ⟨some hi, none⟩]

theorem eval_quadNegGapsM (d₁ e₁ d₂ e₂ : ℝ) :
    let gaps := (quadNegGapsM d₁ e₁ d₂ e₂).eval realGeomOracle
    gaps.length ≤ 2 ∧
    (∀ t : ℝ, (∃ g ∈ gaps, g.contains t) ↔ (d₁ * t + e₁) * (d₂ * t + e₂) < 0) ∧
    (quadNegGapsM d₁ e₁ d₂ e₂).countQueries realGeomOracle ≤ 15 := by
  simp only [quadNegGapsM, eval_bind, countQueries_bind, eval_gConst, Rat.cast_zero,
    countQueries_gConst, countQueries_gEq]
  by_cases hd1 : d₁ = 0
  · have hz1 : (gEq d₁ (0 : ℝ)).eval realGeomOracle = true := (eval_gEq_eq_true _ _).2 hd1
    by_cases hd2 : d₂ = 0
    · have hz2 : (gEq d₂ (0 : ℝ)).eval realGeomOracle = true := (eval_gEq_eq_true _ _).2 hd2
      simp only [hz1, hz2, Bool.and_self, ↓reduceIte, eval_bind, countQueries_bind, eval_gMul,
        countQueries_gMul, countQueries_gLt]
      by_cases hneg : e₁ * e₂ < 0
      · have hlt : (gLt (e₁ * e₂) (0 : ℝ)).eval realGeomOracle = true :=
          (eval_gLt_eq_true _ _).2 hneg
        simp only [hlt, ↓reduceIte, eval_pure, countQueries_pure, List.length_singleton]
        refine ⟨by omega, fun t ↦ ?_, by omega⟩
        simp only [List.mem_singleton, exists_eq_left, OpenGap.contains, inOpenSlab_iff, hd1, hd2,
          zero_mul, zero_add]
        exact ⟨fun _ ↦ hneg, fun _ ↦ ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩⟩
      · have hlt : (gLt (e₁ * e₂) (0 : ℝ)).eval realGeomOracle = false :=
          (eval_gLt_eq_false _ _).2 hneg
        simp only [hlt, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure,
          List.length_nil]
        refine ⟨by omega, fun t ↦ ?_, by omega⟩
        simp only [List.not_mem_nil, false_and, exists_false, hd1, hd2, zero_mul, zero_add]
        exact ⟨False.elim, hneg⟩
    · have hz2 : (gEq d₂ (0 : ℝ)).eval realGeomOracle = false := (eval_gEq_eq_false _ _).2 hd2
      simp only [hz1, hz2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, eval_bind,
        countQueries_bind, eval_gNeg, eval_gDiv, eval_gMul, countQueries_gNeg, countQueries_gDiv,
        countQueries_gMul, countQueries_gLt]
      have hfac : ∀ t : ℝ, (d₁ * t + e₁) * (d₂ * t + e₂) = (e₁ * d₂) * (t - -e₂ / d₂) := by
        intro t; rw [hd1]; field_simp [hd2]; ring
      by_cases hpos : 0 < e₁ * d₂
      · have hp : (gLt (0 : ℝ) (e₁ * d₂)).eval realGeomOracle = true :=
          (eval_gLt_eq_true _ _).2 hpos
        simp only [hp, ↓reduceIte, eval_pure, countQueries_pure, List.length_singleton]
        refine ⟨by omega, fun t ↦ ?_, by omega⟩
        rw [hfac t]; simp only [List.mem_singleton, exists_eq_left, OpenGap.contains,
          inOpenSlab_iff]
        constructor
        · rintro ⟨-, h2⟩; have := h2 _ rfl; nlinarith
        · intro h; exact ⟨(fun _ h1 ↦ by cases h1), (fun b hb ↦ by cases hb; nlinarith)⟩
      · have hp : (gLt (0 : ℝ) (e₁ * d₂)).eval realGeomOracle = false :=
          (eval_gLt_eq_false _ _).2 hpos
        simp only [hp, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind,
          countQueries_gLt]
        by_cases hneg : e₁ * d₂ < 0
        · have hn : (gLt (e₁ * d₂) (0 : ℝ)).eval realGeomOracle = true :=
            (eval_gLt_eq_true _ _).2 hneg
          simp only [hn, ↓reduceIte, eval_pure, countQueries_pure, List.length_singleton]
          refine ⟨by omega, fun t ↦ ?_, by omega⟩
          rw [hfac t]; simp only [List.mem_singleton, exists_eq_left, OpenGap.contains,
            inOpenSlab_iff]
          constructor
          · rintro ⟨h1, -⟩; have := h1 _ rfl; nlinarith
          · intro h; exact ⟨(fun a ha ↦ by cases ha; nlinarith), (fun _ h1 ↦ by cases h1)⟩
        · have hn : (gLt (e₁ * d₂) (0 : ℝ)).eval realGeomOracle = false :=
            (eval_gLt_eq_false _ _).2 hneg
          simp only [hn, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure,
            List.length_nil]
          have h0 : e₁ * d₂ = 0 := by linarith
          refine ⟨by omega, fun t ↦ ?_, by omega⟩
          rw [hfac t, h0, zero_mul]; simp
  · have hz1 : (gEq d₁ (0 : ℝ)).eval realGeomOracle = false := (eval_gEq_eq_false _ _).2 hd1
    by_cases hd2 : d₂ = 0
    · have hz2 : (gEq d₂ (0 : ℝ)).eval realGeomOracle = true := (eval_gEq_eq_true _ _).2 hd2
      simp only [hz1, hz2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval_bind,
        countQueries_bind, eval_gNeg, eval_gDiv, eval_gMul, countQueries_gNeg, countQueries_gDiv,
        countQueries_gMul, countQueries_gLt]
      have hfac : ∀ t : ℝ, (d₁ * t + e₁) * (d₂ * t + e₂) = (e₂ * d₁) * (t - -e₁ / d₁) := by
        intro t; rw [hd2]; field_simp [hd1]; ring
      by_cases hpos : 0 < e₂ * d₁
      · have hp : (gLt (0 : ℝ) (e₂ * d₁)).eval realGeomOracle = true :=
          (eval_gLt_eq_true _ _).2 hpos
        simp only [hp, ↓reduceIte, eval_pure, countQueries_pure, List.length_singleton]
        refine ⟨by omega, fun t ↦ ?_, by omega⟩
        rw [hfac t]; simp only [List.mem_singleton, exists_eq_left, OpenGap.contains,
          inOpenSlab_iff]
        constructor
        · rintro ⟨-, h2⟩; have := h2 _ rfl; nlinarith
        · intro h; exact ⟨(fun _ h1 ↦ by cases h1), (fun b hb ↦ by cases hb; nlinarith)⟩
      · have hp : (gLt (0 : ℝ) (e₂ * d₁)).eval realGeomOracle = false :=
          (eval_gLt_eq_false _ _).2 hpos
        simp only [hp, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind,
          countQueries_gLt]
        by_cases hneg : e₂ * d₁ < 0
        · have hn : (gLt (e₂ * d₁) (0 : ℝ)).eval realGeomOracle = true :=
            (eval_gLt_eq_true _ _).2 hneg
          simp only [hn, ↓reduceIte, eval_pure, countQueries_pure, List.length_singleton]
          refine ⟨by omega, fun t ↦ ?_, by omega⟩
          rw [hfac t]; simp only [List.mem_singleton, exists_eq_left, OpenGap.contains,
            inOpenSlab_iff]
          constructor
          · rintro ⟨h1, -⟩; have := h1 _ rfl; nlinarith
          · intro h; exact ⟨(fun a ha ↦ by cases ha; nlinarith), (fun _ h1 ↦ by cases h1)⟩
        · have hn : (gLt (e₂ * d₁) (0 : ℝ)).eval realGeomOracle = false :=
            (eval_gLt_eq_false _ _).2 hneg
          simp only [hn, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure,
            List.length_nil]
          have h0 : e₂ * d₁ = 0 := by linarith
          refine ⟨by omega, fun t ↦ ?_, by omega⟩
          rw [hfac t, h0, zero_mul]; simp
    · have hz2 : (gEq d₂ (0 : ℝ)).eval realGeomOracle = false := (eval_gEq_eq_false _ _).2 hd2
      simp only [hz1, hz2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval_bind,
        countQueries_bind, eval_gNeg, eval_gDiv, eval_gMin, eval_gMax, eval_gMul,
        countQueries_gNeg, countQueries_gDiv, countQueries_gMin, countQueries_gMax,
        countQueries_gMul, countQueries_gLt]
      set r₁ := -e₁ / d₁; set r₂ := -e₂ / d₂
      have hfac : ∀ t : ℝ, (d₁ * t + e₁) * (d₂ * t + e₂) =
          (d₁ * d₂) * ((t - min r₁ r₂) * (t - max r₁ r₂)) := by
        intro t
        have h1 : (d₁ * t + e₁) * (d₂ * t + e₂) = (d₁ * d₂) * ((t - r₁) * (t - r₂)) := by
          dsimp only [r₁, r₂]; field_simp [hd1, hd2]; ring
        rw [h1]
        rcases le_total r₁ r₂ with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h]; ring
      have hprod_ne : d₁ * d₂ ≠ 0 := mul_ne_zero hd1 hd2
      by_cases hpos : 0 < d₁ * d₂
      · have hp : (gLt (0 : ℝ) (d₁ * d₂)).eval realGeomOracle = true :=
          (eval_gLt_eq_true _ _).2 hpos
        simp only [hp, ↓reduceIte, eval_pure, countQueries_pure, List.length_singleton]
        refine ⟨by omega, fun t ↦ ?_, by omega⟩
        rw [hfac t]; simp only [List.mem_singleton, exists_eq_left, OpenGap.contains,
          inOpenSlab_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have hm : (t - min r₁ r₂) * (t - max r₁ r₂) < 0 :=
            mul_neg_of_pos_of_neg (by linarith [h1 _ rfl]) (by linarith [h2 _ rfl])
          nlinarith
        · intro h
          have hm : (t - min r₁ r₂) * (t - max r₁ r₂) < 0 := by nlinarith
          have hle : min r₁ r₂ ≤ max r₁ r₂ := min_le_max
          exact ⟨(fun a ha ↦ by cases ha; nlinarith), (fun b hb ↦ by cases hb; nlinarith)⟩
      · have hneg : d₁ * d₂ < 0 := lt_of_le_of_ne (not_lt.1 hpos) hprod_ne
        have hp : (gLt (0 : ℝ) (d₁ * d₂)).eval realGeomOracle = false :=
          (eval_gLt_eq_false _ _).2 hpos
        simp only [hp, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure,
          List.length_cons, List.length_nil]
        refine ⟨by omega, fun t ↦ ?_, by omega⟩
        rw [hfac t]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          OpenGap.contains, inOpenSlab_iff]
        have hle : min r₁ r₂ ≤ max r₁ r₂ := min_le_max
        constructor
        · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · have hlt := h2 _ rfl
            have hm : 0 < (t - min r₁ r₂) * (t - max r₁ r₂) :=
              mul_pos_of_neg_of_neg (by linarith) (by linarith)
            nlinarith
          · have hgt := h1 _ rfl
            have hm : 0 < (t - min r₁ r₂) * (t - max r₁ r₂) :=
              mul_pos (by linarith) (by linarith)
            nlinarith
        · intro h
          have hm : 0 < (t - min r₁ r₂) * (t - max r₁ r₂) := by nlinarith
          by_cases h1 : t < min r₁ r₂
          · left; exact ⟨(fun _ h' ↦ by cases h'), (fun b hb ↦ by cases hb; exact h1)⟩
          · right; exact ⟨(fun a ha ↦ by cases ha; nlinarith), (fun _ h' ↦ by cases h')⟩

private def hourglassOneGapsM {R : Type} (L : ParamLine R) (d : DoubleWedgeData R) :
    GeomM R (List (OpenGap R)) :=
  match L with
  | .vertical x₀ => do
    let o ← gConst 1
    let t1 ← gMul d.a₁ x₀; let v1 ← gAdd t1 d.b₁; let e1 ← gNeg v1
    let t2 ← gMul d.a₂ x₀; let v2 ← gAdd t2 d.b₂; let e2 ← gNeg v2
    quadNegGapsM o e1 o e2
  | .nonVert a b => do
    let d1 ← gSub a d.a₁; let e1 ← gSub b d.b₁
    let d2 ← gSub a d.a₂; let e2 ← gSub b d.b₂
    quadNegGapsM d1 e1 d2 e2

private theorem mem_hourglass_iff_quad {h : DoubleWedge} (hh : h.kind = .hourglass) (p : Pt) :
    p ∈ h.toSet ↔
      ¬((p 1 - h.line₁.eval (p 0)) * (p 1 - h.line₂.eval (p 0)) < 0) := by
  rw [DoubleWedge.mem_toSet_hourglass_iff _ hh]
  simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
  rcases le_total (h.line₁.eval (p 0)) (h.line₂.eval (p 0)) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    constructor
    · rintro (h1 | h1) <;> nlinarith
    · intro hnot; by_contra hbad; push Not at hbad; exact hnot (by nlinarith)
  · rw [min_eq_right hle, max_eq_left hle]
    constructor
    · rintro (h1 | h1) <;> nlinarith
    · intro hnot; by_contra hbad; push Not at hbad; exact hnot (by nlinarith)

private theorem eval_hourglassOneGapsM (L : ParamLine ℝ) {h : DoubleWedge}
    (hh : h.kind = .hourglass) :
    ((hourglassOneGapsM L h.toData).eval realGeomOracle).length ≤ 2 ∧
    (∀ t : ℝ, (∃ g ∈ (hourglassOneGapsM L h.toData).eval realGeomOracle, g.contains t) ↔
      L.pt t ∉ h.toSet) ∧
    (hourglassOneGapsM L h.toData).countQueries realGeomOracle ≤ 22 := by
  cases L with
  | vertical x₀ =>
    simp only [hourglassOneGapsM, eval_bind, countQueries_bind, eval_gConst, Rat.cast_one,
      eval_gMul, eval_gAdd, eval_gNeg, countQueries_gConst, countQueries_gMul, countQueries_gAdd,
      countQueries_gNeg, DoubleWedge.toData_a₁, DoubleWedge.toData_b₁, DoubleWedge.toData_a₂,
      DoubleWedge.toData_b₂]
    obtain ⟨hl, hiff, hq⟩ :=
      eval_quadNegGapsM 1 (-(h.line₁.slope * x₀ + h.line₁.intercept))
        1 (-(h.line₂.slope * x₀ + h.line₂.intercept))
    refine ⟨hl, fun t ↦ ?_, by omega⟩
    rw [hiff t, mem_hourglass_iff_quad hh, not_not]
    simp only [ParamLine.pt, mkPt_zero, mkPt_one, NonVerticalLine.eval_coords]
    have heq : (1 * t + -(h.line₁.slope * x₀ + h.line₁.intercept)) *
        (1 * t + -(h.line₂.slope * x₀ + h.line₂.intercept)) =
        (t - (h.line₁.slope * x₀ + h.line₁.intercept)) *
        (t - (h.line₂.slope * x₀ + h.line₂.intercept)) := by ring
    rw [heq]
  | nonVert a b =>
    simp only [hourglassOneGapsM, eval_bind, countQueries_bind, eval_gSub, countQueries_gSub,
      DoubleWedge.toData_a₁, DoubleWedge.toData_b₁, DoubleWedge.toData_a₂,
      DoubleWedge.toData_b₂]
    obtain ⟨hl, hiff, hq⟩ :=
      eval_quadNegGapsM (a - h.line₁.slope) (b - h.line₁.intercept)
        (a - h.line₂.slope) (b - h.line₂.intercept)
    refine ⟨hl, fun t ↦ ?_, by omega⟩
    rw [hiff t, mem_hourglass_iff_quad hh, not_not]
    simp only [ParamLine.pt, mkPt_zero, mkPt_one, NonVerticalLine.eval_coords]
    have heq : ((a - h.line₁.slope) * t + (b - h.line₁.intercept)) *
        ((a - h.line₂.slope) * t + (b - h.line₂.intercept)) =
        (a * t + b - (h.line₁.slope * t + h.line₁.intercept)) *
        (a * t + b - (h.line₂.slope * t + h.line₂.intercept)) := by ring
    rw [heq]

/-- Emit `≤ 2 * H.length` open gaps on `L` covering `{t | ∃ h ∈ H, L.pt t ∉ h.toSet}`. -/
def hourglassGapsOnLineM {R : Type} (L : ParamLine R) :
    List (DoubleWedgeData R) → GeomM R (List (OpenGap R))
  | [] => pure []
  | d :: rest => do
    gTick
    let gHead ← hourglassOneGapsM L d
    let gTail ← hourglassGapsOnLineM L rest
    pure (gHead ++ gTail)

theorem eval_hourglassGapsOnLineM (L : ParamLine ℝ) :
    ∀ (H : List DoubleWedge), (∀ h ∈ H, h.kind = .hourglass) →
      let gaps := (hourglassGapsOnLineM L (H.map DoubleWedge.toData)).eval realGeomOracle
      gaps.length ≤ 2 * H.length ∧
      (∀ t : ℝ, (∀ g ∈ gaps, ¬g.contains t) ↔ ∀ h ∈ H, L.pt t ∈ h.toSet) ∧
      (hourglassGapsOnLineM L (H.map DoubleWedge.toData)).countQueries realGeomOracle ≤
        23 * H.length := by
  intro H
  induction H with
  | nil =>
    intro _
    simp only [List.map_nil, hourglassGapsOnLineM, eval_pure, countQueries_pure, List.length_nil]
    exact ⟨by omega, fun _ ↦ by simp, by omega⟩
  | cons h rest ih =>
    intro hH
    have hh : h.kind = .hourglass := hH h List.mem_cons_self
    obtain ⟨hHLen, hHIff, hHq⟩ := eval_hourglassOneGapsM L hh
    obtain ⟨hTLen, hTIff, hTq⟩ := ih fun x hx ↦ hH x (List.mem_cons_of_mem h hx)
    simp only [List.map_cons, hourglassGapsOnLineM, eval_bind, eval_pure, countQueries_bind,
      countQueries_gTick, countQueries_pure, List.length_append, List.length_cons]
    refine ⟨by omega, fun t ↦ ?_, by omega⟩
    simp only [List.mem_append, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro hall
      refine ⟨by_contra fun hnot ↦ ?_, (hTIff t).1 fun g hg ↦ hall g (Or.inr hg)⟩
      obtain ⟨g, hg, hgt⟩ := (hHIff t).2 hnot
      exact hall g (Or.inl hg) hgt
    · rintro ⟨hhm, htm⟩ g (hg | hg)
      · intro hgt; exact ((hHIff t).1 ⟨g, hg, hgt⟩) hhm
      · exact (hTIff t).2 htm g hg

private def slabLoGapsM {R : Type} (z o : R) (L : ParamLine R) :
    Option R → GeomM R (List (OpenGap R))
  | none => pure []
  | some a => match L with
    | .vertical x₀ => do let d ← gSub x₀ a; quadNegGapsM z o z d
    | .nonVert _ _ => do let na ← gNeg a; quadNegGapsM z o o na

private def slabHiGapsM {R : Type} (z o : R) (L : ParamLine R) :
    Option R → GeomM R (List (OpenGap R))
  | none => pure []
  | some b => match L with
    | .vertical x₀ => do let d ← gSub b x₀; quadNegGapsM z o z d
    | .nonVert _ _ => do let no ← gNeg o; quadNegGapsM z o no b

private def slabBotGapsM {R : Type} (z o : R) (L : ParamLine R) (aff : AffineData R) :
    GeomM R (List (OpenGap R)) :=
  match L with
  | .vertical x₀ => do
    let t ← gMul aff.a x₀; let v ← gAdd t aff.b; let nv ← gNeg v
    quadNegGapsM z o o nv
  | .nonVert a b => do
    let c ← gSub a aff.a; let d ← gSub b aff.b
    quadNegGapsM z o c d

private def slabTopGapsM {R : Type} (z o : R) (L : ParamLine R) (aff : AffineData R) :
    GeomM R (List (OpenGap R)) :=
  match L with
  | .vertical x₀ => do
    let t ← gMul aff.a x₀; let v ← gAdd t aff.b; let no ← gNeg o
    quadNegGapsM z o no v
  | .nonVert a b => do
    let c ← gSub aff.a a; let d ← gSub aff.b b
    quadNegGapsM z o c d

/-- Emit `≤ 8` open gaps on `L` covering `{t | L.pt t ∉ T.toSet}` in `O(1)`. -/
def slabBoundaryBoundsM {R : Type} (L : ParamLine R) (T : BowtieSlab R) :
    GeomM R (List (OpenGap R)) := do
  let z ← gConst 0
  let o ← gConst 1
  let gLo ← slabLoGapsM z o L T.xLo
  let gHi ← slabHiGapsM z o L T.xHi
  let gBot ← slabBotGapsM z o L T.lower
  let gTop ← slabTopGapsM z o L T.upper
  pure (gLo ++ gHi ++ gBot ++ gTop)

private theorem eval_linGap (c d : ℝ) :
    ((quadNegGapsM (0 : ℝ) 1 c d).eval realGeomOracle).length ≤ 2 ∧
    (∀ t : ℝ, (∀ g ∈ (quadNegGapsM (0 : ℝ) 1 c d).eval realGeomOracle, ¬g.contains t) ↔
      0 ≤ c * t + d) ∧
    (quadNegGapsM (0 : ℝ) 1 c d).countQueries realGeomOracle ≤ 15 := by
  obtain ⟨hl, hiff, hq⟩ := eval_quadNegGapsM 0 1 c d
  refine ⟨hl, fun t ↦ ?_, hq⟩
  have h1 : (∀ g ∈ (quadNegGapsM (0 : ℝ) 1 c d).eval realGeomOracle, ¬g.contains t) ↔
      ¬∃ g ∈ (quadNegGapsM (0 : ℝ) 1 c d).eval realGeomOracle, g.contains t := by simp
  rw [h1, hiff t]; simp [not_lt]

theorem eval_slabBoundaryBoundsM (L : ParamLine ℝ) (T : BowtieSlab ℝ) :
    let gaps := (slabBoundaryBoundsM L T).eval realGeomOracle
    gaps.length ≤ 8 ∧
    (∀ t : ℝ, (∀ g ∈ gaps, ¬g.contains t) ↔ L.pt t ∈ T.toSet) ∧
    (slabBoundaryBoundsM L T).countQueries realGeomOracle ≤ 80 := by
  have h1 : ((slabLoGapsM (0 : ℝ) 1 L T.xLo).eval realGeomOracle).length ≤ 2 ∧
      (∀ t : ℝ, (∀ g ∈ (slabLoGapsM (0 : ℝ) 1 L T.xLo).eval realGeomOracle, ¬g.contains t) ↔
        ∀ a, T.xLo = some a → a ≤ (L.pt t) 0) ∧
      (slabLoGapsM (0 : ℝ) 1 L T.xLo).countQueries realGeomOracle ≤ 16 := by
    cases hx : T.xLo with
    | none => simp [slabLoGapsM]
    | some a =>
      cases L with
      | vertical x₀ =>
        simp only [slabLoGapsM, eval_bind, countQueries_bind, eval_gSub, countQueries_gSub]
        obtain ⟨hl, hiff, hq⟩ := eval_linGap 0 (x₀ - a)
        refine ⟨hl, fun t ↦ ?_, by omega⟩
        rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, Option.some.injEq, forall_eq', zero_mul,
          zero_add, sub_nonneg]
      | nonVert s b =>
        simp only [slabLoGapsM, eval_bind, countQueries_bind, eval_gNeg, countQueries_gNeg]
        obtain ⟨hl, hiff, hq⟩ := eval_linGap 1 (-a)
        refine ⟨hl, fun t ↦ ?_, by omega⟩
        rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, Option.some.injEq, forall_eq', one_mul]
        constructor <;> intro h <;> linarith
  have h2 : ((slabHiGapsM (0 : ℝ) 1 L T.xHi).eval realGeomOracle).length ≤ 2 ∧
      (∀ t : ℝ, (∀ g ∈ (slabHiGapsM (0 : ℝ) 1 L T.xHi).eval realGeomOracle, ¬g.contains t) ↔
        ∀ b, T.xHi = some b → (L.pt t) 0 ≤ b) ∧
      (slabHiGapsM (0 : ℝ) 1 L T.xHi).countQueries realGeomOracle ≤ 16 := by
    cases hx : T.xHi with
    | none => simp [slabHiGapsM]
    | some b =>
      cases L with
      | vertical x₀ =>
        simp only [slabHiGapsM, eval_bind, countQueries_bind, eval_gSub, countQueries_gSub]
        obtain ⟨hl, hiff, hq⟩ := eval_linGap 0 (b - x₀)
        refine ⟨hl, fun t ↦ ?_, by omega⟩
        rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, Option.some.injEq, forall_eq', zero_mul,
          zero_add, sub_nonneg]
      | nonVert s b0 =>
        simp only [slabHiGapsM, eval_bind, countQueries_bind, eval_gNeg, countQueries_gNeg]
        obtain ⟨hl, hiff, hq⟩ := eval_linGap (-1) b
        refine ⟨hl, fun t ↦ ?_, by omega⟩
        rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, Option.some.injEq, forall_eq']
        constructor <;> intro h <;> linarith
  have h3 : ((slabBotGapsM (0 : ℝ) 1 L T.lower).eval realGeomOracle).length ≤ 2 ∧
      (∀ t : ℝ, (∀ g ∈ (slabBotGapsM (0 : ℝ) 1 L T.lower).eval realGeomOracle, ¬g.contains t) ↔
        T.lower.eval ((L.pt t) 0) ≤ (L.pt t) 1) ∧
      (slabBotGapsM (0 : ℝ) 1 L T.lower).countQueries realGeomOracle ≤ 18 := by
    cases L with
    | vertical x₀ =>
      simp only [slabBotGapsM, eval_bind, countQueries_bind, eval_gMul, eval_gAdd, eval_gNeg,
        countQueries_gMul, countQueries_gAdd, countQueries_gNeg]
      obtain ⟨hl, hiff, hq⟩ := eval_linGap 1 (-(T.lower.a * x₀ + T.lower.b))
      refine ⟨hl, fun t ↦ ?_, by omega⟩
      rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, mkPt_one, AffineData.eval_coords]
      constructor <;> intro h <;> linarith
    | nonVert a b =>
      simp only [slabBotGapsM, eval_bind, countQueries_bind, eval_gSub, countQueries_gSub]
      obtain ⟨hl, hiff, hq⟩ := eval_linGap (a - T.lower.a) (b - T.lower.b)
      refine ⟨hl, fun t ↦ ?_, by omega⟩
      rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, mkPt_one, AffineData.eval_coords]
      constructor <;> intro h <;> linarith
  have h4 : ((slabTopGapsM (0 : ℝ) 1 L T.upper).eval realGeomOracle).length ≤ 2 ∧
      (∀ t : ℝ, (∀ g ∈ (slabTopGapsM (0 : ℝ) 1 L T.upper).eval realGeomOracle, ¬g.contains t) ↔
        (L.pt t) 1 ≤ T.upper.eval ((L.pt t) 0)) ∧
      (slabTopGapsM (0 : ℝ) 1 L T.upper).countQueries realGeomOracle ≤ 18 := by
    cases L with
    | vertical x₀ =>
      simp only [slabTopGapsM, eval_bind, countQueries_bind, eval_gMul, eval_gAdd, eval_gNeg,
        countQueries_gMul, countQueries_gAdd, countQueries_gNeg]
      obtain ⟨hl, hiff, hq⟩ := eval_linGap (-1) (T.upper.a * x₀ + T.upper.b)
      refine ⟨hl, fun t ↦ ?_, by omega⟩
      rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, mkPt_one, AffineData.eval_coords]
      constructor <;> intro h <;> linarith
    | nonVert a b =>
      simp only [slabTopGapsM, eval_bind, countQueries_bind, eval_gSub, countQueries_gSub]
      obtain ⟨hl, hiff, hq⟩ := eval_linGap (T.upper.a - a) (T.upper.b - b)
      refine ⟨hl, fun t ↦ ?_, by omega⟩
      rw [hiff t]; simp only [ParamLine.pt, mkPt_zero, mkPt_one, AffineData.eval_coords]
      constructor <;> intro h <;> linarith
  obtain ⟨hl1, hi1, hq1⟩ := h1
  obtain ⟨hl2, hi2, hq2⟩ := h2
  obtain ⟨hl3, hi3, hq3⟩ := h3
  obtain ⟨hl4, hi4, hq4⟩ := h4
  simp only [slabBoundaryBoundsM, eval_bind, eval_pure, countQueries_bind, countQueries_gConst,
    countQueries_pure, eval_gConst, Rat.cast_zero, Rat.cast_one, List.length_append]
  refine ⟨by omega, fun t ↦ ?_, by omega⟩
  simp only [List.mem_append, BowtieSlab.mem_toSet_iff, inClosedSlab_iff]
  constructor
  · intro hall
    exact ⟨⟨(hi1 t).1 fun g hg ↦ hall g (Or.inl (Or.inl (Or.inl hg))),
      (hi2 t).1 fun g hg ↦ hall g (Or.inl (Or.inl (Or.inr hg)))⟩,
      (hi3 t).1 fun g hg ↦ hall g (Or.inl (Or.inr hg)),
      (hi4 t).1 fun g hg ↦ hall g (Or.inr hg)⟩
  · rintro ⟨⟨ha, hb⟩, hL, hU⟩ g (((hg | hg) | hg) | hg)
    · exact (hi1 t).2 ha g hg
    · exact (hi2 t).2 hb g hg
    · exact (hi3 t).2 hL g hg
    · exact (hi4 t).2 hU g hg

/-! ### Part 2: Converting parameter intervals and 1D complement sweep -/

private def paramLineBaseM {R : Type} (z o no : R) (L : ParamLine R) :
    GeomM R (ConvexRegionData R) :=
  match L with
  | .vertical x₀ => do
    let nx ← gNeg x₀
    pure [⟨o, z, x₀⟩, ⟨no, z, nx⟩]
  | .nonVert a b => do
    let na ← gNeg a; let nb ← gNeg b
    pure [⟨a, no, nb⟩, ⟨na, o, b⟩]

/-- Convert a closed parameter interval `[lo, hi]` along `L` into `≤ 4` closed half-planes. -/
def paramIntervalToConvexM {R : Type} (L : ParamLine R) (lo hi : Option R) :
    GeomM R (ConvexRegionData R) := do
  let z ← gConst 0
  let o ← gConst 1
  let no ← gNeg o
  let base ← paramLineBaseM z o no L
  let withHi : ConvexRegionData R := match hi with
    | none => base
    | some v => match L with
      | .vertical _ => ⟨z, o, v⟩ :: base
      | .nonVert _ _ => ⟨o, z, v⟩ :: base
  match lo with
  | none => pure withHi
  | some u => do
    let nu ← gNeg u
    match L with
    | .vertical _ => pure (⟨z, no, nu⟩ :: withHi)
    | .nonVert _ _ => pure (⟨no, z, nu⟩ :: withHi)

theorem eval_paramIntervalToConvexM (L : ParamLine ℝ) (lo hi : Option ℝ) :
    ((paramIntervalToConvexM L lo hi).eval realGeomOracle).toSet =
      {p : Pt | ∃ t : ℝ, p = L.pt t ∧ InClosedSlab lo hi t} ∧
    (paramIntervalToConvexM L lo hi).countQueries realGeomOracle ≤ 6 := by
  have hmem : ((paramIntervalToConvexM L lo hi).eval realGeomOracle).toSet =
      {p : Pt | ∃ t : ℝ, p = L.pt t ∧ InClosedSlab lo hi t} := by
    ext p
    simp only [paramIntervalToConvexM, eval_bind, eval_gConst, eval_gNeg, Rat.cast_zero,
      Rat.cast_one, Set.mem_ofPred_eq, inClosedSlab_iff]
    cases L with
    | vertical x₀ =>
      have hbase : ∀ q : Pt,
          (1 * q 0 + 0 * q 1 ≤ x₀ ∧ -1 * q 0 + 0 * q 1 ≤ -x₀) ↔ q 0 = x₀ := fun q ↦
        ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
      cases lo with
      | none =>
        cases hi with
        | none =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · intro h
            have hx : p 0 = x₀ := (hbase p).1 h
            exact ⟨p 1, (by apply pt_ext <;> simp [hx]),
              (fun _ h' ↦ by cases h'), (fun _ h' ↦ by cases h')⟩
          · rintro ⟨t, rfl, -⟩; exact (hbase _).2 (by simp)
        | some v =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · rintro ⟨hv, h1, h2⟩
            have hx : p 0 = x₀ := (hbase p).1 ⟨h1, h2⟩
            exact ⟨p 1, (by apply pt_ext <;> simp [hx]),
              (fun _ h' ↦ by cases h'), (fun b hb ↦ by cases hb; linarith)⟩
          · rintro ⟨t, rfl, -, hb⟩
            have := hb v rfl
            exact ⟨by simp; linarith, (hbase _).2 (by simp)⟩
      | some u =>
        cases hi with
        | none =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · rintro ⟨hu, h1, h2⟩
            have hx : p 0 = x₀ := (hbase p).1 ⟨h1, h2⟩
            exact ⟨p 1, (by apply pt_ext <;> simp [hx]),
              (fun a ha ↦ by cases ha; linarith), (fun _ h' ↦ by cases h')⟩
          · rintro ⟨t, rfl, ha, -⟩
            have := ha u rfl
            exact ⟨by simp; linarith, (hbase _).2 (by simp)⟩
        | some v =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · rintro ⟨hu, hv, h1, h2⟩
            have hx : p 0 = x₀ := (hbase p).1 ⟨h1, h2⟩
            exact ⟨p 1, (by apply pt_ext <;> simp [hx]),
              (fun a ha ↦ by cases ha; linarith), (fun b hb ↦ by cases hb; linarith)⟩
          · rintro ⟨t, rfl, ha, hb⟩
            have := ha u rfl; have := hb v rfl
            exact ⟨by simp; linarith, by simp; linarith, (hbase _).2 (by simp)⟩
    | nonVert a b =>
      have hbase : ∀ q : Pt,
          (a * q 0 + -1 * q 1 ≤ -b ∧ -a * q 0 + 1 * q 1 ≤ b) ↔ q 1 = a * q 0 + b := fun q ↦
        ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
      cases lo with
      | none =>
        cases hi with
        | none =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · intro h
            have hy : p 1 = a * p 0 + b := (hbase p).1 h
            exact ⟨p 0, (by apply pt_ext <;> simp [hy]),
              (fun _ h' ↦ by cases h'), (fun _ h' ↦ by cases h')⟩
          · rintro ⟨t, rfl, -⟩; exact (hbase _).2 (by simp)
        | some v =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · rintro ⟨hv, h1, h2⟩
            have hy : p 1 = a * p 0 + b := (hbase p).1 ⟨h1, h2⟩
            exact ⟨p 0, (by apply pt_ext <;> simp [hy]),
              (fun _ h' ↦ by cases h'), (fun w hw ↦ by cases hw; linarith)⟩
          · rintro ⟨t, rfl, -, hb⟩
            have := hb v rfl
            exact ⟨by simp; linarith, (hbase _).2 (by simp)⟩
      | some u =>
        cases hi with
        | none =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · rintro ⟨hu, h1, h2⟩
            have hy : p 1 = a * p 0 + b := (hbase p).1 ⟨h1, h2⟩
            exact ⟨p 0, (by apply pt_ext <;> simp [hy]),
              (fun w hw ↦ by cases hw; linarith), (fun _ h' ↦ by cases h')⟩
          · rintro ⟨t, rfl, ha, -⟩
            have := ha u rfl
            exact ⟨by simp; linarith, (hbase _).2 (by simp)⟩
        | some v =>
          simp only [paramLineBaseM, eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ParamLine.pt]
          constructor
          · rintro ⟨hu, hv, h1, h2⟩
            have hy : p 1 = a * p 0 + b := (hbase p).1 ⟨h1, h2⟩
            exact ⟨p 0, (by apply pt_ext <;> simp [hy]),
              (fun w hw ↦ by cases hw; linarith), (fun w hw ↦ by cases hw; linarith)⟩
          · rintro ⟨t, rfl, ha, hb⟩
            have := ha u rfl; have := hb v rfl
            exact ⟨by simp; linarith, by simp; linarith, (hbase _).2 (by simp)⟩
  refine ⟨hmem, ?_⟩
  simp only [paramIntervalToConvexM, countQueries_bind, countQueries_gConst, countQueries_gNeg]
  cases L <;> cases lo <;> simp [paramLineBaseM]

private def optMaxOptM {R : Type} (cOpt : Option R) (b : R) : GeomM R (Option R) :=
  match cOpt with
  | none => pure (some b)
  | some c => do let mx ← gMax c b; pure (some mx)

private theorem eval_optMaxOptM (cOpt : Option ℝ) (b : ℝ) :
    (∀ t : ℝ, (∀ d, (optMaxOptM cOpt b).eval realGeomOracle = some d → d ≤ t) ↔
      (∀ c, cOpt = some c → c ≤ t) ∧ b ≤ t) ∧
    (optMaxOptM cOpt b).countQueries realGeomOracle ≤ 1 := by
  cases cOpt with
  | none => simp [optMaxOptM]
  | some c =>
    refine ⟨fun t ↦ ?_, by simp [optMaxOptM]⟩
    simp only [optMaxOptM, eval_bind, eval_gMax, eval_pure, Option.some.injEq, forall_eq',
      max_le_iff]

private def splitGapsM {R : Type} :
    List (OpenGap R) → Bool → Option R → List (R × Option R) →
      GeomM R (Bool × Option R × List (R × Option R))
  | [], allCov, negMax, finAcc => pure (allCov, negMax, finAcc)
  | g :: rest, allCov, negMax, finAcc => do
    gTick
    match g.lo, g.hi with
    | none, none => splitGapsM rest true negMax finAcc
    | none, some b =>
      let nm' ← optMaxOptM negMax b
      splitGapsM rest allCov nm' finAcc
    | some a, none => splitGapsM rest allCov negMax ((a, none) :: finAcc)
    | some a, some b =>
      let isLt ← gLt a b
      if isLt then splitGapsM rest allCov negMax ((a, some b) :: finAcc)
      else splitGapsM rest allCov negMax finAcc

private theorem eval_splitGapsM :
    ∀ (gs : List (OpenGap ℝ)) (allCov : Bool) (negMax : Option ℝ) (finAcc : List (ℝ × Option ℝ)),
      (∀ x ∈ finAcc, ∀ b, x.2 = some b → x.1 < b) →
      let res := (splitGapsM gs allCov negMax finAcc).eval realGeomOracle
      res.2.2.length ≤ gs.length + finAcc.length ∧
      (∀ x ∈ res.2.2, ∀ b, x.2 = some b → x.1 < b) ∧
      (∀ t : ℝ,
        (res.1 = false ∧ (∀ c, res.2.1 = some c → c ≤ t) ∧
          ∀ x ∈ res.2.2, ¬InOpenSlab (some x.1) x.2 t) ↔
        (allCov = false ∧ (∀ c, negMax = some c → c ≤ t) ∧
          (∀ x ∈ finAcc, ¬InOpenSlab (some x.1) x.2 t) ∧
          ∀ g ∈ gs, ¬g.contains t)) ∧
      (splitGapsM gs allCov negMax finAcc).countQueries realGeomOracle ≤ 2 * gs.length := by
  intro gs
  induction gs with
  | nil =>
    intro allCov negMax finAcc hfa
    simp only [splitGapsM, eval_pure, countQueries_pure, List.length_nil, zero_add, mul_zero]
    exact ⟨le_rfl, hfa, fun _ ↦ by simp, le_rfl⟩
  | cons g rest ih =>
    intro allCov negMax finAcc hfa
    rcases g with ⟨lo, hi⟩
    cases lo with
    | none =>
      cases hi with
      | none =>
        simp only [splitGapsM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
        obtain ⟨hl, hwf, hiff, hq⟩ := ih true negMax finAcc hfa
        refine ⟨by omega, hwf, fun t ↦ ?_, by omega⟩
        rw [hiff t]
        have hcov : (OpenGap.mk (none : Option ℝ) none).contains t :=
          ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
        simp [hcov]
      | some b =>
        simp only [splitGapsM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
        obtain ⟨hnm_iff, hnm_q⟩ := eval_optMaxOptM negMax b
        set nm' := (optMaxOptM negMax b).eval realGeomOracle
        obtain ⟨hl, hwf, hiff, hq⟩ := ih allCov nm' finAcc hfa
        refine ⟨by omega, hwf, fun t ↦ ?_, by omega⟩
        rw [hiff t, hnm_iff t]
        have hct : ¬(OpenGap.mk (none : Option ℝ) (some b)).contains t ↔ b ≤ t := by
          simp only [OpenGap.contains, inOpenSlab_iff, not_and_or]
          constructor
          · rintro (h | h)
            · exfalso; exact h (fun _ h' ↦ by cases h')
            · push Not at h; obtain ⟨b', hb', hle⟩ := h; cases hb'; exact hle
          · intro hle; right; push Not; exact ⟨b, rfl, hle⟩
        simp only [List.mem_cons, forall_eq_or_imp, hct]; tauto
    | some a =>
      cases hi with
      | none =>
        simp only [splitGapsM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
        obtain ⟨hl, hwf, hiff, hq⟩ := ih allCov negMax ((a, none) :: finAcc)
          (fun x hx b hb ↦ by
            rcases List.mem_cons.1 hx with rfl | hm
            · cases hb
            · exact hfa x hm b hb)
        simp only [List.length_cons] at hl
        refine ⟨by omega, hwf, fun t ↦ ?_, by omega⟩
        rw [hiff t]
        simp only [List.mem_cons, forall_eq_or_imp, OpenGap.contains]; tauto
      | some b =>
        simp only [splitGapsM, eval_bind, countQueries_bind, countQueries_gTick, countQueries_gLt,
          List.length_cons]
        by_cases hab : a < b
        · have hlt : (gLt a b).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hab
          simp only [hlt, ↓reduceIte]
          obtain ⟨hl, hwf, hiff, hq⟩ := ih allCov negMax ((a, some b) :: finAcc)
            (fun x hx b' hb' ↦ by
              rcases List.mem_cons.1 hx with rfl | hm
              · cases hb'; exact hab
              · exact hfa x hm b' hb')
          simp only [List.length_cons] at hl
          refine ⟨by omega, hwf, fun t ↦ ?_, by omega⟩
          rw [hiff t]
          simp only [List.mem_cons, forall_eq_or_imp, OpenGap.contains]; tauto
        · have hlt : (gLt a b).eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hab
          simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hl, hwf, hiff, hq⟩ := ih allCov negMax finAcc hfa
          refine ⟨by omega, hwf, fun t ↦ ?_, by omega⟩
          rw [hiff t]
          have hvac : ¬(OpenGap.mk (some a) (some b)).contains t := by
            intro ⟨h1, h2⟩; have := h1 a rfl; have := h2 b rfl; linarith
          simp only [List.mem_cons, forall_eq_or_imp, hvac, not_false_eq_true, true_and]

private def emitHeadIntervalM {R : Type} (L : ParamLine R) (cur : Option R) (a : R) :
    GeomM R (PlanarRegionData R) := do
  let emit ← match cur with
    | none => pure true
    | some c => gLe c a
  if emit then
    let r ← paramIntervalToConvexM L cur (some a)
    pure [r]
  else pure []

private theorem eval_emitHeadIntervalM (L : ParamLine ℝ) (cur : Option ℝ) (a : ℝ) :
    ((emitHeadIntervalM L cur a).eval realGeomOracle).toSet =
      {p : Pt | ∃ t : ℝ, p = L.pt t ∧ (∀ c, cur = some c → c ≤ t) ∧ t ≤ a} ∧
    (emitHeadIntervalM L cur a).countQueries realGeomOracle ≤ 7 := by
  obtain ⟨hseg_set, hseg_q⟩ := eval_paramIntervalToConvexM L cur (some a)
  cases cur with
  | none =>
    simp only [emitHeadIntervalM, eval_bind, eval_pure, countQueries_bind, countQueries_pure,
      ↓reduceIte]
    refine ⟨?_, by omega⟩
    ext p
    simp only [mem_planarRegionData_toSet, List.mem_singleton, exists_eq_left, hseg_set,
      Set.mem_ofPred_eq, inClosedSlab_iff]
    exact exists_congr fun t ↦ ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, h2 a rfl⟩,
      fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, fun b hb ↦ by cases hb; exact h2⟩⟩
  | some c =>
    simp only [emitHeadIntervalM, eval_bind, countQueries_bind, countQueries_gLe]
    by_cases hca : c ≤ a
    · have hle : (gLe c a).eval realGeomOracle = true := (eval_gLe_eq_true _ _).2 hca
      simp only [hle, ↓reduceIte, eval_bind, eval_pure, countQueries_bind, countQueries_pure]
      refine ⟨?_, by omega⟩
      ext p
      simp only [mem_planarRegionData_toSet, List.mem_singleton, exists_eq_left, hseg_set,
        Set.mem_ofPred_eq, inClosedSlab_iff]
      exact exists_congr fun t ↦ ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, h2 a rfl⟩,
        fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, fun b hb ↦ by cases hb; exact h2⟩⟩
    · have hle : (gLe c a).eval realGeomOracle = false := by
        rw [Bool.eq_false_iff]; intro h; exact hca ((eval_gLe_eq_true _ _).1 h)
      simp only [hle, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
      refine ⟨?_, by omega⟩
      ext p
      simp only [mem_planarRegionData_toSet, List.not_mem_nil, false_and, exists_false,
        Set.mem_ofPred_eq, false_iff, not_exists, not_and]
      intro t _ hct hta; linarith [hct c rfl]

/-- Sweep sorted finite gaps `sortedFin` starting from left frontier `cur`, emitting all uncovered
closed intervals on `L` in `O(sortedFin.length)`. -/
private def sweepSortedM {R : Type} (L : ParamLine R) :
    Option R → List (R × Option R) → GeomM R (PlanarRegionData R)
  | cur, [] => do
    let r ← paramIntervalToConvexM L cur none
    pure [r]
  | cur, (a, hiOpt) :: rest => do
    gTick
    let headRegs ← emitHeadIntervalM L cur a
    match hiOpt with
    | none => pure headRegs
    | some b =>
      let cur' ← optMaxOptM cur b
      let tailRegs ← sweepSortedM L cur' rest
      pure (headRegs ++ tailRegs)

private theorem eval_sweepSortedM (L : ParamLine ℝ) :
    ∀ (sortedFin : List (ℝ × Option ℝ)) (cur : Option ℝ),
      sortedFin.Pairwise (fun x y ↦ x.1 ≤ y.1) →
      (∀ x ∈ sortedFin, ∀ b, x.2 = some b → x.1 < b) →
      ((sweepSortedM L cur sortedFin).eval realGeomOracle).toSet =
        {p : Pt | ∃ t : ℝ, p = L.pt t ∧ (∀ c, cur = some c → c ≤ t) ∧
          ∀ x ∈ sortedFin, ¬InOpenSlab (some x.1) x.2 t} ∧
      (sweepSortedM L cur sortedFin).countQueries realGeomOracle ≤
        9 * sortedFin.length + 6 := by
  intro sortedFin
  induction sortedFin with
  | nil =>
    intro cur _ _
    obtain ⟨hset, hq⟩ := eval_paramIntervalToConvexM L cur none
    simp only [sweepSortedM, eval_bind, eval_pure, countQueries_bind, countQueries_pure,
      List.length_nil]
    refine ⟨?_, by omega⟩
    ext p
    simp only [mem_planarRegionData_toSet, List.mem_singleton, exists_eq_left, hset,
      Set.mem_ofPred_eq, inClosedSlab_iff, List.not_mem_nil, false_implies, implies_true, and_true]
    exact exists_congr fun t ↦ ⟨fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩,
      fun ⟨hp, h1⟩ ↦ ⟨hp, h1, fun _ h ↦ by cases h⟩⟩
  | cons x rest ih =>
    intro cur hpw hwf
    rcases x with ⟨a, hiOpt⟩
    obtain ⟨ha_le, hpw_rest⟩ := List.pairwise_cons.1 hpw
    have hwf_rest : ∀ y ∈ rest, ∀ b, y.2 = some b → y.1 < b :=
      fun y hy ↦ hwf y (List.mem_cons_of_mem _ hy)
    obtain ⟨hhead_set, hhead_q⟩ := eval_emitHeadIntervalM L cur a
    cases hiOpt with
    | none =>
      simp only [sweepSortedM, eval_bind, eval_pure, countQueries_bind, countQueries_gTick,
        countQueries_pure, List.length_cons]
      refine ⟨?_, by omega⟩
      rw [hhead_set]
      ext p; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun t ↦ ⟨fun ⟨hp, hcur, hta⟩ ↦ ⟨hp, hcur, fun y hy ↦ ?_⟩,
        fun ⟨hp, hcur, hall⟩ ↦ ⟨hp, hcur, ?_⟩⟩
      · rcases List.mem_cons.1 hy with rfl | hmr
        · intro ⟨h1, _⟩; linarith [h1 a rfl]
        · intro ⟨h1, _⟩; linarith [h1 y.1 rfl, ha_le y hmr]
      · by_contra hgt; push Not at hgt
        exact hall (a, none) List.mem_cons_self
          ⟨(fun a' ha' ↦ by cases ha'; exact hgt), (fun _ h ↦ by cases h)⟩
    | some b =>
      obtain ⟨hcur'_iff, hcur'_q⟩ := eval_optMaxOptM cur b
      set cur' := (optMaxOptM cur b).eval realGeomOracle
      obtain ⟨htail_set, htail_q⟩ := ih cur' hpw_rest hwf_rest
      simp only [sweepSortedM, eval_bind, eval_pure, countQueries_bind, countQueries_gTick,
        countQueries_pure, List.length_cons]
      refine ⟨?_, by dsimp only [cur'] at htail_q ⊢; omega⟩
      rw [planarRegionData_append_toSet, hhead_set]
      dsimp only [cur'] at htail_set ⊢
      rw [htail_set]
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨t, rfl, hct, hta⟩ | ⟨t, rfl, hct', hrest⟩)
        · refine ⟨t, rfl, hct, fun y hy ↦ ?_⟩
          rcases List.mem_cons.1 hy with rfl | hmr
          · intro ⟨h1, _⟩; linarith [h1 a rfl]
          · intro ⟨h1, _⟩; linarith [h1 y.1 rfl, ha_le y hmr]
        · obtain ⟨hct, hbt⟩ := (hcur'_iff t).1 hct'
          refine ⟨t, rfl, hct, fun y hy ↦ ?_⟩
          rcases List.mem_cons.1 hy with rfl | hmr
          · intro ⟨_, h2⟩; linarith [h2 b rfl]
          · exact hrest y hmr
      · rintro ⟨t, rfl, hct, hall⟩
        by_cases hta : t ≤ a
        · exact Or.inl ⟨t, rfl, hct, hta⟩
        · push Not at hta
          have hbt : b ≤ t := by
            by_contra hlt; push Not at hlt
            exact hall (a, some b) List.mem_cons_self
              ⟨(fun a' ha' ↦ by cases ha'; exact hta), (fun b' hb' ↦ by cases hb'; exact hlt)⟩
          exact Or.inr ⟨t, rfl, (hcur'_iff t).2 ⟨hct, hbt⟩,
            fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)⟩

/-- Compute the exact complement on `L` of a finite list of open gaps `gaps` in `O(m log m)`. -/
def sweep1DComplementM {R : Type} (L : ParamLine R) (gaps : List (OpenGap R)) :
    GeomM R (PlanarRegionData R) := do
  let (allCov, negMax, finGaps) ← splitGapsM gaps false none []
  if allCov then pure []
  else
    let sorted ← mergeSortByKeyM Prod.fst finGaps
    sweepSortedM L negMax sorted

theorem eval_sweep1DComplementM (L : ParamLine ℝ) (gaps : List (OpenGap ℝ)) :
    ((sweep1DComplementM L gaps).eval realGeomOracle).toSet =
      {p : Pt | ∃ t : ℝ, p = L.pt t ∧ ∀ g ∈ gaps, ¬g.contains t} ∧
    (sweep1DComplementM L gaps).countQueries realGeomOracle ≤
      gaps.length * Nat.clog 2 gaps.length + 11 * gaps.length + 6 := by
  obtain ⟨hlen, hwf, hiff, hqSplit⟩ := eval_splitGapsM gaps false none [] (fun _ h ↦ by cases h)
  simp only [List.length_nil, add_zero] at hlen
  set sp := (splitGapsM gaps false none []).eval realGeomOracle
  have hsp_eq : (splitGapsM gaps false none []).eval realGeomOracle = (sp.1, sp.2.1, sp.2.2) := rfl
  have hperm := eval_mergeSortByKeyM_perm (Prod.fst : ℝ × Option ℝ → ℝ) sp.2.2
  have hpw := eval_mergeSortByKeyM_pairwise (Prod.fst : ℝ × Option ℝ → ℝ) sp.2.2
  have hqSort := countQueries_mergeSortByKeyM_le (Prod.fst : ℝ × Option ℝ → ℝ) sp.2.2
  set sorted := (mergeSortByKeyM (Prod.fst : ℝ × Option ℝ → ℝ) sp.2.2).eval realGeomOracle
  have hwf_s : ∀ x ∈ sorted, ∀ b, x.2 = some b → x.1 < b := fun x hx ↦ hwf x (hperm.subset hx)
  obtain ⟨hsweep_set, hqSweep⟩ := eval_sweepSortedM L sorted sp.2.1 hpw hwf_s
  have hslen : sorted.length = sp.2.2.length := hperm.length_eq
  have hlog : sp.2.2.length * Nat.clog 2 sp.2.2.length ≤ gaps.length * Nat.clog 2 gaps.length :=
    Nat.mul_le_mul hlen (Nat.clog_mono_right 2 hlen)
  simp only [sweep1DComplementM, eval_bind, countQueries_bind, hsp_eq]
  cases hall : sp.1 with
  | true =>
    simp only [↓reduceIte, eval_pure, countQueries_pure]
    refine ⟨?_, by omega⟩
    ext p
    simp only [mem_planarRegionData_toSet, List.not_mem_nil, false_and, exists_false,
      Set.mem_ofPred_eq, false_iff, not_exists, not_and]
    intro t _ hg
    have h1 := (hiff t).2 ⟨rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), hg⟩
    exact absurd (hall ▸ h1.1) (by decide)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind]
    refine ⟨?_, ?_⟩
    · dsimp only [sorted] at hsweep_set ⊢
      rw [hsweep_set]
      ext p; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      have hp_mem : (∀ x ∈ sorted, ¬InOpenSlab (some x.1) x.2 t) ↔
          ∀ x ∈ sp.2.2, ¬InOpenSlab (some x.1) x.2 t :=
        ⟨fun h x hx ↦ h x (hperm.symm.subset hx), fun h x hx ↦ h x (hperm.subset hx)⟩
      rw [hp_mem]
      have ht := hiff t
      simp only [hall, true_and, List.not_mem_nil, false_implies, implies_true] at ht
      rw [ht]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(fun _ h' ↦ by cases h'), h⟩⟩
    · dsimp only [sorted] at hqSweep hslen ⊢
      omega

/-- Compute a `PlanarRegionData R` on one boundary line `L` of `T` whose point set equals
`{L.pt t | L.pt t ∈ T.toSet ∧ ∀ h ∈ H, L.pt t ∈ h.toSet}` in `O(k log k)`. -/
def slabLineIntersectM {R : Type} (L : ParamLine R) (T : BowtieSlab R)
    (H : List (DoubleWedgeData R)) : GeomM R (PlanarRegionData R) := do
  let gT ← slabBoundaryBoundsM L T
  let gH ← hourglassGapsOnLineM L H
  sweep1DComplementM L (gT ++ gH)

theorem eval_slabLineIntersectM (L : ParamLine ℝ) (T : BowtieSlab ℝ)
    {H : List DoubleWedge} (hH : ∀ h ∈ H, h.kind = .hourglass) :
    ((slabLineIntersectM L T (H.map DoubleWedge.toData)).eval realGeomOracle).toSet =
      {p : Pt | (∃ t : ℝ, p = L.pt t) ∧ p ∈ T.toSet ∧ ∀ h ∈ H, p ∈ h.toSet} ∧
    (slabLineIntersectM L T (H.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      (2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8) + 45 * H.length + 174 := by
  obtain ⟨hlT, hiT, hqT⟩ := eval_slabBoundaryBoundsM L T
  obtain ⟨hlH, hiH, hqH⟩ := eval_hourglassGapsOnLineM L H hH
  set gT := (slabBoundaryBoundsM L T).eval realGeomOracle
  set gH := (hourglassGapsOnLineM L (H.map DoubleWedge.toData)).eval realGeomOracle
  obtain ⟨hsw, hqSw⟩ := eval_sweep1DComplementM L (gT ++ gH)
  have hlen : (gT ++ gH).length ≤ 2 * H.length + 8 := by simp only [List.length_append]; omega
  have hlog : (gT ++ gH).length * Nat.clog 2 (gT ++ gH).length ≤
      (2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8) :=
    Nat.mul_le_mul hlen (Nat.clog_mono_right 2 hlen)
  simp only [slabLineIntersectM, eval_bind, countQueries_bind]
  refine ⟨?_, ?_⟩
  · dsimp only [gT, gH] at hsw ⊢
    rw [hsw]
    ext p; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl, hall⟩
      exact ⟨⟨t, rfl⟩, (hiT t).1 fun g hg ↦ hall g (List.mem_append_left _ hg),
        (hiH t).1 fun g hg ↦ hall g (List.mem_append_right _ hg)⟩
    · rintro ⟨⟨t, rfl⟩, hpT, hpH⟩
      refine ⟨t, rfl, fun g hg ↦ ?_⟩
      rcases List.mem_append.1 hg with hgT | hgH
      · exact (hiT t).2 hpT g hgT
      · exact (hiH t).2 hpH g hgH
  · dsimp only [gT, gH] at hlen hlog hqSw ⊢
    omega

private def optVertLineIntersectM {R : Type} (o : Option R) (T : BowtieSlab R)
    (H : List (DoubleWedgeData R)) : GeomM R (PlanarRegionData R) :=
  match o with
  | none => pure []
  | some x₀ => slabLineIntersectM (.vertical x₀) T H

private theorem eval_optVertLineIntersectM (o : Option ℝ) (T : BowtieSlab ℝ)
    {H : List DoubleWedge} (hH : ∀ h ∈ H, h.kind = .hourglass) :
    (∀ p ∈ ((optVertLineIntersectM o T (H.map DoubleWedge.toData)).eval realGeomOracle).toSet,
      p ∈ T.toSet ∧ ∀ h ∈ H, p ∈ h.toSet) ∧
    (∀ x₀, o = some x₀ → ∀ p : Pt, p 0 = x₀ → p ∈ T.toSet → (∀ h ∈ H, p ∈ h.toSet) →
      p ∈ ((optVertLineIntersectM o T (H.map DoubleWedge.toData)).eval realGeomOracle).toSet) ∧
    (optVertLineIntersectM o T (H.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      (2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8) + 45 * H.length + 174 := by
  cases o with
  | none =>
    exact ⟨(fun p hp ↦ by simp [optVertLineIntersectM] at hp),
      (fun _ h ↦ by cases h), by simp [optVertLineIntersectM]⟩
  | some x₀ =>
    obtain ⟨hs, hq⟩ := eval_slabLineIntersectM (.vertical x₀) T hH
    refine ⟨fun p hp ↦ ?_, fun x' hx' p hpx hpT hpH ↦ ?_, hq⟩
    · simp only [optVertLineIntersectM, hs] at hp; exact hp.2
    · cases hx'; simp only [optVertLineIntersectM, hs]
      exact ⟨⟨p 1, by apply pt_ext <;> simp [ParamLine.pt, hpx]⟩, hpT, hpH⟩

/-- Intersect the `≤ 4` boundary lines of a `BowtieSlab R` with all `k` hourglasses in `H`, in
`O(k log k)` operations. Covers 100% of `(T.toSet \ T.toOpenSet) ∩ (⋂ h ∈ H, h.toSet)` and stays
contained in `T.toSet ∩ (⋂ h ∈ H, h.toSet)`. -/
def slabBoundaryRegionsM {R : Type} (T : BowtieSlab R) (H : List (DoubleWedgeData R)) :
    GeomM R (PlanarRegionData R) := do
  let rBot ← slabLineIntersectM (.nonVert T.lower.a T.lower.b) T H
  let rTop ← slabLineIntersectM (.nonVert T.upper.a T.upper.b) T H
  let rLo ← optVertLineIntersectM T.xLo T H
  let rHi ← optVertLineIntersectM T.xHi T H
  pure (rBot ++ rTop ++ rLo ++ rHi)

theorem eval_slabBoundaryRegionsM (T : BowtieSlab ℝ) {H : List DoubleWedge}
    (hH : ∀ h ∈ H, h.kind = .hourglass) :
    let out := (slabBoundaryRegionsM T (H.map DoubleWedge.toData)).eval realGeomOracle
    (∀ p ∈ out.toSet, p ∈ T.toSet ∧ ∀ h ∈ H, p ∈ h.toSet) ∧
    (∀ p ∈ T.toSet, p ∉ T.toOpenSet → (∀ h ∈ H, p ∈ h.toSet) → p ∈ out.toSet) ∧
    (slabBoundaryRegionsM T (H.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      4 * ((2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8)) + 180 * H.length + 696 := by
  obtain ⟨hsBot, hqBot⟩ := eval_slabLineIntersectM (.nonVert T.lower.a T.lower.b) T hH
  obtain ⟨hsTop, hqTop⟩ := eval_slabLineIntersectM (.nonVert T.upper.a T.upper.b) T hH
  obtain ⟨hLo_s, hLo_c, hqLo⟩ := eval_optVertLineIntersectM T.xLo T hH
  obtain ⟨hHi_s, hHi_c, hqHi⟩ := eval_optVertLineIntersectM T.xHi T hH
  simp only [slabBoundaryRegionsM, eval_bind, eval_pure, countQueries_bind, countQueries_pure]
  refine ⟨?_, ?_, by omega⟩
  · intro p hp
    rw [planarRegionData_append_toSet, planarRegionData_append_toSet,
      planarRegionData_append_toSet] at hp
    rcases hp with ((h | h) | h) | h
    · rw [hsBot] at h; exact h.2
    · rw [hsTop] at h; exact h.2
    · exact hLo_s p h
    · exact hHi_s p h
  · intro p hpT hpNO hpH
    rw [planarRegionData_append_toSet, planarRegionData_append_toSet,
      planarRegionData_append_toSet]
    obtain ⟨⟨h1, h2⟩, hL, hU⟩ := hpT
    by_cases hLeq : p 1 = T.lower.eval (p 0)
    · left; left; left; rw [hsBot]
      exact ⟨⟨p 0, by apply pt_ext <;> simp [ParamLine.pt, AffineData.eval_coords, hLeq]⟩,
        ⟨⟨h1, h2⟩, hL, hU⟩, hpH⟩
    by_cases hUeq : p 1 = T.upper.eval (p 0)
    · left; left; right; rw [hsTop]
      exact ⟨⟨p 0, by apply pt_ext <;> simp [ParamLine.pt, AffineData.eval_coords, hUeq]⟩,
        ⟨⟨h1, h2⟩, hL, hU⟩, hpH⟩
    have hLlt : T.lower.eval (p 0) < p 1 := lt_of_le_of_ne hL (Ne.symm hLeq)
    have hUlt : p 1 < T.upper.eval (p 0) := lt_of_le_of_ne hU hUeq
    have hnotOpen : ¬InOpenSlab T.xLo T.xHi (p 0) := fun ho ↦ hpNO ⟨ho, hLlt, hUlt⟩
    simp only [inOpenSlab_iff, not_and_or] at hnotOpen
    rcases hnotOpen with hbadLo | hbadHi
    · push Not at hbadLo; obtain ⟨a, ha, hpa⟩ := hbadLo
      have heq : p 0 = a := le_antisymm hpa (h1 a ha)
      left; right; exact hLo_c a ha p heq ⟨⟨h1, h2⟩, hL, hU⟩ hpH
    · push Not at hbadHi; obtain ⟨b, hb, hpb⟩ := hbadHi
      have heq : p 0 = b := le_antisymm (h2 b hb) hpb
      right; exact hHi_c b hb p heq ⟨⟨h1, h2⟩, hL, hU⟩ hpH

end Papers.arxiv_2604_23330

end
