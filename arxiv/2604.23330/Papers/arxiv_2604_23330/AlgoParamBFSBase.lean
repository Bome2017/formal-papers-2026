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

public import Papers.arxiv_2604_23330.AlgoParamWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Timestamped Slab BFS and Open-Slab Dual Connectivity

This module implements and verifies the per-slab timestamped DCEL BFS for Section 4.3
(`AlgoParameterized.lean`, Theorem 4.3):

1. **Open-Segment / Open-Slab Test** (`clipOpenPosM`, `segMeetsSlabOpenM`): exact `O(1)` test
   deciding whether the open segment of a DCEL half-edge meets `T.toOpenSet`.
2. **Open-Slab Dual Connectivity** (`SlabDualAdj`, `slab_dual_connected`): any two faces whose
   open cells meet `T.toOpenSet` are connected by a path of twin half-edges whose open segments
   meet `T.toOpenSet`.
3. **Timestamped Slab BFS** (`bfsSlabM`, `eval_bfsSlabM`): visits every face meeting `T.toOpenSet`,
   emits clipped qualifying faces (`slabHPs ++ faceToRegionM`) and clipped qualifying edges
   (`slabHPs ++ edgeToRegionM`), and charges `O(deg f)` per visited face — partitioned into
   interior faces (`cellOpen f ⊆ T.toOpenSet`, pairwise disjoint across distinct slabs) and
   boundary faces (lying in the zones of the `≤ 4` boundary lines of `T`, total `O(k)` per slab).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Open-segment / open-slab intersection test (`O(1)`) -/

/-- Intersect open interval `(tLo, tHi)` with `{t | (1 - t) * fu + t * fv > 0}` in `O(1)`. -/
def clipOpenPosM {R : Type} (fu fv tLo tHi : R) : GeomM R (R × R) := do
  let df ← gSub fv fu
  let z ← gConst 0
  let eq0 ← gEq df z
  if eq0 then
    let pos ← gLt z fu
    if pos then pure (tLo, tHi) else pure (tLo, tLo)
  else
    let nfu ← gNeg fu
    let t0 ← gDiv nfu df
    let posDf ← gLt z df
    if posDf then
      let lo' ← gMax tLo t0
      pure (lo', tHi)
    else
      let hi' ← gMin tHi t0
      pure (tLo, hi')

theorem eval_clipOpenPosM (fu fv tLo tHi : ℝ) :
    let res := (clipOpenPosM fu fv tLo tHi).eval realGeomOracle
    (∀ t : ℝ, (res.1 < t ∧ t < res.2) ↔
      (tLo < t ∧ t < tHi ∧ 0 < (1 - t) * fu + t * fv)) ∧
    (clipOpenPosM fu fv tLo tHi).countQueries realGeomOracle ≤ 8 := by
  simp only [clipOpenPosM, eval_bind, countQueries_bind, eval_gSub, eval_gConst, Rat.cast_zero,
    countQueries_gSub, countQueries_gConst, countQueries_gEq]
  by_cases hdf : fv - fu = 0
  · have hfeq : fv = fu := sub_eq_zero.1 hdf
    have heq : (gEq (fv - fu) (0 : ℝ)).eval realGeomOracle = true := (eval_gEq_eq_true _ _).2 hdf
    simp only [heq, ↓reduceIte, eval_bind, countQueries_bind, countQueries_gLt]
    by_cases hpos : 0 < fu
    · have hp : (gLt (0 : ℝ) fu).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hpos
      simp only [hp, ↓reduceIte, eval_pure, countQueries_pure]
      refine ⟨fun t ↦ ?_, by omega⟩
      have hid : (1 - t) * fu + t * fv = fu := by rw [hfeq]; ring
      rw [hid]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hpos⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    · have hp : (gLt (0 : ℝ) fu).eval realGeomOracle = false := (eval_gLt_eq_false _ _).2 hpos
      simp only [hp, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
      refine ⟨fun t ↦ ?_, by omega⟩
      have hid : (1 - t) * fu + t * fv = fu := by rw [hfeq]; ring
      rw [hid]; constructor
      · rintro ⟨h1, h2⟩; linarith
      · rintro ⟨_, _, h3⟩; exact absurd h3 hpos
  · have heq : (gEq (fv - fu) (0 : ℝ)).eval realGeomOracle = false := (eval_gEq_eq_false _ _).2 hdf
    simp only [heq, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind, eval_gNeg,
      eval_gDiv, countQueries_gNeg, countQueries_gDiv, countQueries_gLt]
    set t0 : ℝ := -fu / (fv - fu)
    have hfac : ∀ t : ℝ, (1 - t) * fu + t * fv = (fv - fu) * (t - t0) := by
      intro t; dsimp only [t0]; field_simp [hdf]; ring
    by_cases hpos : 0 < fv - fu
    · have hp : (gLt (0 : ℝ) (fv - fu)).eval realGeomOracle = true := (eval_gLt_eq_true _ _).2 hpos
      simp only [hp, ↓reduceIte, eval_bind, eval_gMax, eval_pure, countQueries_bind,
        countQueries_gMax, countQueries_pure]
      refine ⟨fun t ↦ ?_, by omega⟩
      rw [hfac t, max_lt_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, mul_pos hpos (sub_pos.2 h2)⟩,
        fun ⟨h1, h3, hmul⟩ ↦ ⟨⟨h1, by nlinarith⟩, h3⟩⟩
    · have hneg : fv - fu < 0 := lt_of_le_of_ne (not_lt.1 hpos) hdf
      have hp : (gLt (0 : ℝ) (fv - fu)).eval realGeomOracle = false :=
        (eval_gLt_eq_false _ _).2 hpos
      simp only [hp, Bool.false_eq_true, ↓reduceIte, eval_bind, eval_gMin, eval_pure,
        countQueries_bind, countQueries_gMin, countQueries_pure]
      refine ⟨fun t ↦ ?_, by omega⟩
      rw [hfac t, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, mul_pos_of_neg_of_neg hneg (sub_neg.2 h3)⟩,
        fun ⟨h1, h2, hmul⟩ ↦ ⟨h1, h2, by nlinarith⟩⟩

private def clipOptLoM {R : Type} (o : Option R) (ux vx tLo tHi : R) : GeomM R (R × R) :=
  match o with
  | none => pure (tLo, tHi)
  | some a => do
    let fu ← gSub ux a
    let fv ← gSub vx a
    clipOpenPosM fu fv tLo tHi

private def clipOptHiM {R : Type} (o : Option R) (ux vx tLo tHi : R) : GeomM R (R × R) :=
  match o with
  | none => pure (tLo, tHi)
  | some b => do
    let fu ← gSub b ux
    let fv ← gSub b vx
    clipOpenPosM fu fv tLo tHi

/-- Test in `O(1)` whether the open segment of half-edge `e` intersects `T.toOpenSet`. -/
def segMeetsSlabOpenM {R : Type} (e : HalfEdge R) (T : BowtieSlab R) : GeomM R Bool := do
  let z ← gConst 0
  let o ← gConst 1
  let (lo1, hi1) ← clipOptLoM T.xLo e.origX e.dstX z o
  let (lo2, hi2) ← clipOptHiM T.xHi e.origX e.dstX lo1 hi1
  let lu1 ← gMul T.lower.a e.origX; let lu2 ← gAdd lu1 T.lower.b; let fLu ← gSub e.origY lu2
  let lv1 ← gMul T.lower.a e.dstX; let lv2 ← gAdd lv1 T.lower.b; let fLv ← gSub e.dstY lv2
  let (lo3, hi3) ← clipOpenPosM fLu fLv lo2 hi2
  let uu1 ← gMul T.upper.a e.origX; let uu2 ← gAdd uu1 T.upper.b; let fUu ← gSub uu2 e.origY
  let uv1 ← gMul T.upper.a e.dstX; let uv2 ← gAdd uv1 T.upper.b; let fUv ← gSub uv2 e.dstY
  let (lo4, hi4) ← clipOpenPosM fUu fUv lo3 hi3
  gLt lo4 hi4

theorem eval_segMeetsSlabOpenM (e : HalfEdge ℝ) (T : BowtieSlab ℝ) :
    ((segMeetsSlabOpenM e T).eval realGeomOracle = true ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ((1 - t) • e.origPt + t • e.dstPt) ∈ T.toOpenSet) ∧
    (segMeetsSlabOpenM e T).countQueries realGeomOracle ≤ 52 := by
  have hc1 : ∀ (lo hi : ℝ),
      let r := (clipOptLoM T.xLo e.origX e.dstX lo hi).eval realGeomOracle
      (∀ t : ℝ, (r.1 < t ∧ t < r.2) ↔
        (lo < t ∧ t < hi ∧ ∀ a, T.xLo = some a → a < (1 - t) * e.origX + t * e.dstX)) ∧
      (clipOptLoM T.xLo e.origX e.dstX lo hi).countQueries realGeomOracle ≤ 10 := by
    intro lo hi
    cases hx : T.xLo with
    | none =>
      refine ⟨fun t ↦ ?_, by simp [clipOptLoM]⟩
      simp only [clipOptLoM, eval_pure]
      exact ⟨fun h ↦ ⟨h.1, h.2, fun _ h' ↦ by cases h'⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
    | some a =>
      obtain ⟨hiff, hq⟩ := eval_clipOpenPosM (e.origX - a) (e.dstX - a) lo hi
      simp only [clipOptLoM, eval_bind, eval_gSub, countQueries_bind, countQueries_gSub]
      refine ⟨fun t ↦ ?_, by omega⟩
      rw [hiff t]; simp only [Option.some.injEq, forall_eq']
      have hid : (1 - t) * (e.origX - a) + t * (e.dstX - a) =
        (1 - t) * e.origX + t * e.dstX - a := by
        ring
      rw [hid]; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2,
        by linarith⟩⟩
  have hc2 : ∀ (lo hi : ℝ),
      let r := (clipOptHiM T.xHi e.origX e.dstX lo hi).eval realGeomOracle
      (∀ t : ℝ, (r.1 < t ∧ t < r.2) ↔
        (lo < t ∧ t < hi ∧ ∀ b, T.xHi = some b → (1 - t) * e.origX + t * e.dstX < b)) ∧
      (clipOptHiM T.xHi e.origX e.dstX lo hi).countQueries realGeomOracle ≤ 10 := by
    intro lo hi
    cases hx : T.xHi with
    | none =>
      refine ⟨fun t ↦ ?_, by simp [clipOptHiM]⟩
      simp only [clipOptHiM, eval_pure]
      exact ⟨fun h ↦ ⟨h.1, h.2, fun _ h' ↦ by cases h'⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
    | some b =>
      obtain ⟨hiff, hq⟩ := eval_clipOpenPosM (b - e.origX) (b - e.dstX) lo hi
      simp only [clipOptHiM, eval_bind, eval_gSub, countQueries_bind, countQueries_gSub]
      refine ⟨fun t ↦ ?_, by omega⟩
      rw [hiff t]; simp only [Option.some.injEq, forall_eq']
      have hid : (1 - t) * (b - e.origX) + t * (b - e.dstX) =
        b - ((1 - t) * e.origX + t * e.dstX) := by
        ring
      rw [hid]; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2,
        by linarith⟩⟩
  obtain ⟨hi1, hq1⟩ := hc1 0 1
  set r1 := (clipOptLoM T.xLo e.origX e.dstX 0 1).eval realGeomOracle
  obtain ⟨hi2, hq2⟩ := hc2 r1.1 r1.2
  set r2 := (clipOptHiM T.xHi e.origX e.dstX r1.1 r1.2).eval realGeomOracle
  set fLu : ℝ := e.origY - (T.lower.a * e.origX + T.lower.b)
  set fLv : ℝ := e.dstY - (T.lower.a * e.dstX + T.lower.b)
  obtain ⟨hi3, hq3⟩ := eval_clipOpenPosM fLu fLv r2.1 r2.2
  set r3 := (clipOpenPosM fLu fLv r2.1 r2.2).eval realGeomOracle
  set fUu : ℝ := (T.upper.a * e.origX + T.upper.b) - e.origY
  set fUv : ℝ := (T.upper.a * e.dstX + T.upper.b) - e.dstY
  obtain ⟨hi4, hq4⟩ := eval_clipOpenPosM fUu fUv r3.1 r3.2
  set r4 := (clipOpenPosM fUu fUv r3.1 r3.2).eval realGeomOracle
  have hr1_eq : (clipOptLoM T.xLo e.origX e.dstX 0 1).eval realGeomOracle = (r1.1, r1.2) := rfl
  have hr2_eq : (clipOptHiM T.xHi e.origX e.dstX r1.1 r1.2).eval realGeomOracle = (r2.1, r2.2) :=
    rfl
  have hr3_eq : (clipOpenPosM fLu fLv r2.1 r2.2).eval realGeomOracle = (r3.1, r3.2) := rfl
  have hr4_eq : (clipOpenPosM fUu fUv r3.1 r3.2).eval realGeomOracle = (r4.1, r4.2) := rfl
  have hev_lt : (segMeetsSlabOpenM e T).eval realGeomOracle =
      (gLt r4.1 r4.2).eval realGeomOracle := by
    simp only [segMeetsSlabOpenM, eval_bind, eval_gConst, Rat.cast_zero, Rat.cast_one,
      eval_gMul, eval_gAdd, eval_gSub]
    rfl
  have hiff_all : ∀ t : ℝ, (r4.1 < t ∧ t < r4.2) ↔
      (0 < t ∧ t < 1 ∧ ((1 - t) • e.origPt + t • e.dstPt) ∈ T.toOpenSet) := by
    intro t
    have h4 := hi4 t; have h3 := hi3 t; have h2 := hi2 t; have h1 := hi1 t
    simp only [BowtieSlab.mem_toOpenSet_iff, inOpenSlab_iff, AffineData.eval_coords,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, HalfEdge.origPt_eq, HalfEdge.dstPt_eq,
      mkPt_zero, mkPt_one]
    have hL : (1 - t) * fLu + t * fLv =
        ((1 - t) * e.origY + t * e.dstY) -
          (T.lower.a * ((1 - t) * e.origX + t * e.dstX) + T.lower.b) := by
      dsimp only [fLu, fLv]; ring
    have hU : (1 - t) * fUu + t * fUv =
        (T.upper.a * ((1 - t) * e.origX + t * e.dstX) + T.upper.b) -
          ((1 - t) * e.origY + t * e.dstY) := by
      dsimp only [fUu, fUv]; ring
    rw [hL] at h3; rw [hU] at h4
    constructor
    · intro hr4
      obtain ⟨hr3a, hr3b, hUpos⟩ := h4.1 hr4
      obtain ⟨hr2a, hr2b, hLpos⟩ := h3.1 ⟨hr3a, hr3b⟩
      obtain ⟨hr1a, hr1b, hb⟩ := h2.1 ⟨hr2a, hr2b⟩
      obtain ⟨ht0, ht1, ha⟩ := h1.1 ⟨hr1a, hr1b⟩
      exact ⟨ht0, ht1, ⟨ha, hb⟩, by linarith, by linarith⟩
    · rintro ⟨ht0, ht1, ⟨ha, hb⟩, hLo, hHi⟩
      exact h4.2 ⟨(h3.2 ⟨(h2.2 ⟨(h1.2 ⟨ht0, ht1, ha⟩).1, (h1.2 ⟨ht0, ht1, ha⟩).2, hb⟩).1,
        (h2.2 ⟨(h1.2 ⟨ht0, ht1, ha⟩).1, (h1.2 ⟨ht0, ht1, ha⟩).2, hb⟩).2, by linarith⟩).1,
        (h3.2 ⟨(h2.2 ⟨(h1.2 ⟨ht0, ht1, ha⟩).1, (h1.2 ⟨ht0, ht1, ha⟩).2, hb⟩).1,
        (h2.2 ⟨(h1.2 ⟨ht0, ht1, ha⟩).1, (h1.2 ⟨ht0, ht1, ha⟩).2, hb⟩).2, by linarith⟩).2,
        by linarith⟩
  refine ⟨?_, ?_⟩
  · have hstep : (gLt r4.1 r4.2).eval realGeomOracle = true ↔
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ((1 - t) • e.origPt + t • e.dstPt) ∈ T.toOpenSet := by
      rw [eval_gLt_eq_true]
      constructor
      · intro hlt; exact ⟨(r4.1 + r4.2) / 2, (hiff_all _).1 ⟨by linarith, by linarith⟩⟩
      · rintro ⟨t, ht⟩; obtain ⟨h1, h2⟩ := (hiff_all t).2 ht; linarith
    exact (hev_lt ▸ hstep)
  · have hadd : ∀ a b c d : ℕ, a ≤ 10 → b ≤ 10 → c ≤ 8 → d ≤ 8 →
        1 + (1 + (a + (b + (1 + (1 + (1 + (1 + (1 + (1 +
          (c + (1 + (1 + (1 + (1 + (1 + (1 + (d + 1))))))))))))))))) ≤ 52 := by omega
    simp only [segMeetsSlabOpenM, countQueries_bind, countQueries_gConst, countQueries_gMul,
      countQueries_gAdd, countQueries_gSub, countQueries_gLt, eval_gConst, eval_gMul, eval_gAdd,
      eval_gSub, Rat.cast_zero, Rat.cast_one]
    exact hadd _ _ _ _ (hc1 0 1).2 (hc2 _ _).2 (eval_clipOpenPosM _ _ _ _).2
      (eval_clipOpenPosM _ _ _ _).2

/-! ### Part 2: Open-slab dual connectivity (`slab_dual_connected`) -/

/-- Dual adjacency of faces in `D` across a twin pair whose open segment meets `T.toOpenSet`. -/
@[expose] def SlabDualAdj (D : LineArrDCEL ℝ) (T : BowtieSlab ℝ) (f₁ f₂ : ℕ) : Prop :=
  f₁ < D.faces.size ∧ f₂ < D.faces.size ∧
  ∃ h ∈ D.faces[f₁]!, ∃ hTw, (D.hedges[h]!).twin = some hTw ∧ (D.hedges[hTw]!).face = f₂ ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ((1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt) ∈ T.toOpenSet

theorem slabOpen_convex {T : BowtieSlab ℝ} {p q : Pt} (hp : p ∈ T.toOpenSet)
    (hq : q ∈ T.toOpenSet) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • p + t • q) ∈ T.toOpenSet := by
  have h1t : 0 ≤ 1 - t := by linarith
  simp only [BowtieSlab.mem_toOpenSet_iff, inOpenSlab_iff, AffineData.eval_coords,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_, ?_⟩
  · have h1 := hp.1.1 a ha; have h2 := hq.1.1 a ha
    have hid : (1 - t) * p 0 + t * q 0 - a = (1 - t) * (p 0 - a) + t * (q 0 - a) := by ring
    by_cases ht : t = 0
    · subst ht; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (sub_pos.2 h2),
        mul_nonneg h1t (sub_pos.2 h1).le]
  · have h1 := hp.1.2 b hb; have h2 := hq.1.2 b hb
    have hid : b - ((1 - t) * p 0 + t * q 0) = (1 - t) * (b - p 0) + t * (b - q 0) := by ring
    by_cases ht : t = 0
    · subst ht; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (sub_pos.2 h2),
        mul_nonneg h1t (sub_pos.2 h1).le]
  · have hid : ((1 - t) * p 1 + t * q 1) -
        (T.lower.a * ((1 - t) * p 0 + t * q 0) + T.lower.b) =
        (1 - t) * (p 1 - (T.lower.a * p 0 + T.lower.b)) +
        t * (q 1 - (T.lower.a * q 0 + T.lower.b)) := by ring
    by_cases ht : t = 0
    · subst ht; linarith [hp.2.1]
    · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (sub_pos.2 hq.2.1),
        mul_nonneg h1t (sub_pos.2 hp.2.1).le]
  · have hid : (T.upper.a * ((1 - t) * p 0 + t * q 0) + T.upper.b) -
        ((1 - t) * p 1 + t * q 1) =
        (1 - t) * ((T.upper.a * p 0 + T.upper.b) - p 1) +
        t * ((T.upper.a * q 0 + T.upper.b) - q 1) := by ring
    by_cases ht : t = 0
    · subst ht; linarith [hp.2.2]
    · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (sub_pos.2 hq.2.2),
        mul_nonneg h1t (sub_pos.2 hp.2.2).le]

theorem slabOpen_ball {T : BowtieSlab ℝ} {q : Pt} (hq : q ∈ T.toOpenSet) :
    ∃ δ > 0, ∀ r : Pt, |r 0 - q 0| < δ → |r 1 - q 1| < δ → r ∈ T.toOpenSet := by
  have h1 : ∃ δ1 > 0, ∀ r : Pt, |r 0 - q 0| < δ1 → ∀ a, T.xLo = some a → a < r 0 := by
    cases hx : T.xLo with
    | none => exact ⟨1, zero_lt_one, fun _ _ _ h ↦ by cases h⟩
    | some a =>
      have ha := hq.1.1 a hx
      exact ⟨q 0 - a, by linarith, fun r hr a' ha' ↦ by cases ha'; linarith [(abs_lt.1 hr).1]⟩
  have h2 : ∃ δ2 > 0, ∀ r : Pt, |r 0 - q 0| < δ2 → ∀ b, T.xHi = some b → r 0 < b := by
    cases hx : T.xHi with
    | none => exact ⟨1, zero_lt_one, fun _ _ _ h ↦ by cases h⟩
    | some b =>
      have hb := hq.1.2 b hx
      exact ⟨b - q 0, by linarith, fun r hr b' hb' ↦ by cases hb'; linarith [(abs_lt.1 hr).2]⟩
  obtain ⟨δ1, hδ1, hlo⟩ := h1
  obtain ⟨δ2, hδ2, hhi⟩ := h2
  set ML := |T.lower.a| + 1
  set MU := |T.upper.a| + 1
  have hML : 0 < ML := by positivity
  have hMU : 0 < MU := by positivity
  set δ3 := (q 1 - T.lower.eval (q 0)) / (2 * ML)
  set δ4 := (T.upper.eval (q 0) - q 1) / (2 * MU)
  have hδ3 : 0 < δ3 := div_pos (sub_pos.2 hq.2.1) (mul_pos two_pos hML)
  have hδ4 : 0 < δ4 := div_pos (sub_pos.2 hq.2.2) (mul_pos two_pos hMU)
  refine ⟨min (min δ1 δ2) (min δ3 δ4), lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4), fun r hr0 hr1 ↦ ?_⟩
  have hr0_1 : |r 0 - q 0| < δ1 := lt_of_lt_of_le hr0 ((min_le_left _ _).trans (min_le_left _ _))
  have hr0_2 : |r 0 - q 0| < δ2 := lt_of_lt_of_le hr0 ((min_le_left _ _).trans (min_le_right _ _))
  have hr0_3 : |r 0 - q 0| < δ3 := lt_of_lt_of_le hr0 ((min_le_right _ _).trans (min_le_left _ _))
  have hr1_3 : |r 1 - q 1| < δ3 := lt_of_lt_of_le hr1 ((min_le_right _ _).trans (min_le_left _ _))
  have hr0_4 : |r 0 - q 0| < δ4 := lt_of_lt_of_le hr0 ((min_le_right _ _).trans (min_le_right _ _))
  have hr1_4 : |r 1 - q 1| < δ4 := lt_of_lt_of_le hr1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨hlo r hr0_1, hhi r hr0_2⟩, ?_, ?_⟩
  · have hdiff : |T.lower.eval (r 0) - T.lower.eval (q 0)| ≤ |T.lower.a| * |r 0 - q 0| := by
      simp only [AffineData.eval_coords, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]; exact le_rfl
    have hML_mul : ML * δ3 = (q 1 - T.lower.eval (q 0)) / 2 := by
      dsimp only [δ3]; field_simp [hML.ne']
    have hbound : |T.lower.a| * |r 0 - q 0| + |r 1 - q 1| < (q 1 - T.lower.eval (q 0)) / 2 := by
      have : |T.lower.a| * |r 0 - q 0| + |r 1 - q 1| < ML * δ3 := by
        dsimp only [ML]; nlinarith [abs_nonneg T.lower.a]
      linarith
    linarith [(abs_le.1 hdiff).2, neg_le_abs (r 1 - q 1), hq.2.1]
  · have hdiff : |T.upper.eval (r 0) - T.upper.eval (q 0)| ≤ |T.upper.a| * |r 0 - q 0| := by
      simp only [AffineData.eval_coords, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]; exact le_rfl
    have hMU_mul : MU * δ4 = (T.upper.eval (q 0) - q 1) / 2 := by
      dsimp only [δ4]; field_simp [hMU.ne']
    have hbound : |T.upper.a| * |r 0 - q 0| + |r 1 - q 1| < (T.upper.eval (q 0) - q 1) / 2 := by
      have : |T.upper.a| * |r 0 - q 0| + |r 1 - q 1| < MU * δ4 := by
        dsimp only [MU]; nlinarith [abs_nonneg T.upper.a]
      linarith
    linarith [(abs_le.1 hdiff).1, le_abs_self (r 1 - q 1), hq.2.2]

private theorem facet_pt_in_open_edge {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) {h : ℕ} (hh : h ∈ D.faces[f]!) {i : ℕ} (_hi : i < Ls.length)
    (hsu : (D.hedges[h]!).supp = .arrLine i) {r : Pt}
    (hr_on : (getLine Ls i).toLine2D.eval r = 0)
    (hr_fac : ∀ s : EdgeSupport, ValidSupport Ls.length s → s ≠ .arrLine i →
      lineSat (suppSign (faceSign f) s) (s.toLine Ls D.xm D.ym) r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = (1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt := by
  have hfv := hV.face_valid f hf
  set e := D.hedges[h]!
  have hg := hfv.edge_geom h hh
  have hO_on : (getLine Ls i).toLine2D.eval e.origPt = 0 := by
    have := hg.2.1; rw [hsu] at this; exact this
  have hD_on : (getLine Ls i).toLine2D.eval e.dstPt = 0 := by
    have := hg.2.2.1; rw [hsu] at this; exact this
  have hne_x : e.origX ≠ e.dstX := by
    intro heq; apply hg.1; apply pt_ext
    · simpa [HalfEdge.origPt_eq, HalfEdge.dstPt_eq] using heq
    · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero,
        mkPt_one] at hO_on hD_on ⊢
      rw [heq] at hO_on; linarith
  -- Show `r` is strictly between `e.origX` and `e.dstX` by `face_edge_ccw_closed` on the two
  -- adjacent edges of `f` at `e.origPt` and `e.dstPt`!
  obtain ⟨idx, hidx, hget_h⟩ := List.mem_iff_getElem.1 hh
  have hlen2 : 2 ≤ (D.faces[f]!).length := face_cyc_length_ge_two hfv
  have hr_cl : cellClosed Ls Ls.length D.xm D.ym (faceSign f) r := by
    intro s hs
    by_cases hsi : s = .arrLine i
    · subst hsi; simp [lineSatClosed_iff_eval, hr_on]
    · have := hr_fac s hs hsi; rw [lineSat_iff_eval] at this; rw [lineSatClosed_iff_eval]
      split_ifs at this ⊢ <;> linarith
  -- At `e.origPt` (resp. `e.dstPt`), the adjacent edge `hAdj` of `f` has `hAdj.supp ≠ .arrLine i`
  -- and passes through `e.origPt` (resp. `e.dstPt`), while `r` satisfies `hAdj.supp` strictly
  -- on the same side as `e.midPt`!
  have hmid_on : (getLine Ls i).toLine2D.eval e.midPt = 0 := by
    have hm : e.midPt = (1 - (1 / 2 : ℝ)) • e.origPt + (1 / 2 : ℝ) • e.dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hm, Line2D.eval_affine_comb, hO_on, hD_on]; ring
  have hsame_side : ∀ (v : Pt) (hAdj : ℕ), hAdj ∈ D.faces[f]! →
      (D.hedges[hAdj]!).supp ≠ .arrLine i →
      ((D.hedges[hAdj]!).supp.toLine Ls D.xm D.ym).eval v = 0 →
      (getLine Ls i).toLine2D.eval v = 0 →
      0 < (r 0 - v 0) * (e.midPt 0 - v 0) := by
    intro v hAdj hAdj_mem hsu_ne hv_adj hv_i
    set sA := (D.hedges[hAdj]!).supp
    have hsA_val : ValidSupport Ls.length sA := (hfv.supp_valid hAdj hAdj_mem).1
    have hsat_r := hr_fac sA hsA_val hsu_ne
    have hsat_m := hfv.edge_facet h hh sA hsA_val (hsu.symm ▸ hsu_ne)
    set ℓA := sA.toLine Ls D.xm D.ym
    have hev_lin : ∀ q : Pt, (getLine Ls i).toLine2D.eval q = 0 →
        ℓA.eval q = (ℓA.a + ℓA.b * (getLine Ls i).slope) * (q 0 - v 0) := by
      intro q hq
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hq hv_i
      simp only [Line2D.eval_coords] at hv_adj ⊢
      have hqy : q 1 - v 1 = (getLine Ls i).slope * (q 0 - v 0) := by linarith
      have : ℓA.a * q 0 + ℓA.b * q 1 - ℓA.c - (ℓA.a * v 0 + ℓA.b * v 1 - ℓA.c) =
          ℓA.a * (q 0 - v 0) + ℓA.b * (q 1 - v 1) := by ring
      rw [hv_adj, sub_zero, hqy] at this; linarith
    have hmul : 0 < ℓA.eval r * ℓA.eval e.midPt := by
      rw [lineSat_iff_eval] at hsat_r hsat_m; split_ifs at hsat_r hsat_m <;> nlinarith
    rw [hev_lin r hr_on, hev_lin e.midPt hmid_on] at hmul
    set c := ℓA.a + ℓA.b * (getLine Ls i).slope
    have hc2 : 0 < c ^ 2 :=
      sq_pos_of_ne_zero (by intro hc0; rw [hc0, zero_mul, zero_mul] at hmul; linarith)
    nlinarith
  -- Previous edge gives `hAdj` at `e.origPt`; next edge gives `hAdj` at `e.dstPt`.
  set pIdx := (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length
  have hpIdx : pIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
  set hPrev := (D.faces[f]!)[pIdx]
  have hPrev_mem : hPrev ∈ D.faces[f]! := List.getElem_mem hpIdx
  have hpStep : (pIdx + 1) % (D.faces[f]!).length = idx := by
    dsimp only [pIdx]
    by_cases hz : idx = 0
    · subst hz; rw [zero_add, Nat.mod_eq_of_lt (by omega : (D.faces[f]!).length - 1 < _),
        Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [show idx + (D.faces[f]!).length - 1 = (D.faces[f]!).length + (idx - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : idx - 1 < _),
        Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hidx]
  have hpNe : pIdx ≠ idx := by
    intro he; rw [he] at hpStep
    by_cases h1 : idx + 1 < (D.faces[f]!).length
    · rw [Nat.mod_eq_of_lt h1] at hpStep; omega
    · rw [show idx + 1 = (D.faces[f]!).length by omega, Nat.mod_self] at hpStep; omega
  have hpSu : (D.hedges[hPrev]!).supp ≠ .arrLine i := by
    intro h1
    have h2 : (D.hedges[(D.faces[f]!)[idx]]!).supp = .arrLine i := by rw [hget_h]; exact hsu
    exact hpNe ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1
      (by simp only [List.getElem_map]; exact h1.trans h2.symm :
        ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[pIdx]'(by simp [hpIdx]) =
        ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simp [hidx])))
  have hpDst : (D.hedges[hPrev]!).dstPt = e.origPt := by
    have hc := hfv.cyc_chain pIdx hpIdx
    rw [hpStep, getElem!_pos _ idx hidx, hget_h] at hc; exact hc
  set nIdx := (idx + 1) % (D.faces[f]!).length
  have hnIdx : nIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
  set hNext := (D.faces[f]!)[nIdx]
  have hNext_mem : hNext ∈ D.faces[f]! := List.getElem_mem hnIdx
  have hnNe : nIdx ≠ idx := by
    intro he; dsimp only [nIdx] at he
    by_cases h1 : idx + 1 < (D.faces[f]!).length
    · rw [Nat.mod_eq_of_lt h1] at he; omega
    · rw [show idx + 1 = (D.faces[f]!).length by omega, Nat.mod_self] at he; omega
  have hnSu : (D.hedges[hNext]!).supp ≠ .arrLine i := by
    intro h1
    have h2 : (D.hedges[(D.faces[f]!)[idx]]!).supp = .arrLine i := by rw [hget_h]; exact hsu
    exact hnNe ((List.Nodup.getElem_inj_iff hfv.supp_nodup).1
      (by simp only [List.getElem_map]; exact h1.trans h2.symm :
        ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[nIdx]'(by simp [hnIdx]) =
        ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simp [hidx])))
  have hnOrig : (D.hedges[hNext]!).origPt = e.dstPt := by
    have hc := hfv.cyc_chain idx hidx
    rw [getElem!_pos _ nIdx hnIdx, hget_h] at hc; exact hc.symm
  have hpos1 := hsame_side e.origPt hPrev hPrev_mem hpSu
    (hpDst ▸ (hfv.edge_geom hPrev hPrev_mem).2.2.1) hO_on
  have hpos2 := hsame_side e.dstPt hNext hNext_mem hnSu
    (hnOrig ▸ (hfv.edge_geom hNext hNext_mem).2.1) hD_on
  simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, HalfEdge.midPt_eq, mkPt_zero] at hpos1 hpos2
  set t : ℝ := (r 0 - e.origX) / (e.dstX - e.origX)
  have hdx : e.dstX - e.origX ≠ 0 := sub_ne_zero.2 hne_x.symm
  have ht0 : 0 < t := by
    dsimp only [t]
    rcases lt_or_gt_of_ne hne_x with hlt | hgt
    · exact div_pos (by nlinarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rcases lt_or_gt_of_ne hne_x with hlt | hgt
    · rw [div_lt_one (by linarith)]; nlinarith
    · rw [div_lt_one_of_neg (by linarith)]; nlinarith
  refine ⟨t, ht0, ht1, ?_⟩
  apply pt_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, HalfEdge.origPt_eq, HalfEdge.dstPt_eq,
    mkPt_zero, t]; field_simp [hdx]; ring
  · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
    Line2D.eval_coords, HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero,
      mkPt_one] at hr_on hO_on hD_on
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, HalfEdge.origPt_eq, HalfEdge.dstPt_eq,
      mkPt_one, t]; field_simp [hdx]
    have h1 : (getLine Ls i).slope * (r 0 - e.origX) = r 1 - e.origY := by linarith
    have h2 : (getLine Ls i).slope * (e.dstX - e.origX) = e.dstY - e.origY := by linarith
    have h3 : (r 1 - e.origY) * (e.dstX - e.origX) = (r 0 - e.origX) * (e.dstY - e.origY) := by
      rw [← h1, ← h2]; ring
    linarith

/-- **Open-Slab Dual Connectivity**: any two faces `f₁, f₂` of `D` whose open cells meet
`T.toOpenSet` are connected by a path of `SlabDualAdj D T` steps. -/
theorem slab_dual_connected {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    (T : BowtieSlab ℝ) {f₁ f₂ : ℕ} (hf₁ : f₁ < D.faces.size) (hf₂ : f₂ < D.faces.size)
    {p₁ p₂₀ : Pt} (hp₁T : p₁ ∈ T.toOpenSet) (hp₁ : cellOpen Ls Ls.length D.xm D.ym (faceSign f₁) p₁)
    (hp₂T : p₂₀ ∈ T.toOpenSet) (hp₂₀ : cellOpen Ls Ls.length D.xm D.ym (faceSign f₂) p₂₀) :
    Relation.ReflTransGen (SlabDualAdj D T) f₁ f₂ := by
  classical
  set m := Ls.length
  by_cases heq_f : f₁ = f₂
  · subst heq_f; exact .refl
  have hp_ne : p₁ ≠ p₂₀ := by
    rintro rfl
    obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f₁ f₂ hf₁ hf₂ heq_f
    have h1 := hp₁ (.arrLine i) hi; have h2 := hp₂₀ (.arrLine i) hi
    simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
          lineSat_iff_eval] at h1 h2
    cases hb1 : faceSign f₁ i <;> cases hb2 : faceSign f₂ i <;>
      simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h1 h2 hdiff
    · exact absurd rfl hdiff
    · linarith
    · linarith
    · exact absurd rfl hdiff
  -- Perturb `p₂₀` inside `T.toOpenSet ∩ cellOpen f₂` so `(p₁, p₂)` avoids all `O(m²)` vertices!
  have hex_p₂ : ∃ p₂ : Pt, p₂ ∈ T.toOpenSet ∧ cellOpen Ls m D.xm D.ym (faceSign f₂) p₂ ∧
      ∀ i j, i < m → j < m → i ≠ j → ∀ t : ℝ, 0 < t → t < 1 →
        ¬((getLine Ls i).toLine2D.eval ((1 - t) • p₁ + t • p₂) = 0 ∧
          (getLine Ls j).toLine2D.eval ((1 - t) • p₁ + t • p₂) = 0) := by
    obtain ⟨δT, hδT, hradT⟩ := slabOpen_ball hp₂T
    have hcell_ball : ∃ δC > 0, ∀ r : Pt, |r 0 - p₂₀ 0| < δC → |r 1 - p₂₀ 1| < δC →
        cellOpen Ls m D.xm D.ym (faceSign f₂) r := by
      have hqB := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂₀).1 hp₂₀).1
      set δB := min (min (p₂₀ 0 + D.xm) (D.xm - p₂₀ 0)) (min (p₂₀ 1 + D.ym) (D.ym - p₂₀ 1))
      have hδB : 0 < δB := lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (by linarith))
      have hlines : ∀ k ≤ m, ∃ δL > 0, ∀ r : Pt, |r 0 - p₂₀ 0| < δL → |r 1 - p₂₀ 1| < δL →
          ∀ i < k, lineSat (faceSign f₂ i) (getLine Ls i).toLine2D r := by
        intro k; induction k with
        | zero => intro _; exact ⟨1, zero_lt_one, fun _ _ _ _ hi ↦ by omega⟩
        | succ k ihk =>
          intro hkm
          obtain ⟨δ₁, hδ₁, hL₁⟩ := ihk (by omega)
          have hqk := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂₀).1 hp₂₀).2 k (by omega)
          set ℓ := getLine Ls k; set M := |ℓ.slope| + 2
          set δ₂ := |ℓ.toLine2D.eval p₂₀| / (2 * M)
          have hδ₂ : 0 < δ₂ :=
            div_pos (abs_pos.2 (by rw [lineSat_iff_eval] at hqk; split_ifs at hqk <;> linarith))
            (by positivity)
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr0 hr1 i hi ↦ ?_⟩
          by_cases hik : i < k
          · exact hL₁ r (lt_of_lt_of_le hr0 (min_le_left _ _))
              (lt_of_lt_of_le hr1 (min_le_left _ _)) i hik
          · have : i = k := by omega
            subst this
            have hdiff : ℓ.toLine2D.eval r - ℓ.toLine2D.eval p₂₀ =
                ℓ.slope * (r 0 - p₂₀ 0) - (r 1 - p₂₀ 1) := by
              simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                NonVerticalLine.toLine2D_c, Line2D.eval_coords]; ring
            have habs : |ℓ.toLine2D.eval r - ℓ.toLine2D.eval p₂₀| < |ℓ.toLine2D.eval p₂₀| := by
              rw [hdiff]
              have hM : 0 < M := by positivity
              have hpos_q : 0 < |ℓ.toLine2D.eval p₂₀| :=
                abs_pos.2 (by rw [lineSat_iff_eval] at hqk; split_ifs at hqk <;> linarith)
              have hr0' : |r 0 - p₂₀ 0| < δ₂ := lt_of_lt_of_le hr0 (min_le_right _ _)
              have hr1' : |r 1 - p₂₀ 1| < δ₂ := lt_of_lt_of_le hr1 (min_le_right _ _)
              calc |ℓ.slope * (r 0 - p₂₀ 0) - (r 1 - p₂₀ 1)|
                  ≤ |ℓ.slope * (r 0 - p₂₀ 0)| + |r 1 - p₂₀ 1| := abs_sub _ _
                _ = |ℓ.slope| * |r 0 - p₂₀ 0| + |r 1 - p₂₀ 1| := by rw [abs_mul]
                _ ≤ |ℓ.slope| * δ₂ + δ₂ := by nlinarith [abs_nonneg ℓ.slope]
                _ < M * δ₂ := by dsimp [M]; nlinarith
                _ = |ℓ.toLine2D.eval p₂₀| / 2 := by dsimp only [δ₂]; field_simp [hM.ne']
                _ < |ℓ.toLine2D.eval p₂₀| := by linarith
            rw [lineSat_iff_eval] at hqk ⊢; rcases abs_lt.1 habs with ⟨hl, hu⟩
            split_ifs at hqk ⊢
            · rw [abs_of_pos hqk] at hl; linarith
            · rw [abs_of_neg hqk] at hu; linarith
      obtain ⟨δL, hδL, hL⟩ := hlines m le_rfl
      refine ⟨min δB δL, lt_min hδB hδL, fun r hr0 hr1 ↦ ?_⟩
      rw [cellOpen_iff]
      have h0b := abs_lt.1 (lt_of_lt_of_le hr0 (min_le_left _ _))
      have h1b := abs_lt.1 (lt_of_lt_of_le hr1 (min_le_left _ _))
      have hb1 : δB ≤ p₂₀ 0 + D.xm := (min_le_left _ _).trans (min_le_left _ _)
      have hb2 : δB ≤ D.xm - p₂₀ 0 := (min_le_left _ _).trans (min_le_right _ _)
      have hb3 : δB ≤ p₂₀ 1 + D.ym := (min_le_right _ _).trans (min_le_left _ _)
      have hb4 : δB ≤ D.ym - p₂₀ 1 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun i hi ↦ hL r (lt_of_lt_of_le hr0 (min_le_right _ _))
          (lt_of_lt_of_le hr1 (min_le_right _ _)) i hi⟩
    obtain ⟨δC, hδC, hradC⟩ := hcell_ball
    set δ := min δT δC
    have hδ : 0 < δ := lt_min hδT hδC
    let u : Pt := if p₁ 1 ≠ p₂₀ 1 then mkPt 1 0 else mkPt 0 1
    let badFor : ℕ → ℕ → List ℝ := fun i j ↦
      let ℓ₁ := getLine Ls i; let ℓ₂ := getLine Ls j
      if ℓ₁.slope = ℓ₂.slope then [] else
        let vx := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
        let vy := ℓ₁.eval vx
        let denom := (vx - p₁ 0) * u 1 - (vy - p₁ 1) * u 0
        if denom = 0 then [] else
          [-((vx - p₁ 0) * (p₂₀ 1 - p₁ 1) - (vy - p₁ 1) * (p₂₀ 0 - p₁ 0)) / denom]
    let bad : List ℝ := (List.range m).flatMap fun i ↦ (List.range m).flatMap fun j ↦ badFor i j
    have hex_s : ∃ s : ℝ, |s| < δ ∧ s ∉ bad := by
      let g : Fin (bad.length + 1) → ℝ := fun k ↦ δ / ((k.val : ℝ) + 2)
      have hg_inj : Function.Injective g := fun a b hab ↦ by
        have ha : (0 : ℝ) < (a.val : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (b.val : ℝ) + 2 := by positivity
        have h1 : (a.val : ℝ) = (b.val : ℝ) := by
          have := (div_eq_div_iff ha.ne' hb.ne').1 hab; nlinarith
        exact Fin.ext (by exact_mod_cast h1)
      have hex_k : ∃ k : Fin (bad.length + 1), g k ∉ bad := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ.image g) ⊆ bad.toFinset := fun x hx ↦ by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx; exact List.mem_toFinset.2 (hall k)
        have hc1 : (Finset.univ.image g).card = bad.length + 1 := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
        have hc2 : bad.toFinset.card ≤ bad.length := List.toFinset_card_le bad
        have hc3 := Finset.card_le_card hsub; omega
      obtain ⟨k, hk⟩ := hex_k
      have hkpos : (0 : ℝ) < (k.val : ℝ) + 2 := by positivity
      exact ⟨g k, by rw [abs_of_pos (div_pos hδ hkpos)]; exact (div_lt_iff₀ hkpos).2 (by nlinarith),
        hk⟩
    obtain ⟨s, hs_abs, hs_not⟩ := hex_s
    have hr0 : |(p₂₀ + s • u) 0 - p₂₀ 0| < δ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      have hu0 : |u 0| ≤ 1 := by dsimp only [u]; split_ifs <;> simp
      rw [abs_mul]; nlinarith [abs_nonneg s]
    have hr1 : |(p₂₀ + s • u) 1 - p₂₀ 1| < δ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      have hu1 : |u 1| ≤ 1 := by dsimp only [u]; split_ifs <;> simp
      rw [abs_mul]; nlinarith [abs_nonneg s]
    refine ⟨p₂₀ + s • u,
      hradT _ (lt_of_lt_of_le hr0 (min_le_left _ _)) (lt_of_lt_of_le hr1 (min_le_left _ _)),
      hradC _ (lt_of_lt_of_le hr0 (min_le_right _ _)) (lt_of_lt_of_le hr1 (min_le_right _ _)),
      fun i j hi hj hne t ht0 ht1 ⟨he1, he2⟩ ↦ ?_⟩
    set ℓ₁ := getLine Ls i; set ℓ₂ := getLine Ls j
    set r := (1 - t) • p₁ + t • (p₂₀ + s • u)
    have hsl : ℓ₁.slope ≠ ℓ₂.slope := by
      intro hseq; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1 he2
      rw [hseq] at he1
      have hleq : ℓ₁ = ℓ₂ := NonVerticalLine.ext hseq (by linarith)
      dsimp only [ℓ₁, ℓ₂] at hleq
      rw [getLine_eq_getElem hi, getLine_eq_getElem hj] at hleq
      exact hne ((List.Nodup.getElem_inj_iff hV.hnodup).1 hleq)
    have hsub : ℓ₁.slope - ℓ₂.slope ≠ 0 := sub_ne_zero.2 hsl
    set vx := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
    set vy := ℓ₁.eval vx
    have hrx : r 0 = vx := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at he1 he2
      dsimp only [vx]; field_simp [hsub]; linarith
    have hry : r 1 = vy := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at he1
      simp only [vy, NonVerticalLine.eval_coords, ← hrx]; linarith
    have hdet0 : (vx - p₁ 0) * ((p₂₀ 1 + s * u 1) - p₁ 1) -
        (vy - p₁ 1) * ((p₂₀ 0 + s * u 0) - p₁ 0) = 0 := by
      have hx_eq : vx - p₁ 0 = t * (p₂₀ 0 + s * u 0 - p₁ 0) := by
        rw [← hrx]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hy_eq : vy - p₁ 1 = t * (p₂₀ 1 + s * u 1 - p₁ 1) := by
        rw [← hry]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hx_eq, hy_eq]; ring
    set denom := (vx - p₁ 0) * u 1 - (vy - p₁ 1) * u 0
    have hdenom : denom ≠ 0 := by
      intro hd0; dsimp only [denom, u] at hd0
      split_ifs at hd0 with hp1
      · simp only [mkPt_zero, mkPt_one, mul_zero, mul_one, zero_sub, neg_eq_zero] at hd0
        have hu1 : u 1 = 0 := by simp [u, hp1]
        have hry' : vy = (1 - t) * p₁ 1 + t * p₂₀ 1 := by
          rw [← hry]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1]; ring
        have : t * (p₂₀ 1 - p₁ 1) = 0 := by linarith
        exact hp1 (by nlinarith)
      · push Not at hp1
        simp only [mkPt_zero, mkPt_one, mul_zero, mul_one, sub_zero] at hd0
        have hp0 : p₁ 0 ≠ p₂₀ 0 := fun h ↦ hp_ne (pt_ext h hp1)
        have hu0 : u 0 = 0 := by simp [u, hp1]
        have hrx' : vx = (1 - t) * p₁ 0 + t * p₂₀ 0 := by
          rw [← hrx]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0]; ring
        have : t * (p₂₀ 0 - p₁ 0) = 0 := by linarith
        exact hp0 (by nlinarith)
    have hs_eq : s = -((vx - p₁ 0) * (p₂₀ 1 - p₁ 1) - (vy - p₁ 1) * (p₂₀ 0 - p₁ 0)) / denom := by
      field_simp [hdenom]; dsimp only [denom]; linarith
    apply hs_not
    refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ?_⟩⟩
    dsimp only [badFor]
    have hsl' : (getLine Ls i).slope ≠ (getLine Ls j).slope := hsl
    have hd' : (vx - p₁ 0) * u 1 - (vy - p₁ 1) * u 0 ≠ 0 := hdenom
    dsimp only [ℓ₁, ℓ₂, vx, vy, denom] at hd' hs_eq
    simp only [hsl', ↓reduceIte, hd', List.mem_singleton]
    exact hs_eq
  obtain ⟨p₂, hp₂T, hp₂, havoid⟩ := hex_p₂
  suffices hstep : ∀ (d : ℕ) (fCur : ℕ) (hfCur : fCur < D.faces.size) (pCur : Pt),
      pCur ∈ T.toOpenSet → cellOpen Ls m D.xm D.ym (faceSign fCur) pCur →
      (∀ i j, i < m → j < m → i ≠ j → ∀ t : ℝ, 0 < t → t < 1 →
        ¬((getLine Ls i).toLine2D.eval ((1 - t) • pCur + t • p₂) = 0 ∧
          (getLine Ls j).toLine2D.eval ((1 - t) • pCur + t • p₂) = 0)) →
      ((Finset.range m).filter fun i ↦ faceSign fCur i ≠ faceSign f₂ i).card = d →
      Relation.ReflTransGen (SlabDualAdj D T) fCur f₂ by
    exact hstep _ f₁ hf₁ p₁ hp₁T hp₁ havoid rfl
  intro d
  induction d with
  | zero =>
    intro fCur hfCur _ _ _ _ hcard
    have heq : fCur = f₂ := by
      by_contra hne
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint fCur f₂ hfCur hf₂ hne
      have hpos : 0 < ((Finset.range m).filter fun i ↦ faceSign fCur i ≠ faceSign f₂ i).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hdiff⟩⟩
      omega
    subst heq; exact .refl
  | succ d ih =>
    intro fCur hfCur pCur hpCurT hpCur havCur hcard
    set S := (Finset.range m).filter fun i ↦ faceSign fCur i ≠ faceSign f₂ i
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    let cParam : ℕ → ℝ := fun i ↦
      let e1 := (getLine Ls i).toLine2D.eval pCur
      let e2 := (getLine Ls i).toLine2D.eval p₂
      e1 / (e1 - e2)
    have hcP : ∀ i ∈ S, 0 < cParam i ∧ cParam i < 1 ∧
        (getLine Ls i).toLine2D.eval ((1 - cParam i) • pCur + cParam i • p₂) = 0 := by
      intro i hiS
      have hi : i < m := Finset.mem_range.1 (Finset.mem_filter.1 hiS).1
      have hdiff : faceSign fCur i ≠ faceSign f₂ i := (Finset.mem_filter.1 hiS).2
      have h1 := hpCur (.arrLine i) hi; have h2 := hp₂ (.arrLine i) hi
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at h1 h2
      dsimp only [cParam]
      cases hb1 : faceSign fCur i <;> cases hb2 : faceSign f₂ i <;>
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h1 h2 hdiff
      · exact absurd rfl hdiff
      · have hd : (getLine Ls i).toLine2D.eval pCur - (getLine Ls i).toLine2D.eval p₂ < 0 := by
          linarith
        refine ⟨div_pos_of_neg_of_neg h1 hd, (div_lt_one_of_neg hd).2 (by linarith), ?_⟩
        rw [Line2D.eval_affine_comb]; have hne := hd.ne; field_simp; ring
      · have hd : 0 < (getLine Ls i).toLine2D.eval pCur - (getLine Ls i).toLine2D.eval p₂ := by
          linarith
        refine ⟨div_pos h1 hd, (div_lt_one hd).2 (by linarith), ?_⟩
        rw [Line2D.eval_affine_comb]; field_simp [hd.ne']; ring
      · exact absurd rfl hdiff
    obtain ⟨iMin, hiMinS, hiMin_le⟩ := Finset.exists_min_image S cParam hSne
    have hiMin : iMin < m := Finset.mem_range.1 (Finset.mem_filter.1 hiMinS).1
    obtain ⟨ht0, ht1, ht_eq⟩ := hcP iMin hiMinS
    set t := cParam iMin
    set r := (1 - t) • pCur + t • p₂
    have hrT : r ∈ T.toOpenSet := slabOpen_convex hpCurT hp₂T ht0.le ht1.le
    have hr_fac : ∀ s : EdgeSupport, ValidSupport m s → s ≠ .arrLine iMin →
        lineSat (suppSign (faceSign fCur) s) (s.toLine Ls D.xm D.ym) r := by
      intro s hs hne_s
      cases s with
      | boxLeft =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂).1 hp₂).1.1
        simp only [suppSign_boxLeft, EdgeSupport.toLine_boxLeft, lineSat_iff_eval,
          Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                Line2D.eval_coords, ↓reduceIte, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  one_mul, zero_mul, add_zero]
        nlinarith
      | boxRight =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂).1 hp₂).1.2.1
        simp only [suppSign_boxRight, EdgeSupport.toLine_boxRight,
            lineSat_iff_eval, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                Line2D.eval_coords, Bool.false_eq_true, ↓reduceIte, r, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]
        nlinarith
      | boxBottom =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.2.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂).1 hp₂).1.2.2.1
        simp only [suppSign_boxBottom, EdgeSupport.toLine_boxBottom, lineSat_iff_eval,
          Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c,
                Line2D.eval_coords, ↓reduceIte, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  one_mul, zero_mul, zero_add]
        nlinarith
      | boxTop =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.2.2
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂).1 hp₂).1.2.2.2
        simp only [suppSign_boxTop,
          EdgeSupport.toLine_boxTop, lineSat_iff_eval, Line2D.horizontal_a, Line2D.horizontal_b,
            Line2D.horizontal_c,
                Line2D.eval_coords, Bool.false_eq_true, ↓reduceIte, r, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul, one_mul, zero_mul, zero_add]
        nlinarith
      | arrLine j =>
        have hj : j < m := hs
        have hjne : j ≠ iMin := fun h ↦ hne_s (by rw [h])
        have h1 := hpCur (.arrLine j) hj; have h2 := hp₂ (.arrLine j) hj
        simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine] at h1 h2 ⊢
        by_cases hjS : j ∈ S
        · obtain ⟨ht'0, _, ht'_eq⟩ := hcP j hjS
          have hlt : t < cParam j := lt_of_le_of_ne (hiMin_le j hjS) fun heq ↦
            havCur j iMin hj hiMin hjne t ht0 ht1 ⟨by simpa [r, heq] using ht'_eq, ht_eq⟩
          have hev : (getLine Ls j).toLine2D.eval r =
              (1 - t / cParam j) * (getLine Ls j).toLine2D.eval pCur := by
            rw [Line2D.eval_affine_comb]; rw [Line2D.eval_affine_comb] at ht'_eq
            field_simp [ht'0.ne']; nlinarith
          have hfrac : 0 < 1 - t / cParam j := by rw [sub_pos, div_lt_one ht'0]; exact hlt
          rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at h1
          split_ifs at h1 ⊢
          · exact mul_pos hfrac h1
          · exact mul_neg_of_pos_of_neg hfrac h1
        · have hsame : faceSign fCur j = faceSign f₂ j := by
            by_contra hne; exact hjS (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hne⟩)
          rw [← hsame] at h2
          rw [lineSat_iff_eval, Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1 h2
          split_ifs at h1 h2 ⊢ <;> nlinarith
    obtain ⟨h, hh_mem, hh_supp⟩ := (hV.face_valid fCur hfCur).facet_covered (.arrLine iMin) hiMin
      ⟨r, ht_eq, hr_fac⟩
    obtain ⟨sE, hsE0, hsE1, hr_edge⟩ :=
      facet_pt_in_open_edge hV hfCur hh_mem hiMin hh_supp ht_eq hr_fac
    have hts := hV.twin_symm fCur hfCur h hh_mem
    rw [hh_supp] at hts
    obtain ⟨h', htw', _, hf'_lt, hh'_mem, _, _, _, hsupp', hsign', _, hother⟩ := hts
    set f' := (D.hedges[h']!).face
    have hadj : SlabDualAdj D T fCur f' :=
      ⟨hfCur, hf'_lt, h, hh_mem, h', htw', rfl, sE, hsE0, hsE1, hr_edge ▸ hrT⟩
    have hflip : faceSign f' iMin = !(faceSign fCur iMin) := by
      have h1 := ((hV.face_valid fCur hfCur).supp_valid h hh_mem).2
      have h2 := ((hV.face_valid f' hf'_lt).supp_valid h' hh'_mem).2
      rw [hh_supp] at h1; rw [hsupp', hsign'] at h2
      simp only [suppSign_arrLine] at h1 h2; rw [← h2, ← h1]
    have hex_t' : ∃ t' : ℝ, t < t' ∧ t' < 1 ∧ ∀ j ∈ S, j ≠ iMin → t' < cParam j := by
      have haux : ∀ L : List ℕ, (∀ j ∈ L, j ∈ S ∧ j ≠ iMin) →
          ∃ t' : ℝ, t < t' ∧ t' < 1 ∧ ∀ j ∈ L, t' < cParam j := by
        intro L; induction L with
        | nil => intro _; exact ⟨(t + 1) / 2, by linarith, by linarith, fun _ h ↦ by cases h⟩
        | cons j js ihL =>
          intro hL
          obtain ⟨t₁, ht1a, ht1b, hjs⟩ := ihL fun x hx ↦ hL x (List.mem_cons_of_mem j hx)
          obtain ⟨hjS, hjne⟩ := hL j List.mem_cons_self
          have hlt_j : t < cParam j := lt_of_le_of_ne (hiMin_le j hjS) fun heq ↦
            havCur j iMin (Finset.mem_range.1 (Finset.mem_filter.1 hjS).1) hiMin hjne t ht0 ht1
              ⟨by simpa [r, heq] using (hcP j hjS).2.2, ht_eq⟩
          refine ⟨(t + min t₁ (cParam j)) / 2, by linarith [lt_min ht1a hlt_j],
            by linarith [min_le_left t₁ (cParam j)], fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with hxj | hm
          · rw [hxj]; linarith [min_le_right t₁ (cParam j), lt_min ht1a hlt_j]
          · linarith [min_le_left t₁ (cParam j), hjs x hm]
      obtain ⟨t', ht'1, ht'2, hall⟩ := haux (S.erase iMin).toList fun j hj ↦ by
        have hm := Finset.mem_toList.1 hj
        exact ⟨(Finset.mem_erase.1 hm).2, (Finset.mem_erase.1 hm).1⟩
      exact ⟨t', ht'1, ht'2, fun j hj hne ↦ hall j (Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hne,
        hj⟩))⟩
    obtain ⟨t', ht'1, ht'2, ht'all⟩ := hex_t'
    set p' := (1 - t') • pCur + t' • p₂
    have hp'T : p' ∈ T.toOpenSet := slabOpen_convex hpCurT hp₂T (by linarith) ht'2.le
    have hp'_open : cellOpen Ls m D.xm D.ym (faceSign f') p' := by
      rw [cellOpen_iff]
      have h1B := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1
      have h2B := ((cellOpen_iff Ls m D.xm D.ym (faceSign f₂) p₂).1 hp₂).1
      have h1t' : 0 < 1 - t' := by linarith
      have ht'0 : 0 < t' := by linarith
      have hBx1 : -D.xm < p'.ofLp 0 := by
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [mul_lt_mul_of_pos_left h1B.1 h1t', mul_lt_mul_of_pos_left h2B.1 ht'0]
      have hBx2 : p'.ofLp 0 < D.xm := by
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [mul_lt_mul_of_pos_left h1B.2.1 h1t', mul_lt_mul_of_pos_left h2B.2.1 ht'0]
      have hBy1 : -D.ym < p'.ofLp 1 := by
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [mul_lt_mul_of_pos_left h1B.2.2.1 h1t', mul_lt_mul_of_pos_left h2B.2.2.1 ht'0]
      have hBy2 : p'.ofLp 1 < D.ym := by
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [mul_lt_mul_of_pos_left h1B.2.2.2 h1t', mul_lt_mul_of_pos_left h2B.2.2.2 ht'0]
      refine ⟨⟨hBx1, hBx2, hBy1, hBy2⟩, fun j hj ↦ ?_⟩
      by_cases hji : j = iMin
      · rw [hji]
        have hdiff : faceSign fCur iMin ≠ faceSign f₂ iMin := (Finset.mem_filter.1 hiMinS).2
        have hfs : faceSign f' iMin = faceSign f₂ iMin := by
          rw [hflip]
          revert hdiff; cases faceSign fCur iMin <;> cases faceSign f₂ iMin <;> decide
        rw [hfs]
        have hev : (getLine Ls iMin).toLine2D.eval p' =
            ((t' - t) / (1 - t)) * (getLine Ls iMin).toLine2D.eval p₂ := by
          rw [Line2D.eval_affine_comb]; rw [Line2D.eval_affine_comb] at ht_eq
          have h1t : 1 - t ≠ 0 := by linarith
          set e1 := (getLine Ls iMin).toLine2D.eval pCur
          set e2 := (getLine Ls iMin).toLine2D.eval p₂
          have hlin : (1 - t) * e1 = -t * e2 := by linarith
          have hmul : ((1 - t') * e1 + t' * e2) * (1 - t) = (t' - t) * e2 := by
            calc ((1 - t') * e1 + t' * e2) * (1 - t)
                = (1 - t') * ((1 - t) * e1) + t' * (1 - t) * e2 := by ring
              _ = (1 - t') * (-t * e2) + t' * (1 - t) * e2 := by rw [hlin]
              _ = (t' - t) * e2 := by ring
          have hdiv : ((t' - t) / (1 - t)) * (1 - t) = t' - t := div_mul_cancel₀ _ h1t
          exact mul_right_cancel₀ h1t (by
            rw [hmul, mul_assoc, mul_comm e2 (1 - t), ← mul_assoc, hdiv])
        have hpos : 0 < (t' - t) / (1 - t) := div_pos (by linarith) (by linarith)
        have h2 := hp₂ (.arrLine iMin) hiMin
        simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
              lineSat_iff_eval] at h2 ⊢
        rw [hev]
        cases hb2 : faceSign f₂ iMin
        · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          exact mul_neg_of_pos_of_neg hpos h2
        · simp only [hb2, ↓reduceIte] at h2 ⊢
          exact mul_pos hpos h2
      · have hsame : faceSign f' j = faceSign fCur j := hother j hj hji
        rw [hsame]
        have h1 := hpCur (.arrLine j) hj; have h2 := hp₂ (.arrLine j) hj
        simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine] at h1 h2
        by_cases hjS : j ∈ S
        · obtain ⟨ht'0, _, ht'_eq⟩ := hcP j hjS
          have hlt := ht'all j hjS hji
          set cj := cParam j
          have hev : (getLine Ls j).toLine2D.eval p' =
              (1 - t' / cj) * (getLine Ls j).toLine2D.eval pCur := by
            rw [Line2D.eval_affine_comb]; rw [Line2D.eval_affine_comb] at ht'_eq
            set e1 := (getLine Ls j).toLine2D.eval pCur
            set e2 := (getLine Ls j).toLine2D.eval p₂
            have hlin : cj * e2 = -(1 - cj) * e1 := by linarith
            have hdiv : (1 - t' / cj) * cj = cj - t' := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ ht'0.ne']
            have hmul : ((1 - t') * e1 + t' * e2) * cj = (cj - t') * e1 := by
              calc ((1 - t') * e1 + t' * e2) * cj
                  = (1 - t') * cj * e1 + t' * (cj * e2) := by ring
                _ = (1 - t') * cj * e1 + t' * (-(1 - cj) * e1) := by rw [hlin]
                _ = (cj - t') * e1 := by ring
            exact mul_right_cancel₀ ht'0.ne'
              (by rw [hmul, mul_assoc, mul_comm e1 cj, ← mul_assoc, hdiv])
          have hfrac : 0 < 1 - t' / cj := by rw [sub_pos, div_lt_one ht'0]; exact hlt
          rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at h1
          cases hbj : faceSign fCur j
          · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            exact mul_neg_of_pos_of_neg hfrac h1
          · simp only [hbj, ↓reduceIte] at h1 ⊢
            exact mul_pos hfrac h1
        · have h2eq : faceSign fCur j = faceSign f₂ j := by
            by_contra hne; exact hjS (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hne⟩)
          rw [← h2eq] at h2
          rw [lineSat_iff_eval, Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1 h2
          cases hbj : faceSign fCur j
          · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
            exact add_neg (mul_neg_of_pos_of_neg h1t' h1) (mul_neg_of_pos_of_neg ht'0 h2)
          · simp only [hbj, ↓reduceIte] at h1 h2 ⊢
            exact add_pos (mul_pos h1t' h1) (mul_pos ht'0 h2)
    have hav' : ∀ i j, i < m → j < m → i ≠ j → ∀ s : ℝ, 0 < s → s < 1 →
        ¬((getLine Ls i).toLine2D.eval ((1 - s) • p' + s • p₂) = 0 ∧
          (getLine Ls j).toLine2D.eval ((1 - s) • p' + s • p₂) = 0) := by
      intro i j hi hj hne s hs0 hs1 ⟨he1, he2⟩
      set u := t' + s * (1 - t')
      have hcomb : (1 - s) • p' + s • p₂ = (1 - u) • pCur + u • p₂ := by
        apply pt_ext <;> simp only [p', u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [hcomb] at he1 he2
      have hu0 : 0 < u := add_pos (by linarith) (mul_pos hs0 (by linarith))
      have hu1 : u < 1 := by
        have h1u : 1 - u = (1 - s) * (1 - t') := by dsimp only [u]; ring
        have hp : 0 < (1 - s) * (1 - t') := mul_pos (by linarith) (by linarith)
        linarith
      exact havCur i j hi hj hne u hu0 hu1 ⟨he1, he2⟩
    have hcard' : ((Finset.range m).filter fun j ↦ faceSign f' j ≠ faceSign f₂ j).card = d := by
      have hS' : ((Finset.range m).filter fun j ↦ faceSign f' j ≠ faceSign f₂ j) =
        S.erase iMin := by
        ext j; simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hne⟩
          have hji : j ≠ iMin := by
            rintro rfl
            have hdiff := (Finset.mem_filter.1 hiMinS).2
            rw [hflip] at hne
            revert hdiff hne; cases faceSign fCur j <;> cases faceSign f₂ j <;> decide
          have hsame : faceSign f' j = faceSign fCur j := hother j hj hji
          exact ⟨hji, hj, hsame ▸ hne⟩
        · rintro ⟨hji, hj, hne⟩
          have hsame : faceSign f' j = faceSign fCur j := hother j hj hji
          exact ⟨hj, hsame.symm ▸ hne⟩
      rw [hS', Finset.card_erase_of_mem hiMinS]; omega
    exact .head hadj (ih f' hf'_lt p' hp'T hp'_open hav' hcard')

end Papers.arxiv_2604_23330

end
