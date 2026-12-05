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

public import Papers.arxiv_2604_23330.SlabFun
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(n log n)` Bowtie Intersection via Sorted Linear Slabs

This module formalizes the Edelsbrunner–Maurer–Preparata–Rosenberg–Welzl–Wood (1982)
`O(n log n)` intersection algorithm for a pure bowtie arrangement, outputting both a sorted list
of at most `16 * n + 8` vertical slabs (`bowtieSlabsM`, reused in Section 4.3 `AlgoParameterized`)
and an exact `PlanarRegionData` (`bowtieIntersectionM`, reused in Section 4.1 `AlgoNoAllSlopes`).

## Main definitions

* `BowtieSlab`: a vertical slab `[xLo, xHi]` bounded below by `lower` and above by `upper`.
* `bowtieSlabsM`: `O(n log n)` exact slab decomposition of the lower/upper envelopes of `n` bowties.
* `bowtieIntersectionM`: `O(n log n)` exact intersection of `n` bowties as `PlanarRegionData`.

## Main results

* `eval_bowtieSlabsM`: exact closed-slab agreement and `≤ 16 * n + 8` slab count.
* `eval_bowtieIntersectionM`: exact point-set equality `output.toSet = ⋂ d ∈ B, d.toSet`.
* `countQueries_bowtieSlabsM_le`, `countQueries_bowtieIntersectionM_le`: `O(n log n)` query bounds.
-/

namespace Papers.arxiv_2604_23330

open Cslib.FreeM

public section

/-! ### Vertical bowtie slabs and closed-interval continuity upgrade -/

/-- A vertical slab `[xLo, xHi]` bounded below by `lower(x)` and above by `upper(x)`. -/
structure BowtieSlab (R : Type) where
  /-- Left x-boundary (`none` represents `-∞`). -/
  xLo : Option R
  /-- Right x-boundary (`none` represents `+∞`). -/
  xHi : Option R
  /-- Lower affine boundary function on the slab. -/
  lower : AffineData R
  /-- Upper affine boundary function on the slab. -/
  upper : AffineData R

/-- Exact closed point set of a `BowtieSlab ℝ`:
`{(x, y) | x ∈ [xLo, xHi], lower(x) ≤ y ≤ upper(x)}`. -/
@[expose] def BowtieSlab.toSet (s : BowtieSlab ℝ) : Set Pt :=
  {p : Pt | InClosedSlab s.xLo s.xHi (p 0) ∧
    s.lower.eval (p 0) ≤ p 1 ∧ p 1 ≤ s.upper.eval (p 0)}

theorem BowtieSlab.mem_toSet_iff {s : BowtieSlab ℝ} {p : Pt} :
    p ∈ s.toSet ↔
      InClosedSlab s.xLo s.xHi (p 0) ∧
      s.lower.eval (p 0) ≤ p 1 ∧ p 1 ≤ s.upper.eval (p 0) := Iff.rfl

/-- Validity of a sorted vertical slab list representing continuous envelopes `L, U : ℝ → ℝ`
on `[xLo, +∞)`. -/
@[expose] def ValidBowtieSlabs (L U : ℝ → ℝ) : Option ℝ → List (BowtieSlab ℝ) → Prop
  | _, [] => False
  | xLo, [s] =>
    s.xLo = xLo ∧ s.xHi = none ∧
      ∀ x, InClosedSlab xLo none x → s.lower.eval x = L x ∧ s.upper.eval x = U x
  | xLo, s :: t :: rest =>
    ∃ b : ℝ, s.xLo = xLo ∧ s.xHi = some b ∧ OptLt xLo (some b) ∧
      (∀ x, InClosedSlab xLo (some b) x → s.lower.eval x = L x ∧ s.upper.eval x = U x) ∧
      ValidBowtieSlabs L U (some b) (t :: rest)

private theorem continuous_eq_on_closedSlab {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {xLo xHi : Option ℝ} (hlt : OptLt xLo xHi)
    (heq : ∀ x, InOpenSlab xLo xHi x → f x = g x) :
    ∀ x, InClosedSlab xLo xHi x → f x = g x := by
  have hcl : IsClosed {x : ℝ | f x = g x} := isClosed_eq hf hg
  intro x hx
  have hmem : x ∈ closure {y : ℝ | InOpenSlab xLo xHi y} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    cases xLo with
    | none =>
      cases xHi with
      | none => exact ⟨x, by simp [inOpenSlab_iff], by simp [hε]⟩
      | some b =>
        refine ⟨x - ε / 2, ?_, ?_⟩
        · have hxb := hx.2 b rfl
          exact ⟨fun _ h ↦ (by cases h), fun b' hb' ↦ by cases hb'; linarith⟩
        · rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith
    | some a =>
      cases xHi with
      | none =>
        refine ⟨x + ε / 2, ?_, ?_⟩
        · have hax := hx.1 a rfl
          exact ⟨fun a' ha' ↦ (by cases ha'; linarith), fun _ h ↦ (by cases h)⟩
        · rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith
      | some b =>
        rw [optLt_some_some] at hlt
        have hax := hx.1 a rfl
        have hxb := hx.2 b rfl
        let δ := min (ε / 2) ((b - a) / 4)
        have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
        by_cases hmid : x ≤ (a + b) / 2
        · refine ⟨x + δ, ?_, ?_⟩
          · have hδ2 : δ ≤ (b - a) / 4 := min_le_right _ _
            exact ⟨fun a' ha' ↦ (by cases ha'; linarith), fun b' hb' ↦ (by cases hb'; linarith)⟩
          · rw [Real.dist_eq, show x - (x + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
            exact (min_le_left _ _).trans_lt (by linarith)
        · refine ⟨x - δ, ?_, ?_⟩
          · have hδ2 : δ ≤ (b - a) / 4 := min_le_right _ _
            exact ⟨fun a' ha' ↦ (by cases ha'; linarith), fun b' hb' ↦ (by cases hb'; linarith)⟩
          · rw [Real.dist_eq, show x - (x - δ) = δ by ring, abs_of_pos hδ]
            exact (min_le_left _ _).trans_lt (by linarith)
  exact (hcl.closure_subset_iff.2 (fun y hy ↦ heq y hy)) hmem

private def overlaySlabsM {R : Type} (zero : R) (xLo : Option R) :
    List (SlabFun R) → List (SlabFun R) → GeomM R (List (BowtieSlab R))
  | [], _ => pure []
  | _, [] => pure []
  | p :: ps, q :: qs => do
    let _ ← gTick
    let fL := p.fn.getD ⟨zero, zero⟩
    let fU := q.fn.getD ⟨zero, zero⟩
    match p.xHi, q.xHi with
    | none, none => pure [⟨xLo, none, fL, fU⟩]
    | some xp, none =>
      let rest ← overlaySlabsM zero (some xp) ps (q :: qs)
      pure (⟨xLo, some xp, fL, fU⟩ :: rest)
    | none, some xq =>
      let rest ← overlaySlabsM zero (some xq) (p :: ps) qs
      pure (⟨xLo, some xq, fL, fU⟩ :: rest)
    | some xp, some xq =>
      let ltPQ ← gLt xp xq
      if ltPQ then
        let rest ← overlaySlabsM zero (some xp) ps (q :: qs)
        pure (⟨xLo, some xp, fL, fU⟩ :: rest)
      else
        let eqPQ ← gEq xp xq
        if eqPQ then
          let rest ← overlaySlabsM zero (some xp) ps qs
          pure (⟨xLo, some xp, fL, fU⟩ :: rest)
        else
          let rest ← overlaySlabsM zero (some xq) (p :: ps) qs
          pure (⟨xLo, some xq, fL, fU⟩ :: rest)
termination_by EL EU => EL.length + EU.length

private theorem countQueries_overlaySlabsM_le (zero : ℝ) (xLo : Option ℝ)
    (EL EU : List (SlabFun ℝ)) :
    (overlaySlabsM zero xLo EL EU).countQueries realGeomOracle ≤ 3 * (EL.length + EU.length) := by
  induction hn : EL.length + EU.length using Nat.strong_induction_on generalizing xLo EL EU with
  | _ n ih =>
    subst hn
    cases EL with
    | nil => simp [overlaySlabsM]
    | cons p ps =>
      cases EU with
      | nil => simp [overlaySlabsM]
      | cons q qs =>
        rw [overlaySlabsM]
        simp only [countQueries_bind, countQueries_gTick, List.length_cons]
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none => dsimp only; simp only [countQueries_pure]; omega
          | some xq =>
            dsimp only; simp only [countQueries_bind, countQueries_pure]
            have := ih _ (by simp) (some xq) (p :: ps) qs rfl
            simp only [List.length_cons] at this; omega
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only; simp only [countQueries_bind, countQueries_pure]
            have := ih _ (by simp) (some xp) ps (q :: qs) rfl
            simp only [List.length_cons] at this; omega
          | some xq =>
            dsimp only; simp only [countQueries_bind, countQueries_gLt]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]
              simp only [↓reduceIte, countQueries_bind, countQueries_pure]
              have := ih _ (by simp) (some xp) ps (q :: qs) rfl
              simp only [List.length_cons] at this; omega
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_gEq]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]
                simp only [↓reduceIte, countQueries_bind, countQueries_pure]
                have := ih _ (by simp; omega) (some xp) ps qs rfl; omega
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, countQueries_bind, countQueries_pure]
                have := ih _ (by simp) (some xq) (p :: ps) qs rfl
                simp only [List.length_cons] at this; omega

private theorem length_overlaySlabsM_le (zero : ℝ) (xLo : Option ℝ)
    (EL EU : List (SlabFun ℝ)) :
    ((overlaySlabsM zero xLo EL EU).eval realGeomOracle).length ≤ EL.length + EU.length := by
  induction hn : EL.length + EU.length using Nat.strong_induction_on generalizing xLo EL EU with
  | _ n ih =>
    subst hn
    cases EL with
    | nil => simp [overlaySlabsM]
    | cons p ps =>
      cases EU with
      | nil => simp [overlaySlabsM]
      | cons q qs =>
        rw [overlaySlabsM]
        simp only [eval_bind, List.length_cons]
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none => dsimp only; simp only [eval_pure, List.length_singleton]; omega
          | some xq =>
            dsimp only; simp only [eval_bind, eval_pure, List.length_cons]
            have := ih _ (by simp) (some xq) (p :: ps) qs rfl
            simp only [List.length_cons] at this; omega
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only; simp only [eval_bind, eval_pure, List.length_cons]
            have := ih _ (by simp) (some xp) ps (q :: qs) rfl
            simp only [List.length_cons] at this; omega
          | some xq =>
            dsimp only; simp only [eval_bind]
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]
              simp only [↓reduceIte, eval_bind, eval_pure, List.length_cons]
              have := ih _ (by simp) (some xp) ps (q :: qs) rfl
              simp only [List.length_cons] at this; omega
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]
                simp only [↓reduceIte, eval_bind, eval_pure, List.length_cons]
                have := ih _ (by simp; omega) (some xp) ps qs rfl; omega
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure, List.length_cons]
                have := ih _ (by simp) (some xq) (p :: ps) qs rfl
                simp only [List.length_cons] at this; omega

private theorem eval_overlaySlabsM_valid {L U : ℝ → ℝ} (hL : Continuous L) (hU : Continuous U)
    (zero : ℝ) (xLo : Option ℝ) (EL EU : List (SlabFun ℝ))
    (hVL : ValidSlabFun (fun x ↦ ((L x : ℝ) : WithTop ℝ)) xLo EL)
    (hVU : ValidSlabFun (fun x ↦ ((U x : ℝ) : WithTop ℝ)) xLo EU) :
    ValidBowtieSlabs L U xLo ((overlaySlabsM zero xLo EL EU).eval realGeomOracle) := by
  have upgrade : ∀ (lo hi : Option ℝ) (oL oU : Option (AffineData ℝ)),
      OptLt lo hi →
      (∀ x, InOpenSlab lo hi x → optAffineEval oL x = ((L x : ℝ) : WithTop ℝ)) →
      (∀ x, InOpenSlab lo hi x → optAffineEval oU x = ((U x : ℝ) : WithTop ℝ)) →
      ∀ x, InClosedSlab lo hi x →
        (oL.getD ⟨zero, zero⟩).eval x = L x ∧ (oU.getD ⟨zero, zero⟩).eval x = U x := by
    intro lo hi oL oU hlt heL heU
    obtain ⟨x₀, hx₀⟩ := exists_inOpenSlab hlt
    have hoL : ∃ fL, oL = some fL := by
      cases ho : oL with
      | none => exact absurd (ho ▸ heL x₀ hx₀) WithTop.top_ne_coe
      | some fL => exact ⟨fL, rfl⟩
    have hoU : ∃ fU, oU = some fU := by
      cases ho : oU with
      | none => exact absurd (ho ▸ heU x₀ hx₀) WithTop.top_ne_coe
      | some fU => exact ⟨fU, rfl⟩
    obtain ⟨fL, rfl⟩ := hoL
    obtain ⟨fU, rfl⟩ := hoU
    simp only [Option.getD_some]
    have hcontL : Continuous fL.eval := (continuous_const.mul continuous_id).add continuous_const
    have hcontU : Continuous fU.eval := (continuous_const.mul continuous_id).add continuous_const
    have h1 := continuous_eq_on_closedSlab hcontL hL hlt (fun x hx ↦
      WithTop.coe_eq_coe.1 (heL x hx))
    have h2 := continuous_eq_on_closedSlab hcontU hU hlt (fun x hx ↦
      WithTop.coe_eq_coe.1 (heU x hx))
    exact fun x hx ↦ ⟨h1 x hx, h2 x hx⟩
  have prependSlab : ∀ (lo : Option ℝ) (b : ℝ) (fL fU : AffineData ℝ) (rest : List (BowtieSlab ℝ)),
      OptLt lo (some b) →
      (∀ x, InClosedSlab lo (some b) x → fL.eval x = L x ∧ fU.eval x = U x) →
      ValidBowtieSlabs L U (some b) rest →
      ValidBowtieSlabs L U lo (⟨lo, some b, fL, fU⟩ :: rest) := by
    intro lo b fL fU rest hlt hag hr
    cases rest with
    | nil => exact False.elim hr
    | cons t ts => exact ⟨b, rfl, rfl, hlt, hag, hr⟩
  induction hn : EL.length + EU.length using Nat.strong_induction_on generalizing xLo EL EU with
  | _ n ih =>
    subst hn
    cases EL with
    | nil => exact False.elim hVL
    | cons p ps =>
      cases EU with
      | nil => exact False.elim hVU
      | cons q qs =>
        rw [overlaySlabsM]
        simp only [eval_bind]
        obtain ⟨hps, hlt1, hev1⟩ := validSlabFun_head hVL
        obtain ⟨hqs, hlt2, hev2⟩ := validSlabFun_head hVU
        cases hp : p.xHi with
        | none =>
          cases hq : q.xHi with
          | none =>
            dsimp only; simp only [eval_pure]
            exact ⟨rfl, rfl, upgrade xLo none p.fn q.fn (by cases xLo <;> trivial)
              (hp ▸ hev1) (hq ▸ hev2)⟩
          | some xq =>
            dsimp only; simp only [eval_bind, eval_pure]
            have hqs_ne : qs ≠ [] := fun h ↦ by rw [hqs.1 h] at hq; cases hq
            rcases qs with _ | ⟨q', qs'⟩; · exact absurd rfl hqs_ne
            have hlt_xq := hlt2 xq hq
            have htail1 := validSlabFun_restrict_some hVL
              (fun a ha ↦ by rw [ha] at hlt_xq; exact le_of_lt hlt_xq)
              (fun b hb ↦ by rw [hp] at hb; cases hb)
            have htail2 := validSlabFun_tail hq hVU
            exact prependSlab xLo xq _ _ _ hlt_xq
              (upgrade xLo (some xq) p.fn q.fn hlt_xq
                (fun x hx ↦ (hp ▸ hev1) x ⟨hx.1, fun _ h ↦ by cases h⟩) (hq ▸ hev2))
              (ih _ (by simp) (some xq) (p :: ps) (q' :: qs') htail1 htail2 rfl)
        | some xp =>
          cases hq : q.xHi with
          | none =>
            dsimp only; simp only [eval_bind, eval_pure]
            have hps_ne : ps ≠ [] := fun h ↦ by rw [hps.1 h] at hp; cases hp
            rcases ps with _ | ⟨p', ps'⟩; · exact absurd rfl hps_ne
            have hlt_xp := hlt1 xp hp
            have htail1 := validSlabFun_tail hp hVL
            have htail2 := validSlabFun_restrict_some hVU
              (fun a ha ↦ by rw [ha] at hlt_xp; exact le_of_lt hlt_xp)
              (fun b hb ↦ by rw [hq] at hb; cases hb)
            exact prependSlab xLo xp _ _ _ hlt_xp
              (upgrade xLo (some xp) p.fn q.fn hlt_xp
                (hp ▸ hev1) (fun x hx ↦ (hq ▸ hev2) x ⟨hx.1, fun _ h ↦ by cases h⟩))
              (ih _ (by simp) (some xp) (p' :: ps') (q :: qs) htail1 htail2 rfl)
          | some xq =>
            dsimp only; simp only [eval_bind]
            have hps_ne : ps ≠ [] := fun h ↦ by rw [hps.1 h] at hp; cases hp
            have hqs_ne : qs ≠ [] := fun h ↦ by rw [hqs.1 h] at hq; cases hq
            rcases ps with _ | ⟨p', ps'⟩; · exact absurd rfl hps_ne
            rcases qs with _ | ⟨q', qs'⟩; · exact absurd rfl hqs_ne
            by_cases hlt : xp < xq
            · rw [(eval_gLt_eq_true _ _).2 hlt]; simp only [↓reduceIte, eval_bind, eval_pure]
              have hlt_xp := hlt1 xp hp
              have htail1 := validSlabFun_tail hp hVL
              have htail2 := validSlabFun_restrict_some hVU
                (fun a ha ↦ by rw [ha] at hlt_xp; exact le_of_lt hlt_xp)
                (fun b hb ↦ by rw [hq] at hb; cases hb; exact hlt)
              exact prependSlab xLo xp _ _ _ hlt_xp
                (upgrade xLo (some xp) p.fn q.fn hlt_xp (hp ▸ hev1)
                  (fun x hx ↦ (hq ▸ hev2) x
                    ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xp rfl).trans hlt⟩))
                (ih _ (by simp) (some xp) (p' :: ps') (q :: q' :: qs') htail1 htail2 rfl)
            · rw [(eval_gLt_eq_false _ _).2 hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
              by_cases heq : xp = xq
              · rw [(eval_gEq_eq_true _ _).2 heq]; simp only [↓reduceIte, eval_bind, eval_pure]
                have hlt_xp := hlt1 xp hp
                have htail1 := validSlabFun_tail hp hVL
                have htail2 := validSlabFun_tail (heq ▸ hq) hVU
                exact prependSlab xLo xp _ _ _ hlt_xp
                  (upgrade xLo (some xp) p.fn q.fn hlt_xp (hp ▸ hev1) ((heq ▸ hq) ▸ hev2))
                  (ih _ (by simp; omega) (some xp) (p' :: ps') (q' :: qs') htail1 htail2 rfl)
              · rw [(eval_gEq_eq_false _ _).2 heq]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure]
                have hgt : xq < xp := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
                have hlt_xq := hlt2 xq hq
                have htail1 := validSlabFun_restrict_some hVL
                  (fun a ha ↦ by rw [ha] at hlt_xq; exact le_of_lt hlt_xq)
                  (fun b hb ↦ by rw [hp] at hb; cases hb; exact hgt)
                have htail2 := validSlabFun_tail hq hVU
                exact prependSlab xLo xq _ _ _ hlt_xq
                  (upgrade xLo (some xq) p.fn q.fn hlt_xq
                    (fun x hx ↦ (hp ▸ hev1) x
                      ⟨hx.1, fun b hb ↦ by cases hb; exact (hx.2 xq rfl).trans hgt⟩)
                    (hq ▸ hev2))
                  (ih _ (by simp) (some xq) (p :: p' :: ps') (q' :: qs') htail1 htail2 rfl)

/-! ### Bowtie envelope functions and `bowtieSlabsM` -/

/-- Exact upper envelope `min_{d ∈ B} d.upperVal x` of a nonempty list of bowties `B`. -/
noncomputable def bowtieUpperEnv : List DoubleWedge → ℝ → ℝ
  | [], _ => 0
  | [d], x => d.upperVal x
  | d :: d' :: ds, x => min (d.upperVal x) (bowtieUpperEnv (d' :: ds) x)

/-- Exact lower envelope `max_{d ∈ B} d.lowerVal x` of a nonempty list of bowties `B`. -/
noncomputable def bowtieLowerEnv : List DoubleWedge → ℝ → ℝ
  | [], _ => 0
  | [d], x => d.lowerVal x
  | d :: d' :: ds, x => max (d.lowerVal x) (bowtieLowerEnv (d' :: ds) x)

private theorem continuous_bowtieUpperEnv (B : List DoubleWedge) :
    Continuous (bowtieUpperEnv B) := by
  induction B with
  | nil => exact continuous_const
  | cons d ds ih =>
    cases ds with
    | nil =>
      have h1 : Continuous (fun x ↦ d.line₁.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      have h2 : Continuous (fun x ↦ d.line₂.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      exact h1.max h2
    | cons d' ds' =>
      have h1 : Continuous (fun x ↦ d.line₁.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      have h2 : Continuous (fun x ↦ d.line₂.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      exact (h1.max h2).min ih

private theorem continuous_bowtieLowerEnv (B : List DoubleWedge) :
    Continuous (bowtieLowerEnv B) := by
  induction B with
  | nil => exact continuous_const
  | cons d ds ih =>
    cases ds with
    | nil =>
      have h1 : Continuous (fun x ↦ d.line₁.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      have h2 : Continuous (fun x ↦ d.line₂.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      exact h1.min h2
    | cons d' ds' =>
      have h1 : Continuous (fun x ↦ d.line₁.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      have h2 : Continuous (fun x ↦ d.line₂.eval x) :=
        (continuous_const.mul continuous_id).add continuous_const
      exact (h1.min h2).max ih

theorem mem_iInter_bowties_iff {B : List DoubleWedge} (hne : B ≠ [])
    (hbow : ∀ d ∈ B, d.kind = .bowtie) (p : Pt) :
    (∀ d ∈ B, p ∈ d.toSet) ↔
      bowtieLowerEnv B (p 0) ≤ p 1 ∧ p 1 ≤ bowtieUpperEnv B (p 0) := by
  induction B with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
    cases ds with
    | nil =>
      simp only [List.mem_singleton, forall_eq, bowtieLowerEnv, bowtieUpperEnv]
      exact d.mem_toSet_bowtie_iff (hbow d List.mem_cons_self) p
    | cons d' ds' =>
      have h1 := d.mem_toSet_bowtie_iff (hbow d List.mem_cons_self) p
      have h2 := ih (List.cons_ne_nil _ _) (fun w hw ↦ hbow w (List.mem_cons_of_mem d hw))
      simp only [List.mem_cons, forall_eq_or_imp, bowtieLowerEnv, bowtieUpperEnv, max_le_iff,
        le_min_iff] at h2 ⊢
      rw [h1, h2]
      tauto

/-- Split each bowtie into its four left-infinite ray contributions:
`(raysUL, raysURRef, raysLL, raysLRRef)` with sequential IDs starting at `idx`. -/
private def buildBowtieRaysAuxM {R : Type} :
    ℕ → List (DoubleWedgeData R) →
      GeomM R (List (LeftRay R) × List (LeftRay R) × List (LeftRay R) × List (LeftRay R))
  | _, [] => pure ([], [], [], [])
  | idx, d :: ds => do
    let _ ← gTick
    let num ← gSub d.b₂ d.b₁
    let den ← gSub d.a₁ d.a₂
    let xd ← gDiv num den
    let nxd ← gNeg xd
    let lt12 ← gLt d.a₁ d.a₂
    let loA := if lt12 then d.a₁ else d.a₂
    let loB := if lt12 then d.b₁ else d.b₂
    let hiA := if lt12 then d.a₂ else d.a₁
    let hiB := if lt12 then d.b₂ else d.b₁
    let nHiA ← gNeg hiA
    let nHiB ← gNeg hiB
    let nLoB ← gNeg loB
    let rUL : LeftRay R := ⟨idx, loA, loB, xd⟩
    let rUR : LeftRay R := ⟨idx, nHiA, hiB, nxd⟩
    let rLL : LeftRay R := ⟨idx, nHiA, nHiB, xd⟩
    let rLR : LeftRay R := ⟨idx, loA, nLoB, nxd⟩
    let (uL, uR, lL, lR) ← buildBowtieRaysAuxM (idx + 1) ds
    pure (rUL :: uL, rUR :: uR, rLL :: lL, rLR :: lR)

private theorem countQueries_buildBowtieRaysAuxM_le (idx : ℕ) (B : List (DoubleWedgeData ℝ)) :
    (buildBowtieRaysAuxM idx B).countQueries realGeomOracle ≤ 9 * B.length := by
  induction B generalizing idx with
  | nil => simp [buildBowtieRaysAuxM]
  | cons d ds ih =>
    simp only [buildBowtieRaysAuxM, countQueries_bind, countQueries_gTick, countQueries_gSub,
      countQueries_gDiv, countQueries_gNeg, countQueries_gLt, countQueries_pure, List.length_cons]
    have := ih (idx + 1)
    omega

private theorem eval_buildBowtieRaysAuxM_spec (idx : ℕ) (B : List DoubleWedge) :
    let res := (buildBowtieRaysAuxM idx (B.map (·.toData))).eval realGeomOracle
    res.1.length = B.length ∧ res.2.1.length = B.length ∧
    res.2.2.1.length = B.length ∧ res.2.2.2.length = B.length ∧
    res.1.map (·.id) = List.range' idx B.length ∧
    res.2.1.map (·.id) = List.range' idx B.length ∧
    res.2.2.1.map (·.id) = List.range' idx B.length ∧
    res.2.2.2.map (·.id) = List.range' idx B.length ∧
    (B ≠ [] → ∀ x : ℝ,
      min (raysMin res.1 x) (raysMin res.2.1 (-x)) = ((bowtieUpperEnv B x : ℝ) : WithTop ℝ) ∧
      min (raysMin res.2.2.1 x) (raysMin res.2.2.2 (-x)) =
        ((-bowtieLowerEnv B x : ℝ) : WithTop ℝ)) := by
  induction B generalizing idx with
  | nil =>
    simp [buildBowtieRaysAuxM]
  | cons d ds ih =>
    obtain ⟨hL1, hL2, hL3, hL4, hI1, hI2, hI3, hI4, hEnv⟩ := ih (idx + 1)
    rcases hres : (buildBowtieRaysAuxM (idx + 1) (ds.map (·.toData))).eval realGeomOracle with
      ⟨uL, uR, lL, lR⟩
    rw [hres] at hL1 hL2 hL3 hL4 hI1 hI2 hI3 hI4 hEnv
    dsimp only at hL1 hL2 hL3 hL4 hI1 hI2 hI3 hI4 hEnv
    simp only [List.map_cons, buildBowtieRaysAuxM, eval_bind, eval_gSub,
      eval_gDiv, eval_gNeg, eval_pure, hres, List.length_cons, List.range'_succ,
      DoubleWedge.toData_a₁, DoubleWedge.toData_b₁, DoubleWedge.toData_a₂,
      DoubleWedge.toData_b₂]
    refine ⟨by omega, by omega, by omega, by omega, by rw [hI1], by rw [hI2], by rw [hI3],
      by rw [hI4], fun _ x ↦ ?_⟩
    set xd : ℝ := (d.line₂.intercept - d.line₁.intercept) / (d.line₁.slope - d.line₂.slope)
    have hden : d.line₁.slope - d.line₂.slope ≠ 0 := sub_ne_zero.2 d.hslope
    have hcross : d.line₁.slope * xd + d.line₁.intercept =
        d.line₂.slope * xd + d.line₂.intercept := by
      have : (d.line₁.slope - d.line₂.slope) * xd = d.line₂.intercept - d.line₁.intercept :=
        mul_div_cancel₀ _ hden
      linarith
    have hlt_eq : (gLt d.line₁.slope d.line₂.slope).eval realGeomOracle =
        decide (d.line₁.slope < d.line₂.slope) := by
      by_cases h : d.line₁.slope < d.line₂.slope
      · simp [(eval_gLt_eq_true _ _).2 h, h]
      · simp [(eval_gLt_eq_false _ _).2 h, h]
    have hsingle :
        let lt12 := (gLt d.line₁.slope d.line₂.slope).eval realGeomOracle
        let loA := if lt12 then d.line₁.slope else d.line₂.slope
        let loB := if lt12 then d.line₁.intercept else d.line₂.intercept
        let hiA := if lt12 then d.line₂.slope else d.line₁.slope
        let hiB := if lt12 then d.line₂.intercept else d.line₁.intercept
        min (LeftRay.eval ⟨idx, loA, loB, xd⟩ x) (LeftRay.eval ⟨idx, -hiA, hiB, -xd⟩ (-x)) =
          ((d.upperVal x : ℝ) : WithTop ℝ) ∧
        min (LeftRay.eval ⟨idx, -hiA, -hiB, xd⟩ x) (LeftRay.eval ⟨idx, loA, -loB, -xd⟩ (-x)) =
          ((-d.lowerVal x : ℝ) : WithTop ℝ) := by
      dsimp only
      rw [hlt_eq]
      simp only [LeftRay.eval_eq, DoubleWedge.upperVal_eq_max, DoubleWedge.lowerVal_eq_min,
        NonVerticalLine.eval_coords, neg_le_neg_iff]
      by_cases hlt : d.line₁.slope < d.line₂.slope
      · simp only [hlt, decide_true, ↓reduceIte]
        by_cases hx : x ≤ xd
        · by_cases hxd : xd ≤ x
          · have hxeq : x = xd := le_antisymm hx hxd
            subst hxeq
            simp only [le_refl, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_eq_coe]
            constructor
            · rw [max_eq_left hcross.ge, min_eq_left (by linarith)]
            · rw [min_eq_left hcross.le, min_eq_left (by linarith)]; linarith
          · simp only [hx, hxd, ↓reduceIte, min_eq_left le_top, WithTop.coe_eq_coe]
            have hle : d.line₂.slope * x + d.line₂.intercept ≤
                d.line₁.slope * x + d.line₁.intercept := by nlinarith
            exact ⟨(max_eq_left hle).symm, by rw [min_eq_right hle]; ring⟩
        · have hxd : xd ≤ x := le_of_not_ge hx
          simp only [hx, hxd, ↓reduceIte, min_eq_right le_top, WithTop.coe_eq_coe]
          have hle : d.line₁.slope * x + d.line₁.intercept ≤
              d.line₂.slope * x + d.line₂.intercept := by nlinarith
          exact ⟨by rw [max_eq_right hle]; ring, by rw [min_eq_left hle]; ring⟩
      · have hgt : d.line₂.slope < d.line₁.slope :=
          lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm d.hslope)
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hx : x ≤ xd
        · by_cases hxd : xd ≤ x
          · have hxeq : x = xd := le_antisymm hx hxd
            subst hxeq
            simp only [le_refl, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_eq_coe]
            constructor
            · rw [max_eq_right hcross.le, min_eq_left (by linarith)]
            · rw [min_eq_right hcross.ge, min_eq_left (by linarith)]; linarith
          · simp only [hx, hxd, ↓reduceIte, min_eq_left le_top, WithTop.coe_eq_coe]
            have hle : d.line₁.slope * x + d.line₁.intercept ≤
                d.line₂.slope * x + d.line₂.intercept := by nlinarith
            exact ⟨(max_eq_right hle).symm, by rw [min_eq_left hle]; ring⟩
        · have hxd : xd ≤ x := le_of_not_ge hx
          simp only [hx, hxd, ↓reduceIte, min_eq_right le_top, WithTop.coe_eq_coe]
          have hle : d.line₂.slope * x + d.line₂.intercept ≤
              d.line₁.slope * x + d.line₁.intercept := by nlinarith
          exact ⟨by rw [max_eq_left hle]; ring, by rw [min_eq_right hle]; ring⟩
    cases ds with
    | nil =>
      simp only [List.map_nil, buildBowtieRaysAuxM, eval_pure, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
      simp only [raysMin_cons, raysMin_nil, min_eq_left le_top, bowtieUpperEnv, bowtieLowerEnv]
      exact hsingle
    | cons d' ds' =>
      obtain ⟨hUrest, hLrest⟩ := hEnv (List.cons_ne_nil _ _) x
      dsimp only at hsingle
      simp only [raysMin_cons, bowtieUpperEnv, bowtieLowerEnv]
      have hrearr : ∀ a b c e : WithTop ℝ,
          min (min a b) (min c e) = min (min a c) (min b e) := by
        intro a b c e; ac_rfl
      constructor
      · rw [hrearr]
        exact (congrArg₂ min hsingle.1 hUrest).trans (WithTop.coe_min _ _).symm
      · rw [hrearr]
        exact (congrArg₂ min hsingle.2 hLrest).trans
          ((WithTop.coe_min _ _).symm.trans (congrArg _ (min_neg_neg _ _)))

/-- Compute the sorted vertical slab decomposition of a nonempty bowtie arrangement in
`O(n log n)` geometric operations. Returns `[]` on empty input. -/
def bowtieSlabsM {R : Type} (B : List (DoubleWedgeData R)) : GeomM R (List (BowtieSlab R)) :=
  match B with
  | [] => pure []
  | _ :: _ => do
    let z ← gConst 0
    let (rUL, rUR, rLL, rLR) ← buildBowtieRaysAuxM 0 B
    let eUL ← lowerEnvLeftRaysM rUL
    let eUR ← lowerEnvLeftRaysM rUR
    let eLL ← lowerEnvLeftRaysM rLL
    let eLR ← lowerEnvLeftRaysM rLR
    let sUR ← reflectSlabFunsM (envToSlabFuns eUR)
    let sLR ← reflectSlabFunsM (envToSlabFuns eLR)
    let sU ← minSlabFunsAuxM none (envToSlabFuns eUL) sUR
    let sNegL ← minSlabFunsAuxM none (envToSlabFuns eLL) sLR
    let sL ← negSlabFunsM sNegL
    overlaySlabsM z none sL sU

private def loHalfPlaneM {R : Type} (mone z : R) : Option R → GeomM R (List (HalfPlaneData R))
  | none => pure []
  | some a => do let na ← gNeg a; pure [⟨mone, z, na⟩]

/-- Convert one `BowtieSlab R` into `≤ 4` half-planes representing the exact closed slab. -/
def bowtieSlabToConvexM {R : Type} (s : BowtieSlab R) : GeomM R (ConvexRegionData R) := do
  let one ← gConst 1
  let mone ← gNeg one
  let z ← gConst 0
  let nUa ← gNeg s.upper.a
  let nLb ← gNeg s.lower.b
  let hU : HalfPlaneData R := ⟨nUa, one, s.upper.b⟩
  let hL : HalfPlaneData R := ⟨s.lower.a, mone, nLb⟩
  let loList ← loHalfPlaneM mone z s.xLo
  let hiList := match s.xHi with
    | none => []
    | some b => [⟨one, z, b⟩]
  pure (loList ++ hiList ++ [hU, hL])

private theorem eval_bowtieSlabToConvexM (s : BowtieSlab ℝ) :
    ((bowtieSlabToConvexM s).eval realGeomOracle).toSet = s.toSet ∧
    ((bowtieSlabToConvexM s).eval realGeomOracle).length ≤ 4 := by
  have hlen : ((bowtieSlabToConvexM s).eval realGeomOracle).length ≤ 4 := by
    simp only [bowtieSlabToConvexM, eval_bind, eval_gConst, eval_gNeg, eval_pure]
    cases s.xLo <;> cases s.xHi <;> simp [loHalfPlaneM]
  refine ⟨?_, hlen⟩
  ext p
  simp only [bowtieSlabToConvexM, eval_bind, eval_gConst, Rat.cast_one, Rat.cast_zero, eval_gNeg,
    eval_pure, BowtieSlab.toSet, inClosedSlab_iff, AffineData.eval_coords, Set.mem_ofPred_eq]
  cases s.xLo with
  | none =>
    cases s.xHi with
    | none =>
      simp only [loHalfPlaneM, eval_pure, List.nil_append, mem_convexRegionData_toSet,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩, by linarith, by linarith⟩
      · rintro ⟨-, h1, h2⟩; exact ⟨by linarith, by linarith⟩
    | some b =>
      simp only [loHalfPlaneM, eval_pure, List.nil_append, List.cons_append,
        mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      constructor
      · rintro ⟨hb, h1, h2⟩
        exact ⟨⟨fun _ h ↦ (by cases h), fun b' hb' ↦ (by cases hb'; linarith)⟩,
          by linarith, by linarith⟩
      · rintro ⟨⟨-, hb⟩, h1, h2⟩; have := hb b rfl; exact ⟨by linarith, by linarith, by linarith⟩
  | some a =>
    cases s.xHi with
    | none =>
      simp only [loHalfPlaneM, eval_bind, eval_gNeg, eval_pure, List.append_nil, List.cons_append,
        List.nil_append, mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨ha, h1, h2⟩
        exact ⟨⟨fun a' ha' ↦ (by cases ha'; linarith), fun _ h ↦ (by cases h)⟩,
          by linarith, by linarith⟩
      · rintro ⟨⟨ha, -⟩, h1, h2⟩; have := ha a rfl; exact ⟨by linarith, by linarith, by linarith⟩
    | some b =>
      simp only [loHalfPlaneM, eval_bind, eval_gNeg, eval_pure, List.cons_append, List.nil_append,
        mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      constructor
      · rintro ⟨ha, hb, h1, h2⟩
        exact ⟨⟨fun a' ha' ↦ (by cases ha'; linarith), fun b' hb' ↦ (by cases hb'; linarith)⟩,
          by linarith, by linarith⟩
      · rintro ⟨⟨ha, hb⟩, h1, h2⟩
        have := ha a rfl; have := hb b rfl
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem countQueries_bowtieSlabToConvexM_le (s : BowtieSlab ℝ) :
    (bowtieSlabToConvexM s).countQueries realGeomOracle ≤ 6 := by
  simp only [bowtieSlabToConvexM, countQueries_bind, countQueries_gConst, countQueries_gNeg]
  cases s.xLo <;> simp [loHalfPlaneM]

private def bowtieSlabsToRegionM {R : Type} :
    List (BowtieSlab R) → GeomM R (PlanarRegionData R)
  | [] => pure []
  | s :: ss => do
    let _ ← gTick
    let c ← bowtieSlabToConvexM s
    let rest ← bowtieSlabsToRegionM ss
    pure (c :: rest)

private theorem eval_bowtieSlabsToRegionM (slabs : List (BowtieSlab ℝ)) :
    ((bowtieSlabsToRegionM slabs).eval realGeomOracle).toSet = (⋃ s ∈ slabs, s.toSet) ∧
    (∀ P ∈ (bowtieSlabsToRegionM slabs).eval realGeomOracle, P.length ≤ 4) ∧
    ((bowtieSlabsToRegionM slabs).eval realGeomOracle).length = slabs.length := by
  induction slabs with
  | nil =>
    refine ⟨?_, by simp [bowtieSlabsToRegionM], by simp [bowtieSlabsToRegionM]⟩
    ext p; simp [bowtieSlabsToRegionM]
  | cons s ss ih =>
    obtain ⟨hset, hlen4, hlen⟩ := ih
    obtain ⟨hs_set, hs_len⟩ := eval_bowtieSlabToConvexM s
    simp only [bowtieSlabsToRegionM, eval_bind, eval_pure, List.length_cons, hlen]
    refine ⟨?_, ?_, trivial⟩
    · ext p
      simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp, Set.mem_iUnion,
        exists_prop]
      have htail : (∃ P ∈ (bowtieSlabsToRegionM ss).eval realGeomOracle, p ∈ P.toSet) ↔
          ∃ t ∈ ss, p ∈ t.toSet := by
        have := congrArg (p ∈ ·) hset
        exact eq_iff_iff.1 (by simpa only [mem_planarRegionData_toSet, Set.mem_iUnion,
          exists_prop] using this)
      rw [hs_set, htail]
    · intro P hP
      rcases List.mem_cons.1 hP with rfl | hP'
      · exact hs_len
      · exact hlen4 P hP'

private theorem countQueries_bowtieSlabsToRegionM_le (slabs : List (BowtieSlab ℝ)) :
    (bowtieSlabsToRegionM slabs).countQueries realGeomOracle ≤ 7 * slabs.length := by
  induction slabs with
  | nil => simp [bowtieSlabsToRegionM]
  | cons s ss ih =>
    simp only [bowtieSlabsToRegionM, countQueries_bind, countQueries_gTick, countQueries_pure,
      List.length_cons]
    have := countQueries_bowtieSlabToConvexM_le s
    omega

/-- `O(n log n)` exact intersection algorithm for a pure bowtie arrangement. -/
def bowtieIntersectionM {R : Type} (B : List (DoubleWedgeData R)) : GeomM R (PlanarRegionData R) :=
  match B with
  | [] => pure [[]]
  | _ :: _ => do
    let slabs ← bowtieSlabsM B
    bowtieSlabsToRegionM slabs

/-! ### Correctness and `O(n log n)` complexity of `bowtieSlabsM` and `bowtieIntersectionM` -/

theorem validBowtieSlabs_iUnion_eq {L U : ℝ → ℝ} {xLo : Option ℝ} {slabs : List (BowtieSlab ℝ)}
    (hV : ValidBowtieSlabs L U xLo slabs) :
    (⋃ s ∈ slabs, s.toSet) =
      {p : Pt | (∀ a, xLo = some a → a ≤ p 0) ∧ L (p 0) ≤ p 1 ∧ p 1 ≤ U (p 0)} := by
  induction slabs generalizing xLo with
  | nil => exact False.elim hV
  | cons s rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hxLo, hxHi, hag⟩ := hV
      ext p
      simp only [Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left, BowtieSlab.toSet,
        hxLo, hxHi, inClosedSlab_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, -⟩, hL, hU⟩
        obtain ⟨eL, eU⟩ := hag (p 0) ⟨h1, fun _ h ↦ by cases h⟩
        exact ⟨h1, eL ▸ hL, eU ▸ hU⟩
      · rintro ⟨h1, hL, hU⟩
        obtain ⟨eL, eU⟩ := hag (p 0) ⟨h1, fun _ h ↦ by cases h⟩
        exact ⟨⟨h1, fun _ h ↦ by cases h⟩, eL.symm ▸ hL, eU.symm ▸ hU⟩
    | cons t ts =>
      obtain ⟨b, hxLo, hxHi, hlt, hag, hVt⟩ := hV
      have htEq := ih hVt
      ext p
      simp only [Set.mem_iUnion, List.mem_cons, exists_prop, exists_eq_or_imp, Set.mem_ofPred_eq]
      have hrest : (p ∈ t.toSet ∨ ∃ s' ∈ ts, p ∈ s'.toSet) ↔
          b ≤ p 0 ∧ L (p 0) ≤ p 1 ∧ p 1 ≤ U (p 0) := by
        have := congrArg (p ∈ ·) htEq
        exact eq_iff_iff.1 (by simpa only [Set.mem_iUnion, List.mem_cons, exists_prop,
          exists_eq_or_imp, Set.mem_ofPred_eq, Option.some.injEq, forall_eq'] using this)
      rw [hrest]
      constructor
      · rintro (hs | ⟨hb, hL, hU⟩)
        · obtain ⟨⟨h1, h2⟩, hL, hU⟩ := hs
          rw [hxLo] at h1; rw [hxHi] at h2
          obtain ⟨eL, eU⟩ := hag (p 0) ⟨h1, h2⟩
          exact ⟨h1, eL ▸ hL, eU ▸ hU⟩
        · refine ⟨fun a ha ↦ ?_, hL, hU⟩
          rw [ha, optLt_some_some] at hlt; exact hlt.le.trans hb
      · rintro ⟨h1, hL, hU⟩
        by_cases hpb : p 0 ≤ b
        · left
          have hcl : InClosedSlab xLo (some b) (p 0) := ⟨h1, fun b' hb' ↦ by cases hb'; exact hpb⟩
          obtain ⟨eL, eU⟩ := hag (p 0) hcl
          exact ⟨⟨hxLo.symm ▸ h1, hxHi.symm ▸ hcl.2⟩, eL.symm ▸ hL, eU.symm ▸ hU⟩
        · right; exact ⟨le_of_not_ge hpb, hL, hU⟩

/-- Exact correctness and `≤ 16 * B.length + 8` slab count of `bowtieSlabsM`. -/
theorem eval_bowtieSlabsM (B : List DoubleWedge) (hne : B ≠ []) :
    let slabs := (bowtieSlabsM (B.map (·.toData))).eval realGeomOracle
    ValidBowtieSlabs (bowtieLowerEnv B) (bowtieUpperEnv B) none slabs ∧
    slabs.length ≤ 16 * B.length + 8 := by
  cases B with
  | nil => exact absurd rfl hne
  | cons d ds =>
    let B' := d :: ds
    obtain ⟨hL1, hL2, hL3, hL4, hI1, hI2, hI3, hI4, hEnv⟩ := eval_buildBowtieRaysAuxM_spec 0 B'
    have hnd : ∀ (L : List (LeftRay ℝ)), L.map (·.id) = List.range' 0 B'.length →
        (L.map (·.id)).Nodup := fun _ h ↦ h ▸ List.nodup_range'
    rcases hres : (buildBowtieRaysAuxM 0 (B'.map (·.toData))).eval realGeomOracle with
      ⟨rUL, rUR, rLL, rLR⟩
    rw [hres] at hL1 hL2 hL3 hL4 hI1 hI2 hI3 hI4 hEnv
    dsimp only at hL1 hL2 hL3 hL4 hI1 hI2 hI3 hI4 hEnv
    obtain ⟨hVUL, -, hLenUL⟩ := eval_lowerEnvLeftRaysM rUL (hnd _ hI1)
    obtain ⟨hVUR, -, hLenUR⟩ := eval_lowerEnvLeftRaysM rUR (hnd _ hI2)
    obtain ⟨hVLL, -, hLenLL⟩ := eval_lowerEnvLeftRaysM rLL (hnd _ hI3)
    obtain ⟨hVLR, -, hLenLR⟩ := eval_lowerEnvLeftRaysM rLR (hnd _ hI4)
    have hSUL := validSlabFun_envToSlabFuns hVUL
    have hSUR := eval_reflectSlabFunsM (validSlabFun_envToSlabFuns hVUR)
    have hSLL := validSlabFun_envToSlabFuns hVLL
    have hSLR := eval_reflectSlabFunsM (validSlabFun_envToSlabFuns hVLR)
    have hSU_raw := eval_minSlabFunsAuxM_valid _ _ none _ _ hSUL hSUR
    have hSNL_raw := eval_minSlabFunsAuxM_valid _ _ none _ _ hSLL hSLR
    have hSU_fun : (fun x ↦ min (raysMin rUL x) (raysMin rUR (-x))) =
        (fun x ↦ ((bowtieUpperEnv B' x : ℝ) : WithTop ℝ)) :=
      funext fun x ↦ (hEnv (List.cons_ne_nil _ _) x).1
    have hSNL_fun : (fun x ↦ min (raysMin rLL x) (raysMin rLR (-x))) =
        (fun x ↦ ((-bowtieLowerEnv B' x : ℝ) : WithTop ℝ)) :=
      funext fun x ↦ (hEnv (List.cons_ne_nil _ _) x).2
    rw [hSU_fun] at hSU_raw
    rw [hSNL_fun] at hSNL_raw
    have hSL := eval_negSlabFunsM hSNL_raw
    have hValid := eval_overlaySlabsM_valid (continuous_bowtieLowerEnv B')
      (continuous_bowtieUpperEnv B') 0 none _ _ hSL hSU_raw
    have hLenSUR : ((reflectSlabFunsM (envToSlabFuns
        ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval realGeomOracle).length =
        ((lowerEnvLeftRaysM rUR).eval realGeomOracle).length := by
      rw [length_reflectSlabFunsM, length_envToSlabFuns]
    have hLenSLR : ((reflectSlabFunsM (envToSlabFuns
        ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval realGeomOracle).length =
        ((lowerEnvLeftRaysM rLR).eval realGeomOracle).length := by
      rw [length_reflectSlabFunsM, length_envToSlabFuns]
    have hLenU := length_minSlabFunsAuxM_le none
      (envToSlabFuns ((lowerEnvLeftRaysM rUL).eval realGeomOracle))
      ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval
        realGeomOracle)
    have hLenNL := length_minSlabFunsAuxM_le none
      (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
      ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
        realGeomOracle)
    have hLenL := length_negSlabFunsM
      ((minSlabFunsAuxM none (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)
    have hLenOver := length_overlaySlabsM_le 0 none
      ((negSlabFunsM ((minSlabFunsAuxM none
        (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)).eval realGeomOracle)
      ((minSlabFunsAuxM none (envToSlabFuns ((lowerEnvLeftRaysM rUL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)
    have hMapLen : ∀ (E : List (EnvPiece ℝ)), (envToSlabFuns E).length = E.length :=
      length_envToSlabFuns
    have hUnfold : bowtieSlabsM (B'.map (·.toData)) = (do
        let z ← gConst 0
        let (rUL, rUR, rLL, rLR) ← buildBowtieRaysAuxM 0 (B'.map (·.toData))
        let eUL ← lowerEnvLeftRaysM rUL
        let eUR ← lowerEnvLeftRaysM rUR
        let eLL ← lowerEnvLeftRaysM rLL
        let eLR ← lowerEnvLeftRaysM rLR
        let sUR ← reflectSlabFunsM (envToSlabFuns eUR)
        let sLR ← reflectSlabFunsM (envToSlabFuns eLR)
        let sU ← minSlabFunsAuxM none (envToSlabFuns eUL) sUR
        let sNegL ← minSlabFunsAuxM none (envToSlabFuns eLL) sLR
        let sL ← negSlabFunsM sNegL
        overlaySlabsM z none sL sU) := rfl
    refine ⟨?_, ?_⟩
    · change ValidBowtieSlabs (bowtieLowerEnv B') (bowtieUpperEnv B') none
        ((bowtieSlabsM (B'.map (·.toData))).eval realGeomOracle)
      rw [hUnfold]
      simpa only [eval_bind, eval_gConst, Rat.cast_zero, hres] using hValid
    · change ((bowtieSlabsM (B'.map (·.toData))).eval realGeomOracle).length ≤ 16 * B'.length + 8
      rw [hUnfold]
      simp only [eval_bind, eval_gConst, Rat.cast_zero, hres]
      rw [hMapLen, hLenSUR] at hLenU
      rw [hMapLen, hLenSLR] at hLenNL
      omega

/-- Exact `O(n log n)` query complexity of `bowtieSlabsM`. -/
theorem countQueries_bowtieSlabsM_le (B : List DoubleWedge) :
    (bowtieSlabsM (B.map (·.toData))).countQueries realGeomOracle ≤
      360 * (B.length * Nat.clog 2 B.length) + 220 * B.length + 100 := by
  cases B with
  | nil => simp [bowtieSlabsM]
  | cons d ds =>
    let B' := d :: ds
    obtain ⟨hL1, hL2, hL3, hL4, hI1, hI2, hI3, hI4, -⟩ := eval_buildBowtieRaysAuxM_spec 0 B'
    have hnd : ∀ (L : List (LeftRay ℝ)), L.map (·.id) = List.range' 0 B'.length →
        (L.map (·.id)).Nodup := fun _ h ↦ h ▸ List.nodup_range'
    rcases hres : (buildBowtieRaysAuxM 0 (B'.map (·.toData))).eval realGeomOracle with
      ⟨rUL, rUR, rLL, rLR⟩
    rw [hres] at hL1 hL2 hL3 hL4 hI1 hI2 hI3 hI4
    dsimp only at hL1 hL2 hL3 hL4 hI1 hI2 hI3 hI4
    have hqBuild := countQueries_buildBowtieRaysAuxM_le 0 (B'.map (·.toData))
    have hqUL := countQueries_lowerEnvLeftRaysM_le rUL (hnd _ hI1)
    have hqUR := countQueries_lowerEnvLeftRaysM_le rUR (hnd _ hI2)
    have hqLL := countQueries_lowerEnvLeftRaysM_le rLL (hnd _ hI3)
    have hqLR := countQueries_lowerEnvLeftRaysM_le rLR (hnd _ hI4)
    obtain ⟨-, -, hLenUL⟩ := eval_lowerEnvLeftRaysM rUL (hnd _ hI1)
    obtain ⟨-, -, hLenUR⟩ := eval_lowerEnvLeftRaysM rUR (hnd _ hI2)
    obtain ⟨-, -, hLenLL⟩ := eval_lowerEnvLeftRaysM rLL (hnd _ hI3)
    obtain ⟨-, -, hLenLR⟩ := eval_lowerEnvLeftRaysM rLR (hnd _ hI4)
    have hqRefU := countQueries_reflectSlabFunsM_le
      (envToSlabFuns ((lowerEnvLeftRaysM rUR).eval realGeomOracle))
    have hqRefL := countQueries_reflectSlabFunsM_le
      (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))
    have hLenSUR : ((reflectSlabFunsM (envToSlabFuns
        ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval realGeomOracle).length =
        ((lowerEnvLeftRaysM rUR).eval realGeomOracle).length := by
      rw [length_reflectSlabFunsM, length_envToSlabFuns]
    have hLenSLR : ((reflectSlabFunsM (envToSlabFuns
        ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval realGeomOracle).length =
        ((lowerEnvLeftRaysM rLR).eval realGeomOracle).length := by
      rw [length_reflectSlabFunsM, length_envToSlabFuns]
    have hqMinU := countQueries_minSlabFunsAuxM_le none
      (envToSlabFuns ((lowerEnvLeftRaysM rUL).eval realGeomOracle))
      ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval
        realGeomOracle)
    have hqMinL := countQueries_minSlabFunsAuxM_le none
      (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
      ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
        realGeomOracle)
    have hLenU := length_minSlabFunsAuxM_le none
      (envToSlabFuns ((lowerEnvLeftRaysM rUL).eval realGeomOracle))
      ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval
        realGeomOracle)
    have hLenNL := length_minSlabFunsAuxM_le none
      (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
      ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
        realGeomOracle)
    have hqNegL := countQueries_negSlabFunsM_le
      ((minSlabFunsAuxM none (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)
    have hLenL := length_negSlabFunsM
      ((minSlabFunsAuxM none (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)
    have hqOver := countQueries_overlaySlabsM_le 0 none
      ((negSlabFunsM ((minSlabFunsAuxM none
        (envToSlabFuns ((lowerEnvLeftRaysM rLL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rLR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)).eval realGeomOracle)
      ((minSlabFunsAuxM none (envToSlabFuns ((lowerEnvLeftRaysM rUL).eval realGeomOracle))
        ((reflectSlabFunsM (envToSlabFuns ((lowerEnvLeftRaysM rUR).eval realGeomOracle))).eval
          realGeomOracle)).eval realGeomOracle)
    have hMapLen : ∀ (E : List (EnvPiece ℝ)), (envToSlabFuns E).length = E.length :=
      length_envToSlabFuns
    have hUnfold : bowtieSlabsM (B'.map (·.toData)) = (do
        let z ← gConst 0
        let (rUL, rUR, rLL, rLR) ← buildBowtieRaysAuxM 0 (B'.map (·.toData))
        let eUL ← lowerEnvLeftRaysM rUL
        let eUR ← lowerEnvLeftRaysM rUR
        let eLL ← lowerEnvLeftRaysM rLL
        let eLR ← lowerEnvLeftRaysM rLR
        let sUR ← reflectSlabFunsM (envToSlabFuns eUR)
        let sLR ← reflectSlabFunsM (envToSlabFuns eLR)
        let sU ← minSlabFunsAuxM none (envToSlabFuns eUL) sUR
        let sNegL ← minSlabFunsAuxM none (envToSlabFuns eLL) sLR
        let sL ← negSlabFunsM sNegL
        overlaySlabsM z none sL sU) := rfl
    change (bowtieSlabsM (B'.map (·.toData))).countQueries realGeomOracle ≤
      360 * (B'.length * Nat.clog 2 B'.length) + 220 * B'.length + 100
    rw [hUnfold]
    simp only [countQueries_bind, countQueries_gConst, eval_gConst, Rat.cast_zero, hres]
    rw [hL1] at hqUL hLenUL; rw [hL2] at hqUR hLenUR
    rw [hL3] at hqLL hLenLL; rw [hL4] at hqLR hLenLR
    rw [List.length_map] at hqBuild
    rw [hMapLen] at hqRefU hqRefL
    rw [hMapLen, hLenSUR] at hqMinU hLenU
    rw [hMapLen, hLenSLR] at hqMinL hLenNL
    omega

/-- Exact point-set correctness and size bound of `bowtieIntersectionM`. -/
theorem eval_bowtieIntersectionM (B : List DoubleWedge) (hbow : ∀ d ∈ B, d.kind = .bowtie) :
    let out := (bowtieIntersectionM (B.map (·.toData))).eval realGeomOracle
    out.toSet = (⋂ d ∈ B, d.toSet) ∧
    out.length ≤ 16 * B.length + 8 ∧
    (∀ P ∈ out, P.length ≤ 4) := by
  cases B with
  | nil =>
    refine ⟨?_, by simp [bowtieIntersectionM], by simp [bowtieIntersectionM]⟩
    ext p; simp [bowtieIntersectionM]
  | cons d ds =>
    let B' := d :: ds
    obtain ⟨hV, hLen⟩ := eval_bowtieSlabsM B' (List.cons_ne_nil _ _)
    obtain ⟨hRegSet, hReg4, hRegLen⟩ :=
      eval_bowtieSlabsToRegionM ((bowtieSlabsM (B'.map (·.toData))).eval realGeomOracle)
    have hU := validBowtieSlabs_iUnion_eq hV
    change ((bowtieIntersectionM (B'.map (·.toData))).eval realGeomOracle).toSet =
        (⋂ w ∈ B', w.toSet) ∧
      ((bowtieIntersectionM (B'.map (·.toData))).eval realGeomOracle).length ≤ 16 * B'.length + 8 ∧
      (∀ P ∈ (bowtieIntersectionM (B'.map (·.toData))).eval realGeomOracle, P.length ≤ 4)
    have hEq : (bowtieIntersectionM (B'.map (·.toData))).eval realGeomOracle =
        (bowtieSlabsToRegionM ((bowtieSlabsM (B'.map (·.toData))).eval realGeomOracle)).eval
          realGeomOracle := by
      simp [bowtieIntersectionM, B']
    rw [hEq]
    refine ⟨?_, by omega, hReg4⟩
    rw [hRegSet, hU]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h ↦ (mem_iInter_bowties_iff (List.cons_ne_nil _ _) hbow p).2 h.2,
      fun h ↦ ⟨fun _ ha ↦ (by cases ha),
        (mem_iInter_bowties_iff (List.cons_ne_nil _ _) hbow p).1 h⟩⟩

/-- Exact `O(n log n)` query complexity of `bowtieIntersectionM`. -/
theorem countQueries_bowtieIntersectionM_le (B : List DoubleWedge) :
    (bowtieIntersectionM (B.map (·.toData))).countQueries realGeomOracle ≤
      360 * (B.length * Nat.clog 2 B.length) + 332 * B.length + 156 := by
  cases B with
  | nil => simp [bowtieIntersectionM]
  | cons d ds =>
    let B' := d :: ds
    have hq1 := countQueries_bowtieSlabsM_le B'
    obtain ⟨-, hLen⟩ := eval_bowtieSlabsM B' (List.cons_ne_nil _ _)
    have hq2 := countQueries_bowtieSlabsToRegionM_le
      ((bowtieSlabsM (B'.map (·.toData))).eval realGeomOracle)
    have hEq : (bowtieIntersectionM (B'.map (·.toData))).countQueries realGeomOracle =
        (bowtieSlabsM (B'.map (·.toData))).countQueries realGeomOracle +
        (bowtieSlabsToRegionM ((bowtieSlabsM (B'.map (·.toData))).eval realGeomOracle)).countQueries
          realGeomOracle := by
      simp [bowtieIntersectionM, B']
    change (bowtieIntersectionM (B'.map (·.toData))).countQueries realGeomOracle ≤
      360 * (B'.length * Nat.clog 2 B'.length) + 332 * B'.length + 156
    rw [hEq]
    omega

end

end Papers.arxiv_2604_23330
