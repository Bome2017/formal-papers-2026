module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04072.Defs
public import Papers.arxiv_2601_04072.Branching
public import Papers.arxiv_2601_04072.UpperBoundPhi2dCases
public import Papers.arxiv_2601_04072.UpperBoundPhi3Cases
public import Papers.arxiv_2601_04072.UpperBoundPhi3IsoCases

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Computable Branching Selector for Formula Type `3` (`Φ_3`)

This module defines the computable branching selector `selectActionPhi3` and proves its full
`BranchActionSpec` soundness certificate `selectActionPhi3_spec` for cleaned monotone 3-CNFs in
family `3` (`UpperBounds/threeclauses/phi3_{path,triangle,isolated}.tex`).

## Main definitions

- `selectActionPhi3`: computable branching selector for cleaned monotone 3-CNFs in family `3`.

## Main results

- `selectActionPhi3_spec`: full `BranchActionSpec` soundness certificate for Type `3`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Computable Helper Selectors for Type `3` -/

/-- Helper for triangle vertex `x` of degree `3` (with triangle `{x, y}, {y, z}, {x, z}` and
`deg y ≥ 3, deg z ≥ 3`). -/
private def selectTriDeg3 [LinearOrder α] (F : MonotoneCNF α) (x y z : α) : BranchAction α :=
  match findClause F fun C ↦ decide (x ∈ C ∧ C ≠ {x, y} ∧ C ≠ {x, z}) with
  | some Cx =>
    if Cx.card = 2 then
      match oneElem (Cx.erase x) with
      | some d =>
        .branch
          [ ⟨{y, z, d}, {x}, .zero⟩
          , ⟨{x, z}, {y}, .one⟩
          , ⟨{x, y}, {z}, .one⟩
          , ⟨{x, y, z}, {d}, .zero⟩ ]
      | none => .branch []
    else
      match twoElems (Cx.erase x) with
      | some (d, e) =>
        .branch
          [ ⟨{y, z}, {x}, .one⟩
          , ⟨{x, z}, {y}, .one⟩
          , ⟨{x, y}, {z}, .one⟩
          , ⟨{x, y, z}, {d, e}, .zero⟩ ]
      | none => .branch []
  | none => .branch []

/-- Helper for `P(3-ie, 2)`: three pairwise disjoint 2-clauses `{u₁, u₂}, {v₁, v₂}, {w₁, w₂}`,
even `s`, `deg u₁ ≤ 2`, and a clause `C` containing both `u₁` and `v₁`. -/
private def selectDisjEvenConn [LinearOrder α] (u₁ u₂ v₁ v₂ w₁ w₂ : α) (C : Finset α) :
    BranchAction α :=
  if C.card = 2 then
    .branch [⟨{u₁}, ∅, .twoD⟩, ⟨{u₂, v₁}, {u₁}, .one⟩]
  else
    match oneElem ((C.erase u₁).erase v₁) with
    | some x =>
      if x = w₁ then
        .branch
          [ ⟨{u₁, v₁}, {u₂}, .one⟩
          , ⟨{u₁, v₂}, {v₁}, .one⟩
          , ⟨{u₂, v₁}, {u₁}, .one⟩
          , ⟨{u₂, v₂, w₁}, {u₁, v₁}, .zero⟩ ]
      else if x = w₂ then
        .branch
          [ ⟨{u₁, v₁}, {u₂}, .one⟩
          , ⟨{u₁, v₂}, {v₁}, .one⟩
          , ⟨{u₂, v₁}, {u₁}, .one⟩
          , ⟨{u₂, v₂, w₂}, {u₁, v₁}, .zero⟩ ]
      else
        .branch [⟨{u₁}, ∅, .twoD⟩, ⟨{u₂, v₁}, {u₁}, .one⟩, ⟨{u₂, v₂, x}, {u₁, v₁}, .one⟩]
    | none => .branch []

/-- Helper for even-`s` pairwise disjoint 2-clauses `{a, b}, {c, d}, {e, f}`. -/
private def selectDisjEven [LinearOrder α] (F : MonotoneCNF α) (a b c d e f : α) :
    BranchAction α :=
  -- P(3-ie, 1): any of the 6 vertices has degree ≤ 1.
  if F.deg a ≤ 1 then .branch [⟨{a}, {b}, .twoD⟩, ⟨{b}, {a}, .twoD⟩]
  else if F.deg b ≤ 1 then .branch [⟨{b}, {a}, .twoD⟩, ⟨{a}, {b}, .twoD⟩]
  else if F.deg c ≤ 1 then .branch [⟨{c}, {d}, .twoD⟩, ⟨{d}, {c}, .twoD⟩]
  else if F.deg d ≤ 1 then .branch [⟨{d}, {c}, .twoD⟩, ⟨{c}, {d}, .twoD⟩]
  else if F.deg e ≤ 1 then .branch [⟨{e}, {f}, .twoD⟩, ⟨{f}, {e}, .twoD⟩]
  else if F.deg f ≤ 1 then .branch [⟨{f}, {e}, .twoD⟩, ⟨{e}, {f}, .twoD⟩]
  -- P(3-ie, 6): any of the 6 vertices has degree ≥ 3.
  else if 3 ≤ F.deg a then .branch [⟨{a}, ∅, .twoD⟩, ⟨{b}, {a}, .four⟩]
  else if 3 ≤ F.deg b then .branch [⟨{b}, ∅, .twoD⟩, ⟨{a}, {b}, .four⟩]
  else if 3 ≤ F.deg c then .branch [⟨{c}, ∅, .twoD⟩, ⟨{d}, {c}, .four⟩]
  else if 3 ≤ F.deg d then .branch [⟨{d}, ∅, .twoD⟩, ⟨{c}, {d}, .four⟩]
  else if 3 ≤ F.deg e then .branch [⟨{e}, ∅, .twoD⟩, ⟨{f}, {e}, .four⟩]
  else if 3 ≤ F.deg f then .branch [⟨{f}, ∅, .twoD⟩, ⟨{e}, {f}, .four⟩]
  -- All 6 vertices have degree 2; inspect unique outside clauses of `a`, `c`, `e`.
  else match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b}),
      findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {c, d}),
      findClause F fun C ↦ decide (e ∈ C ∧ C ≠ {e, f}) with
  | some Ca, some Cc, some Ce =>
    if c ∈ Ca then selectDisjEvenConn a b c d e f Ca
    else if d ∈ Ca then selectDisjEvenConn a b d c e f Ca
    else if e ∈ Ca then selectDisjEvenConn a b e f c d Ca
    else if f ∈ Ca then selectDisjEvenConn a b f e c d Ca
    else if b ∈ Cc then selectDisjEvenConn c d b a e f Cc
    else if e ∈ Cc then selectDisjEvenConn c d e f a b Cc
    else if f ∈ Cc then selectDisjEvenConn c d f e a b Cc
    else if b ∈ Ce then selectDisjEvenConn e f b a c d Ce
    else if d ∈ Ce then selectDisjEvenConn e f d c a b Ce
    -- P(3-ie, 5): all three outside pairs are disjoint from `{a, b, c, d, e, f}`.
    else if Ca.erase a ≠ Cc.erase c then
      .branch [⟨{a}, ∅, .twoD⟩, ⟨{b, c}, {a}, .twoD⟩, ⟨{b, d}, {a, c}, .three⟩]
    else
      .branch [⟨{a}, ∅, .twoD⟩, ⟨{b, e}, {a}, .twoD⟩, ⟨{b, f}, {a, e}, .three⟩]
  | _, _, _ => .branch []

/-- Computable branching selector for a cleaned monotone 3-CNF of Type `3`
(`UpperBounds/threeclauses/phi3_{path,triangle,isolated}.tex`). -/
def selectActionPhi3 [LinearOrder α] (F : MonotoneCNF α) (t : ℕ) : BranchAction α :=
  -- 1. Triangle `{a, b}, {b, c}, {a, c}` (P(3-t, 1..3)).
  match findTriple F.vars fun a b c ↦
      decide (a < b ∧ b < c ∧ {a, b} ∈ F.clauses ∧ {b, c} ∈ F.clauses ∧ {a, c} ∈ F.clauses) with
  | some (a, b, c) =>
    if F.deg a ≤ 2 then
      .branch [⟨{b, c}, {a}, .zero⟩, ⟨{a, c}, {b}, .zero⟩, ⟨{a, b}, {c}, .zero⟩]
    else if F.deg b ≤ 2 then
      .branch [⟨{a, c}, {b}, .zero⟩, ⟨{b, c}, {a}, .zero⟩, ⟨{b, a}, {c}, .zero⟩]
    else if F.deg c ≤ 2 then
      .branch [⟨{a, b}, {c}, .zero⟩, ⟨{c, b}, {a}, .zero⟩, ⟨{c, a}, {b}, .zero⟩]
    else if F.deg a = 3 then selectTriDeg3 F a b c
    else if F.deg b = 3 then selectTriDeg3 F b a c
    else if F.deg c = 3 then selectTriDeg3 F c a b
    else
      match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b} ∧ C ≠ {a, c}),
          findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c}),
          findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ {b, c}) with
      | some Ca₁, some Cb₁, some Cc₁ =>
        match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b} ∧ C ≠ {a, c} ∧ C ≠ Ca₁),
            findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c} ∧ C ≠ Cb₁),
            findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ {b, c} ∧ C ≠ Cc₁) with
        | some Ca₂, some Cb₂, some Cc₂ =>
          .branch
            [ ⟨{b, c}, {a}, typeTwoChoice (Ca₁.erase a) (Ca₂.erase a)⟩
            , ⟨{a, c}, {b}, typeTwoChoice (Cb₁.erase b) (Cb₂.erase b)⟩
            , ⟨{a, b}, {c}, typeTwoChoice (Cc₁.erase c) (Cc₂.erase c)⟩
            , ⟨{a, b, c}, ∅, .zero⟩ ]
        | _, _, _ => .branch []
      | _, _, _ => .branch []
  | none =>
    -- 2. 3-edge path `{a, b}, {b, c}, {c, d}` (P(3-p, 1..2)).
    match findPair F.vars fun a b ↦
        decide (a ≠ b ∧ {a, b} ∈ F.clauses ∧
          (findPair F.vars fun c d ↦
            decide (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
              {b, c} ∈ F.clauses ∧ {c, d} ∈ F.clauses)).isSome) with
    | some (a, b) =>
      match findPair F.vars fun c d ↦
          decide (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
            {b, c} ∈ F.clauses ∧ {c, d} ∈ F.clauses) with
      | some (c, d) =>
        match findClause F fun Cb ↦ decide (b ∈ Cb ∧ Cb ≠ {a, b} ∧ Cb ≠ {b, c}) with
        | none => .branch [⟨{a, c}, {b}, .zero⟩, ⟨{b, c}, {a}, .zero⟩, ⟨{b, d}, {c}, .zero⟩]
        | some _ => .branch [⟨{b}, ∅, .one⟩, ⟨{a, c}, {b}, .one⟩]
      | none => .branch []
    | none =>
      -- 3. Isolated `{a, b}` disjoint from overlapping `{w, u}, {w, v}`.
      match findPair F.vars fun a b ↦
          decide (a < b ∧ {a, b} ∈ F.clauses ∧
            (findTriple F.vars fun w u v ↦
              decide (u < v ∧ w ≠ u ∧ w ≠ v ∧
                w ∉ ({a, b} : Finset α) ∧ u ∉ ({a, b} : Finset α) ∧ v ∉ ({a, b} : Finset α) ∧
                {w, u} ∈ F.clauses ∧ {w, v} ∈ F.clauses)).isSome) with
      | some (a, b) =>
        match findTriple F.vars fun w u v ↦
            decide (u < v ∧ w ≠ u ∧ w ≠ v ∧
              w ∉ ({a, b} : Finset α) ∧ u ∉ ({a, b} : Finset α) ∧ v ∉ ({a, b} : Finset α) ∧
              {w, u} ∈ F.clauses ∧ {w, v} ∈ F.clauses) with
        | some (w, u, v) =>
          if (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 != 0 then
            .branch [⟨{a}, ∅, .twoO⟩, ⟨{b}, {a}, .twoO⟩]
          else
            match findClause F fun Ca ↦ decide (a ∈ Ca ∧ Ca ≠ {a, b}) with
            | none => .branch [⟨{a}, {b}, .twoO⟩, ⟨{b}, {a}, .twoO⟩]
            | some Ca =>
              if w ∉ Ca then
                .branch [⟨{a}, ∅, .twoO⟩, ⟨{b}, {a}, .three⟩]
              else if Ca.card = 2 then
                .branch [⟨{a}, ∅, .twoO⟩, ⟨{b, w}, {a}, .zero⟩]
              else
                match oneElem ((Ca.erase a).erase w) with
                | some x =>
                  .branch [⟨{a}, ∅, .twoO⟩, ⟨{b, w}, {a}, .zero⟩, ⟨{b, u, v, x}, {a, w}, .zero⟩]
                | none => .branch []
        | none => .branch []
      | none =>
        -- 4. Three pairwise disjoint 2-clauses `{a, b}, {c, d}, {e, f}`.
        match findPair F.vars fun a b ↦
            decide (a < b ∧ {a, b} ∈ F.clauses ∧
              (findPair F.vars fun c d ↦
                decide (c < d ∧ c ∉ ({a, b} : Finset α) ∧ d ∉ ({a, b} : Finset α) ∧
                  {c, d} ∈ F.clauses ∧
                  (findPair F.vars fun e f ↦
                    decide (e < f ∧ e ∉ ({a, b, c, d} : Finset α) ∧
                      f ∉ ({a, b, c, d} : Finset α) ∧ {e, f} ∈ F.clauses)).isSome)).isSome) with
        | some (a, b) =>
          match findPair F.vars fun c d ↦
              decide (c < d ∧ c ∉ ({a, b} : Finset α) ∧ d ∉ ({a, b} : Finset α) ∧
                {c, d} ∈ F.clauses ∧
                (findPair F.vars fun e f ↦
                  decide (e < f ∧ e ∉ ({a, b, c, d} : Finset α) ∧
                    f ∉ ({a, b, c, d} : Finset α) ∧ {e, f} ∈ F.clauses)).isSome) with
          | some (c, d) =>
            match findPair F.vars fun e f ↦
                decide (e < f ∧ e ∉ ({a, b, c, d} : Finset α) ∧
                  f ∉ ({a, b, c, d} : Finset α) ∧ {e, f} ∈ F.clauses) with
            | some (e, f) =>
              if (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 != 0 then
                if F.deg a ≤ 1 then
                  .branch [⟨{a}, {b}, .twoD⟩, ⟨{b}, {a}, .twoD⟩]
                else
                  .branch [⟨{a}, ∅, .twoD⟩, ⟨{b}, {a}, .three⟩]
              else
                selectDisjEven F a b c d e f
            | none => .branch []
          | none => .branch []
        | none => .branch []

/-! ### Private Structural Lemmas for `selectActionPhi3_spec` -/

private theorem exists_outside_clause_of_deg_ge_two [DecidableEq α] {F : MonotoneCNF α}
    {v : α} {C₀ : Finset α} (hdeg : 2 ≤ F.deg v) :
    ∃ C ∈ F.clauses, v ∈ C ∧ C ≠ C₀ := by
  rw [deg_eq] at hdeg
  have h1lt : 1 < (F.clauses.filter fun D ↦ v ∈ D).card := by omega
  obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne h1lt C₀
  exact ⟨C, (mem_filter.mp hC).1, (mem_filter.mp hC).2, hne⟩

private theorem exists_outside_two_of_deg_ge_three [DecidableEq α] {F : MonotoneCNF α}
    {v : α} {C₀ : Finset α} (hdeg : 3 ≤ F.deg v) (hC₀ : C₀ ∈ F.clauses) (hv₀ : v ∈ C₀) :
    ∃ C₁ C₂ : Finset α, C₁ ∈ F.clauses ∧ C₂ ∈ F.clauses ∧ C₁ ≠ C₂ ∧
      v ∈ C₁ ∧ v ∈ C₂ ∧ C₁ ≠ C₀ ∧ C₂ ≠ C₀ := by
  rw [deg_eq] at hdeg
  have hmem : C₀ ∈ F.clauses.filter fun D ↦ v ∈ D := mem_filter.mpr ⟨hC₀, hv₀⟩
  have hcard : 2 ≤ ((F.clauses.filter fun D ↦ v ∈ D).erase C₀).card := by
    rw [card_erase_of_mem hmem]; omega
  obtain ⟨S, hSsub, hS2⟩ := exists_subset_card_eq hcard
  obtain ⟨C₁, C₂, h12, hSeq⟩ := card_eq_two.mp hS2
  have hm1 := mem_erase.mp (hSsub (hSeq ▸ by simp : C₁ ∈ S))
  have hm2 := mem_erase.mp (hSsub (hSeq ▸ by simp : C₂ ∈ S))
  exact ⟨C₁, C₂, (mem_filter.mp hm1.2).1, (mem_filter.mp hm2.2).1, h12,
    (mem_filter.mp hm1.2).2, (mem_filter.mp hm2.2).2, hm1.1, hm2.1⟩

private theorem exists_outside_of_deg_ge_three_two [DecidableEq α] {F : MonotoneCNF α}
    {v : α} {C₁ C₂ : Finset α} (hdeg : 3 ≤ F.deg v) :
    ∃ C ∈ F.clauses, v ∈ C ∧ C ≠ C₁ ∧ C ≠ C₂ := by
  rw [deg_eq] at hdeg
  have hsub : ((F.clauses.filter fun D ↦ v ∈ D) \ {C₁, C₂}).Nonempty := by
    rw [← card_pos]
    have hle := card_le_card_sdiff_add_card (s := F.clauses.filter fun D ↦ v ∈ D)
      (t := ({C₁, C₂} : Finset (Finset α)))
    have h2 : ({C₁, C₂} : Finset (Finset α)).card ≤ 2 := card_le_two
    omega
  obtain ⟨C, hC⟩ := hsub
  obtain ⟨hCf, hCnot⟩ := mem_sdiff.mp hC
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hCnot
  exact ⟨C, (mem_filter.mp hCf).1, (mem_filter.mp hCf).2, hCnot.1, hCnot.2⟩

private theorem exists_outside_of_deg_ge_four_three [DecidableEq α] {F : MonotoneCNF α}
    {v : α} {C₁ C₂ C₃ : Finset α} (hdeg : 4 ≤ F.deg v) :
    ∃ C ∈ F.clauses, v ∈ C ∧ C ≠ C₁ ∧ C ≠ C₂ ∧ C ≠ C₃ := by
  rw [deg_eq] at hdeg
  have hsub : ((F.clauses.filter fun D ↦ v ∈ D) \ {C₁, C₂, C₃}).Nonempty := by
    rw [← card_pos]
    have hle := card_le_card_sdiff_add_card (s := F.clauses.filter fun D ↦ v ∈ D)
      (t := ({C₁, C₂, C₃} : Finset (Finset α)))
    have h3 : ({C₁, C₂, C₃} : Finset (Finset α)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    omega
  obtain ⟨C, hC⟩ := hsub
  obtain ⟨hCf, hCnot⟩ := mem_sdiff.mp hC
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hCnot
  exact ⟨C, (mem_filter.mp hCf).1, (mem_filter.mp hCf).2, hCnot.1, hCnot.2.1, hCnot.2.2⟩

private theorem selectTriDeg3_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxyF : {x, y} ∈ F.clauses) (hyzF : {y, z} ∈ F.clauses) (hxzF : {x, z} ∈ F.clauses)
    (hdegx : F.deg x = 3) (hdegy : 3 ≤ F.deg y) (hdegz : 3 ≤ F.deg z) :
    BranchActionSpec F .three t (selectTriDeg3 F x y z) := by
  obtain ⟨hk, hge2, hclut⟩ := isClean3_iff.mp hclean
  obtain ⟨Cy, hCy, hyCy, hCy1, hCy2⟩ :=
    exists_outside_of_deg_ge_three_two (C₁ := {x, y}) (C₂ := {y, z}) hdegy
  obtain ⟨Cz, hCz, hzCz, hCz1, hCz2⟩ :=
    exists_outside_of_deg_ge_three_two (C₁ := {x, z}) (C₂ := {y, z}) hdegz
  have hxCy : x ∉ Cy := notMem_of_clutter_pair hclut (pair_comm x y ▸ hxyF) hCy
    (by rwa [pair_comm y x]) hyCy
  have hzCy : z ∉ Cy := notMem_of_clutter_pair hclut hyzF hCy hCy2 hyCy
  have hxCz : x ∉ Cz := notMem_of_clutter_pair hclut (pair_comm x z ▸ hxzF) hCz
    (by rwa [pair_comm z x]) hzCz
  have hyCz : y ∉ Cz := notMem_of_clutter_pair hclut (pair_comm y z ▸ hyzF) hCz
    (by rwa [pair_comm z y]) hzCz
  unfold selectTriDeg3
  cases hCx : findClause F fun C ↦ decide (x ∈ C ∧ C ≠ {x, y} ∧ C ≠ {x, z}) with
  | none =>
    exfalso
    obtain ⟨Cx, hCxF, hxCx, hne1, hne2⟩ :=
      exists_outside_of_deg_ge_three_two (C₁ := {x, y}) (C₂ := {x, z}) (by omega : 3 ≤ F.deg x)
    have hf := findClause_eq_none hk hCx hCxF
    simp [hxCx, hne1, hne2] at hf
  | some Cx =>
    obtain ⟨hCxF, hsp⟩ := findClause_eq_some hCx
    simp only [decide_eq_true_eq] at hsp
    obtain ⟨hxCx, hne1, hne2⟩ := hsp
    have hyCx : y ∉ Cx := notMem_of_clutter_pair hclut hxyF hCxF hne1 hxCx
    have hzCx : z ∉ Cx := notMem_of_clutter_pair hclut hxzF hCxF hne2 hxCx
    have hCle := hk.card_le hCxF
    have hCge := hge2 Cx hCxF
    by_cases hc2 : Cx.card = 2
    · simp only [hc2, ↓reduceIte]
      have hcard1 : (Cx.erase x).card = 1 := by rw [card_erase_of_mem hxCx, hc2]
      cases hoe : oneElem (Cx.erase x) with
      | none =>
        exfalso
        obtain ⟨d, hd, _⟩ := oneElem_of_card_one hcard1
        simp [hd] at hoe
      | some d =>
        have heq := oneElem_eq_some hoe
        have hdmem : d ∈ Cx.erase x := heq ▸ mem_singleton_self d
        have hdx : d ≠ x := (mem_erase.mp hdmem).1
        have hdCx : d ∈ Cx := (mem_erase.mp hdmem).2
        have hdy : d ≠ y := fun h ↦ hyCx (h ▸ hdCx)
        have hdz : d ≠ z := fun h ↦ hzCx (h ▸ hdCx)
        have hCxeq : Cx = {x, d} := by rw [← insert_erase hxCx, heq]
        have hdist : ([x, y, z, d] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
          exact ⟨⟨hxy, hxz, hdx.symm⟩, ⟨hyz, hdy.symm⟩, hdz.symm⟩
        exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_t2_two ht hdist hxyF hyzF hxzF
          (hCxeq ▸ hCxF) (by omega) hCy (hk.card_le hCy) hyCy hxCy hzCy
          hCz (hk.card_le hCz) hzCz hxCz hyCz)
    · simp only [hc2, ↓reduceIte]
      have hc3 : Cx.card = 3 := by omega
      have hcard2 : (Cx.erase x).card = 2 := by rw [card_erase_of_mem hxCx, hc3]
      cases hte : twoElems (Cx.erase x) with
      | none =>
        exfalso; obtain ⟨d, e, hte', -, -⟩ := twoElems_of_card_two hcard2; simp [hte'] at hte
      | some de =>
        obtain ⟨d, e⟩ := de
        obtain ⟨hde, heq⟩ := twoElems_eq_some hte
        have hdmem : d ∈ Cx.erase x := heq ▸ by simp
        have hemem : e ∈ Cx.erase x := heq ▸ by simp
        have hdx : d ≠ x := (mem_erase.mp hdmem).1
        have hex : e ≠ x := (mem_erase.mp hemem).1
        have hdCx : d ∈ Cx := (mem_erase.mp hdmem).2
        have heCx : e ∈ Cx := (mem_erase.mp hemem).2
        have hdy : d ≠ y := fun h ↦ hyCx (h ▸ hdCx)
        have hdz : d ≠ z := fun h ↦ hzCx (h ▸ hdCx)
        have hey : e ≠ y := fun h ↦ hyCx (h ▸ heCx)
        have hez : e ≠ z := fun h ↦ hzCx (h ▸ heCx)
        have hCxeq : Cx = {x, d, e} := by rw [← insert_erase hxCx, heq]
        have hdist : ([x, y, z, d, e] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
          exact ⟨⟨hxy, hxz, hdx.symm, hex.symm⟩, ⟨hyz, hdy.symm, hey.symm⟩,
            ⟨hdz.symm, hez.symm⟩, hde.ne⟩
        exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_t2_three ht hdist hxyF hyzF hxzF
          (hCxeq ▸ hCxF) (by omega) hCy (hk.card_le hCy) hyCy hxCy hzCy
          hCz (hk.card_le hCz) hzCz hxCz hyCz)

private theorem selectDisjEvenConn_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t) (hnp : F.NoPairInThree)
    (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {u₁ u₂ v₁ v₂ w₁ w₂ : α} (hdist : ([u₁, u₂, v₁, v₂, w₁, w₂] : List α).Nodup)
    (huF : {u₁, u₂} ∈ F.clauses) (hvF : {v₁, v₂} ∈ F.clauses) (hwF : {w₁, w₂} ∈ F.clauses)
    (hdegu : F.deg u₁ ≤ 2) {C : Finset α} (hCF : C ∈ F.clauses) (huC : u₁ ∈ C) (hvC : v₁ ∈ C) :
    BranchActionSpec F .three t (selectDisjEvenConn u₁ u₂ v₁ v₂ w₁ w₂ C) := by
  obtain ⟨hk, hge2, hclut⟩ := isClean3_iff.mp hclean
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist'
  obtain ⟨⟨hu12, huv1, huv2, huw1, huw2⟩, ⟨hu2v1, hu2v2, hu2w1, hu2w2⟩,
    ⟨hv12, hvw1, hvw2⟩, ⟨hv2w1, hv2w2⟩, hw12⟩ := hdist'
  have hne_u : C ≠ {u₁, u₂} := fun h ↦ by
    have : v₁ ∈ ({u₁, u₂} : Finset α) := h ▸ hvC
    simp [huv1.symm, hu2v1.symm] at this
  have hne_v : C ≠ {v₁, v₂} := fun h ↦ by
    have : u₁ ∈ ({v₁, v₂} : Finset α) := h ▸ huC
    simp [huv1, huv2] at this
  have hu2C : u₂ ∉ C := notMem_of_clutter_pair hclut huF hCF hne_u huC
  have hv2C : v₂ ∉ C := notMem_of_clutter_pair hclut hvF hCF hne_v hvC
  have hCle := hk.card_le hCF
  have hCge := hge2 C hCF
  unfold selectDisjEvenConn
  by_cases hc2 : C.card = 2
  · simp only [hc2, ↓reduceIte]
    have hCeq : C = {u₁, v₁} := by
      have hsub : ({u₁, v₁} : Finset α) ⊆ C := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv1, hc2])).symm
    exact branchActionSpec_branch_iff.mpr
      (branchSpec_phi3_ie2_two hnp heven hdist huF hvF hwF (hCeq ▸ hCF))
  · simp only [hc2, ↓reduceIte]
    have hc3 : C.card = 3 := by omega
    have hcard1 : ((C.erase u₁).erase v₁).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv1.symm, hvC⟩), card_erase_of_mem huC, hc3]
    cases hoe : oneElem ((C.erase u₁).erase v₁) with
    | none =>
      exfalso
      obtain ⟨x, hx, _⟩ := oneElem_of_card_one hcard1
      simp [hx] at hoe
    | some x =>
      have heq := oneElem_eq_some hoe
      have hxmem : x ∈ (C.erase u₁).erase v₁ := heq ▸ mem_singleton_self x
      have hxv1 : x ≠ v₁ := (mem_erase.mp hxmem).1
      have hxu1 : x ≠ u₁ := (mem_erase.mp (mem_erase.mp hxmem).2).1
      have hxC : x ∈ C := (mem_erase.mp (mem_erase.mp hxmem).2).2
      have hxu2 : x ≠ u₂ := fun h ↦ hu2C (h ▸ hxC)
      have hxv2 : x ≠ v₂ := fun h ↦ hv2C (h ▸ hxC)
      have hCeq : C = {u₁, v₁, x} := by
        rw [← insert_erase huC, ← insert_erase (mem_erase.mpr ⟨huv1.symm, hvC⟩), heq]
      by_cases hxw1 : x = w₁
      · simp only [hxw1, ↓reduceIte]
        subst hxw1
        exact branchActionSpec_branch_iff.mpr
          (branchSpec_phi3_ie2_ace ht heven hdist huF hvF hwF (hCeq ▸ hCF) hdegu)
      · simp only [hxw1, ↓reduceIte]
        by_cases hxw2 : x = w₂
        · simp only [hxw2, ↓reduceIte]
          subst hxw2
          have hdist2 : ([u₁, u₂, v₁, v₂, x, w₁] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
            exact ⟨⟨hu12, huv1, huv2, huw2, huw1⟩, ⟨hu2v1, hu2v2, hu2w2, hu2w1⟩,
              ⟨hv12, hvw2, hvw1⟩, ⟨hv2w2, hv2w1⟩, hw12.symm⟩
          exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_ie2_ace ht heven hdist2
            huF hvF (pair_comm w₁ x ▸ hwF) (hCeq ▸ hCF) hdegu)
        · simp only [hxw2, ↓reduceIte]
          have hdist7 : ([u₁, u₂, v₁, v₂, w₁, w₂, x] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
            exact ⟨⟨hu12, huv1, huv2, huw1, huw2, hxu1.symm⟩,
              ⟨hu2v1, hu2v2, hu2w1, hu2w2, hxu2.symm⟩,
              ⟨hv12, hvw1, hvw2, hxv1.symm⟩,
              ⟨hv2w1, hv2w2, hxv2.symm⟩,
              ⟨hw12, Ne.symm hxw1⟩, Ne.symm hxw2⟩
          exact branchActionSpec_branch_iff.mpr
            (branchSpec_phi3_ie2_three hnp heven hdist7 huF hvF hwF (hCeq ▸ hCF))

private theorem selectDisjEvenDeg2_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (hnp : F.NoPairInThree)
    (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    (hno_ov : ∀ a b w u v : α, a ≠ b → w ≠ u → w ≠ v → u ≠ v →
      w ∉ ({a, b} : Finset α) → u ∉ ({a, b} : Finset α) → v ∉ ({a, b} : Finset α) →
      {a, b} ∈ F.clauses → {w, u} ∈ F.clauses → {w, v} ∈ F.clauses → False)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    (hdega : F.deg a = 2) (hdegc : F.deg c = 2)
    {Ca Cc Ce : Finset α}
    (hCaF : Ca ∈ F.clauses) (hCcF : Cc ∈ F.clauses) (hCeF : Ce ∈ F.clauses)
    (haCa : a ∈ Ca) (hneCa : Ca ≠ {a, b}) (hbCa : b ∉ Ca)
    (hcCc : c ∈ Cc) (hneCc : Cc ≠ {c, d}) (hdCc : d ∉ Cc)
    (heCe : e ∈ Ce) (hfCe : f ∉ Ce)
    (hcA : c ∉ Ca) (hdA : d ∉ Ca) (heA : e ∉ Ca) (hfA : f ∉ Ca)
    (hbC : b ∉ Cc) (heC : e ∉ Cc) (hfC : f ∉ Cc) (hbE : b ∉ Ce) (hdE : d ∉ Ce) :
    BranchActionSpec F .three t
      (if Ca.erase a ≠ Cc.erase c then
        .branch [⟨{a}, ∅, .twoD⟩, ⟨{b, c}, {a}, .twoD⟩, ⟨{b, d}, {a, c}, .three⟩]
      else
        .branch [⟨{a}, ∅, .twoD⟩, ⟨{b, e}, {a}, .twoD⟩, ⟨{b, f}, {a, e}, .three⟩]) := by
  obtain ⟨hk, hge2, -⟩ := isClean3_iff.mp hclean
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist'
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := hdist'
  have haC : a ∉ Cc := fun haCc ↦ by
    rcases mem_two_of_deg_two (by omega : F.deg a ≤ 2) habF (by simp) hCaF haCa
        hneCa.symm hCcF haCc with rfl | rfl
    · simp [hac.symm, hbc.symm] at hcCc
    · exact hcA hcCc
  have haE : a ∉ Ce := fun haCe ↦ by
    rcases mem_two_of_deg_two (by omega : F.deg a ≤ 2) habF (by simp) hCaF haCa
        hneCa.symm hCeF haCe with rfl | rfl
    · simp [hae.symm, hbe.symm] at heCe
    · exact heA heCe
  have hcE : c ∉ Ce := fun hcCe ↦ by
    rcases mem_two_of_deg_two (by omega : F.deg c ≤ 2) hcdF (by simp) hCcF hcCc
        hneCc.symm hCeF hcCe with rfl | rfl
    · simp [hce.symm, hde.symm] at heCe
    · exact heC heCe
  have hCa3 : Ca.card = 3 := by
    have hle := hk.card_le hCaF; have hge := hge2 Ca hCaF
    by_contra hne3; have hc2 : Ca.card = 2 := by omega
    obtain ⟨x, hxCa, hxa⟩ := Finset.exists_mem_ne (by omega : 1 < Ca.card) a
    have hCaeq : Ca = {a, x} := by
      have hsub : ({a, x} : Finset α) ⊆ Ca := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hxa.symm, hc2])).symm
    have hxc : x ≠ c := fun h ↦ hcA (h ▸ hxCa)
    have hxd : x ≠ d := fun h ↦ hdA (h ▸ hxCa)
    exact hno_ov c d a b x hcd hab hxa.symm (fun h ↦ hbCa (h ▸ hxCa))
      (by simp [hac, had]) (by simp [hbc, hbd]) (by simp [hxc, hxd])
      hcdF habF (hCaeq ▸ hCaF)
  by_cases hAC : Ca.erase a = Cc.erase c
  · simp only [hAC, ne_eq, not_true_eq_false, ↓reduceIte]
    have hdisjA : Disjoint (Ca.erase a) {a, b, e, f, c, d} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨hza, hzCa⟩ := mem_erase.mp hz1
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
    have hdisjE : Disjoint (Ce.erase e) {a, b, e, f, c, d} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨hze, hzCe⟩ := mem_erase.mp hz1
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
    have hCe3 : Ce.card = 3 := by
      have hle := hk.card_le hCeF; have hge := hge2 Ce hCeF
      by_contra hne3; have hc2 : Ce.card = 2 := by omega
      obtain ⟨x, hxCe, hxe⟩ := Finset.exists_mem_ne (by omega : 1 < Ce.card) e
      have hCeeq : Ce = {e, x} := by
        have hsub : ({e, x} : Finset α) ⊆ Ce := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hxe.symm, hc2])).symm
      have hxa : x ≠ a := fun h ↦ haE (h ▸ hxCe)
      have hxb : x ≠ b := fun h ↦ hbE (h ▸ hxCe)
      exact hno_ov a b e f x hab hef hxe.symm (fun h ↦ hfCe (h ▸ hxCe))
        (by simp [hae.symm, hbe.symm]) (by simp [haf.symm, hbf.symm]) (by simp [hxa, hxb])
        habF hefF (hCeeq ▸ hCeF)
    have hneAE : Ca.erase a ≠ Ce.erase e := by
      intro hAE
      have hcard2 : (Ca.erase a).card = 2 := by rw [card_erase_of_mem haCa, hCa3]
      obtain ⟨x, y, hxy, hxyEq⟩ := card_eq_two.mp hcard2
      have hxA : x ∈ Ca := (mem_erase.mp (hxyEq ▸ by simp : x ∈ Ca.erase a)).2
      have hyA : y ∈ Ca := (mem_erase.mp (hxyEq ▸ by simp : y ∈ Ca.erase a)).2
      have hxC : x ∈ Cc := (mem_erase.mp ((hAC ▸ hxyEq) ▸ by simp : x ∈ Cc.erase c)).2
      have hyC : y ∈ Cc := (mem_erase.mp ((hAC ▸ hxyEq) ▸ by simp : y ∈ Cc.erase c)).2
      have hxE : x ∈ Ce := (mem_erase.mp ((hAE ▸ hxyEq) ▸ by simp : x ∈ Ce.erase e)).2
      have hyE : y ∈ Ce := (mem_erase.mp ((hAE ▸ hxyEq) ▸ by simp : y ∈ Ce.erase e)).2
      have hne1 : Ca ≠ Cc := fun h ↦ haC (h ▸ haCa)
      have hne2 : Ca ≠ Ce := fun h ↦ haE (h ▸ haCa)
      have hne3 : Cc ≠ Ce := fun h ↦ hcE (h ▸ hcCc)
      have hsub : ({Ca, Cc, Ce} : Finset (Finset α)) ⊆
          F.clauses.filter fun D ↦ x ∈ D ∧ y ∈ D := by
        intro D hD; simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hCaF, hxA, hyA⟩
        · exact mem_filter.mpr ⟨hCcF, hxC, hyC⟩
        · exact mem_filter.mpr ⟨hCeF, hxE, hyE⟩
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem, card_pair hne3] at h3
      · have hco := (noPairInThree_iff.mp hnp) x y hxy
        omega
      · simp [hne1, hne2]
    have hdist2 : ([a, b, e, f, c, d] : List α).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨hab, hae, haf, hac, had⟩, ⟨hbe, hbf, hbc, hbd⟩,
        ⟨hef, hce.symm, hde.symm⟩, ⟨hcf.symm, hdf.symm⟩, hcd⟩
    exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_ie5 hnp heven hdist2
      habF hefF hcdF hCaF hCeF hCa3 hCe3 haCa heCe hdisjA hdisjE hneAE)
  · simp only [hAC, ne_eq, not_false_eq_true, ↓reduceIte]
    have hdisjA : Disjoint (Ca.erase a) {a, b, c, d, e, f} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨hza, hzCa⟩ := mem_erase.mp hz1
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
    have hdisjC : Disjoint (Cc.erase c) {a, b, c, d, e, f} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨hzc, hzCc⟩ := mem_erase.mp hz1
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
    have hCc3 : Cc.card = 3 := by
      have hle := hk.card_le hCcF; have hge := hge2 Cc hCcF
      by_contra hne3; have hc2 : Cc.card = 2 := by omega
      obtain ⟨x, hxCc, hxc⟩ := Finset.exists_mem_ne (by omega : 1 < Cc.card) c
      have hCceq : Cc = {c, x} := by
        have hsub : ({c, x} : Finset α) ⊆ Cc := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hxc.symm, hc2])).symm
      have hxa : x ≠ a := fun h ↦ haC (h ▸ hxCc)
      have hxb : x ≠ b := fun h ↦ hbC (h ▸ hxCc)
      exact hno_ov a b c d x hab hcd hxc.symm (fun h ↦ hdCc (h ▸ hxCc))
        (by simp [hac.symm, hbc.symm]) (by simp [had.symm, hbd.symm]) (by simp [hxa, hxb])
        habF hcdF (hCceq ▸ hCcF)
    exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_ie5 hnp heven hdist
      habF hcdF hefF hCaF hCcF hCa3 hCc3 haCa hcCc hdisjA hdisjC hAC)

private theorem selectDisjEven_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t) (hnp : F.NoPairInThree)
    (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    (hno_ov : ∀ a b w u v : α, a ≠ b → w ≠ u → w ≠ v → u ≠ v →
      w ∉ ({a, b} : Finset α) → u ∉ ({a, b} : Finset α) → v ∉ ({a, b} : Finset α) →
      {a, b} ∈ F.clauses → {w, u} ∈ F.clauses → {w, v} ∈ F.clauses → False)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses) :
    BranchActionSpec F .three t (selectDisjEven F a b c d e f) := by
  obtain ⟨hk, hge2, hclut⟩ := isClean3_iff.mp hclean
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist'
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := hdist'
  have hdeg1_help : ∀ (u₁ u₂ v₁ v₂ w₁ w₂ : α),
      ([u₁, u₂, v₁, v₂, w₁, w₂] : List α).Nodup →
      {u₁, u₂} ∈ F.clauses → {v₁, v₂} ∈ F.clauses → {w₁, w₂} ∈ F.clauses →
      F.deg u₁ ≤ 1 →
      BranchSpec F .three t [⟨{u₁}, {u₂}, .twoD⟩, ⟨{u₂}, {u₁}, .twoD⟩] := by
    intro u₁ u₂ v₁ v₂ w₁ w₂ hd hu hv hw hdu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hd
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hd
    have hdisj_vw : Disjoint ({v₁, v₂} : Finset α) {w₁, w₂} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction
    have hne_vw : ({v₁, v₂} : Finset α) ≠ {w₁, w₂} := fun h ↦
      Finset.disjoint_left.mp hdisj_vw (by simp : v₁ ∈ ({v₁, v₂} : Finset α)) (h ▸ by simp)
    have hspec := branchSpec_phi3_isolated_deg1 ht hnp h1 hu hdu
      (mem_twoClauses.mpr ⟨hv, card_pair h10⟩) (mem_twoClauses.mpr ⟨hw, card_pair h15⟩) hne_vw
      (by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction)
      (by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction)
    simpa [typeTwoChoice_eq_twoD hdisj_vw] using hspec
  have hdeg3_help : ∀ (u₁ u₂ v₁ v₂ w₁ w₂ : α),
      ([u₁, u₂, v₁, v₂, w₁, w₂] : List α).Nodup →
      {u₁, u₂} ∈ F.clauses → {v₁, v₂} ∈ F.clauses → {w₁, w₂} ∈ F.clauses →
      3 ≤ F.deg u₁ →
      BranchSpec F .three t [⟨{u₁}, ∅, .twoD⟩, ⟨{u₂}, {u₁}, .four⟩] := by
    intro u₁ u₂ v₁ v₂ w₁ w₂ hd hu hv hw hdu
    obtain ⟨C₁, C₂, hC₁, hC₂, h12, hu1, hu2, hne1, hne2⟩ :=
      exists_outside_two_of_deg_ge_three hdu hu (by simp)
    have hd' := hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hd'
    obtain ⟨⟨_, h2, h3, h4, h5⟩, _, _, _, _⟩ := hd'
    have hnot_sub : ∀ C ∈ F.clauses, u₁ ∈ C →
        ¬ ({v₁, v₂} : Finset α) ⊆ C ∧ ¬ ({w₁, w₂} : Finset α) ⊆ C := fun C hCF huC ↦
      ⟨fun hsub ↦ by
        have hEq := (isClutter_iff.mp hclut) {v₁, v₂} hv C hCF hsub
        have : u₁ ∈ ({v₁, v₂} : Finset α) := hEq ▸ huC
        simp [h2, h3] at this,
       fun hsub ↦ by
        have hEq := (isClutter_iff.mp hclut) {w₁, w₂} hw C hCF hsub
        have : u₁ ∈ ({w₁, w₂} : Finset α) := hEq ▸ huC
        simp [h4, h5] at this⟩
    exact branchSpec_phi3_ie6 hnp heven hd hu hv hw hC₁ hC₂ h12
      (hk.card_le hC₁) (hk.card_le hC₂) hu1 hu2
      (notMem_of_clutter_pair hclut hu hC₁ hne1 hu1)
      (notMem_of_clutter_pair hclut hu hC₂ hne2 hu2)
      (hnot_sub C₁ hC₁ hu1).1 (hnot_sub C₁ hC₁ hu1).2
      (hnot_sub C₂ hC₂ hu2).1 (hnot_sub C₂ hC₂ hu2).2
  have hd_ba : ([b, a, c, d, e, f] : List α).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨hab.symm, hbc, hbd, hbe, hbf⟩, ⟨hac, had, hae, haf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
  have hd_cd : ([c, d, a, b, e, f] : List α).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨hcd, hac.symm, hbc.symm, hce, hcf⟩, ⟨had.symm, hbd.symm, hde, hdf⟩,
      ⟨hab, hae, haf⟩, ⟨hbe, hbf⟩, hef⟩
  have hd_dc : ([d, c, a, b, e, f] : List α).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨hcd.symm, had.symm, hbd.symm, hde, hdf⟩, ⟨hac.symm, hbc.symm, hce, hcf⟩,
      ⟨hab, hae, haf⟩, ⟨hbe, hbf⟩, hef⟩
  have hd_ef : ([e, f, a, b, c, d] : List α).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨hef, hae.symm, hbe.symm, hce.symm, hde.symm⟩,
      ⟨haf.symm, hbf.symm, hcf.symm, hdf.symm⟩, ⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  have hd_fe : ([f, e, a, b, c, d] : List α).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨hef.symm, haf.symm, hbf.symm, hcf.symm, hdf.symm⟩,
      ⟨hae.symm, hbe.symm, hce.symm, hde.symm⟩, ⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  unfold selectDisjEven
  by_cases ha1 : F.deg a ≤ 1
  · simp only [ha1, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr (hdeg1_help a b c d e f hdist habF hcdF hefF ha1)
  simp only [ha1, ↓reduceIte]
  by_cases hb1 : F.deg b ≤ 1
  · simp only [hb1, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr
      (hdeg1_help b a c d e f hd_ba (pair_comm a b ▸ habF) hcdF hefF hb1)
  simp only [hb1, ↓reduceIte]
  by_cases hc1 : F.deg c ≤ 1
  · simp only [hc1, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr (hdeg1_help c d a b e f hd_cd hcdF habF hefF hc1)
  simp only [hc1, ↓reduceIte]
  by_cases hd1 : F.deg d ≤ 1
  · simp only [hd1, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr
      (hdeg1_help d c a b e f hd_dc (pair_comm c d ▸ hcdF) habF hefF hd1)
  simp only [hd1, ↓reduceIte]
  by_cases he1 : F.deg e ≤ 1
  · simp only [he1, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr (hdeg1_help e f a b c d hd_ef hefF habF hcdF he1)
  simp only [he1, ↓reduceIte]
  by_cases hf1 : F.deg f ≤ 1
  · simp only [hf1, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr
      (hdeg1_help f e a b c d hd_fe (pair_comm e f ▸ hefF) habF hcdF hf1)
  simp only [hf1, ↓reduceIte]
  by_cases ha3 : 3 ≤ F.deg a
  · simp only [ha3, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr (hdeg3_help a b c d e f hdist habF hcdF hefF ha3)
  simp only [ha3, ↓reduceIte]
  by_cases hb3 : 3 ≤ F.deg b
  · simp only [hb3, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr
      (hdeg3_help b a c d e f hd_ba (pair_comm a b ▸ habF) hcdF hefF hb3)
  simp only [hb3, ↓reduceIte]
  by_cases hc3 : 3 ≤ F.deg c
  · simp only [hc3, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr (hdeg3_help c d a b e f hd_cd hcdF habF hefF hc3)
  simp only [hc3, ↓reduceIte]
  by_cases hd3 : 3 ≤ F.deg d
  · simp only [hd3, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr
      (hdeg3_help d c a b e f hd_dc (pair_comm c d ▸ hcdF) habF hefF hd3)
  simp only [hd3, ↓reduceIte]
  by_cases he3 : 3 ≤ F.deg e
  · simp only [he3, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr (hdeg3_help e f a b c d hd_ef hefF habF hcdF he3)
  simp only [he3, ↓reduceIte]
  by_cases hf3 : 3 ≤ F.deg f
  · simp only [hf3, ↓reduceIte]
    exact branchActionSpec_branch_iff.mpr
      (hdeg3_help f e a b c d hd_fe (pair_comm e f ▸ hefF) habF hcdF hf3)
  simp only [hf3, ↓reduceIte]
  have hdega : F.deg a = 2 := by omega
  have hdegc : F.deg c = 2 := by omega
  have hdege : F.deg e = 2 := by omega
  cases hCa : findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b}) with
  | none =>
    exfalso
    obtain ⟨C, hCF, haC, hne⟩ := exists_outside_clause_of_deg_ge_two (C₀ := {a, b}) hdega.ge
    have hf := findClause_eq_none hk hCa hCF; simp [haC, hne] at hf
  | some Ca =>
    cases hCc : findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {c, d}) with
    | none =>
      exfalso
      obtain ⟨C, hCF, hcC, hne⟩ := exists_outside_clause_of_deg_ge_two (C₀ := {c, d}) hdegc.ge
      have hf := findClause_eq_none hk hCc hCF; simp [hcC, hne] at hf
    | some Cc =>
      cases hCe : findClause F fun C ↦ decide (e ∈ C ∧ C ≠ {e, f}) with
      | none =>
        exfalso
        obtain ⟨C, hCF, heC, hne⟩ := exists_outside_clause_of_deg_ge_two (C₀ := {e, f}) hdege.ge
        have hf := findClause_eq_none hk hCe hCF; simp [heC, hne] at hf
      | some Ce =>
        obtain ⟨hCaF, hspA⟩ := findClause_eq_some hCa
        obtain ⟨hCcF, hspC⟩ := findClause_eq_some hCc
        obtain ⟨hCeF, hspE⟩ := findClause_eq_some hCe
        simp only [decide_eq_true_eq] at hspA hspC hspE
        obtain ⟨haCa, hneCa⟩ := hspA
        obtain ⟨hcCc, hneCc⟩ := hspC
        obtain ⟨heCe, hneCe⟩ := hspE
        have hbCa : b ∉ Ca := notMem_of_clutter_pair hclut habF hCaF hneCa haCa
        have hdCc : d ∉ Cc := notMem_of_clutter_pair hclut hcdF hCcF hneCc hcCc
        have hfCe : f ∉ Ce := notMem_of_clutter_pair hclut hefF hCeF hneCe heCe
        dsimp only
        by_cases hcA : c ∈ Ca
        · simp only [hcA, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven hdist habF hcdF hefF
            (by omega) hCaF haCa hcA
        simp only [hcA, ↓reduceIte]
        by_cases hdA : d ∈ Ca
        · simp only [hdA, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hab, had, hac, hae, haf⟩, ⟨hbd, hbc, hbe, hbf⟩,
                ⟨hcd.symm, hde, hdf⟩, ⟨hce, hcf⟩, hef⟩)
            habF (pair_comm c d ▸ hcdF) hefF (by omega) hCaF haCa hdA
        simp only [hdA, ↓reduceIte]
        by_cases heA : e ∈ Ca
        · simp only [heA, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hab, hae, haf, hac, had⟩, ⟨hbe, hbf, hbc, hbd⟩,
                ⟨hef, hce.symm, hde.symm⟩, ⟨hcf.symm, hdf.symm⟩, hcd⟩)
            habF hefF hcdF (by omega) hCaF haCa heA
        simp only [heA, ↓reduceIte]
        by_cases hfA : f ∈ Ca
        · simp only [hfA, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hab, haf, hae, hac, had⟩, ⟨hbf, hbe, hbc, hbd⟩,
                ⟨hef.symm, hcf.symm, hdf.symm⟩, ⟨hce.symm, hde.symm⟩, hcd⟩)
            habF (pair_comm e f ▸ hefF) hcdF (by omega) hCaF haCa hfA
        simp only [hfA, ↓reduceIte]
        by_cases hbC : b ∈ Cc
        · simp only [hbC, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hcd, hbc.symm, hac.symm, hce, hcf⟩, ⟨hbd.symm, had.symm, hde, hdf⟩,
                ⟨hab.symm, hbe, hbf⟩, ⟨hae, haf⟩, hef⟩)
            hcdF (pair_comm a b ▸ habF) hefF (by omega) hCcF hcCc hbC
        simp only [hbC, ↓reduceIte]
        by_cases heC : e ∈ Cc
        · simp only [heC, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hcd, hce, hcf, hac.symm, hbc.symm⟩, ⟨hde, hdf, had.symm, hbd.symm⟩,
                ⟨hef, hae.symm, hbe.symm⟩, ⟨haf.symm, hbf.symm⟩, hab⟩)
            hcdF hefF habF (by omega) hCcF hcCc heC
        simp only [heC, ↓reduceIte]
        by_cases hfC : f ∈ Cc
        · simp only [hfC, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hcd, hcf, hce, hac.symm, hbc.symm⟩, ⟨hdf, hde, had.symm, hbd.symm⟩,
                ⟨hef.symm, haf.symm, hbf.symm⟩, ⟨hae.symm, hbe.symm⟩, hab⟩)
            hcdF (pair_comm e f ▸ hefF) habF (by omega) hCcF hcCc hfC
        simp only [hfC, ↓reduceIte]
        by_cases hbE : b ∈ Ce
        · simp only [hbE, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hef, hbe.symm, hae.symm, hce.symm, hde.symm⟩,
                ⟨hbf.symm, haf.symm, hcf.symm, hdf.symm⟩, ⟨hab.symm, hbc, hbd⟩, ⟨hac, had⟩, hcd⟩)
            hefF (pair_comm a b ▸ habF) hcdF (by omega) hCeF heCe hbE
        simp only [hbE, ↓reduceIte]
        by_cases hdE : d ∈ Ce
        · simp only [hdE, ↓reduceIte]
          exact selectDisjEvenConn_spec hclean ht hnp heven
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hef, hde.symm, hce.symm, hae.symm, hbe.symm⟩,
                ⟨hdf.symm, hcf.symm, haf.symm, hbf.symm⟩, ⟨hcd.symm, had.symm, hbd.symm⟩,
                ⟨hac.symm, hbc.symm⟩, hab⟩)
            hefF (pair_comm c d ▸ hcdF) habF (by omega) hCeF heCe hdE
        simp only [hdE, ↓reduceIte]
        exact selectDisjEvenDeg2_spec hclean hnp heven hno_ov hdist habF hcdF hefF hdega hdegc
          hCaF hCcF hCeF haCa hneCa hbCa hcCc hneCc hdCc heCe hfCe hcA hdA heA hfA hbC heC hfC
          hbE hdE

/-- Soundness theorem for `selectActionPhi3` (`UpperBounds/threeclauses/phi3_*.tex`). -/
theorem selectActionPhi3_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t) (hfam : F.InFamily .three) :
    BranchActionSpec F .three t (selectActionPhi3 F t) := by
  obtain ⟨hk, hge2, hclut⟩ := isClean3_iff.mp hclean
  obtain ⟨hT3, hnp⟩ := inFamily_three_iff.mp hfam
  unfold selectActionPhi3
  cases htri : findTriple F.vars fun a b c ↦
      decide (a < b ∧ b < c ∧ {a, b} ∈ F.clauses ∧ {b, c} ∈ F.clauses ∧ {a, c} ∈ F.clauses) with
  | some abc =>
    obtain ⟨a, b, c⟩ := abc
    dsimp only
    obtain ⟨_, _, _, hsp⟩ := findTriple_eq_some htri
    simp only [decide_eq_true_eq] at hsp
    obtain ⟨hab, hbc, habF, hbcF, hacF⟩ := hsp
    have hac : a < c := hab.trans hbc
    split_ifs with hda2 hdb2 hdc2 hda3 hdb3 hdc3
    · exact branchActionSpec_branch_iff.mpr
        (branchSpec_phi3_t1 ht hab.ne hac.ne hbc.ne habF hbcF hacF hda2)
    · exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_t1 ht hab.ne.symm hbc.ne hac.ne
        (pair_comm a b ▸ habF) hacF hbcF hdb2)
    · exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_t1 ht hac.ne.symm hbc.ne.symm hab.ne
        (pair_comm a c ▸ hacF) habF (pair_comm b c ▸ hbcF) hdc2)
    · exact selectTriDeg3_spec hclean ht hab.ne hac.ne hbc.ne habF hbcF hacF hda3
        (by omega) (by omega)
    · exact selectTriDeg3_spec hclean ht hab.ne.symm hbc.ne hac.ne
        (pair_comm a b ▸ habF) hacF hbcF hdb3 (by omega) (by omega)
    · exact selectTriDeg3_spec hclean ht hac.ne.symm hbc.ne.symm hab.ne
        (pair_comm a c ▸ hacF) habF (pair_comm b c ▸ hbcF) hdc3 (by omega) (by omega)
    · -- All three triangle vertices have degree ≥ 4.
      have hda4 : 4 ≤ F.deg a := by omega
      have hdb4 : 4 ≤ F.deg b := by omega
      have hdc4 : 4 ≤ F.deg c := by omega
      cases hCa1 : findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b} ∧ C ≠ {a, c}) with
      | none =>
        exfalso
        obtain ⟨C, hCF, haC, h1, h2⟩ :=
          exists_outside_of_deg_ge_three_two (F := F) (v := a)
            (C₁ := {a, b}) (C₂ := {a, c}) (by omega)
        have hf := findClause_eq_none hk hCa1 hCF; simp [haC, h1, h2] at hf
      | some Ca₁ =>
        cases hCb1 : findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c}) with
        | none =>
          exfalso
          obtain ⟨C, hCF, hbC, h1, h2⟩ :=
            exists_outside_of_deg_ge_three_two (F := F) (v := b)
              (C₁ := {a, b}) (C₂ := {b, c}) (by omega)
          have hf := findClause_eq_none hk hCb1 hCF; simp [hbC, h1, h2] at hf
        | some Cb₁ =>
          cases hCc1 : findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ {b, c}) with
          | none =>
            exfalso
            obtain ⟨C, hCF, hcC, h1, h2⟩ :=
              exists_outside_of_deg_ge_three_two (F := F) (v := c)
                (C₁ := {a, c}) (C₂ := {b, c}) (by omega)
            have hf := findClause_eq_none hk hCc1 hCF; simp [hcC, h1, h2] at hf
          | some Cc₁ =>
            dsimp only
            cases hCa2 : findClause F fun C ↦
                decide (a ∈ C ∧ C ≠ {a, b} ∧ C ≠ {a, c} ∧ C ≠ Ca₁) with
            | none =>
              exfalso
              obtain ⟨C, hCF, haC, h1, h2, h3⟩ :=
                exists_outside_of_deg_ge_four_three (C₁ := {a, b}) (C₂ := {a, c}) (C₃ := Ca₁) hda4
              have hf := findClause_eq_none hk hCa2 hCF; simp [haC, h1, h2, h3] at hf
            | some Ca₂ =>
              cases hCb2 : findClause F fun C ↦
                  decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c} ∧ C ≠ Cb₁) with
              | none =>
                exfalso
                obtain ⟨C, hCF, hbC, h1, h2, h3⟩ :=
                  exists_outside_of_deg_ge_four_three (C₁ := {a, b}) (C₂ := {b, c}) (C₃ := Cb₁) hdb4
                have hf := findClause_eq_none hk hCb2 hCF; simp [hbC, h1, h2, h3] at hf
              | some Cb₂ =>
                cases hCc2 : findClause F fun C ↦
                    decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ {b, c} ∧ C ≠ Cc₁) with
                | none =>
                  exfalso
                  obtain ⟨C, hCF, hcC, h1, h2, h3⟩ :=
                    exists_outside_of_deg_ge_four_three (C₁ := {a, c}) (C₂ := {b, c}) (C₃ := Cc₁)
                      hdc4
                  have hf := findClause_eq_none hk hCc2 hCF; simp [hcC, h1, h2, h3] at hf
                | some Cc₂ =>
                  obtain ⟨hCa₁F, hsA1⟩ := findClause_eq_some hCa1
                  obtain ⟨hCb₁F, hsB1⟩ := findClause_eq_some hCb1
                  obtain ⟨hCc₁F, hsC1⟩ := findClause_eq_some hCc1
                  obtain ⟨hCa₂F, hsA2⟩ := findClause_eq_some hCa2
                  obtain ⟨hCb₂F, hsB2⟩ := findClause_eq_some hCb2
                  obtain ⟨hCc₂F, hsC2⟩ := findClause_eq_some hCc2
                  simp only [decide_eq_true_eq] at hsA1 hsB1 hsC1 hsA2 hsB2 hsC2
                  dsimp only
                  have hdisj_cl : ∀ (u v w : α) (C : Finset α),
                      {u, v} ∈ F.clauses → {u, w} ∈ F.clauses → C ∈ F.clauses →
                      u ∈ C → C ≠ {u, v} → C ≠ {u, w} → Disjoint C {v, w} := by
                    intro u v w C huv huw hCF huC h1 h2
                    rw [Finset.disjoint_left]; intro z hz1 hz2
                    simp only [mem_insert, mem_singleton] at hz2
                    rcases hz2 with rfl | rfl
                    · exact notMem_of_clutter_pair hclut huv hCF h1 huC hz1
                    · exact notMem_of_clutter_pair hclut huw hCF h2 huC hz1
                  exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_t3 hnp
                    hab.ne hac.ne hbc.ne habF hbcF hacF
                    hCa₁F hCa₂F hsA2.2.2.2.symm (hk.card_le hCa₁F) (hk.card_le hCa₂F)
                    hsA1.1 hsA2.1
                    (hdisj_cl a b c Ca₁ habF hacF hCa₁F hsA1.1 hsA1.2.1 hsA1.2.2)
                    (hdisj_cl a b c Ca₂ habF hacF hCa₂F hsA2.1 hsA2.2.1 hsA2.2.2.1)
                    hCb₁F hCb₂F hsB2.2.2.2.symm (hk.card_le hCb₁F) (hk.card_le hCb₂F)
                    hsB1.1 hsB2.1
                    (hdisj_cl b a c Cb₁ (pair_comm a b ▸ habF) hbcF hCb₁F hsB1.1
                      (by rw [pair_comm b a]; exact hsB1.2.1) hsB1.2.2)
                    (hdisj_cl b a c Cb₂ (pair_comm a b ▸ habF) hbcF hCb₂F hsB2.1
                      (by rw [pair_comm b a]; exact hsB2.2.1) hsB2.2.2.1)
                    hCc₁F hCc₂F hsC2.2.2.2.symm (hk.card_le hCc₁F) (hk.card_le hCc₂F)
                    hsC1.1 hsC2.1
                    (hdisj_cl c a b Cc₁ (pair_comm a c ▸ hacF) (pair_comm b c ▸ hbcF) hCc₁F hsC1.1
                      (by rw [pair_comm c a]; exact hsC1.2.1)
                      (by rw [pair_comm c b]; exact hsC1.2.2))
                    (hdisj_cl c a b Cc₂ (pair_comm a c ▸ hacF) (pair_comm b c ▸ hbcF) hCc₂F hsC2.1
                      (by rw [pair_comm c a]; exact hsC2.2.1)
                      (by rw [pair_comm c b]; exact hsC2.2.2.1)))
  | none =>
    cases hpath : findPair F.vars fun a b ↦
        decide (a ≠ b ∧ {a, b} ∈ F.clauses ∧
          (findPair F.vars fun c d ↦
            decide (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
              {b, c} ∈ F.clauses ∧ {c, d} ∈ F.clauses)).isSome) with
    | some ab =>
      obtain ⟨a, b⟩ := ab
      dsimp only
      obtain ⟨_, _, hsp1⟩ := findPair_eq_some hpath
      simp only [decide_eq_true_eq] at hsp1
      obtain ⟨hab, habF, hcd_some⟩ := hsp1
      cases hcd : findPair F.vars fun c d ↦
          decide (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
            {b, c} ∈ F.clauses ∧ {c, d} ∈ F.clauses) with
      | none => rw [hcd] at hcd_some; simp at hcd_some
      | some cd =>
        obtain ⟨c, d⟩ := cd
        dsimp only
        obtain ⟨_, _, hsp2⟩ := findPair_eq_some hcd
        simp only [decide_eq_true_eq] at hsp2
        obtain ⟨hca, hcb, hda, hdb, hcd', hbcF, hcdF⟩ := hsp2
        have hdist : ([a, b, c, d] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
          exact ⟨⟨hab, hca.symm, hda.symm⟩, ⟨hcb.symm, hdb.symm⟩, hcd'⟩
        cases hCb : findClause F fun Cb ↦ decide (b ∈ Cb ∧ Cb ≠ {a, b} ∧ Cb ≠ {b, c}) with
        | none =>
          have hdegb : F.deg b ≤ 2 := by
            by_contra hgt
            obtain ⟨C, hCF, hbC, h1, h2⟩ :=
              exists_outside_of_deg_ge_three_two (F := F) (v := b)
                (C₁ := {a, b}) (C₂ := {b, c}) (by omega)
            have hf := findClause_eq_none hk hCb hCF
            simp [hbC, h1, h2] at hf
          dsimp only
          exact branchActionSpec_branch_iff.mpr
            (branchSpec_phi3_p1 ht hdist habF hbcF hcdF hdegb)
        | some Cb =>
          obtain ⟨hCbF, hspC⟩ := findClause_eq_some hCb
          simp only [decide_eq_true_eq] at hspC
          obtain ⟨hbCb, h1, h2⟩ := hspC
          have haCb : a ∉ Cb := notMem_of_clutter_pair hclut (pair_comm a b ▸ habF) hCbF
            (by rwa [pair_comm b a]) hbCb
          have hcCb : c ∉ Cb := notMem_of_clutter_pair hclut hbcF hCbF h2 hbCb
          dsimp only
          exact branchActionSpec_branch_iff.mpr
            (branchSpec_phi3_p2 hdist habF hbcF hcdF hCbF (hk.card_le hCbF) hbCb haCb hcCb)
    | none =>
      -- Check isolated `{a, b}` disjoint from overlapping `{w, u}, {w, v}`.
      cases hov : findPair F.vars fun a b ↦
          decide (a < b ∧ {a, b} ∈ F.clauses ∧
            (findTriple F.vars fun w u v ↦
              decide (u < v ∧ w ≠ u ∧ w ≠ v ∧
                w ∉ ({a, b} : Finset α) ∧ u ∉ ({a, b} : Finset α) ∧ v ∉ ({a, b} : Finset α) ∧
                {w, u} ∈ F.clauses ∧ {w, v} ∈ F.clauses)).isSome) with
      | some ab =>
        obtain ⟨a, b⟩ := ab
        dsimp only
        obtain ⟨_, _, hsp1⟩ := findPair_eq_some hov
        simp only [decide_eq_true_eq] at hsp1
        obtain ⟨hab, habF, htri_some⟩ := hsp1
        cases hwuv : findTriple F.vars fun w u v ↦
            decide (u < v ∧ w ≠ u ∧ w ≠ v ∧
              w ∉ ({a, b} : Finset α) ∧ u ∉ ({a, b} : Finset α) ∧ v ∉ ({a, b} : Finset α) ∧
              {w, u} ∈ F.clauses ∧ {w, v} ∈ F.clauses) with
        | none => rw [hwuv] at htri_some; simp at htri_some
        | some wuv =>
          obtain ⟨w, u, v⟩ := wuv
          dsimp only
          obtain ⟨_, _, _, hsp2⟩ := findTriple_eq_some hwuv
          simp only [decide_eq_true_eq] at hsp2
          obtain ⟨huv, hwu, hwv, hwab, huab, hvab, hwuF, hwvF⟩ := hsp2
          simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hwab huab hvab
          have hdist5 : ([a, b, w, u, v] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
            exact ⟨⟨hab.ne, hwab.1.symm, huab.1.symm, hvab.1.symm⟩,
              ⟨hwab.2.symm, huab.2.symm, hvab.2.symm⟩, ⟨hwu, hwv⟩, huv.ne⟩
          by_cases hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0
          · have hbt : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 != 0) = true := bne_iff_ne.mpr hodd
            simp only [hbt, ↓reduceIte]
            exact branchActionSpec_branch_iff.mpr
              (branchSpec_phi3_io1 hnp hodd hdist5 habF hwuF hwvF)
          · push Not at hodd
            have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 != 0) = false := by simp [hodd]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            cases hCa : findClause F fun Ca ↦ decide (a ∈ Ca ∧ Ca ≠ {a, b}) with
            | none =>
              have hdega : F.deg a ≤ 1 := by
                by_contra hgt
                obtain ⟨C, hCF, haC, hne⟩ :=
                  exists_outside_clause_of_deg_ge_two (F := F) (v := a)
                  (C₀ := {a, b}) (by omega)
                have hf := findClause_eq_none hk hCa hCF; simp [haC, hne] at hf
              have hne_w : ({w, u} : Finset α) ≠ {w, v} := fun h ↦ by
                have : u ∈ ({w, v} : Finset α) := h ▸ by simp
                simp [hwu.symm, huv.ne] at this
              have hnd : ¬ Disjoint ({w, u} : Finset α) {w, v} :=
                Finset.not_disjoint_iff.mpr ⟨w, by simp, by simp⟩
              have hspec := branchSpec_phi3_isolated_deg1 ht hnp hab.ne habF hdega
                (mem_twoClauses.mpr ⟨hwuF, card_pair hwu⟩)
                (mem_twoClauses.mpr ⟨hwvF, card_pair hwv⟩) hne_w
                (by
                  rw [Finset.disjoint_left]; intro z hz1 hz2
                  simp only [mem_insert, mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
                    first | exact hwab.1 rfl | exact hwab.2 rfl | exact huab.1 rfl |
                      exact huab.2 rfl)
                (by
                  rw [Finset.disjoint_left]; intro z hz1 hz2
                  simp only [mem_insert, mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
                    first | exact hwab.1 rfl | exact hwab.2 rfl | exact hvab.1 rfl |
                      exact hvab.2 rfl)
              exact branchActionSpec_branch_iff.mpr
                (by simpa [typeTwoChoice_eq_twoO hnd] using hspec)
            | some Ca =>
              obtain ⟨hCaF, hspC⟩ := findClause_eq_some hCa
              simp only [decide_eq_true_eq] at hspC
              obtain ⟨haCa, hneCa⟩ := hspC
              have hbCa : b ∉ Ca := notMem_of_clutter_pair hclut habF hCaF hneCa haCa
              by_cases hwCa : w ∉ Ca
              · simp only [hwCa]
                exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_ie4 hnp hodd hdist5
                  habF hwuF hwvF hCaF (hk.card_le hCaF) haCa hbCa hwCa)
              · simp only [hwCa, ↓reduceIte]
                push Not at hwCa
                have hne_wu : Ca ≠ {w, u} := fun h ↦ by
                  have : a ∈ ({w, u} : Finset α) := h ▸ haCa
                  simp [hwab.1.symm, huab.1.symm] at this
                have hne_wv : Ca ≠ {w, v} := fun h ↦ by
                  have : a ∈ ({w, v} : Finset α) := h ▸ haCa
                  simp [hwab.1.symm, hvab.1.symm] at this
                have huCa : u ∉ Ca := notMem_of_clutter_pair hclut hwuF hCaF hne_wu hwCa
                have hvCa : v ∉ Ca := notMem_of_clutter_pair hclut hwvF hCaF hne_wv hwCa
                have hCle := hk.card_le hCaF
                have hCge := hge2 Ca hCaF
                by_cases hc2 : Ca.card = 2
                · simp only [hc2, ↓reduceIte]
                  have hCaeq : Ca = {a, w} := by
                    have hsub : ({a, w} : Finset α) ⊆ Ca := by
                      intro z hz; simp only [mem_insert, mem_singleton] at hz
                      rcases hz with rfl | rfl <;> assumption
                    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwab.1.symm, hc2])).symm
                  exact branchActionSpec_branch_iff.mpr
                    (branchSpec_phi3_ie3_two hnp hodd hdist5 habF hwuF hwvF (hCaeq ▸ hCaF))
                · simp only [hc2, ↓reduceIte]
                  have hc3 : Ca.card = 3 := by omega
                  have hcard1 : ((Ca.erase a).erase w).card = 1 := by
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hwab.1, hwCa⟩),
                      card_erase_of_mem haCa, hc3]
                  cases hoe : oneElem ((Ca.erase a).erase w) with
                  | none =>
                    exfalso
                    obtain ⟨x, hx, _⟩ := oneElem_of_card_one hcard1
                    simp [hx] at hoe
                  | some x =>
                    have heq := oneElem_eq_some hoe
                    have hxmem : x ∈ (Ca.erase a).erase w := heq ▸ mem_singleton_self x
                    have hxw : x ≠ w := (mem_erase.mp hxmem).1
                    have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hxmem).2).1
                    have hxCa : x ∈ Ca := (mem_erase.mp (mem_erase.mp hxmem).2).2
                    have hxb : x ≠ b := fun h ↦ hbCa (h ▸ hxCa)
                    have hxu : x ≠ u := fun h ↦ huCa (h ▸ hxCa)
                    have hxv : x ≠ v := fun h ↦ hvCa (h ▸ hxCa)
                    have hCaeq : Ca = {a, w, x} := by
                      rw [← insert_erase haCa,
                        ← insert_erase (mem_erase.mpr ⟨hwab.1, hwCa⟩), heq]
                    have hdist6 : ([a, b, w, u, v, x] : List α).Nodup := by
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
                      exact ⟨⟨hab.ne, hwab.1.symm, huab.1.symm, hvab.1.symm, hxa.symm⟩,
                        ⟨hwab.2.symm, huab.2.symm, hvab.2.symm, hxb.symm⟩,
                        ⟨hwu, hwv, hxw.symm⟩, ⟨huv.ne, hxu.symm⟩, hxv.symm⟩
                    exact branchActionSpec_branch_iff.mpr
                      (branchSpec_phi3_ie3_three hnp hodd hdist6 habF hwuF hwvF (hCaeq ▸ hCaF))
      | none =>
        -- No triangle, no 3-edge path, and no isolated 2-clause disjoint from an overlapping pair!
        have hno_ov : ∀ a b w u v : α, a ≠ b → w ≠ u → w ≠ v → u ≠ v →
            w ∉ ({a, b} : Finset α) → u ∉ ({a, b} : Finset α) → v ∉ ({a, b} : Finset α) →
            {a, b} ∈ F.clauses → {w, u} ∈ F.clauses → {w, v} ∈ F.clauses → False := by
          intro a b w u v hab hwu hwv huv hwab huab hvab habF hwuF hwvF
          -- Order `(a, b)` and `(u, v)` to match `hov`.
          have hpair : ∀ a' b' u' v' : α, a' < b' → u' < v' → w ≠ u' → w ≠ v' →
              w ∉ ({a', b'} : Finset α) → u' ∉ ({a', b'} : Finset α) →
              v' ∉ ({a', b'} : Finset α) →
              {a', b'} ∈ F.clauses → {w, u'} ∈ F.clauses → {w, v'} ∈ F.clauses → False := by
            intro a' b' u' v' hab' huv' hwu' hwv' hw' hu' hv' habF' hwuF' hwvF'
            have haV := F.clauses_subset _ habF' (by simp : a' ∈ _)
            have hbV := F.clauses_subset _ habF' (by simp : b' ∈ _)
            have hwV := F.clauses_subset _ hwuF' (by simp : w ∈ _)
            have huV := F.clauses_subset _ hwuF' (by simp : u' ∈ _)
            have hvV := F.clauses_subset _ hwvF' (by simp : v' ∈ _)
            have hf := findPair_eq_none hov haV hbV
            have htr : (findTriple F.vars fun w₁ u₁ v₁ ↦
                decide (u₁ < v₁ ∧ w₁ ≠ u₁ ∧ w₁ ≠ v₁ ∧
                  w₁ ∉ ({a', b'} : Finset α) ∧ u₁ ∉ ({a', b'} : Finset α) ∧
                  v₁ ∉ ({a', b'} : Finset α) ∧
                  {w₁, u₁} ∈ F.clauses ∧ {w₁, v₁} ∈ F.clauses)).isSome = true := by
              cases h3 : findTriple F.vars fun w₁ u₁ v₁ ↦
                  decide (u₁ < v₁ ∧ w₁ ≠ u₁ ∧ w₁ ≠ v₁ ∧
                    w₁ ∉ ({a', b'} : Finset α) ∧ u₁ ∉ ({a', b'} : Finset α) ∧
                    v₁ ∉ ({a', b'} : Finset α) ∧
                    {w₁, u₁} ∈ F.clauses ∧ {w₁, v₁} ∈ F.clauses) with
              | some _ => rfl
              | none =>
                have hf3 := findTriple_eq_none h3 hwV huV hvV
                simp [huv', hwu', hwv', hw', hu', hv', hwuF', hwvF'] at hf3
            rw [decide_eq_false_iff_not] at hf
            exact hf ⟨hab', habF', htr⟩
          rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne huv with h2 | h2
          · exact hpair a b u v h1 h2 hwu hwv hwab huab hvab habF hwuF hwvF
          · exact hpair a b v u h1 h2 hwv hwu hwab hvab huab habF hwvF hwuF
          · exact hpair b a u v h1 h2 hwu hwv (pair_comm a b ▸ hwab) (pair_comm a b ▸ huab)
              (pair_comm a b ▸ hvab) (pair_comm a b ▸ habF) hwuF hwvF
          · exact hpair b a v u h1 h2 hwv hwu (pair_comm a b ▸ hwab) (pair_comm a b ▸ hvab)
              (pair_comm a b ▸ huab) (pair_comm a b ▸ habF) hwvF hwuF
        cases hdisj : findPair F.vars fun a b ↦
            decide (a < b ∧ {a, b} ∈ F.clauses ∧
              (findPair F.vars fun c d ↦
                decide (c < d ∧ c ∉ ({a, b} : Finset α) ∧ d ∉ ({a, b} : Finset α) ∧
                  {c, d} ∈ F.clauses ∧
                  (findPair F.vars fun e f ↦
                    decide (e < f ∧ e ∉ ({a, b, c, d} : Finset α) ∧
                      f ∉ ({a, b, c, d} : Finset α) ∧ {e, f} ∈ F.clauses)).isSome)).isSome) with
        | none =>
          -- Impossible by trichotomy!
          exfalso
          obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, h12, h13, h23, hno⟩ := hasType_three_iff.mp hT3
          obtain ⟨hC₁F, hc1⟩ := mem_twoClauses.mp hC₁
          obtain ⟨hC₂F, hc2⟩ := mem_twoClauses.mp hC₂
          obtain ⟨hC₃F, hc3⟩ := mem_twoClauses.mp hC₃
          have hmemF : ∀ C ∈ ({C₁, C₂, C₃} : Finset (Finset α)), C ∈ F.clauses := by
            intro C hC; simp only [mem_insert, mem_singleton] at hC
            rcases hC with rfl | rfl | rfl <;> assumption
          rcases three_twoClauses_trichotomy hc1 hc2 hc3 h12 h13 h23 hno with
              ⟨x, y, z, hxy, hxz, hyz, h1, h2, h3⟩ |
              ⟨a, b, c, d, hd4, h1, h2, h3⟩ |
              ⟨A, B, D, hA, hB, hD, hBD, hdAB, hdAD⟩
          · -- Triangle impossible (contradicts `htri = none`).
            have hs : ({x, y, z} : Finset α).card = 3 := by
              rw [card_insert_of_notMem, card_pair hyz]; simp [hxy, hxz]
            have hlen : (({x, y, z} : Finset α).sort (· ≤ ·)).length = 3 := by
              rw [length_sort, hs]
            cases hso : ({x, y, z} : Finset α).sort (· ≤ ·) with
            | nil => simp [hso] at hlen
            | cons a l1 =>
              cases l1 with
              | nil => simp [hso] at hlen
              | cons b l2 =>
                cases l2 with
                | nil => simp [hso] at hlen
                | cons c l3 =>
                  cases l3 with
                  | cons _ _ => simp [hso] at hlen
                  | nil =>
                    have hpw := ({x, y, z} : Finset α).sortedLT_sort.pairwise
                    rw [hso] at hpw
                    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
                    have hbc : b < c :=
                      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
                    have hset : ({a, b, c} : Finset α) = {x, y, z} := by
                      ext w; rw [← mem_sort (· ≤ ·) (s := {x, y, z}), hso]; simp
                    have hpair_in : ∀ u v : α, u ≠ v → u ∈ ({x, y, z} : Finset α) →
                        v ∈ ({x, y, z} : Finset α) → {u, v} ∈ F.clauses := by
                      intro u v huv hu hv
                      simp only [mem_insert, mem_singleton] at hu hv
                      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
                      · exact (huv rfl).elim
                      · exact hmemF _ h1
                      · exact hmemF _ h3
                      · exact pair_comm u v ▸ hmemF _ h1
                      · exact (huv rfl).elim
                      · exact hmemF _ h2
                      · exact pair_comm u v ▸ hmemF _ h3
                      · exact pair_comm u v ▸ hmemF _ h2
                      · exact (huv rfl).elim
                    have habF := hpair_in a b hab.ne (hset ▸ by simp) (hset ▸ by simp)
                    have hbcF := hpair_in b c hbc.ne (hset ▸ by simp) (hset ▸ by simp)
                    have hacF := hpair_in a c (hab.trans hbc).ne (hset ▸ by simp) (hset ▸ by simp)
                    have hf := findTriple_eq_none htri
                      (F.clauses_subset _ habF (by simp : a ∈ _))
                      (F.clauses_subset _ habF (by simp : b ∈ _))
                      (F.clauses_subset _ hbcF (by simp : c ∈ _))
                    simp [hab, hbc, habF, hbcF, hacF] at hf
          · -- 3-edge path impossible (contradicts `hpath = none`).
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hd4
            obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hd4
            have h1F := hmemF _ h1
            have h2F := hmemF _ h2
            have h3F := hmemF _ h3
            have hf := findPair_eq_none hpath
              (F.clauses_subset _ h1F (by simp : a ∈ _))
              (F.clauses_subset _ h1F (by simp : b ∈ _))
            have h2s : (findPair F.vars fun c₁ d₁ ↦
                decide (c₁ ≠ a ∧ c₁ ≠ b ∧ d₁ ≠ a ∧ d₁ ≠ b ∧ c₁ ≠ d₁ ∧
                  {b, c₁} ∈ F.clauses ∧ {c₁, d₁} ∈ F.clauses)).isSome = true := by
              cases hp2 : findPair F.vars fun c₁ d₁ ↦
                  decide (c₁ ≠ a ∧ c₁ ≠ b ∧ d₁ ≠ a ∧ d₁ ≠ b ∧ c₁ ≠ d₁ ∧
                    {b, c₁} ∈ F.clauses ∧ {c₁, d₁} ∈ F.clauses) with
              | some _ => rfl
              | none =>
                have hf2 := findPair_eq_none hp2
                  (F.clauses_subset _ h2F (by simp : c ∈ _))
                  (F.clauses_subset _ h3F (by simp : d ∈ _))
                simp [hac.symm, hbc.symm, had.symm, hbd.symm, hcd, h2F, h3F] at hf2
            rw [decide_eq_false_iff_not] at hf; exact hf ⟨hab, h1F, h2s⟩
          · -- Isolated `A` disjoint from `B ≠ D`.
            have hcard : ∀ C ∈ ({C₁, C₂, C₃} : Finset (Finset α)), C.card = 2 := by
              intro C hC; simp only [mem_insert, mem_singleton] at hC
              rcases hC with rfl | rfl | rfl <;> assumption
            obtain ⟨a, b, -, hab, rfl⟩ := twoElems_of_card_two (hcard A hA)
            obtain ⟨c, d, -, hcd, rfl⟩ := twoElems_of_card_two (hcard B hB)
            obtain ⟨e, f, -, hef, rfl⟩ := twoElems_of_card_two (hcard D hD)
            have habF := hmemF _ hA
            have hcdF := hmemF _ hB
            have hefF := hmemF _ hD
            by_cases hdBD : Disjoint ({c, d} : Finset α) {e, f}
            · -- Pairwise disjoint contradicts `hdisj = none`.
              have hf := findPair_eq_none hdisj
                (F.clauses_subset _ habF (by simp : a ∈ _))
                (F.clauses_subset _ habF (by simp : b ∈ _))
              have h3s : (findPair F.vars fun e₁ f₁ ↦
                  decide (e₁ < f₁ ∧ e₁ ∉ ({a, b, c, d} : Finset α) ∧
                    f₁ ∉ ({a, b, c, d} : Finset α) ∧ {e₁, f₁} ∈ F.clauses)).isSome = true := by
                cases hp3 : findPair F.vars fun e₁ f₁ ↦
                    decide (e₁ < f₁ ∧ e₁ ∉ ({a, b, c, d} : Finset α) ∧
                      f₁ ∉ ({a, b, c, d} : Finset α) ∧ {e₁, f₁} ∈ F.clauses) with
                | some _ => rfl
                | none =>
                  have hf3 := findPair_eq_none hp3
                    (F.clauses_subset _ hefF (by simp : e ∈ _))
                    (F.clauses_subset _ hefF (by simp : f ∈ _))
                  have hef_out : ∀ z ∈ ({e, f} : Finset α), z ∉ ({a, b, c, d} : Finset α) := by
                    intro z hz hm; simp only [mem_insert, mem_singleton] at hm
                    rcases hm with rfl | rfl | rfl | rfl
                    · exact Finset.disjoint_left.mp hdAD (by simp) hz
                    · exact Finset.disjoint_left.mp hdAD (by simp) hz
                    · exact Finset.disjoint_left.mp hdBD (by simp) hz
                    · exact Finset.disjoint_left.mp hdBD (by simp) hz
                  have he_out := hef_out e (by simp)
                  have hf_out := hef_out f (by simp)
                  simp [hef, he_out, hf_out, hefF] at hf3
              have h2s : (findPair F.vars fun c₁ d₁ ↦
                  decide (c₁ < d₁ ∧ c₁ ∉ ({a, b} : Finset α) ∧ d₁ ∉ ({a, b} : Finset α) ∧
                    {c₁, d₁} ∈ F.clauses ∧
                    (findPair F.vars fun e₁ f₁ ↦
                      decide (e₁ < f₁ ∧ e₁ ∉ ({a, b, c₁, d₁} : Finset α) ∧
                        f₁ ∉ ({a, b, c₁, d₁} : Finset α) ∧ {e₁, f₁} ∈ F.clauses)).isSome)).isSome =
                  true := by
                cases hp2 : findPair F.vars fun c₁ d₁ ↦
                    decide (c₁ < d₁ ∧ c₁ ∉ ({a, b} : Finset α) ∧ d₁ ∉ ({a, b} : Finset α) ∧
                      {c₁, d₁} ∈ F.clauses ∧
                      (findPair F.vars fun e₁ f₁ ↦
                        decide (e₁ < f₁ ∧ e₁ ∉ ({a, b, c₁, d₁} : Finset α) ∧
                          f₁ ∉ ({a, b, c₁, d₁} : Finset α) ∧ {e₁, f₁} ∈ F.clauses)).isSome) with
                | some _ => rfl
                | none =>
                  have hf2 := findPair_eq_none hp2
                    (F.clauses_subset _ hcdF (by simp : c ∈ _))
                    (F.clauses_subset _ hcdF (by simp : d ∈ _))
                  have hc_out : c ∉ ({a, b} : Finset α) := fun hm ↦
                    Finset.disjoint_left.mp hdAB hm (by simp)
                  have hd_out : d ∉ ({a, b} : Finset α) := fun hm ↦
                    Finset.disjoint_left.mp hdAB hm (by simp)
                  exfalso
                  rw [decide_eq_false_iff_not] at hf2; exact hf2 ⟨hcd, hc_out, hd_out, hcdF, h3s⟩
              rw [decide_eq_false_iff_not] at hf; exact hf ⟨hab, habF, h2s⟩
            · -- Overlapping `B, D` disjoint from `A` contradicts `hno_ov`!
              obtain ⟨w, hwB, hwD⟩ := Finset.not_disjoint_iff.mp hdBD
              obtain ⟨u, huB, huw⟩ := Finset.exists_mem_ne (by rw [card_pair hcd.ne]; decide) w
              obtain ⟨v, hvD, hvw⟩ := Finset.exists_mem_ne (by rw [card_pair hef.ne]; decide) w
              have hBeq : ({c, d} : Finset α) = {w, u} := by
                have hsub : ({w, u} : Finset α) ⊆ {c, d} := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (eq_of_subset_of_card_le hsub
                  (by rw [card_pair huw.symm, card_pair hcd.ne])).symm
              have hDeq : ({e, f} : Finset α) = {w, v} := by
                have hsub : ({w, v} : Finset α) ⊆ {e, f} := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (eq_of_subset_of_card_le hsub
                  (by rw [card_pair hvw.symm, card_pair hef.ne])).symm
              have huv : u ≠ v := fun h ↦ hBD (by rw [hBeq, hDeq, h])
              exact hno_ov a b w u v hab.ne huw.symm hvw.symm huv
                (fun hm ↦ Finset.disjoint_left.mp hdAB hm hwB)
                (fun hm ↦ Finset.disjoint_left.mp hdAB hm huB)
                (fun hm ↦ Finset.disjoint_left.mp hdAD hm hvD)
                habF (hBeq ▸ hcdF) (hDeq ▸ hefF)
        | some ab =>
          obtain ⟨a, b⟩ := ab
          dsimp only
          obtain ⟨_, _, hsp1⟩ := findPair_eq_some hdisj
          simp only [decide_eq_true_eq] at hsp1
          obtain ⟨hab, habF, hcd_some⟩ := hsp1
          cases hcd : findPair F.vars fun c d ↦
              decide (c < d ∧ c ∉ ({a, b} : Finset α) ∧ d ∉ ({a, b} : Finset α) ∧
                {c, d} ∈ F.clauses ∧
                (findPair F.vars fun e f ↦
                  decide (e < f ∧ e ∉ ({a, b, c, d} : Finset α) ∧
                    f ∉ ({a, b, c, d} : Finset α) ∧ {e, f} ∈ F.clauses)).isSome) with
          | none => rw [hcd] at hcd_some; simp at hcd_some
          | some cd =>
            obtain ⟨c, d⟩ := cd
            dsimp only
            obtain ⟨_, _, hsp2⟩ := findPair_eq_some hcd
            simp only [decide_eq_true_eq] at hsp2
            obtain ⟨hcd', hcab, hdab, hcdF, hef_some⟩ := hsp2
            cases hef : findPair F.vars fun e f ↦
                decide (e < f ∧ e ∉ ({a, b, c, d} : Finset α) ∧
                  f ∉ ({a, b, c, d} : Finset α) ∧ {e, f} ∈ F.clauses) with
            | none => rw [hef] at hef_some; simp at hef_some
            | some ef =>
              obtain ⟨e, f⟩ := ef
              dsimp only
              obtain ⟨_, _, hsp3⟩ := findPair_eq_some hef
              simp only [decide_eq_true_eq] at hsp3
              obtain ⟨hef', heabcd, hfabcd, hefF⟩ := hsp3
              simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hcab hdab heabcd hfabcd
              have hdist6 : ([a, b, c, d, e, f] : List α).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
                exact ⟨⟨hab.ne, hcab.1.symm, hdab.1.symm, heabcd.1.symm, hfabcd.1.symm⟩,
                  ⟨hcab.2.symm, hdab.2.symm, heabcd.2.1.symm, hfabcd.2.1.symm⟩,
                  ⟨hcd'.ne, heabcd.2.2.1.symm, hfabcd.2.2.1.symm⟩,
                  ⟨heabcd.2.2.2.symm, hfabcd.2.2.2.symm⟩, hef'.ne⟩
              by_cases hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0
              · have hbt : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 != 0) = true :=
                  bne_iff_ne.mpr hodd
                simp only [hbt, ↓reduceIte]
                by_cases hda1 : F.deg a ≤ 1
                · simp only [hda1, ↓reduceIte]
                  have hdisj_cdef : Disjoint ({c, d} : Finset α) {e, f} := by
                    rw [Finset.disjoint_left]; intro z hz1 hz2
                    simp only [mem_insert, mem_singleton] at hz1 hz2
                    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
                      first | exact heabcd.2.2.1 rfl | exact heabcd.2.2.2 rfl |
                        exact hfabcd.2.2.1 rfl | exact hfabcd.2.2.2 rfl
                  have hne_cdef : ({c, d} : Finset α) ≠ {e, f} := fun h ↦
                    Finset.disjoint_left.mp hdisj_cdef (by simp : c ∈ ({c, d} : Finset α))
                      (h ▸ by simp)
                  have hspec := branchSpec_phi3_isolated_deg1 ht hnp hab.ne habF hda1
                    (mem_twoClauses.mpr ⟨hcdF, card_pair hcd'.ne⟩)
                    (mem_twoClauses.mpr ⟨hefF, card_pair hef'.ne⟩) hne_cdef
                    (by
                      rw [Finset.disjoint_left]; intro z hz1 hz2
                      simp only [mem_insert, mem_singleton] at hz1 hz2
                      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
                        first | exact hcab.1 rfl | exact hcab.2 rfl | exact hdab.1 rfl |
                          exact hdab.2 rfl)
                    (by
                      rw [Finset.disjoint_left]; intro z hz1 hz2
                      simp only [mem_insert, mem_singleton] at hz1 hz2
                      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
                        first | exact heabcd.1 rfl | exact heabcd.2.1 rfl |
                          exact hfabcd.1 rfl | exact hfabcd.2.1 rfl)
                  exact branchActionSpec_branch_iff.mpr
                    (by simpa [typeTwoChoice_eq_twoD hdisj_cdef] using hspec)
                · simp only [hda1, ↓reduceIte]
                  obtain ⟨Ca, hCaF, haCa, hneCa⟩ :=
                    exists_outside_clause_of_deg_ge_two (F := F) (v := a)
                      (C₀ := {a, b}) (by omega)
                  have hbCa : b ∉ Ca := notMem_of_clutter_pair hclut habF hCaF hneCa haCa
                  have hncd : ¬ ({c, d} : Finset α) ⊆ Ca := fun hsub ↦ by
                    have hEq := (isClutter_iff.mp hclut) {c, d} hcdF Ca hCaF hsub
                    have : a ∈ ({c, d} : Finset α) := hEq ▸ haCa
                    simp [hcab.1.symm, hdab.1.symm] at this
                  have hnef : ¬ ({e, f} : Finset α) ⊆ Ca := fun hsub ↦ by
                    have hEq := (isClutter_iff.mp hclut) {e, f} hefF Ca hCaF hsub
                    have : a ∈ ({e, f} : Finset α) := hEq ▸ haCa
                    simp [heabcd.1.symm, hfabcd.1.symm] at this
                  exact branchActionSpec_branch_iff.mpr (branchSpec_phi3_io3 hnp hodd hdist6
                    habF hcdF hefF hCaF (hk.card_le hCaF) haCa hbCa hncd hnef)
              · push Not at hodd
                have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 != 0) = false := by simp [hodd]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                exact selectDisjEven_spec hclean ht hnp hodd hno_ov hdist6 habF hcdF hefF

end Papers.arxiv_2601_04072
