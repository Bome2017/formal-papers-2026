module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2607_06968.BFSAlgorithm
public import Papers.arxiv_2607_06968.CylindricDrawings
public import Papers.arxiv_2607_06968.DPFramework
public import Papers.arxiv_2607_06968.Drawings
public import Papers.arxiv_2607_06968.Geometry
public import Papers.arxiv_2607_06968.LayerExtract
public import Papers.arxiv_2607_06968.Layering

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Layered DP Solvers and Local Crossing Checkers

This module bridges the generic layered dynamic programming engine (`DPFramework`, `LayerExtract`)
to the combinatorial crossing counts of all five drawing styles (`Drawings`, `LayeredDrawings`,
`CylindricDrawings`) from Sections 3.1–3.3 and the Appendix of Chiu, Eppstein, Goodrich, and Liu,
*Layer-Respecting Linear Graph Layouts* (`arXiv:2607.06968`,
`main.tex`).

## Main definitions

- `chordCrossBool`, `arcCrossBool`, `layeredCrossBool`, `cylindricCrossBool`: `O(1)` boolean
  crossing checkers on canonical oriented edges `(u, v) : Fin n × Fin n`.
- `writeEdgeLabelsM`: `O(w^2)` lookup-table writer for per-layer edge labels.
- `dpSolvePermOnlyM`: generic `O(w^4 (w!)^2 n)` DP solver for permutation-only styles (Styles 1
  and 2).
- `dpSolvePermAndLabelM`: generic `O(w^4 (w!)^2 d^(3 w^2) n)` DP solver for permutation + edge-label
  styles (Styles 3, 4, and 5).

## Main results

- `local_order_agrees_on_endpoints`: `localLayerPos` agrees strictly with the global layout `σ` on
  all pairwise endpoint comparisons for adjacent-layer edge pairs.
- `dpSolvePermOnlyM_correct`, `dpSolvePermOnlyM_time_le`: exact global crossing minimization and
  `O(w^4 (w!)^2 n)` runtime bound for permutation-only styles.
- `dpSolvePermAndLabelM_correct`, `dpSolvePermAndLabelM_time_le`: exact global crossing
  minimization and `O(w^4 (w!)^2 d^(3 w^2) n)` runtime bound for permutation + label styles.
-/

public section

namespace Papers.arxiv_2607_06968

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Algebraic width bounds -/

section WidthBounds

private lemma two_mul_choose_two (w : ℕ) : 2 * w.choose 2 = w * (w - 1) := by
  induction w with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      cases k with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel]
          ring

theorem choose_two_add_sq_le_two_sq (w : ℕ) : w.choose 2 + w ^ 2 ≤ 2 * w ^ 2 := by
  have h := two_mul_choose_two w
  have hle : w * (w - 1) ≤ w ^ 2 := by
    calc w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
      _ = w ^ 2 := (sq w).symm
  omega

theorem two_mul_choose_two_add_sq_le_three_sq (w : ℕ) :
    2 * (w.choose 2 + w ^ 2) ≤ 3 * w ^ 2 := by
  have h := two_mul_choose_two w
  have hle : w * (w - 1) ≤ w ^ 2 := by
    calc w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
      _ = w ^ 2 := (sq w).symm
  omega

theorem layerEdge_card_le_two_sq {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (i : Fin L.height) : (L.layerEdgeFinset i).card ≤ 2 * L.width ^ 2 :=
  (L.card_layerEdgeFinset_le i).trans (choose_two_add_sq_le_two_sq L.width)

private lemma one_le_pow_four {w : ℕ} (hw : 1 ≤ w) : 1 ≤ w ^ 4 :=
  Nat.one_le_pow 4 w (by omega)

private lemma self_le_pow_four {w : ℕ} (hw : 1 ≤ w) : w ≤ w ^ 4 := by
  have h1 : 1 ≤ w ^ 3 := Nat.one_le_pow 3 w (by omega)
  calc w = w * 1 := (mul_one w).symm
    _ ≤ w * w ^ 3 := Nat.mul_le_mul_left w h1
    _ = w ^ 4 := by ring

private lemma sq_le_pow_four {w : ℕ} (hw : 1 ≤ w) : w ^ 2 ≤ w ^ 4 := by
  have h1 : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w (by omega)
  calc w ^ 2 = w ^ 2 * 1 := (mul_one _).symm
    _ ≤ w ^ 2 * w ^ 2 := Nat.mul_le_mul_left _ h1
    _ = w ^ 4 := by ring

private lemma self_le_sq (x : ℕ) : x ≤ x ^ 2 := by
  rw [sq]; exact Nat.le_mul_self x

private lemma succ_sq_le_four_sq {a w : ℕ} (hw : 1 ≤ w) (ha : a ≤ w) :
    (a + 1) ^ 2 ≤ 4 * w ^ 2 := by
  have h1 : a + 1 ≤ 2 * w := by omega
  calc (a + 1) ^ 2 = (a + 1) * (a + 1) := sq _
    _ ≤ (2 * w) * (2 * w) := Nat.mul_le_mul h1 h1
    _ = 4 * w ^ 2 := by ring

private lemma sq_le_four_pow_four {m w : ℕ} (hm : m ≤ 2 * w ^ 2) : m ^ 2 ≤ 4 * w ^ 4 := by
  calc m ^ 2 = m * m := sq m
    _ ≤ (2 * w ^ 2) * (2 * w ^ 2) := Nat.mul_le_mul hm hm
    _ = 4 * w ^ 4 := by ring

end WidthBounds

/-! ### Constant-time boolean crossing checkers -/

section BoolCheckers

/-- `O(1)` boolean chord-crossing test for two oriented edges `(u₁, v₁)` and `(u₂, v₂)`. -/
def chordCrossBool {n : ℕ} (pos : Fin n → ℕ) (p₁ p₂ : Fin n × Fin n) : Bool :=
  let a₁ := min (pos p₁.1) (pos p₁.2)
  let b₁ := max (pos p₁.1) (pos p₁.2)
  let a₂ := min (pos p₂.1) (pos p₂.2)
  let b₂ := max (pos p₂.1) (pos p₂.2)
  (decide (a₁ < a₂) && decide (a₂ < b₁) && decide (b₁ < b₂)) ||
  (decide (a₂ < a₁) && decide (a₁ < b₂) && decide (b₂ < b₁))

theorem chordCrossBool_iff {n : ℕ} (pos : Fin n → ℕ) (p₁ p₂ : Fin n × Fin n) :
    chordCrossBool pos p₁ p₂ = true ↔ IsChordCrossing pos s(p₁.1, p₁.2) s(p₂.1, p₂.2) := by
  simp only [chordCrossBool, isChordCrossing_iff, chordLo_mk, chordHi_mk, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `O(1)` boolean arc-diagram crossing test (Styles 2 and 4). -/
def arcCrossBool {n : ℕ} (pos : Fin n → ℕ) (side : Fin n × Fin n → ArcSide)
    (p₁ p₂ : Fin n × Fin n) : Bool :=
  decide (side p₁ = side p₂) && chordCrossBool pos p₁ p₂

theorem arcCrossBool_iff {n : ℕ} {G : SimpleGraph (Fin n)} (pos : Fin n → ℕ)
    (side : Fin n × Fin n → ArcSide) (sideG : G.edgeSet → ArcSide)
    (p₁ p₂ : Fin n × Fin n) (h₁ : G.Adj p₁.1 p₁.2) (h₂ : G.Adj p₂.1 p₂.2)
    (hs₁ : side p₁ = sideG ⟨s(p₁.1, p₁.2), h₁⟩) (hs₂ : side p₂ = sideG ⟨s(p₂.1, p₂.2), h₂⟩) :
    arcCrossBool pos side p₁ p₂ = true ↔
      arcCombCrosses pos sideG ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩ := by
  simp only [arcCrossBool, arcCombCrosses_iff, Bool.and_eq_true, decide_eq_true_eq,
    chordCrossBool_iff, hs₁, hs₂]

/-- `O(1)` boolean layered-drawing crossing test (Styles 1 and 3). -/
def layeredCrossBool {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G) (pos : Fin n → ℕ)
    (side : Fin n × Fin n → ArcSide) (p₁ p₂ : Fin n × Fin n) : Bool :=
  let intra₁ := decide (L.layer p₁.1 = L.layer p₁.2)
  let intra₂ := decide (L.layer p₂.1 = L.layer p₂.2)
  let max₁ := max (L.layer p₁.1) (L.layer p₁.2)
  let min₁ := min (L.layer p₁.1) (L.layer p₁.2)
  let max₂ := max (L.layer p₂.1) (L.layer p₂.2)
  let min₂ := min (L.layer p₂.1) (L.layer p₂.2)
  let lo₁ := min (pos p₁.1) (pos p₁.2)
  let hi₁ := max (pos p₁.1) (pos p₁.2)
  let lo₂ := min (pos p₂.1) (pos p₂.2)
  let hi₂ := max (pos p₂.1) (pos p₂.2)
  let top₁ := if L.layer p₁.1 < L.layer p₁.2 then pos p₁.1
              else if L.layer p₁.2 < L.layer p₁.1 then pos p₁.2 else lo₁
  let bot₁ := if L.layer p₁.1 < L.layer p₁.2 then pos p₁.2
              else if L.layer p₁.2 < L.layer p₁.1 then pos p₁.1 else hi₁
  let top₂ := if L.layer p₂.1 < L.layer p₂.2 then pos p₂.1
              else if L.layer p₂.2 < L.layer p₂.1 then pos p₂.2 else lo₂
  let bot₂ := if L.layer p₂.1 < L.layer p₂.2 then pos p₂.2
              else if L.layer p₂.2 < L.layer p₂.1 then pos p₂.1 else hi₂
  if intra₁ then
    if intra₂ then
      decide (max₁ = max₂) && decide (side p₁ = side p₂) && chordCrossBool pos p₁ p₂
    else
      (decide (max₁ = min₂) && decide (side p₁ = .below) &&
        decide (lo₁ < top₂) && decide (top₂ < hi₁)) ||
      (decide (max₁ = max₂) && decide (side p₁ = .above) &&
        decide (lo₁ < bot₂) && decide (bot₂ < hi₁))
  else
    if intra₂ then
      (decide (max₂ = min₁) && decide (side p₂ = .below) &&
        decide (lo₂ < top₁) && decide (top₁ < hi₂)) ||
      (decide (max₂ = max₁) && decide (side p₂ = .above) &&
        decide (lo₂ < bot₁) && decide (bot₁ < hi₂))
    else
      decide (max₁ = max₂) &&
        ((decide (top₁ < top₂) && decide (bot₂ < bot₁)) ||
         (decide (top₂ < top₁) && decide (bot₁ < bot₂)))

theorem layeredCrossBool_iff {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (pos : Fin n → ℕ) (side : Fin n × Fin n → ArcSide) (sideG : G.edgeSet → ArcSide)
    (p₁ p₂ : Fin n × Fin n) (h₁ : G.Adj p₁.1 p₁.2) (h₂ : G.Adj p₂.1 p₂.2)
    (hs₁ : side p₁ = sideG ⟨s(p₁.1, p₁.2), h₁⟩) (hs₂ : side p₂ = sideG ⟨s(p₂.1, p₂.2), h₂⟩) :
    layeredCrossBool L pos side p₁ p₂ = true ↔
      layeredCombCrosses L pos sideG ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩ := by
  have he₁ : s(p₁.1, p₁.2) ∈ G.edgeSet := h₁
  have he₂ : s(p₂.1, p₂.2) ∈ G.edgeSet := h₂
  have hmax₁ := L.edgeMaxLayer_mk he₁
  have hmax₂ := L.edgeMaxLayer_mk he₂
  have hmin₁ := L.edgeMinLayer_mk he₁
  have hmin₂ := L.edgeMinLayer_mk he₂
  have htop₁ := L.edgeTopVal_mk pos he₁
  have htop₂ := L.edgeTopVal_mk pos he₂
  have hbot₁ := L.edgeBotVal_mk pos he₁
  have hbot₂ := L.edgeBotVal_mk pos he₂
  have hi₁ : L.edgeIsIntralayer ⟨s(p₁.1, p₁.2), he₁⟩ ↔ L.layer p₁.1 = L.layer p₁.2 :=
    L.edgeIsIntralayer_mk h₁
  have hi₂ : L.edgeIsIntralayer ⟨s(p₂.1, p₂.2), he₂⟩ ↔ L.layer p₂.1 = L.layer p₂.2 :=
    L.edgeIsIntralayer_mk h₂
  unfold layeredCrossBool
  rw [layeredCombCrosses_iff]
  by_cases h1 : L.layer p₁.1 = L.layer p₁.2 <;> by_cases h2 : L.layer p₂.1 = L.layer p₂.2
  · have e1 : L.edgeIsIntralayer ⟨s(p₁.1, p₁.2), he₁⟩ := hi₁.mpr h1
    have e2 : L.edgeIsIntralayer ⟨s(p₂.1, p₂.2), he₂⟩ := hi₂.mpr h2
    simp only [h1, h2, e1, e2, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      chordCrossBool_iff, hmax₁, hmax₂, hs₁, hs₂, and_assoc]
  · have e1 : L.edgeIsIntralayer ⟨s(p₁.1, p₁.2), he₁⟩ := hi₁.mpr h1
    have e2 : ¬ L.edgeIsIntralayer ⟨s(p₂.1, p₂.2), he₂⟩ := fun h ↦ h2 (hi₂.mp h)
    simp only [h1, h2, e1, e2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hmax₁, hmax₂, hmin₂, htop₂, hbot₂,
      chordLo_mk, chordHi_mk, hs₁, and_assoc]
  · have e1 : ¬ L.edgeIsIntralayer ⟨s(p₁.1, p₁.2), he₁⟩ := fun h ↦ h1 (hi₁.mp h)
    have e2 : L.edgeIsIntralayer ⟨s(p₂.1, p₂.2), he₂⟩ := hi₂.mpr h2
    simp only [h1, h2, e1, e2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hmax₁, hmax₂, hmin₁, htop₁, hbot₁,
      chordLo_mk, chordHi_mk, hs₂, and_assoc]
  · have e1 : ¬ L.edgeIsIntralayer ⟨s(p₁.1, p₁.2), he₁⟩ := fun h ↦ h1 (hi₁.mp h)
    have e2 : ¬ L.edgeIsIntralayer ⟨s(p₂.1, p₂.2), he₂⟩ := fun h ↦ h2 (hi₂.mp h)
    simp only [h1, h2, e1, e2, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, hmax₁, hmax₂, htop₁, htop₂, hbot₁, hbot₂]

/-- `O(1)` boolean linear-cylindric crossing test (Style 5). -/
def cylindricCrossBool {n : ℕ} (pos : Fin n → ℕ) (mode : Fin n × Fin n → CylindricEdgeMode)
    (p₁ p₂ : Fin n × Fin n) : Bool :=
  let lo₁ := min (pos p₁.1) (pos p₁.2)
  let hi₁ := max (pos p₁.1) (pos p₁.2)
  let lo₂ := min (pos p₂.1) (pos p₂.2)
  let hi₂ := max (pos p₂.1) (pos p₂.2)
  let top (m : CylindricEdgeMode) (lo hi : ℕ) : ℕ :=
    match m with | .straightUp => hi | _ => lo
  let bot (m : CylindricEdgeMode) (lo hi : ℕ) : ℕ :=
    match m with | .straightUp => lo | _ => hi
  match mode p₁, mode p₂ with
  | .arcBelowTop, .arcBelowTop => chordCrossBool pos p₁ p₂
  | .arcAboveBot, .arcAboveBot => chordCrossBool pos p₁ p₂
  | .arcBelowTop, .arcAboveBot => false
  | .arcAboveBot, .arcBelowTop => false
  | .arcBelowTop, .straightUp => decide (lo₁ < hi₂) && decide (hi₂ < hi₁)
  | .arcBelowTop, .straightDown => decide (lo₁ < lo₂) && decide (lo₂ < hi₁)
  | .arcAboveBot, .straightUp => decide (lo₁ < lo₂) && decide (lo₂ < hi₁)
  | .arcAboveBot, .straightDown => decide (lo₁ < hi₂) && decide (hi₂ < hi₁)
  | .straightUp, .arcBelowTop => decide (lo₂ < hi₁) && decide (hi₁ < hi₂)
  | .straightDown, .arcBelowTop => decide (lo₂ < lo₁) && decide (lo₁ < hi₂)
  | .straightUp, .arcAboveBot => decide (lo₂ < lo₁) && decide (lo₁ < hi₂)
  | .straightDown, .arcAboveBot => decide (lo₂ < hi₁) && decide (hi₁ < hi₂)
  | m₁, m₂ =>
      (decide (top m₁ lo₁ hi₁ < top m₂ lo₂ hi₂) && decide (bot m₂ lo₂ hi₂ < bot m₁ lo₁ hi₁)) ||
      (decide (top m₂ lo₂ hi₂ < top m₁ lo₁ hi₁) && decide (bot m₁ lo₁ hi₁ < bot m₂ lo₂ hi₂))

theorem cylindricCrossBool_iff {n : ℕ} {G : SimpleGraph (Fin n)} (pos : Fin n → ℕ)
    (mode : Fin n × Fin n → CylindricEdgeMode) (modeG : G.edgeSet → CylindricEdgeMode)
    (p₁ p₂ : Fin n × Fin n) (h₁ : G.Adj p₁.1 p₁.2) (h₂ : G.Adj p₂.1 p₂.2)
    (hm₁ : mode p₁ = modeG ⟨s(p₁.1, p₁.2), h₁⟩) (hm₂ : mode p₂ = modeG ⟨s(p₂.1, p₂.2), h₂⟩) :
    cylindricCrossBool pos mode p₁ p₂ = true ↔
      cylindricCombCrosses pos modeG ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩ := by
  unfold cylindricCrossBool
  rw [cylindricCombCrosses_iff, hm₁, hm₂]
  cases modeG ⟨s(p₁.1, p₁.2), h₁⟩ <;> cases modeG ⟨s(p₂.1, p₂.2), h₂⟩ <;>
    simp only [chordCrossBool_iff, cylTopPos_straightUp, cylTopPos_straightDown,
      cylBotPos_straightUp, cylBotPos_straightDown, chordLo_mk, chordHi_mk, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true]

end BoolCheckers

/-! ### Order-preservation congruence for local vertex positions -/

section LocalCongruence

/-- Any two position maps `f, g : V → ℕ` that agree strictly on `<` on all four endpoints of
`s(u₁, v₁)` and `s(u₂, v₂)` induce identical chord-crossing predicates. -/
theorem isChordCrossing_congr_on_endpoints {V : Type*} (f g : V → ℕ) {u₁ v₁ u₂ v₂ : V}
    (hagree : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set V), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set V),
      f a < f b ↔ g a < g b) :
    IsChordCrossing f s(u₁, v₁) s(u₂, v₂) ↔ IsChordCrossing g s(u₁, v₁) s(u₂, v₂) := by
  have hle : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set V), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set V),
      f a ≤ f b ↔ g a ≤ g b := fun a ha b hb ↦ by
    rw [← not_lt, ← not_lt, hagree b hb a ha]
  have hu₁ : u₁ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inl rfl
  have hv₁ : v₁ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inl rfl)
  have hu₂ : u₂ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inr (Or.inl rfl))
  have hv₂ : v₂ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inr (Or.inr rfl))
  simp only [isChordCrossing_iff, chordLo_mk, chordHi_mk]
  rcases le_total (f u₁) (f v₁) with h1 | h1 <;> rcases le_total (f u₂) (f v₂) with h2 | h2
  · have h1' := (hle u₁ hu₁ v₁ hv₁).mp h1; have h2' := (hle u₂ hu₂ v₂ hv₂).mp h2
    simp only [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2,
      min_eq_left h1', max_eq_right h1', min_eq_left h2', max_eq_right h2']
    rw [hagree u₁ hu₁ u₂ hu₂, hagree u₂ hu₂ v₁ hv₁, hagree v₁ hv₁ v₂ hv₂,
      hagree u₂ hu₂ u₁ hu₁, hagree u₁ hu₁ v₂ hv₂, hagree v₂ hv₂ v₁ hv₁]
  · have h1' := (hle u₁ hu₁ v₁ hv₁).mp h1; have h2' := (hle v₂ hv₂ u₂ hu₂).mp h2
    simp only [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2,
      min_eq_left h1', max_eq_right h1', min_eq_right h2', max_eq_left h2']
    rw [hagree u₁ hu₁ v₂ hv₂, hagree v₂ hv₂ v₁ hv₁, hagree v₁ hv₁ u₂ hu₂,
      hagree v₂ hv₂ u₁ hu₁, hagree u₁ hu₁ u₂ hu₂, hagree u₂ hu₂ v₁ hv₁]
  · have h1' := (hle v₁ hv₁ u₁ hu₁).mp h1; have h2' := (hle u₂ hu₂ v₂ hv₂).mp h2
    simp only [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2,
      min_eq_right h1', max_eq_left h1', min_eq_left h2', max_eq_right h2']
    rw [hagree v₁ hv₁ u₂ hu₂, hagree u₂ hu₂ u₁ hu₁, hagree u₁ hu₁ v₂ hv₂,
      hagree u₂ hu₂ v₁ hv₁, hagree v₁ hv₁ v₂ hv₂, hagree v₂ hv₂ u₁ hu₁]
  · have h1' := (hle v₁ hv₁ u₁ hu₁).mp h1; have h2' := (hle v₂ hv₂ u₂ hu₂).mp h2
    simp only [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2,
      min_eq_right h1', max_eq_left h1', min_eq_right h2', max_eq_left h2']
    rw [hagree v₁ hv₁ v₂ hv₂, hagree v₂ hv₂ u₁ hu₁, hagree u₁ hu₁ u₂ hu₂,
      hagree v₂ hv₂ v₁ hv₁, hagree v₁ hv₁ u₂ hu₂, hagree u₂ hu₂ u₁ hu₁]

theorem arcCombCrosses_congr_on_endpoints {V : Type*} {G : SimpleGraph V} (f g : V → ℕ)
    (side : G.edgeSet → ArcSide) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hagree : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set V), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set V),
      f a < f b ↔ g a < g b) :
    arcCombCrosses f side ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ ↔
      arcCombCrosses g side ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ := by
  simp only [arcCombCrosses_iff, isChordCrossing_congr_on_endpoints f g hagree]

theorem layeredCombCrosses_congr_on_endpoints {V : Type*} {G : SimpleGraph V} (L : Layering G)
    (f g : V → ℕ) (side : G.edgeSet → ArcSide) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hagree : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set V), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set V),
      f a < f b ↔ g a < g b) :
    layeredCombCrosses L f side ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ ↔
      layeredCombCrosses L g side ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ := by
  have he₁ : s(u₁, v₁) ∈ G.edgeSet := h₁
  have he₂ : s(u₂, v₂) ∈ G.edgeSet := h₂
  have htop_f1 := L.edgeTopVal_mk f he₁
  have htop_g1 := L.edgeTopVal_mk g he₁
  have hbot_f1 := L.edgeBotVal_mk f he₁
  have hbot_g1 := L.edgeBotVal_mk g he₁
  have htop_f2 := L.edgeTopVal_mk f he₂
  have htop_g2 := L.edgeTopVal_mk g he₂
  have hbot_f2 := L.edgeBotVal_mk f he₂
  have hbot_g2 := L.edgeBotVal_mk g he₂
  have hu₁ : u₁ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inl rfl
  have hv₁ : v₁ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inl rfl)
  have hu₂ : u₂ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inr (Or.inl rfl))
  have hv₂ : v₂ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inr (Or.inr rfl))
  have hlt_min : ∀ {a b c : V}, a ∈ ({u₁, v₁, u₂, v₂} : Set V) → b ∈ ({u₁, v₁, u₂, v₂} : Set V) →
      c ∈ ({u₁, v₁, u₂, v₂} : Set V) →
      (min (f a) (f b) < f c ∧ f c < max (f a) (f b) ↔
       min (g a) (g b) < g c ∧ g c < max (g a) (g b)) := fun ha hb hc ↦ by
    simp only [min_lt_iff, lt_max_iff, hagree _ ha _ hc, hagree _ hb _ hc,
      hagree _ hc _ ha, hagree _ hc _ hb]
  rw [layeredCombCrosses_iff, layeredCombCrosses_iff]
  by_cases hi₁ : L.edgeIsIntralayer ⟨s(u₁, v₁), he₁⟩ <;>
    by_cases hi₂ : L.edgeIsIntralayer ⟨s(u₂, v₂), he₂⟩
  · simp only [hi₁, hi₂, ↓reduceIte, isChordCrossing_congr_on_endpoints f g hagree]
  · simp only [hi₁, hi₂, ↓reduceIte, chordLo_mk, chordHi_mk, htop_f2, htop_g2, hbot_f2, hbot_g2]
    have hne : L.layer u₂ ≠ L.layer v₂ := (L.edgeIsIntralayer_mk h₂).not.mp hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, ↓reduceIte, hlt_min hu₁ hv₁ hu₂, hlt_min hu₁ hv₁ hv₂]
    · simp only [lt_asymm hgt, hgt, ↓reduceIte, hlt_min hu₁ hv₁ hv₂, hlt_min hu₁ hv₁ hu₂]
  · simp only [hi₁, hi₂, ↓reduceIte, chordLo_mk, chordHi_mk, htop_f1, htop_g1, hbot_f1, hbot_g1]
    have hne : L.layer u₁ ≠ L.layer v₁ := (L.edgeIsIntralayer_mk h₁).not.mp hi₁
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, ↓reduceIte, hlt_min hu₂ hv₂ hu₁, hlt_min hu₂ hv₂ hv₁]
    · simp only [lt_asymm hgt, hgt, ↓reduceIte, hlt_min hu₂ hv₂ hv₁, hlt_min hu₂ hv₂ hu₁]
  · simp only [hi₁, hi₂, ↓reduceIte, htop_f1, htop_g1, hbot_f1, hbot_g1,
      htop_f2, htop_g2, hbot_f2, hbot_g2]
    have hne₁ : L.layer u₁ ≠ L.layer v₁ := (L.edgeIsIntralayer_mk h₁).not.mp hi₁
    have hne₂ : L.layer u₂ ≠ L.layer v₂ := (L.edgeIsIntralayer_mk h₂).not.mp hi₂
    rcases lt_or_gt_of_ne hne₁ with h1' | h1' <;> rcases lt_or_gt_of_ne hne₂ with h2' | h2'
    · simp only [h1', h2', ↓reduceIte, hagree u₁ hu₁ u₂ hu₂, hagree v₂ hv₂ v₁ hv₁,
        hagree u₂ hu₂ u₁ hu₁, hagree v₁ hv₁ v₂ hv₂]
    · simp only [h1', lt_asymm h2', h2', ↓reduceIte, hagree u₁ hu₁ v₂ hv₂, hagree u₂ hu₂ v₁ hv₁,
        hagree v₂ hv₂ u₁ hu₁, hagree v₁ hv₁ u₂ hu₂]
    · simp only [lt_asymm h1', h1', h2', ↓reduceIte, hagree v₁ hv₁ u₂ hu₂, hagree v₂ hv₂ u₁ hu₁,
        hagree u₂ hu₂ v₁ hv₁, hagree u₁ hu₁ v₂ hv₂]
    · simp only [lt_asymm h1', h1', lt_asymm h2', h2', ↓reduceIte, hagree v₁ hv₁ v₂ hv₂,
        hagree u₂ hu₂ u₁ hu₁, hagree v₂ hv₂ v₁ hv₁, hagree u₁ hu₁ u₂ hu₂]

theorem cylindricCombCrosses_congr_on_endpoints {V : Type*} {G : SimpleGraph V} (f g : V → ℕ)
    (mode : G.edgeSet → CylindricEdgeMode) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hagree : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set V), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set V),
      f a < f b ↔ g a < g b) :
    cylindricCombCrosses f mode ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ ↔
      cylindricCombCrosses g mode ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ := by
  have hle : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set V), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set V),
      f a ≤ f b ↔ g a ≤ g b := fun a ha b hb ↦ by
    rw [← not_lt, ← not_lt, hagree b hb a ha]
  have hu₁ : u₁ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inl rfl
  have hv₁ : v₁ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inl rfl)
  have hu₂ : u₂ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inr (Or.inl rfl))
  have hv₂ : v₂ ∈ ({u₁, v₁, u₂, v₂} : Set V) := Or.inr (Or.inr (Or.inr rfl))
  have hchord := isChordCrossing_congr_on_endpoints f g hagree
  rw [cylindricCombCrosses_iff, cylindricCombCrosses_iff]
  rcases le_total (f u₁) (f v₁) with h1 | h1 <;> rcases le_total (f u₂) (f v₂) with h2 | h2
  · have h1' := (hle u₁ hu₁ v₁ hv₁).mp h1; have h2' := (hle u₂ hu₂ v₂ hv₂).mp h2
    cases mode ⟨s(u₁, v₁), h₁⟩ <;> cases mode ⟨s(u₂, v₂), h₂⟩ <;>
      simp only [hchord, cylTopPos_straightUp, cylTopPos_straightDown, cylBotPos_straightUp,
        cylBotPos_straightDown, chordLo_mk, chordHi_mk,
        min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2,
        min_eq_left h1', max_eq_right h1', min_eq_left h2', max_eq_right h2',
        hagree u₁ hu₁ u₂ hu₂, hagree u₁ hu₁ v₂ hv₂, hagree v₁ hv₁ u₂ hu₂, hagree v₁ hv₁ v₂ hv₂,
        hagree u₂ hu₂ u₁ hu₁, hagree u₂ hu₂ v₁ hv₁, hagree v₂ hv₂ u₁ hu₁, hagree v₂ hv₂ v₁ hv₁]
  · have h1' := (hle u₁ hu₁ v₁ hv₁).mp h1; have h2' := (hle v₂ hv₂ u₂ hu₂).mp h2
    cases mode ⟨s(u₁, v₁), h₁⟩ <;> cases mode ⟨s(u₂, v₂), h₂⟩ <;>
      simp only [hchord, cylTopPos_straightUp, cylTopPos_straightDown, cylBotPos_straightUp,
        cylBotPos_straightDown, chordLo_mk, chordHi_mk,
        min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2,
        min_eq_left h1', max_eq_right h1', min_eq_right h2', max_eq_left h2',
        hagree u₁ hu₁ u₂ hu₂, hagree u₁ hu₁ v₂ hv₂, hagree v₁ hv₁ u₂ hu₂, hagree v₁ hv₁ v₂ hv₂,
        hagree u₂ hu₂ u₁ hu₁, hagree u₂ hu₂ v₁ hv₁, hagree v₂ hv₂ u₁ hu₁, hagree v₂ hv₂ v₁ hv₁]
  · have h1' := (hle v₁ hv₁ u₁ hu₁).mp h1; have h2' := (hle u₂ hu₂ v₂ hv₂).mp h2
    cases mode ⟨s(u₁, v₁), h₁⟩ <;> cases mode ⟨s(u₂, v₂), h₂⟩ <;>
      simp only [hchord, cylTopPos_straightUp, cylTopPos_straightDown, cylBotPos_straightUp,
        cylBotPos_straightDown, chordLo_mk, chordHi_mk,
        min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2,
        min_eq_right h1', max_eq_left h1', min_eq_left h2', max_eq_right h2',
        hagree u₁ hu₁ u₂ hu₂, hagree u₁ hu₁ v₂ hv₂, hagree v₁ hv₁ u₂ hu₂, hagree v₁ hv₁ v₂ hv₂,
        hagree u₂ hu₂ u₁ hu₁, hagree u₂ hu₂ v₁ hv₁, hagree v₂ hv₂ u₁ hu₁, hagree v₂ hv₂ v₁ hv₁]
  · have h1' := (hle v₁ hv₁ u₁ hu₁).mp h1; have h2' := (hle v₂ hv₂ u₂ hu₂).mp h2
    cases mode ⟨s(u₁, v₁), h₁⟩ <;> cases mode ⟨s(u₂, v₂), h₂⟩ <;>
      simp only [hchord, cylTopPos_straightUp, cylTopPos_straightDown, cylBotPos_straightUp,
        cylBotPos_straightDown, chordLo_mk, chordHi_mk,
        min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2,
        min_eq_right h1', max_eq_left h1', min_eq_right h2', max_eq_left h2',
        hagree u₁ hu₁ u₂ hu₂, hagree u₁ hu₁ v₂ hv₂, hagree v₁ hv₁ u₂ hu₂, hagree v₁ hv₁ v₂ hv₂,
        hagree u₂ hu₂ u₁ hu₁, hagree u₂ hu₂ v₁ hv₁, hagree v₂ hv₂ u₁ hu₁, hagree v₂ hv₂ v₁ hv₁]

/-- Agreement of the layer-0 rank table `(writeRanksM 0 p₀ (fun _ ↦ 0)).ret` with the global
layout `linearLayoutOfLayerOrdering L π` on all vertices in layer `0`. -/
theorem layer0_ranks_agree_global {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (hH : 0 < L.height) (π : LayerOrdering L) (p₀ : List (Fin n))
    (hp₀ : p₀.Perm ((bucketVertsM L).ret ⟨0, hH⟩))
    (hidx : ∀ (v : Fin n) (hv : L.layer v = ⟨0, hH⟩), p₀.idxOf v = (π ⟨0, hH⟩ ⟨v, hv⟩).val)
    {a b : Fin n} (ha : L.layer a = ⟨0, hH⟩) (hb : L.layer b = ⟨0, hH⟩) :
    (writeRanksM 0 p₀ (fun _ ↦ 0)).ret a < (writeRanksM 0 p₀ (fun _ ↦ 0)).ret b ↔
      (linearLayoutOfLayerOrdering L π a).val < (linearLayoutOfLayerOrdering L π b).val := by
  have hspec := bucketVertsM_spec L ⟨0, hH⟩
  have hnodup : p₀.Nodup := hp₀.nodup_iff.mpr hspec.1
  have hma : a ∈ p₀ := hp₀.mem_iff.mpr ((hspec.2.1 a).mpr ha)
  have hmb : b ∈ p₀ := hp₀.mem_iff.mpr ((hspec.2.1 b).mpr hb)
  rw [writeRanksM_ret_mem 0 p₀ _ hnodup hma, writeRanksM_ret_mem 0 p₀ _ hnodup hmb,
    zero_add, zero_add, hidx a ha, hidx b hb]
  have hsame := linearLayoutOfLayerOrdering_lt_iff_same_layer L π (ha.trans hb.symm)
  have hca := layerOrdering_apply_val_eq π ha
  have hcb := layerOrdering_apply_val_eq π hb
  change ((π ⟨0, hH⟩ ⟨a, ha⟩).val < (π ⟨0, hH⟩ ⟨b, hb⟩).val) ↔
    linearLayoutOfLayerOrdering L π a < linearLayoutOfLayerOrdering L π b
  rw [hsame, hca, hcb]

/-- Build the two-layer local position table for step `i` (`0 < i`) in `O(w)` time. -/
def buildLocalPosM {n : ℕ} (pPrev pCurr : List (Fin n)) : TimeM ℕ (Fin n → ℕ) := do
  let tbl₁ ← writeRanksM 1 pPrev (fun _ ↦ 0)
  writeRanksM (1 + pPrev.length) pCurr tbl₁

theorem buildLocalPosM_time {n : ℕ} (pPrev pCurr : List (Fin n)) :
    (buildLocalPosM pPrev pCurr).time = pPrev.length + pCurr.length + 2 := by
  simp only [buildLocalPosM, time_bind, writeRanksM_time]
  omega

/-- Exact equality between `(buildLocalPosM pPrev pCurr).ret` and `localLayerPos`. -/
theorem buildLocalPosM_eq_localLayerPos {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (i : Fin L.height) (hi : 0 < i.val) (π : LayerOrdering L)
    (pPrev pCurr : List (Fin n))
    (hPrev : pPrev.Perm ((bucketVertsM L).ret ⟨i.val - 1, by omega⟩))
    (hCurr : pCurr.Perm ((bucketVertsM L).ret i))
    (hidxPrev : ∀ (v : Fin n) (hv : L.layer v = ⟨i.val - 1, by omega⟩),
      pPrev.idxOf v = (π ⟨i.val - 1, by omega⟩ ⟨v, hv⟩).val)
    (hidxCurr : ∀ (v : Fin n) (hv : L.layer v = i), pCurr.idxOf v = (π i ⟨v, hv⟩).val)
    (v : Fin n) :
    (buildLocalPosM pPrev pCurr).ret v =
      localLayerPos L i hi (π ⟨i.val - 1, by omega⟩) (π i) v := by
  have hspPrev := bucketVertsM_spec L ⟨i.val - 1, by omega⟩
  have hspCurr := bucketVertsM_spec L i
  have hnPrev : pPrev.Nodup := hPrev.nodup_iff.mpr hspPrev.1
  have hnCurr : pCurr.Nodup := hCurr.nodup_iff.mpr hspCurr.1
  have hlenPrev : pPrev.length = (L.layerFinset ⟨i.val - 1, by omega⟩).card :=
    hPrev.length_eq.trans hspPrev.2.2
  simp only [buildLocalPosM, ret_bind]
  by_cases hp : L.layer v = ⟨i.val - 1, by omega⟩
  · have hc_not : L.layer v ≠ i := fun hc ↦ by
      have hval := congrArg Fin.val (hp.symm.trans hc); dsimp only at hval; omega
    have hnotCurr : v ∉ pCurr := fun hm ↦ hc_not ((hspCurr.2.1 v).mp (hCurr.mem_iff.mp hm))
    have hmemPrev : v ∈ pPrev := hPrev.mem_iff.mpr ((hspPrev.2.1 v).mpr hp)
    rw [writeRanksM_ret_not_mem _ pCurr _ hnotCurr, writeRanksM_ret_mem 1 pPrev _ hnPrev hmemPrev,
      hidxPrev v hp, localLayerPos_of_eq_prev i hi _ _ hp]
  · by_cases hc : L.layer v = i
    · have hmemCurr : v ∈ pCurr := hCurr.mem_iff.mpr ((hspCurr.2.1 v).mpr hc)
      rw [writeRanksM_ret_mem _ pCurr _ hnCurr hmemCurr, hlenPrev, hidxCurr v hc,
        localLayerPos_of_eq_curr i hi _ _ hc]
    · have hnotPrev : v ∉ pPrev := fun hm ↦ hp ((hspPrev.2.1 v).mp (hPrev.mem_iff.mp hm))
      have hnotCurr : v ∉ pCurr := fun hm ↦ hc ((hspCurr.2.1 v).mp (hCurr.mem_iff.mp hm))
      rw [writeRanksM_ret_not_mem _ pCurr _ hnotCurr, writeRanksM_ret_not_mem 1 pPrev _ hnotPrev,
        localLayerPos_of_ne i hi _ _ hp hc]

private lemma layerOrdering_cast_val {n : ℕ} {G : SimpleGraph (Fin n)} {L : Layering G}
    (π : LayerOrdering L) {i j : Fin L.height} (hij : i = j) (v : Fin n) (hv : L.layer v = i) :
    (π i ⟨v, hv⟩).val = (π j ⟨v, hv.trans hij⟩).val := by
  subst hij; rfl

/-- Endpoint-agreement theorem for edges `(u₁, v₁)` (max-layer `i - 1` or `i`) and `(u₂, v₂)`
(max-layer `i`): `buildLocalPosM` agrees strictly with `linearLayoutOfLayerOrdering` on all
pairwise comparisons among `{u₁, v₁, u₂, v₂}`. -/
theorem local_order_agrees_on_endpoints {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (i : Fin L.height) (hi : 0 < i.val) (π : LayerOrdering L)
    (pPrev pCurr : List (Fin n))
    (hPrev : pPrev.Perm ((bucketVertsM L).ret ⟨i.val - 1, by omega⟩))
    (hCurr : pCurr.Perm ((bucketVertsM L).ret i))
    (hidxPrev : ∀ (v : Fin n) (hv : L.layer v = ⟨i.val - 1, by omega⟩),
      pPrev.idxOf v = (π ⟨i.val - 1, by omega⟩ ⟨v, hv⟩).val)
    (hidxCurr : ∀ (v : Fin n) (hv : L.layer v = i), pCurr.idxOf v = (π i ⟨v, hv⟩).val)
    {u₁ v₁ u₂ v₂ : Fin n} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hm₁ : max (L.layer u₁) (L.layer v₁) = ⟨i.val - 1, by omega⟩ ∨
      max (L.layer u₁) (L.layer v₁) = i)
    (hm₂ : max (L.layer u₂) (L.layer v₂) = i)
    {a b : Fin n} (ha : a ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n)))
    (hb : b ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n))) :
    (buildLocalPosM pPrev pCurr).ret a < (buildLocalPosM pPrev pCurr).ret b ↔
      (linearLayoutOfLayerOrdering L π a).val < (linearLayoutOfLayerOrdering L π b).val := by
  by_cases hab : a = b
  · subst hab; simp
  rw [buildLocalPosM_eq_localLayerPos L i hi π pPrev pCurr hPrev hCurr hidxPrev hidxCurr a,
    buildLocalPosM_eq_localLayerPos L i hi π pPrev pCurr hPrev hCurr hidxPrev hidxCurr b]
  have hs₁ : Nat.dist (L.layer u₁).val (L.layer v₁).val ≤ 1 := L.span_le_one h₁
  have hs₂ : Nat.dist (L.layer u₂).val (L.layer v₂).val ≤ 1 := L.span_le_one h₂
  rw [Nat.dist] at hs₁ hs₂
  have hmax1 : max (L.layer u₁).val (L.layer v₁).val = i.val - 1 ∨
      max (L.layer u₁).val (L.layer v₁).val = i.val := by
    rcases hm₁ with h | h
    · left; have := congrArg Fin.val h; simpa [Fin.val_max] using this
    · right; have := congrArg Fin.val h; simpa [Fin.val_max] using this
  have hmax2 : max (L.layer u₂).val (L.layer v₂).val = i.val := by
    have := congrArg Fin.val hm₂; simpa [Fin.val_max] using this
  have hbound : ∀ x ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n)), (L.layer x).val ≤ i.val := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hmax1 with h | h <;> omega
  have hnotboth : ¬ ((L.layer a).val < i.val - 1 ∧ (L.layer b).val < i.val - 1) := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | (rcases hmax1 with h | h <;> omega)
  exact localLayerPos_lt_iff π i hi (hbound a ha) (hbound b hb) hnotboth

end LocalCongruence

/-! ### Per-layer edge-label table writer -/

section EdgeLabels

/-- Write an edge-label function `f : Fin es.length → β` into an `O(1)` lookup table,
charging `es.length + 1` ticks. -/
def writeEdgeLabelsM {n : ℕ} {β : Type*} :
    (es : List (Fin n × Fin n)) → (Fin es.length → β) → ((Fin n × Fin n) → β) →
      TimeM ℕ ((Fin n × Fin n) → β)
  | [], _, tbl => do ✓ (pure tbl)
  | e :: es, f, tbl => do
      ✓ (writeEdgeLabelsM es (Fin.tail f) (fun x ↦ if x = e then f 0 else tbl x))

theorem writeEdgeLabelsM_time {n : ℕ} {β : Type*} (es : List (Fin n × Fin n))
    (f : Fin es.length → β) (tbl : (Fin n × Fin n) → β) :
    (writeEdgeLabelsM es f tbl).time = es.length + 1 := by
  induction es generalizing tbl with
  | nil => simp [writeEdgeLabelsM]
  | cons e es ih =>
      simp only [writeEdgeLabelsM, List.length_cons, time_bind, time_tick, ih]
      omega

theorem writeEdgeLabelsM_ret_not_mem {n : ℕ} {β : Type*} (es : List (Fin n × Fin n))
    (f : Fin es.length → β) (tbl : (Fin n × Fin n) → β)
    {x : Fin n × Fin n} (hx : x ∉ es) :
    (writeEdgeLabelsM es f tbl).ret x = tbl x := by
  induction es generalizing tbl with
  | nil => rfl
  | cons e es ih =>
      have hxe : x ≠ e := fun h ↦ hx (h ▸ List.mem_cons_self)
      have hx' : x ∉ es := fun h ↦ hx (List.mem_cons_of_mem e h)
      simp only [writeEdgeLabelsM, ret_bind]
      rw [ih (Fin.tail f) _ hx']
      simp [hxe]

theorem writeEdgeLabelsM_ret_getElem {n : ℕ} {β : Type*} (es : List (Fin n × Fin n))
    (f : Fin es.length → β) (tbl : (Fin n × Fin n) → β) (hnodup : es.Nodup)
    (k : Fin es.length) :
    (writeEdgeLabelsM es f tbl).ret es[k.val] = f k := by
  induction es generalizing tbl with
  | nil => exact Fin.elim0 k
  | cons e es ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨he_not, hes⟩
      simp only [writeEdgeLabelsM, ret_bind]
      cases k using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, List.getElem_cons_zero]
          rw [writeEdgeLabelsM_ret_not_mem es (Fin.tail f) _ he_not]
          simp
      | succ k' =>
          simp only [Fin.val_succ, List.getElem_cons_succ]
          exact ih (Fin.tail f) _ hes k'

theorem writeEdgeLabelsM_ret_mem {n : ℕ} {β : Type*} (es : List (Fin n × Fin n))
    (f : Fin es.length → β) (tbl : (Fin n × Fin n) → β) (hnodup : es.Nodup)
    {x : Fin n × Fin n} (hx : x ∈ es) :
    (writeEdgeLabelsM es f tbl).ret x =
      f ⟨es.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩ := by
  have hlt : es.idxOf x < es.length := List.idxOf_lt_length_iff.mpr hx
  have hget : es[es.idxOf x]'hlt = x := List.getElem_idxOf hlt
  have hres := writeEdgeLabelsM_ret_getElem es f tbl hnodup ⟨es.idxOf x, hlt⟩
  simpa [hget] using hres

end EdgeLabels

/-! ### Generic DP solver for permutation-only styles (Styles 1 and 2) -/

section PermOnlySolver

/-- Generic DP solver for permutation-only drawing styles (Styles 1 and 2): runs vertex/edge
bucketing, permutation enumeration, and layered DP in `TimeM ℕ`, then converts the optimal
permutation sequence into a `LayerOrdering L` (charging `n` ticks for layout output). -/
noncomputable def dpSolvePermOnlyM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n))
    (crossBool : (Fin n → ℕ) → (Fin n × Fin n) → (Fin n × Fin n) → Bool) :
    TimeM ℕ (ℕ × LayerOrdering L) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : 0 < L.height := L.height_pos
  let mVerts := bucketVertsM L
  let mEdges := bucketEdgesM L adj
  let mStates := buildTableM (fun i : Fin L.height ↦ permsM (mVerts.ret i))
  have hne : ∀ i : Fin L.height, mStates.ret i ≠ [] := fun i hnil ↦ by
    have hlen : (mStates.ret i).length = (mVerts.ret i).length.factorial := by
      rw [buildTableM_ret, permsM_length]
    rw [hnil, List.length_nil] at hlen
    have := Nat.factorial_pos (mVerts.ret i).length
    omega
  let baseCostM : List (Fin n) → TimeM ℕ ℕ := fun p₀ ↦ do
    let pos ← writeRanksM 0 p₀ (fun _ ↦ 0)
    withinCrossCountM (crossBool pos) (mEdges.ret ⟨0, hH⟩)
  let stepCostM : Fin (L.height - 1) → List (Fin n) → List (Fin n) → TimeM ℕ ℕ :=
    fun i pPrev pCurr ↦ do
      let pos ← buildLocalPosM pPrev pCurr
      let cw ← withinCrossCountM (crossBool pos) (mEdges.ret ⟨i.val + 1, by omega⟩)
      let cb ← betweenCrossCountM (crossBool pos)
        (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
      pure (cw + cb)
  let mDP := dpSolveM hH mStates.ret hne baseCostM stepCostM
  have hperm_seq : ∀ i : Fin L.height, (mDP.ret.2 i).Perm ((bucketVertsM L).ret i) := fun i ↦ by
    have hmem : mDP.ret.2 i ∈ mStates.ret i :=
      (dpSolveM_correct hH mStates.ret hne baseCostM stepCostM).1 i
    rw [buildTableM_ret, permsM_mem_iff] at hmem
    exact hmem
  ⟨(mDP.ret.1, fun i ↦ permListToLayerEquiv L i (mDP.ret.2 i) (hperm_seq i)),
    mVerts.time + mEdges.time + mStates.time + mDP.time + n⟩

/-- Exact global optimality of `dpSolvePermOnlyM` over all `LayerOrdering L`. -/
theorem dpSolvePermOnlyM_correct {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj)
    (crossBool : (Fin n → ℕ) → (Fin n × Fin n) → (Fin n × Fin n) → Bool)
    (R : (Fin n → ℕ) → G.edgeSet → G.edgeSet → Prop)
    (hRs : ∀ pos, Std.Symm (R pos))
    (hRi : ∀ pos, Std.Irrefl (R pos))
    (hloc : ∀ (π : LayerOrdering L) (e₁ e₂ : G.edgeSet),
      R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) e₁ e₂ →
      Nat.dist (L.edgeMaxLayer e₁).val (L.edgeMaxLayer e₂).val ≤ 1)
    (hbool : ∀ (pos : Fin n → ℕ) (p₁ p₂ : Fin n × Fin n)
      (h₁ : G.Adj p₁.1 p₁.2) (h₂ : G.Adj p₂.1 p₂.2),
      crossBool pos p₁ p₂ = true ↔ R pos ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩)
    (hcongr : ∀ (f g : Fin n → ℕ) {u₁ v₁ u₂ v₂ : Fin n}
      (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      (∀ a ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n)), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n)),
        f a < f b ↔ g a < g b) →
      (R f ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ ↔ R g ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩)) :
    let res := (dpSolvePermOnlyM hn L adj crossBool).ret
    (res.1 = by
      classical
      exact unorderedPairCount
        (R (fun v ↦ (linearLayoutOfLayerOrdering L res.2 v).val)) (hRs _)) ∧
    (∀ π : LayerOrdering L,
      res.1 ≤ by
        classical
        exact unorderedPairCount
          (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val)) (hRs _)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : 0 < L.height := L.height_pos
  unfold dpSolvePermOnlyM
  dsimp only
  set mVerts := bucketVertsM L
  set mEdges := bucketEdgesM L adj
  set mStates := buildTableM (fun i : Fin L.height ↦ permsM (mVerts.ret i))
  set baseCostM : List (Fin n) → TimeM ℕ ℕ := fun p₀ ↦ do
    let pos ← writeRanksM 0 p₀ (fun _ ↦ 0)
    withinCrossCountM (crossBool pos) (mEdges.ret ⟨0, hH⟩)
  set stepCostM : Fin (L.height - 1) → List (Fin n) → List (Fin n) → TimeM ℕ ℕ :=
    fun i pPrev pCurr ↦ do
      let pos ← buildLocalPosM pPrev pCurr
      let cw ← withinCrossCountM (crossBool pos) (mEdges.ret ⟨i.val + 1, by omega⟩)
      let cb ← betweenCrossCountM (crossBool pos)
        (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
      pure (cw + cb)
  have heval_seq : ∀ (seq : Fin L.height → List (Fin n)) (π : LayerOrdering L),
      (∀ i, (seq i).Perm (mVerts.ret i)) →
      (∀ i (v : Fin n) (hv : L.layer v = i), (seq i).idxOf v = (π i ⟨v, hv⟩).val) →
      (baseCostM (seq ⟨0, hH⟩)).ret +
        ∑ i : Fin (L.height - 1),
          (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret =
        unorderedPairCount
          (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val)) (hRs _) := by
    intro seq π hperm hidx
    let σpos : Fin n → ℕ := fun v ↦ (linearLayoutOfLayerOrdering L π v).val
    rw [unorderedPairCount_markov_decomp hH L.edgeMaxLayer (R σpos) (hRs σpos) (hRi σpos)
      (hloc π)]
    have hbase_eq : (baseCostM (seq ⟨0, hH⟩)).ret =
        withinPairCount (L.layerEdgeFinset ⟨0, hH⟩) (R σpos) (hRs σpos) := by
      simp only [baseCostM, ret_bind]
      refine withinCrossCountM_layerEdges_eq L hadj ⟨0, hH⟩ _ (R σpos) (hRs σpos) (hRi σpos)
        (fun p₁ p₂ _ _ h₁ h₂ hm₁ hm₂ ↦ ?_)
      rw [hbool _ p₁ p₂ h₁ h₂]
      refine hcongr _ σpos h₁ h₂ (fun a ha b hb ↦ ?_)
      have h0 : ∀ x ∈ ({p₁.1, p₁.2, p₂.1, p₂.2} : Set (Fin n)), L.layer x = ⟨0, hH⟩ := by
        intro x hx
        have hm1' : max (L.layer p₁.1).val (L.layer p₁.2).val = 0 := by
          have := congrArg Fin.val hm₁; simpa [Fin.val_max] using this
        have hm2' : max (L.layer p₂.1).val (L.layer p₂.2).val = 0 := by
          have := congrArg Fin.val hm₂; simpa [Fin.val_max] using this
        apply Fin.ext; dsimp only
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      exact layer0_ranks_agree_global L hH π (seq ⟨0, hH⟩) (hperm ⟨0, hH⟩) (hidx ⟨0, hH⟩)
        (h0 a ha) (h0 b hb)
    have hstep_eq : ∀ i : Fin (L.height - 1),
        (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret =
          withinPairCount (L.layerEdgeFinset ⟨i.val + 1, by omega⟩) (R σpos) (hRs σpos) +
          betweenPairCount (L.layerEdgeFinset ⟨i.val, by omega⟩)
            (L.layerEdgeFinset ⟨i.val + 1, by omega⟩) (R σpos) := by
      intro i
      let idx : Fin L.height := ⟨i.val + 1, by omega⟩
      have hidx_pos : 0 < idx.val := by dsimp only [idx]; omega
      have hprev_eq : (⟨idx.val - 1, by omega⟩ : Fin L.height) = ⟨i.val, by omega⟩ := by
        apply Fin.ext; dsimp only [idx]; omega
      simp only [stepCostM, ret_bind, ret_pure]
      congr 1
      · refine withinCrossCountM_layerEdges_eq L hadj idx _ (R σpos) (hRs σpos) (hRi σpos)
          (fun p₁ p₂ _ _ h₁ h₂ hm₁ hm₂ ↦ ?_)
        rw [hbool _ p₁ p₂ h₁ h₂]
        refine hcongr _ σpos h₁ h₂ (fun a ha b hb ↦ ?_)
        exact local_order_agrees_on_endpoints L idx hidx_pos π
          (seq ⟨i.val, by omega⟩) (seq idx) (hprev_eq ▸ hperm ⟨i.val, by omega⟩) (hperm idx)
          (fun v hv ↦ by
            rw [layerOrdering_cast_val π hprev_eq v hv]
            exact hidx ⟨i.val, by omega⟩ v (hv.trans hprev_eq))
          (hidx idx) h₁ h₂ (Or.inr hm₁) hm₂ ha hb
      · refine betweenCrossCountM_layerEdges_eq L hadj ⟨i.val, by omega⟩ idx _ (R σpos)
          (fun p₁ p₂ _ _ h₁ h₂ hm₁ hm₂ ↦ ?_)
        rw [hbool _ p₁ p₂ h₁ h₂]
        refine hcongr _ σpos h₁ h₂ (fun a ha b hb ↦ ?_)
        exact local_order_agrees_on_endpoints L idx hidx_pos π
          (seq ⟨i.val, by omega⟩) (seq idx) (hprev_eq ▸ hperm ⟨i.val, by omega⟩) (hperm idx)
          (fun v hv ↦ by
            rw [layerOrdering_cast_val π hprev_eq v hv]
            exact hidx ⟨i.val, by omega⟩ v (hv.trans hprev_eq))
          (hidx idx) h₁ h₂ (Or.inl (hm₁.trans hprev_eq.symm)) hm₂ ha hb
    rw [hbase_eq, Finset.sum_congr rfl (fun i _ ↦ hstep_eq i)]
    congr 1
    · congr 1; ext e; simp [L.mem_layerEdgeFinset_iff]
    · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      congr 1
      · congr 1; ext e; simp [L.mem_layerEdgeFinset_iff]
      · congr 1 <;> (ext e; simp [L.mem_layerEdgeFinset_iff])
  have hne : ∀ i : Fin L.height, mStates.ret i ≠ [] := fun i hnil ↦ by
    have hlen : (mStates.ret i).length = (mVerts.ret i).length.factorial := by
      rw [buildTableM_ret, permsM_length]
    rw [hnil, List.length_nil] at hlen
    have := Nat.factorial_pos (mVerts.ret i).length
    omega
  let mDP := dpSolveM hH mStates.ret hne baseCostM stepCostM
  have hdp_cor := dpSolveM_correct hH mStates.ret hne baseCostM stepCostM
  change mDP.ret.1 = unorderedPairCount (R (fun v ↦ (linearLayoutOfLayerOrdering L (fun i ↦
        permListToLayerEquiv L i (mDP.ret.2 i) _) v).val)) (hRs _) ∧
    ∀ π : LayerOrdering L, mDP.ret.1 ≤
      unorderedPairCount (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val)) (hRs _)
  refine ⟨?_, ?_⟩
  · rw [hdp_cor.2.1]
    exact heval_seq _ _ (fun i ↦ by
      have hm := hdp_cor.1 i; rw [buildTableM_ret, permsM_mem_iff] at hm; exact hm)
      (fun i v hv ↦ (permListToLayerEquiv_val L i _ _ v hv).symm)
  · intro π
    have hex : ∀ i : Fin L.height, ∃ p ∈ mStates.ret i,
        ∀ (v : Fin n) (hv : L.layer v = i), p.idxOf v = (π i ⟨v, hv⟩).val := fun i ↦ by
      rw [buildTableM_ret]
      exact exists_permList_of_layerEquiv L i (π i)
    let seq : Fin L.height → List (Fin n) := fun i ↦ (hex i).choose
    have hseq_mem : ∀ i, seq i ∈ mStates.ret i := fun i ↦ (hex i).choose_spec.1
    have hseq_perm : ∀ i, (seq i).Perm (mVerts.ret i) := fun i ↦ by
      have hm := hseq_mem i; rw [buildTableM_ret, permsM_mem_iff] at hm; exact hm
    calc mDP.ret.1 ≤ (baseCostM (seq ⟨0, hH⟩)).ret +
            ∑ i : Fin (L.height - 1),
              (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret :=
          hdp_cor.2.2 seq hseq_mem
      _ = unorderedPairCount (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val)) (hRs _) :=
          heval_seq seq π hseq_perm (fun i ↦ (hex i).choose_spec.2)

/-- Explicit `O(w^4 (w!)^2 n)` runtime bound for `dpSolvePermOnlyM`. -/
theorem dpSolvePermOnlyM_time_le {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj)
    (crossBool : (Fin n → ℕ) → (Fin n × Fin n) → (Fin n × Fin n) → Bool) :
    (dpSolvePermOnlyM hn L adj crossBool).time ≤
      120 * (L.width ^ 4 * (L.width.factorial) ^ 2 * n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : 0 < L.height := L.height_pos
  have hw : 1 ≤ L.width := L.one_le_width
  have hHn : L.height ≤ n := by simpa [Fintype.card_fin] using L.height_le_card
  set w := L.width
  set F := w.factorial
  have hF : 1 ≤ F := Nat.factorial_pos w
  have hw1 : w ≤ w ^ 4 := self_le_pow_four hw
  have hw2 : w ^ 2 ≤ w ^ 4 := sq_le_pow_four hw
  have h1w : 1 ≤ w ^ 4 := one_le_pow_four hw
  have hF2 : F ≤ F ^ 2 := self_le_sq F
  have h1F2 : 1 ≤ F ^ 2 := Nat.one_le_pow 2 F (by omega)
  have hwf_pos : 1 ≤ w ^ 4 * F ^ 2 := Nat.mul_pos h1w h1F2
  unfold dpSolvePermOnlyM
  dsimp only
  let mVerts := bucketVertsM L
  let mEdges := bucketEdgesM L adj
  let mStates := buildTableM (fun i : Fin L.height ↦ permsM (mVerts.ret i))
  let baseCostM : List (Fin n) → TimeM ℕ ℕ := fun p₀ ↦ do
    let pos ← writeRanksM 0 p₀ (fun _ ↦ 0)
    withinCrossCountM (crossBool pos) (mEdges.ret ⟨0, hH⟩)
  let stepCostM : Fin (L.height - 1) → List (Fin n) → List (Fin n) → TimeM ℕ ℕ :=
    fun i pPrev pCurr ↦ do
      let pos ← buildLocalPosM pPrev pCurr
      let cw ← withinCrossCountM (crossBool pos) (mEdges.ret ⟨i.val + 1, by omega⟩)
      let cb ← betweenCrossCountM (crossBool pos)
        (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
      pure (cw + cb)
  have hne : ∀ i : Fin L.height, mStates.ret i ≠ [] := fun i hnil ↦ by
    have hlen : (mStates.ret i).length = (mVerts.ret i).length.factorial := by
      rw [buildTableM_ret, permsM_length]
    rw [hnil, List.length_nil] at hlen
    have := Nat.factorial_pos (mVerts.ret i).length
    omega
  change mVerts.time + mEdges.time + mStates.time +
    (dpSolveM hH mStates.ret hne baseCostM stepCostM).time + n ≤ 120 * (w ^ 4 * F ^ 2 * n)
  have hS : ∀ i : Fin L.height, (mStates.ret i).length ≤ F := fun i ↦ by
    rw [buildTableM_ret, permsM_length, (bucketVertsM_spec L i).2.2]
    exact Nat.factorial_le (L.card_layerFinset_le_width i)
  have he_len : ∀ i : Fin L.height, (mEdges.ret i).length ≤ 2 * w ^ 2 := fun i ↦ by
    rw [(bucketEdgesM_spec L hadj i).2.2]
    exact layerEdge_card_le_two_sq L i
  have ht_verts : mVerts.time = n + 1 := bucketVertsM_time L
  have ht_edges : mEdges.time ≤ 6 * w * n := bucketEdgesM_time_le hn L hadj
  have ht_states : mStates.time ≤ 26 * (w ^ 4 * F ^ 2 * n) := by
    rw [buildTableM_time]
    have heach : ∀ i : Fin L.height, (permsM (mVerts.ret i)).time ≤ 24 * (w ^ 4 * F ^ 2) := by
      intro i
      have hlen : (mVerts.ret i).length ≤ w := by
        rw [(bucketVertsM_spec L i).2.2]; exact L.card_layerFinset_le_width i
      have hp := permsM_time_le (mVerts.ret i)
      have h1 : ((mVerts.ret i).length + 1) ^ 2 ≤ 4 * w ^ 2 := succ_sq_le_four_sq hw hlen
      have h2 : (mVerts.ret i).length.factorial ≤ F := Nat.factorial_le hlen
      calc (permsM (mVerts.ret i)).time
          ≤ 6 * ((mVerts.ret i).length + 1) ^ 2 * (mVerts.ret i).length.factorial := hp
        _ ≤ 6 * (4 * w ^ 2) * F := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) h2
        _ = 24 * (w ^ 2 * F) := by ring
        _ ≤ 24 * (w ^ 4 * F ^ 2) := Nat.mul_le_mul_left 24 (Nat.mul_le_mul hw2 hF2)
    have hsum : ∑ i : Fin L.height, (permsM (mVerts.ret i)).time ≤
        24 * (w ^ 4 * F ^ 2 * n) := by
      calc ∑ i : Fin L.height, (permsM (mVerts.ret i)).time
          ≤ ∑ _i : Fin L.height, (24 * (w ^ 4 * F ^ 2)) :=
            Finset.sum_le_sum (fun i _ ↦ heach i)
        _ = L.height * (24 * (w ^ 4 * F ^ 2)) := by simp
        _ ≤ n * (24 * (w ^ 4 * F ^ 2)) := Nat.mul_le_mul_right _ hHn
        _ = 24 * (w ^ 4 * F ^ 2 * n) := by ring
    have h2 : L.height + 1 ≤ 2 * (w ^ 4 * F ^ 2 * n) := by
      have : n ≤ w ^ 4 * F ^ 2 * n := Nat.le_mul_of_pos_left n hwf_pos
      omega
    omega
  have hC₀ : ∀ p₀ ∈ mStates.ret ⟨0, hH⟩, (baseCostM p₀).time ≤ 11 * w ^ 4 := by
    intro p₀ hp₀
    rw [buildTableM_ret, permsM_mem_iff] at hp₀
    have hp_len : p₀.length ≤ w := by
      rw [hp₀.length_eq, (bucketVertsM_spec L ⟨0, hH⟩).2.2]
      exact L.card_layerFinset_le_width ⟨0, hH⟩
    simp only [baseCostM, time_bind, writeRanksM_time]
    have hwc := withinCrossCountM_time_le (crossBool (writeRanksM 0 p₀ (fun _ ↦ 0)).ret)
      (mEdges.ret ⟨0, hH⟩)
    have hm := he_len ⟨0, hH⟩
    have hsq := sq_le_four_pow_four hm
    omega
  have hC₁ : ∀ (i : Fin (L.height - 1)) (pPrev : List (Fin n)),
      pPrev ∈ mStates.ret ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L.height 1)⟩ →
      ∀ (pCurr : List (Fin n)),
        pCurr ∈ mStates.ret ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ →
        (stepCostM i pPrev pCurr).time ≤ 22 * w ^ 4 := by
    intro i pPrev hP pCurr hC
    rw [buildTableM_ret, permsM_mem_iff] at hP hC
    have hPl : pPrev.length ≤ w := by
      rw [hP.length_eq, (bucketVertsM_spec L ⟨i.val, by omega⟩).2.2]
      exact L.card_layerFinset_le_width _
    have hCl : pCurr.length ≤ w := by
      rw [hC.length_eq, (bucketVertsM_spec L ⟨i.val + 1, by omega⟩).2.2]
      exact L.card_layerFinset_le_width _
    simp only [stepCostM, time_bind, time_pure, add_zero, buildLocalPosM_time]
    have hwc := withinCrossCountM_time_le (crossBool (buildLocalPosM pPrev pCurr).ret)
      (mEdges.ret ⟨i.val + 1, by omega⟩)
    have hbc := betweenCrossCountM_time_le (crossBool (buildLocalPosM pPrev pCurr).ret)
      (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
    have hm1 := he_len ⟨i.val, by omega⟩
    have hm2 := he_len ⟨i.val + 1, by omega⟩
    have hsq2 := sq_le_four_pow_four hm2
    have hmul : (mEdges.ret ⟨i.val, by omega⟩).length *
        ((mEdges.ret ⟨i.val + 1, by omega⟩).length + 2) ≤ 4 * w ^ 4 + 4 * w ^ 2 := by
      calc (mEdges.ret ⟨i.val, by omega⟩).length *
            ((mEdges.ret ⟨i.val + 1, by omega⟩).length + 2)
          ≤ (2 * w ^ 2) * (2 * w ^ 2 + 2) := Nat.mul_le_mul hm1 (by omega)
        _ = 4 * w ^ 4 + 4 * w ^ 2 := by ring
    omega
  have hdp_t : (dpSolveM hH mStates.ret hne baseCostM stepCostM).time ≤
      43 * (w ^ 4 * F ^ 2 * n) := by
    have h0 := dpSolveM_time_le hH mStates.ret hne baseCostM stepCostM hF hS hC₀ hC₁
    have h43 : 11 * w ^ 4 + 22 * w ^ 4 + 10 ≤ 43 * w ^ 4 := by omega
    calc (dpSolveM hH mStates.ret hne baseCostM stepCostM).time
        ≤ (11 * w ^ 4 + 22 * w ^ 4 + 10) * F ^ 2 * L.height := h0
      _ ≤ (43 * w ^ 4) * F ^ 2 * n :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h43) hHn
      _ = 43 * (w ^ 4 * F ^ 2 * n) := by ring
  have h1n : n ≤ w ^ 4 * F ^ 2 * n := Nat.le_mul_of_pos_left n hwf_pos
  have hwn : 6 * w * n ≤ 6 * (w ^ 4 * F ^ 2 * n) := by
    have : w ≤ w ^ 4 * F ^ 2 := hw1.trans (Nat.le_mul_of_pos_right _ h1F2)
    calc 6 * w * n = 6 * (w * n) := by ring
      _ ≤ 6 * (w ^ 4 * F ^ 2 * n) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right n this)
  omega

end PermOnlySolver

/-! ### Generic DP solver for permutation + edge-label styles (Styles 3, 4, and 5) -/

section PermAndLabelSolver

/-- Canonical oriented pair `(u, v)` with `u.val ≤ v.val` for an unordered pair
`e : Sym2 (Fin n)`. -/
def canonPair {n : ℕ} (e : Sym2 (Fin n)) : Fin n × Fin n :=
  Sym2.lift ⟨fun u v ↦ if u.val ≤ v.val then (u, v) else (v, u), fun u v ↦ by
    by_cases h1 : u.val ≤ v.val <;> by_cases h2 : v.val ≤ u.val
    · have heq : u = v := Fin.ext (le_antisymm h1 h2)
      subst heq; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · omega⟩ e

private lemma canonPair_mk_of_lt {n : ℕ} {u v : Fin n} (h : u.val < v.val) :
    canonPair s(u, v) = (u, v) := by
  unfold canonPair
  simp only [Sym2.lift_mk, h.le, ↓reduceIte]

/-- Reconstruct a global edge-label function `G.edgeSet → β` from per-layer edge label functions. -/
noncomputable def reconstructEdgeLabel {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (edges : Fin L.height → List (Fin n × Fin n)) {β : Type} (d0 : β)
    (f : ∀ i : Fin L.height, Fin (edges i).length → β) (e : G.edgeSet) : β :=
  let i := L.edgeMaxLayer e
  let p := canonPair e.1
  if h : p ∈ edges i then
    f i ⟨(edges i).idxOf p, List.idxOf_lt_length_iff.mpr h⟩
  else d0

private lemma reconstructEdgeLabel_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) {β : Type} (d0 : β)
    (f : ∀ i : Fin L.height, Fin ((bucketEdgesM L adj).ret i).length → β)
    (i : Fin L.height) {p : Fin n × Fin n} (hp : p ∈ (bucketEdgesM L adj).ret i)
    (hadj_p : G.Adj p.1 p.2) :
    reconstructEdgeLabel L (bucketEdgesM L adj).ret d0 f ⟨s(p.1, p.2), hadj_p⟩ =
      f i ⟨((bucketEdgesM L adj).ret i).idxOf p, List.idxOf_lt_length_iff.mpr hp⟩ := by
  have hspec := (bucketEdgesM_spec L hadj i).2.1 p |>.mp hp
  have hmax : L.edgeMaxLayer ⟨s(p.1, p.2), hadj_p⟩ = i := by
    rw [L.edgeMaxLayer_mk hadj_p]; exact hspec.2.2
  have hcp : canonPair s(p.1, p.2) = p := canonPair_mk_of_lt hspec.2.1
  subst hmax
  unfold reconstructEdgeLabel
  dsimp only
  simp only [hcp, hp, ↓reduceDIte]

/-- Generic DP solver for permutation + edge-label styles (Styles 3, 4, and 5): finds a layer
ordering `π : LayerOrdering L` and global edge assignment `lbl : G.edgeSet → β` minimizing a
Markov-local crossing relation `R` in time `O(w^4 (w!)^2 d^(3 w^2) n)` (`d = vals.length ≥ 2`). -/
noncomputable def dpSolvePermAndLabelM {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) (adj : Fin n → List (Fin n)) {β : Type} (vals : List β)
    (hvals : 2 ≤ vals.length) (d0 : β)
    (crossBool : (Fin n → ℕ) → ((Fin n × Fin n) → β) →
      (Fin n × Fin n) → (Fin n × Fin n) → Bool) :
    TimeM ℕ (ℕ × LayerOrdering L × (G.edgeSet → β)) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : 0 < L.height := L.height_pos
  let mVerts := bucketVertsM L
  let mEdges := bucketEdgesM L adj
  let State : Fin L.height → Type := fun i ↦ List (Fin n) × (Fin (mEdges.ret i).length → β)
  let buildLayerStates : ∀ i : Fin L.height, TimeM ℕ (List (State i)) := fun i ↦ do
    let ps ← permsM (mVerts.ret i)
    let asg ← assignmentsM vals (mEdges.ret i).length
    productListM ps asg
  let mStates := buildTableM buildLayerStates
  have hne : ∀ i : Fin L.height, mStates.ret i ≠ [] := fun i hnil ↦ by
    have hlen : (mStates.ret i).length =
        (mVerts.ret i).length.factorial * vals.length ^ (mEdges.ret i).length := by
      rw [buildTableM_ret]; dsimp only [buildLayerStates]
      rw [ret_bind, ret_bind, productListM_length, permsM_length, assignmentsM_length]
    have := Nat.mul_pos (Nat.factorial_pos (mVerts.ret i).length)
      (Nat.one_le_pow (mEdges.ret i).length vals.length (by omega))
    rw [hnil, List.length_nil] at hlen; omega
  let baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ := fun s₀ ↦ do
    let pos ← writeRanksM 0 s₀.1 (fun _ ↦ 0)
    let lbl ← writeEdgeLabelsM (mEdges.ret ⟨0, hH⟩) s₀.2 (fun _ ↦ d0)
    withinCrossCountM (crossBool pos lbl) (mEdges.ret ⟨0, hH⟩)
  let stepCostM : ∀ i : Fin (L.height - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ :=
    fun i sPrev sCurr ↦ do
      let pos ← buildLocalPosM sPrev.1 sCurr.1
      let lbl₁ ← writeEdgeLabelsM (mEdges.ret ⟨i.val, by omega⟩) sPrev.2 (fun _ ↦ d0)
      let lbl ← writeEdgeLabelsM (mEdges.ret ⟨i.val + 1, by omega⟩) sCurr.2 lbl₁
      let cw ← withinCrossCountM (crossBool pos lbl) (mEdges.ret ⟨i.val + 1, by omega⟩)
      let cb ← betweenCrossCountM (crossBool pos lbl)
        (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
      pure (cw + cb)
  let mDP := dpSolveM hH mStates.ret hne baseCostM stepCostM
  have hperm_seq : ∀ i : Fin L.height, (mDP.ret.2 i).1.Perm ((bucketVertsM L).ret i) := fun i ↦ by
    have hmem : mDP.ret.2 i ∈ mStates.ret i :=
      (dpSolveM_correct hH mStates.ret hne baseCostM stepCostM).1 i
    rw [buildTableM_ret] at hmem
    dsimp only [buildLayerStates] at hmem
    rw [ret_bind, ret_bind, productListM_mem_iff, permsM_mem_iff] at hmem
    exact hmem.1
  let π : LayerOrdering L := fun i ↦ permListToLayerEquiv L i (mDP.ret.2 i).1 (hperm_seq i)
  let lblGlobal : G.edgeSet → β := reconstructEdgeLabel L mEdges.ret d0 (fun i ↦ (mDP.ret.2 i).2)
  ⟨(mDP.ret.1, π, lblGlobal), mVerts.time + mEdges.time + mStates.time + mDP.time + n⟩

/-- Exact global optimality of `dpSolvePermAndLabelM` over all `LayerOrdering L` and edge
assignments `G.edgeSet → β`. -/
theorem dpSolvePermAndLabelM_correct {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj)
    {β : Type} (vals : List β) (hvals : 2 ≤ vals.length) (hvals_all : ∀ b : β, b ∈ vals) (d0 : β)
    (crossBool : (Fin n → ℕ) → ((Fin n × Fin n) → β) →
      (Fin n × Fin n) → (Fin n × Fin n) → Bool)
    (R : (Fin n → ℕ) → (G.edgeSet → β) → G.edgeSet → G.edgeSet → Prop)
    (hRs : ∀ pos lbl, Std.Symm (R pos lbl))
    (hRi : ∀ pos lbl, Std.Irrefl (R pos lbl))
    (hloc : ∀ (π : LayerOrdering L) (lbl : G.edgeSet → β) (e₁ e₂ : G.edgeSet),
      R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) lbl e₁ e₂ →
      Nat.dist (L.edgeMaxLayer e₁).val (L.edgeMaxLayer e₂).val ≤ 1)
    (hbool : ∀ (pos : Fin n → ℕ) (lbl : (Fin n × Fin n) → β) (lblG : G.edgeSet → β)
      (p₁ p₂ : Fin n × Fin n) (h₁ : G.Adj p₁.1 p₁.2) (h₂ : G.Adj p₂.1 p₂.2),
      lbl p₁ = lblG ⟨s(p₁.1, p₁.2), h₁⟩ → lbl p₂ = lblG ⟨s(p₂.1, p₂.2), h₂⟩ →
      (crossBool pos lbl p₁ p₂ = true ↔ R pos lblG ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩))
    (hcongr : ∀ (f g : Fin n → ℕ) (lblG : G.edgeSet → β) {u₁ v₁ u₂ v₂ : Fin n}
      (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      (∀ a ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n)), ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set (Fin n)),
        f a < f b ↔ g a < g b) →
      (R f lblG ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ ↔ R g lblG ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩)) :
    let res := (dpSolvePermAndLabelM hn L adj vals hvals d0 crossBool).ret
    (res.1 = by
      classical
      exact unorderedPairCount
        (R (fun v ↦ (linearLayoutOfLayerOrdering L res.2.1 v).val) res.2.2) (hRs _ _)) ∧
    (∀ (π : LayerOrdering L) (lbl : G.edgeSet → β),
      res.1 ≤ by
        classical
        exact unorderedPairCount
          (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) lbl) (hRs _ _)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : 0 < L.height := L.height_pos
  unfold dpSolvePermAndLabelM
  dsimp only
  set mVerts := bucketVertsM L
  set mEdges := bucketEdgesM L adj
  set State : Fin L.height → Type := fun i ↦ List (Fin n) × (Fin (mEdges.ret i).length → β)
  set buildLayerStates : ∀ i : Fin L.height, TimeM ℕ (List (State i)) := fun i ↦ do
    let ps ← permsM (mVerts.ret i)
    let asg ← assignmentsM vals (mEdges.ret i).length
    productListM ps asg
  set mStates := buildTableM buildLayerStates
  set baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ := fun s₀ ↦ do
    let pos ← writeRanksM 0 s₀.1 (fun _ ↦ 0)
    let lbl ← writeEdgeLabelsM (mEdges.ret ⟨0, hH⟩) s₀.2 (fun _ ↦ d0)
    withinCrossCountM (crossBool pos lbl) (mEdges.ret ⟨0, hH⟩)
  set stepCostM : ∀ i : Fin (L.height - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ :=
    fun i sPrev sCurr ↦ do
      let pos ← buildLocalPosM sPrev.1 sCurr.1
      let lbl₁ ← writeEdgeLabelsM (mEdges.ret ⟨i.val, by omega⟩) sPrev.2 (fun _ ↦ d0)
      let lbl ← writeEdgeLabelsM (mEdges.ret ⟨i.val + 1, by omega⟩) sCurr.2 lbl₁
      let cw ← withinCrossCountM (crossBool pos lbl) (mEdges.ret ⟨i.val + 1, by omega⟩)
      let cb ← betweenCrossCountM (crossBool pos lbl)
        (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
      pure (cw + cb)
  have heval_seq : ∀ (seq : ∀ i : Fin L.height, State i) (π : LayerOrdering L)
      (lblG : G.edgeSet → β),
      (∀ i, (seq i).1.Perm (mVerts.ret i)) →
      (∀ i (v : Fin n) (hv : L.layer v = i), (seq i).1.idxOf v = (π i ⟨v, hv⟩).val) →
      (∀ (i : Fin L.height) (p : Fin n × Fin n) (hp : p ∈ mEdges.ret i) (hadj_p : G.Adj p.1 p.2),
        (seq i).2 ⟨(mEdges.ret i).idxOf p, List.idxOf_lt_length_iff.mpr hp⟩ =
          lblG ⟨s(p.1, p.2), hadj_p⟩) →
      (baseCostM (seq ⟨0, hH⟩)).ret +
        ∑ i : Fin (L.height - 1),
          (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret =
        unorderedPairCount
          (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) lblG) (hRs _ _) := by
    intro seq π lblG hperm hidx hlbl
    let σpos : Fin n → ℕ := fun v ↦ (linearLayoutOfLayerOrdering L π v).val
    rw [unorderedPairCount_markov_decomp hH L.edgeMaxLayer (R σpos lblG) (hRs σpos lblG)
      (hRi σpos lblG) (hloc π lblG)]
    have hbase_eq : (baseCostM (seq ⟨0, hH⟩)).ret =
        withinPairCount (L.layerEdgeFinset ⟨0, hH⟩) (R σpos lblG) (hRs σpos lblG) := by
      simp only [baseCostM, ret_bind]
      have hsp0 := bucketEdgesM_spec L hadj ⟨0, hH⟩
      refine withinCrossCountM_layerEdges_eq L hadj ⟨0, hH⟩ _ (R σpos lblG) (hRs σpos lblG)
        (hRi σpos lblG) (fun p₁ p₂ hp₁ hp₂ h₁ h₂ hm₁ hm₂ ↦ ?_)
      have hl₁ : (writeEdgeLabelsM (mEdges.ret ⟨0, hH⟩) (seq ⟨0, hH⟩).2 (fun _ ↦ d0)).ret p₁ =
          lblG ⟨s(p₁.1, p₁.2), h₁⟩ := by
        rw [writeEdgeLabelsM_ret_mem _ _ _ hsp0.1 hp₁]; exact hlbl ⟨0, hH⟩ p₁ hp₁ h₁
      have hl₂ : (writeEdgeLabelsM (mEdges.ret ⟨0, hH⟩) (seq ⟨0, hH⟩).2 (fun _ ↦ d0)).ret p₂ =
          lblG ⟨s(p₂.1, p₂.2), h₂⟩ := by
        rw [writeEdgeLabelsM_ret_mem _ _ _ hsp0.1 hp₂]; exact hlbl ⟨0, hH⟩ p₂ hp₂ h₂
      rw [hbool _ _ lblG p₁ p₂ h₁ h₂ hl₁ hl₂]
      refine hcongr _ σpos lblG h₁ h₂ (fun a ha b hb ↦ ?_)
      have h0 : ∀ x ∈ ({p₁.1, p₁.2, p₂.1, p₂.2} : Set (Fin n)), L.layer x = ⟨0, hH⟩ := by
        intro x hx
        have hm1' : max (L.layer p₁.1).val (L.layer p₁.2).val = 0 := by
          have := congrArg Fin.val hm₁; simpa [Fin.val_max] using this
        have hm2' : max (L.layer p₂.1).val (L.layer p₂.2).val = 0 := by
          have := congrArg Fin.val hm₂; simpa [Fin.val_max] using this
        apply Fin.ext; dsimp only
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      exact layer0_ranks_agree_global L hH π (seq ⟨0, hH⟩).1 (hperm ⟨0, hH⟩) (hidx ⟨0, hH⟩)
        (h0 a ha) (h0 b hb)
    have hstep_eq : ∀ i : Fin (L.height - 1),
        (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret =
          withinPairCount (L.layerEdgeFinset ⟨i.val + 1, by omega⟩) (R σpos lblG) (hRs σpos lblG) +
          betweenPairCount (L.layerEdgeFinset ⟨i.val, by omega⟩)
            (L.layerEdgeFinset ⟨i.val + 1, by omega⟩) (R σpos lblG) := by
      intro i
      let prevIdx : Fin L.height := ⟨i.val, by omega⟩
      let idx : Fin L.height := ⟨i.val + 1, by omega⟩
      have hidx_pos : 0 < idx.val := by dsimp only [idx]; omega
      have hprev_eq : (⟨idx.val - 1, by omega⟩ : Fin L.height) = prevIdx := by
        apply Fin.ext; dsimp only [idx, prevIdx]; omega
      have hspPrev := bucketEdgesM_spec L hadj prevIdx
      have hspCurr := bucketEdgesM_spec L hadj idx
      have hdisj_e : ∀ p ∈ mEdges.ret prevIdx, p ∉ mEdges.ret idx := by
        intro p hp hq
        have h1 := ((hspPrev.2.1 p).mp hp).2.2
        have h2 := ((hspCurr.2.1 p).mp hq).2.2
        have hval := congrArg Fin.val (h1.symm.trans h2)
        dsimp only [prevIdx, idx] at hval; omega
      simp only [stepCostM, ret_bind, ret_pure]
      set lbl₁ := (writeEdgeLabelsM (mEdges.ret prevIdx) (seq prevIdx).2 (fun _ ↦ d0)).ret
      set lbl := (writeEdgeLabelsM (mEdges.ret idx) (seq idx).2 lbl₁).ret
      have hlbl_curr : ∀ (p : Fin n × Fin n) (hp : p ∈ mEdges.ret idx) (h : G.Adj p.1 p.2),
          lbl p = lblG ⟨s(p.1, p.2), h⟩ := by
        intro p hp h
        dsimp only [lbl]
        rw [writeEdgeLabelsM_ret_mem _ _ _ hspCurr.1 hp]
        exact hlbl idx p hp h
      have hlbl_prev : ∀ (p : Fin n × Fin n) (hp : p ∈ mEdges.ret prevIdx) (h : G.Adj p.1 p.2),
          lbl p = lblG ⟨s(p.1, p.2), h⟩ := by
        intro p hp h
        dsimp only [lbl]
        rw [writeEdgeLabelsM_ret_not_mem _ _ _ (hdisj_e p hp)]
        dsimp only [lbl₁]
        rw [writeEdgeLabelsM_ret_mem _ _ _ hspPrev.1 hp]
        exact hlbl prevIdx p hp h
      congr 1
      · refine withinCrossCountM_layerEdges_eq L hadj idx _ (R σpos lblG) (hRs σpos lblG)
          (hRi σpos lblG) (fun p₁ p₂ hp₁ hp₂ h₁ h₂ hm₁ hm₂ ↦ ?_)
        rw [hbool _ _ lblG p₁ p₂ h₁ h₂ (hlbl_curr p₁ hp₁ h₁) (hlbl_curr p₂ hp₂ h₂)]
        refine hcongr _ σpos lblG h₁ h₂ (fun a ha b hb ↦ ?_)
        exact local_order_agrees_on_endpoints L idx hidx_pos π
          (seq prevIdx).1 (seq idx).1 (hprev_eq ▸ hperm prevIdx) (hperm idx)
          (fun v hv ↦ by
            rw [layerOrdering_cast_val π hprev_eq v hv]
            exact hidx prevIdx v (hv.trans hprev_eq))
          (hidx idx) h₁ h₂ (Or.inr hm₁) hm₂ ha hb
      · refine betweenCrossCountM_layerEdges_eq L hadj prevIdx idx _ (R σpos lblG)
          (fun p₁ p₂ hp₁ hp₂ h₁ h₂ hm₁ hm₂ ↦ ?_)
        rw [hbool _ _ lblG p₁ p₂ h₁ h₂ (hlbl_prev p₁ hp₁ h₁) (hlbl_curr p₂ hp₂ h₂)]
        refine hcongr _ σpos lblG h₁ h₂ (fun a ha b hb ↦ ?_)
        exact local_order_agrees_on_endpoints L idx hidx_pos π
          (seq prevIdx).1 (seq idx).1 (hprev_eq ▸ hperm prevIdx) (hperm idx)
          (fun v hv ↦ by
            rw [layerOrdering_cast_val π hprev_eq v hv]
            exact hidx prevIdx v (hv.trans hprev_eq))
          (hidx idx) h₁ h₂ (Or.inl (hm₁.trans hprev_eq.symm)) hm₂ ha hb
    rw [hbase_eq, Finset.sum_congr rfl (fun i _ ↦ hstep_eq i)]
    congr 1
    · congr 1; ext e; simp [L.mem_layerEdgeFinset_iff]
    · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      congr 1
      · congr 1; ext e; simp [L.mem_layerEdgeFinset_iff]
      · congr 1 <;> (ext e; simp [L.mem_layerEdgeFinset_iff])
  have hne : ∀ i : Fin L.height, mStates.ret i ≠ [] := fun i hnil ↦ by
    have hlen : (mStates.ret i).length =
        (mVerts.ret i).length.factorial * vals.length ^ (mEdges.ret i).length := by
      rw [buildTableM_ret]; dsimp only [buildLayerStates]
      rw [ret_bind, ret_bind, productListM_length, permsM_length, assignmentsM_length]
    have := Nat.mul_pos (Nat.factorial_pos (mVerts.ret i).length)
      (Nat.one_le_pow (mEdges.ret i).length vals.length (by omega))
    rw [hnil, List.length_nil] at hlen; omega
  let mDP := dpSolveM hH mStates.ret hne baseCostM stepCostM
  have hdp_cor := dpSolveM_correct hH mStates.ret hne baseCostM stepCostM
  change mDP.ret.1 = unorderedPairCount
      (R (fun v ↦ (linearLayoutOfLayerOrdering L (fun i ↦
          permListToLayerEquiv L i (mDP.ret.2 i).1 _) v).val)
        (reconstructEdgeLabel L mEdges.ret d0 (fun i ↦ (mDP.ret.2 i).2))) (hRs _ _) ∧
    ∀ (π : LayerOrdering L) (lbl : G.edgeSet → β), mDP.ret.1 ≤
      unorderedPairCount (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) lbl) (hRs _ _)
  refine ⟨?_, ?_⟩
  · rw [hdp_cor.2.1]
    exact heval_seq _ _ _
      (fun i ↦ by
        have hm := hdp_cor.1 i
        rw [buildTableM_ret] at hm
        dsimp only [buildLayerStates] at hm
        rw [ret_bind, ret_bind, productListM_mem_iff, permsM_mem_iff] at hm
        exact hm.1)
      (fun i v hv ↦ (permListToLayerEquiv_val L i _ _ v hv).symm)
      (fun i p hp hadj_p ↦
        (reconstructEdgeLabel_eq_of_mem L hadj d0 (fun j ↦ (mDP.ret.2 j).2) i hp hadj_p).symm)
  · intro π lblG
    have hex : ∀ i : Fin L.height, ∃ p ∈ (permsM (mVerts.ret i)).ret,
        ∀ (v : Fin n) (hv : L.layer v = i), p.idxOf v = (π i ⟨v, hv⟩).val :=
      fun i ↦ exists_permList_of_layerEquiv L i (π i)
    let fEdge : ∀ i : Fin L.height, Fin (mEdges.ret i).length → β := fun i k ↦
      let p := (mEdges.ret i)[k.val]
      if h : G.Adj p.1 p.2 then lblG ⟨s(p.1, p.2), h⟩ else d0
    let seq : ∀ i : Fin L.height, State i := fun i ↦ ((hex i).choose, fEdge i)
    have hseq_mem : ∀ i, seq i ∈ mStates.ret i := fun i ↦ by
      rw [buildTableM_ret]
      dsimp only [buildLayerStates]
      rw [ret_bind, ret_bind, productListM_mem_iff]
      exact ⟨(hex i).choose_spec.1,
        assignmentsM_mem_of_forall vals (fEdge i) (fun k ↦ hvals_all _)⟩
    have hseq_perm : ∀ i, (seq i).1.Perm (mVerts.ret i) := fun i ↦
      (permsM_mem_iff (mVerts.ret i) (seq i).1).mp (hex i).choose_spec.1
    have hseq_lbl : ∀ (i : Fin L.height) (p : Fin n × Fin n) (hp : p ∈ mEdges.ret i)
        (hadj_p : G.Adj p.1 p.2),
        (seq i).2 ⟨(mEdges.ret i).idxOf p, List.idxOf_lt_length_iff.mpr hp⟩ =
          lblG ⟨s(p.1, p.2), hadj_p⟩ := by
      intro i p hp hadj_p
      dsimp only [seq, fEdge]
      have hget : (mEdges.ret i)[(mEdges.ret i).idxOf p]'(List.idxOf_lt_length_iff.mpr hp) = p :=
        List.getElem_idxOf _
      simp only [hget, hadj_p, ↓reduceDIte]
    calc mDP.ret.1 ≤ (baseCostM (seq ⟨0, hH⟩)).ret +
            ∑ i : Fin (L.height - 1),
              (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret :=
          hdp_cor.2.2 seq hseq_mem
      _ = unorderedPairCount
            (R (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) lblG) (hRs _ _) :=
          heval_seq seq π lblG hseq_perm (fun i ↦ (hex i).choose_spec.2) hseq_lbl

/-- Explicit `O(w^4 (w!)^2 d^(3 w^2) n)` runtime bound for `dpSolvePermAndLabelM`. -/
theorem dpSolvePermAndLabelM_time_le {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj)
    {β : Type} (vals : List β) (hvals : 2 ≤ vals.length) (d0 : β)
    (crossBool : (Fin n → ℕ) → ((Fin n × Fin n) → β) →
      (Fin n × Fin n) → (Fin n × Fin n) → Bool) :
    (dpSolvePermAndLabelM hn L adj vals hvals d0 crossBool).time ≤
      150 * (L.width ^ 4 * (L.width.factorial) ^ 2 *
        vals.length ^ (3 * L.width ^ 2) * n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : 0 < L.height := L.height_pos
  have hw : 1 ≤ L.width := L.one_le_width
  have hHn : L.height ≤ n := by simpa [Fintype.card_fin] using L.height_le_card
  set w := L.width
  set F := w.factorial
  set d := vals.length
  set m_w := w.choose 2 + w ^ 2
  set P := d ^ m_w
  set S := F * P
  have hF : 1 ≤ F := Nat.factorial_pos w
  have hP : 1 ≤ P := Nat.one_le_pow m_w d (by omega)
  have hS1 : 1 ≤ S := Nat.mul_pos hF hP
  have hw1 : w ≤ w ^ 4 := self_le_pow_four hw
  have hw2 : w ^ 2 ≤ w ^ 4 := sq_le_pow_four hw
  have h1w : 1 ≤ w ^ 4 := one_le_pow_four hw
  have hF2 : F ≤ F ^ 2 := self_le_sq F
  have h1F2 : 1 ≤ F ^ 2 := Nat.one_le_pow 2 F (by omega)
  have h1d3 : 1 ≤ d ^ (3 * w ^ 2) := Nat.one_le_pow _ d (by omega)
  have hP2 : P ^ 2 ≤ d ^ (3 * w ^ 2) := by
    have hsq : P ^ 2 = d ^ (2 * m_w) := by dsimp only [P]; rw [← pow_mul, mul_comm]
    rw [hsq]
    exact Nat.pow_le_pow_right (by omega) (two_mul_choose_two_add_sq_le_three_sq w)
  have hS2 : S ^ 2 ≤ F ^ 2 * d ^ (3 * w ^ 2) := by
    have hsq : S ^ 2 = F ^ 2 * P ^ 2 := by dsimp only [S]; ring
    rw [hsq]
    exact Nat.mul_le_mul_left (F ^ 2) hP2
  have hP_le_d3 : P ≤ d ^ (3 * w ^ 2) := (self_le_sq P).trans hP2
  have hbig : 1 ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) :=
    Nat.mul_pos (Nat.mul_pos h1w h1F2) h1d3
  unfold dpSolvePermAndLabelM
  dsimp only
  let mVerts := bucketVertsM L
  let mEdges := bucketEdgesM L adj
  let State : Fin L.height → Type := fun i ↦ List (Fin n) × (Fin (mEdges.ret i).length → β)
  let buildLayerStates : ∀ i : Fin L.height, TimeM ℕ (List (State i)) := fun i ↦ do
    let ps ← permsM (mVerts.ret i)
    let asg ← assignmentsM vals (mEdges.ret i).length
    productListM ps asg
  let mStates := buildTableM buildLayerStates
  let baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ := fun s₀ ↦ do
    let pos ← writeRanksM 0 s₀.1 (fun _ ↦ 0)
    let lbl ← writeEdgeLabelsM (mEdges.ret ⟨0, hH⟩) s₀.2 (fun _ ↦ d0)
    withinCrossCountM (crossBool pos lbl) (mEdges.ret ⟨0, hH⟩)
  let stepCostM : ∀ i : Fin (L.height - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ :=
    fun i sPrev sCurr ↦ do
      let pos ← buildLocalPosM sPrev.1 sCurr.1
      let lbl₁ ← writeEdgeLabelsM (mEdges.ret ⟨i.val, by omega⟩) sPrev.2 (fun _ ↦ d0)
      let lbl ← writeEdgeLabelsM (mEdges.ret ⟨i.val + 1, by omega⟩) sCurr.2 lbl₁
      let cw ← withinCrossCountM (crossBool pos lbl) (mEdges.ret ⟨i.val + 1, by omega⟩)
      let cb ← betweenCrossCountM (crossBool pos lbl)
        (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
      pure (cw + cb)
  have hne : ∀ i : Fin L.height, mStates.ret i ≠ [] := fun i hnil ↦ by
    have hlen : (mStates.ret i).length =
        (mVerts.ret i).length.factorial * vals.length ^ (mEdges.ret i).length := by
      rw [buildTableM_ret]; dsimp only [buildLayerStates]
      rw [ret_bind, ret_bind, productListM_length, permsM_length, assignmentsM_length]
    have := Nat.mul_pos (Nat.factorial_pos (mVerts.ret i).length)
      (Nat.one_le_pow (mEdges.ret i).length vals.length (by omega))
    rw [hnil, List.length_nil] at hlen; omega
  change mVerts.time + mEdges.time + mStates.time +
      (dpSolveM hH mStates.ret hne baseCostM stepCostM).time + n ≤
    150 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n)
  have hS : ∀ i : Fin L.height, (mStates.ret i).length ≤ S := fun i ↦ by
    rw [buildTableM_ret]
    dsimp only [buildLayerStates]
    rw [ret_bind, ret_bind, productListM_length, permsM_length, assignmentsM_length]
    have h1 : (mVerts.ret i).length.factorial ≤ F := by
      rw [(bucketVertsM_spec L i).2.2]
      exact Nat.factorial_le (L.card_layerFinset_le_width i)
    have h2 : d ^ (mEdges.ret i).length ≤ P := by
      rw [(bucketEdgesM_spec L hadj i).2.2]
      exact Nat.pow_le_pow_right (by omega) (L.card_layerEdgeFinset_le i)
    exact Nat.mul_le_mul h1 h2
  have he_len : ∀ i : Fin L.height, (mEdges.ret i).length ≤ 2 * w ^ 2 := fun i ↦ by
    rw [(bucketEdgesM_spec L hadj i).2.2]
    exact layerEdge_card_le_two_sq L i
  have ht_verts : mVerts.time = n + 1 := bucketVertsM_time L
  have ht_edges : mEdges.time ≤ 6 * w * n := bucketEdgesM_time_le hn L hadj
  have ht_states : mStates.time ≤ 50 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by
    rw [buildTableM_time]
    have heach : ∀ i : Fin L.height,
        (buildLayerStates i).time ≤ 48 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2)) := by
      intro i
      dsimp only [buildLayerStates]
      rw [time_bind, time_bind]
      have hlen_v : (mVerts.ret i).length ≤ w := by
        rw [(bucketVertsM_spec L i).2.2]; exact L.card_layerFinset_le_width i
      have hlen_e : (mEdges.ret i).length ≤ m_w := by
        rw [(bucketEdgesM_spec L hadj i).2.2]; exact L.card_layerEdgeFinset_le i
      have hp_len : (permsM (mVerts.ret i)).ret.length ≤ F := by
        rw [permsM_length]; exact Nat.factorial_le hlen_v
      have ha_len : (assignmentsM vals (mEdges.ret i).length).ret.length ≤ P := by
        rw [assignmentsM_length]; exact Nat.pow_le_pow_right (by omega) hlen_e
      have ht1 : (permsM (mVerts.ret i)).time ≤ 24 * (w ^ 2 * F) := by
        have hp := permsM_time_le (mVerts.ret i)
        have h1 := succ_sq_le_four_sq hw hlen_v
        have h2 : (mVerts.ret i).length.factorial ≤ F := Nat.factorial_le hlen_v
        calc (permsM (mVerts.ret i)).time
            ≤ 6 * ((mVerts.ret i).length + 1) ^ 2 * (mVerts.ret i).length.factorial := hp
          _ ≤ 6 * (4 * w ^ 2) * F := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) h2
          _ = 24 * (w ^ 2 * F) := by ring
      have ht2 : (assignmentsM vals (mEdges.ret i).length).time ≤ 16 * P :=
        (assignmentsM_time_le vals hvals (mEdges.ret i).length).trans
          (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) hlen_e))
      have ht3 : (productListM (permsM (mVerts.ret i)).ret
          (assignmentsM vals (mEdges.ret i).length).ret).time ≤ 6 * (F * P) := by
        have hpr := productListM_time_le (permsM (mVerts.ret i)).ret
          (assignmentsM vals (mEdges.ret i).length).ret
        have hmul : (permsM (mVerts.ret i)).ret.length *
            (3 + 2 * (assignmentsM vals (mEdges.ret i).length).ret.length) ≤ F * (3 + 2 * P) :=
          Nat.mul_le_mul hp_len (by omega)
        have h3F : 3 * F ≤ 3 * (F * P) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right F hP)
        have h1FP : 1 ≤ F * P := hS1
        have hring : F * (3 + 2 * P) = 3 * F + 2 * (F * P) := by ring
        omega
      have h1 : w ^ 2 * F ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) :=
        (Nat.mul_le_mul hw2 hF2).trans (Nat.le_mul_of_pos_right _ h1d3)
      have h2 : P ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) :=
        hP_le_d3.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h1w h1F2))
      have h3 : F * P ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) := by
        have hFP : F * P ≤ F ^ 2 * d ^ (3 * w ^ 2) := Nat.mul_le_mul hF2 hP_le_d3
        calc F * P ≤ F ^ 2 * d ^ (3 * w ^ 2) := hFP
          _ ≤ w ^ 4 * (F ^ 2 * d ^ (3 * w ^ 2)) := Nat.le_mul_of_pos_left _ h1w
          _ = w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) := by ring
      omega
    have hsum : ∑ i : Fin L.height, (buildLayerStates i).time ≤
        48 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by
      calc ∑ i : Fin L.height, (buildLayerStates i).time
          ≤ ∑ _i : Fin L.height, (48 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2))) :=
            Finset.sum_le_sum (fun i _ ↦ heach i)
        _ = L.height * (48 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2))) := by simp
        _ ≤ n * (48 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2))) := Nat.mul_le_mul_right _ hHn
        _ = 48 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by ring
    have h2 : L.height + 1 ≤ 2 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by
      have : n ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n := Nat.le_mul_of_pos_left n hbig
      omega
    omega
  have hC₀ : ∀ s₀ ∈ mStates.ret ⟨0, hH⟩, (baseCostM s₀).time ≤ 15 * w ^ 4 := by
    intro s₀ hs₀
    rw [buildTableM_ret] at hs₀
    dsimp only [buildLayerStates] at hs₀
    rw [ret_bind, ret_bind, productListM_mem_iff, permsM_mem_iff] at hs₀
    have hp_len : s₀.1.length ≤ w := by
      rw [hs₀.1.length_eq, (bucketVertsM_spec L ⟨0, hH⟩).2.2]
      exact L.card_layerFinset_le_width ⟨0, hH⟩
    simp only [baseCostM, time_bind, writeRanksM_time, writeEdgeLabelsM_time]
    have hwc := withinCrossCountM_time_le
      (crossBool (writeRanksM 0 s₀.1 (fun _ ↦ 0)).ret
        (writeEdgeLabelsM (mEdges.ret ⟨0, hH⟩) s₀.2 (fun _ ↦ d0)).ret)
      (mEdges.ret ⟨0, hH⟩)
    have hm := he_len ⟨0, hH⟩
    have hsq := sq_le_four_pow_four hm
    omega
  have hC₁ : ∀ (i : Fin (L.height - 1))
      (sPrev : State ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L.height 1)⟩),
      sPrev ∈ mStates.ret ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L.height 1)⟩ →
      ∀ (sCurr : State ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
        sCurr ∈ mStates.ret ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ →
        (stepCostM i sPrev sCurr).time ≤ 30 * w ^ 4 := by
    intro i sPrev hP' sCurr hC'
    rw [buildTableM_ret] at hP' hC'
    dsimp only [buildLayerStates] at hP' hC'
    rw [ret_bind, ret_bind, productListM_mem_iff, permsM_mem_iff] at hP' hC'
    have hPl : sPrev.1.length ≤ w := by
      rw [hP'.1.length_eq, (bucketVertsM_spec L ⟨i.val, by omega⟩).2.2]
      exact L.card_layerFinset_le_width _
    have hCl : sCurr.1.length ≤ w := by
      rw [hC'.1.length_eq, (bucketVertsM_spec L ⟨i.val + 1, by omega⟩).2.2]
      exact L.card_layerFinset_le_width _
    simp only [stepCostM, time_bind, time_pure, add_zero, buildLocalPosM_time,
      writeEdgeLabelsM_time]
    set pred := crossBool (buildLocalPosM sPrev.1 sCurr.1).ret
      (writeEdgeLabelsM (mEdges.ret ⟨i.val + 1, by omega⟩) sCurr.2
        (writeEdgeLabelsM (mEdges.ret ⟨i.val, by omega⟩) sPrev.2 (fun _ ↦ d0)).ret).ret
    have hwc := withinCrossCountM_time_le pred (mEdges.ret ⟨i.val + 1, by omega⟩)
    have hbc := betweenCrossCountM_time_le pred
      (mEdges.ret ⟨i.val, by omega⟩) (mEdges.ret ⟨i.val + 1, by omega⟩)
    have hm1 := he_len ⟨i.val, by omega⟩
    have hm2 := he_len ⟨i.val + 1, by omega⟩
    have hsq2 := sq_le_four_pow_four hm2
    have hmul : (mEdges.ret ⟨i.val, by omega⟩).length *
        ((mEdges.ret ⟨i.val + 1, by omega⟩).length + 2) ≤ 4 * w ^ 4 + 4 * w ^ 2 := by
      calc (mEdges.ret ⟨i.val, by omega⟩).length *
            ((mEdges.ret ⟨i.val + 1, by omega⟩).length + 2)
          ≤ (2 * w ^ 2) * (2 * w ^ 2 + 2) := Nat.mul_le_mul hm1 (by omega)
        _ = 4 * w ^ 4 + 4 * w ^ 2 := by ring
    omega
  have hdp_t : (dpSolveM hH mStates.ret hne baseCostM stepCostM).time ≤
      55 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by
    have h0 := dpSolveM_time_le hH mStates.ret hne baseCostM stepCostM hS1 hS hC₀ hC₁
    have h55 : 15 * w ^ 4 + 30 * w ^ 4 + 10 ≤ 55 * w ^ 4 := by omega
    calc (dpSolveM hH mStates.ret hne baseCostM stepCostM).time
        ≤ (15 * w ^ 4 + 30 * w ^ 4 + 10) * S ^ 2 * L.height := h0
      _ ≤ (55 * w ^ 4) * (F ^ 2 * d ^ (3 * w ^ 2)) * n :=
          Nat.mul_le_mul (Nat.mul_le_mul h55 hS2) hHn
      _ = 55 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by ring
  have h1n : n ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n := Nat.le_mul_of_pos_left n hbig
  have hwn : 6 * w * n ≤ 6 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) := by
    have hwf : w ≤ w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) :=
      hw1.trans ((Nat.le_mul_of_pos_right _ h1F2).trans (Nat.le_mul_of_pos_right _ h1d3))
    calc 6 * w * n = 6 * (w * n) := by ring
      _ ≤ 6 * (w ^ 4 * F ^ 2 * d ^ (3 * w ^ 2) * n) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right n hwf)
  omega

end PermAndLabelSolver

end Papers.arxiv_2607_06968
