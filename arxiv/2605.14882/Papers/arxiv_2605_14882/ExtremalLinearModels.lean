module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.ExtremalCactusModels
public import Papers.arxiv_2605_14882.GraphPower

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_14882.GraphPowerCycles

/-!
# Extremal Linear `k`-Cactus Model `ℒ_{m,t}^{(k)}`

This module constructs the canonical extremal linear `k`-cactus `extLinearCactus k m t`
(`ℒ_{m,t}^{(k)}`, Figure 1 of `arXiv:2605.14882v1`), proves that it is isomorphic to the `k`-th
power of `extLinearCactus 2 m t`, establishes its linear `k`-cactus membership, size, cycle count,
and uniqueness up to isomorphism for `k = 2` (`iso_extLinearCactus_two_of_prop`), under standard
Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `ExtLinearCactusVert`, `extLinearHub`, `extLinearPendEdge`, `extLinearCycleEdge`,
  `extLinearCactus`, `extLinearCactus_order`, `extLinearCactus_size`, `isUniform_extLinearCactus`,
  `graphPowerExtLinearCactusTwoIso`, `isKCactus_graphPower_iff`,
  `isLinearKCactus_graphPower_iff`, `isKGraph_extLinearCactus_two`,
  `isLinearKCactus_extLinearCactus`, `isKCactus_extLinearCactus`, `extLinearCactus_cycleCount`,
  `iso_extLinearCactus_two_of_prop`.

## Source correspondence

- `arXiv:2605.14882v1`, Figure 1 (lines 227–486) and Section 4 (lines 1497–1507, 1592–1689).

## Formalization notes

None in this module.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

private lemma exists_two_inc_of_mem_edges {V : Type*} {H : Hypergraph V} :
    ∀ {a b : V} (p : H.Walk a b) {f : Set V}, f ∈ p.edges →
      ∃ x₁ x₂ : V, x₁ ∈ f ∧ x₂ ∈ f ∧ x₁ ≠ x₂ ∧
        x₁ ∈ p.vertices ∧ x₂ ∈ p.vertices ∧
        (x₁, f) ∈ walkCycleInc p ∧ (x₂, f) ∈ walkCycleInc p
  | _, _, .nil _, _, hf => by simp at hf
  | a, _, @Walk.cons _ _ _ v _ e _ ha hv hne q, f, hf => by
    simp only [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hq
    · exact ⟨a, v, ha, hv, hne, List.mem_cons_self,
        List.mem_cons_of_mem _ q.start_mem_vertices, by simp, by simp⟩
    · obtain ⟨x₁, x₂, h₁, h₂, hne', hv₁, hv₂, hi₁, hi₂⟩ := exists_two_inc_of_mem_edges q hq
      exact ⟨x₁, x₂, h₁, h₂, hne', List.mem_cons_of_mem _ hv₁, List.mem_cons_of_mem _ hv₂,
        Set.mem_union_right _ hi₁, Set.mem_union_right _ hi₂⟩


section ExtremalLinearKCactus

variable {V : Type*}

private lemma walkCycleInc_mem_iff_of_isUniform_two {H : Hypergraph V} (hu : H.IsUniform 2)
    {C : BergeCycle H} {x : V} {e : Set V} : (x, e) ∈ C.inc ↔ e ∈ C.edgeSet ∧ x ∈ e := by
  refine ⟨fun h ↦ ⟨(C.mem_of_mem_inc h).2.2, (C.mem_of_mem_inc h).1⟩, fun ⟨he, hx⟩ ↦ ?_⟩
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  rw [BergeCycle.edgeSet_ofWalk] at he; rw [BergeCycle.ofWalk_inc]
  obtain ⟨x₁, x₂, h₁, h₂, hne, _, _, hi₁, hi₂⟩ := exists_two_inc_of_mem_edges w he
  have hpair : e = {x₁, x₂} := eq_pair_of_isUniform_two hu (w.mem_edgeSet_of_mem_edges he) h₁ h₂ hne
  rw [hpair] at hx; rcases hx with rfl | rfl <;> assumption

private lemma bergeCycle_ext_of_isUniform_two {H : Hypergraph V} (hu : H.IsUniform 2)
    {C₁ C₂ : BergeCycle H} : C₁ = C₂ ↔ C₁.edgeSet = C₂.edgeSet :=
  ⟨congrArg BergeCycle.edgeSet, fun hed ↦ BergeCycle.ext (Set.ext fun ⟨_, _⟩ ↦ by
    simp only [walkCycleInc_mem_iff_of_isUniform_two hu, hed])⟩

/-- Canonical vertex type of the extremal linear `k`-cactus `extLinearCactus k m t`
(`ℒ_{m,t}^{(k)}`). -/
@[nolint defsWithUnderscore]
abbrev ExtLinearCactusVert (k m t : ℕ) : Type :=
  Unit ⊕ (Fin (m - 3 * t) × Fin (k - 1)) ⊕ (Fin t × Bool) ⊕ (Fin t × Fin 3 × Fin (k - 2))

/-- The universal center vertex `u` of `extLinearCactus k m t`. -/
@[nolint defsWithUnderscore]
def extLinearHub (k m t : ℕ) : ExtLinearCactusVert k m t := Sum.inl ()

lemma extLinearHub_def (k m t : ℕ) : extLinearHub k m t = Sum.inl () := by rfl

/-- The `i`-th pendant hyperedge of `extLinearCactus k m t`. -/
@[nolint defsWithUnderscore]
def extLinearPendEdge (k m t : ℕ) (i : Fin (m - 3 * t)) : Set (ExtLinearCactusVert k m t) :=
  insert (Sum.inl ()) {p | ∃ j : Fin (k - 1), p = Sum.inr (Sum.inl (i, j))}

/-- The `r`-th hyperedge (`r : Fin 3`) of the `c`-th `3`-cycle of `extLinearCactus k m t`. -/
@[nolint defsWithUnderscore]
def extLinearCycleEdge (k m t : ℕ) (c : Fin t) (r : Fin 3) : Set (ExtLinearCactusVert k m t) :=
  (match r.1 with
    | 0 => {Sum.inl (), Sum.inr (Sum.inr (Sum.inl (c, false)))}
    | 1 => {Sum.inr (Sum.inr (Sum.inl (c, false))), Sum.inr (Sum.inr (Sum.inl (c, true)))}
    | _ => {Sum.inr (Sum.inr (Sum.inl (c, true))), Sum.inl ()}) ∪
    {p | ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (c, r, j)))}

lemma extLinearPendEdge_def (k m t : ℕ) (i : Fin (m - 3 * t)) :
    extLinearPendEdge k m t i =
      insert (Sum.inl ()) {p | ∃ j : Fin (k - 1), p = Sum.inr (Sum.inl (i, j))} := by rfl

@[simp] theorem mem_extLinearPendEdge_iff {k m t : ℕ} {i : Fin (m - 3 * t)}
    {p : ExtLinearCactusVert k m t} :
    p ∈ extLinearPendEdge k m t i ↔
      p = Sum.inl () ∨ ∃ j : Fin (k - 1), p = Sum.inr (Sum.inl (i, j)) := by
  rw [extLinearPendEdge_def]; rfl

@[simp, grind =] theorem mem_extLinearCycleEdge_iff {k m t : ℕ} {c : Fin t} {r : Fin 3}
    {p : ExtLinearCactusVert k m t} :
    p ∈ extLinearCycleEdge k m t c r ↔
      (p = Sum.inl () ∧ (r = 0 ∨ r = 2)) ∨
        (p = Sum.inr (Sum.inr (Sum.inl (c, false))) ∧ (r = 0 ∨ r = 1)) ∨
        (p = Sum.inr (Sum.inr (Sum.inl (c, true))) ∧ (r = 1 ∨ r = 2)) ∨
        ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (c, r, j))) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
    rcases r with ⟨_ | _ | _ | _, hr⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  rcases hr with rfl | rfl | rfl
  · change p ∈ {Sum.inl (), Sum.inr (Sum.inr (Sum.inl (c, false)))} ∪
        {q | ∃ j : Fin (k - 2), q = Sum.inr (Sum.inr (Sum.inr (c, 0, j)))} ↔ _
    rcases p with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨c', b⟩ | ⟨c', r', j⟩ <;> (try cases b) <;> simp
  · change p ∈ {Sum.inr (Sum.inr (Sum.inl (c, false))),
          Sum.inr (Sum.inr (Sum.inl (c, true)))} ∪
        {q | ∃ j : Fin (k - 2), q = Sum.inr (Sum.inr (Sum.inr (c, 1, j)))} ↔ _
    rcases p with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨c', b⟩ | ⟨c', r', j⟩ <;> (try cases b) <;> simp
  · change p ∈ {Sum.inr (Sum.inr (Sum.inl (c, true))), Sum.inl ()} ∪
        {q | ∃ j : Fin (k - 2), q = Sum.inr (Sum.inr (Sum.inr (c, 2, j)))} ↔ _
    rcases p with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨c', b⟩ | ⟨c', r', j⟩ <;> (try cases b) <;> simp

private lemma mem_extLinearCycleEdge_corner {k m t : ℕ} {c c' : Fin t} {b : Bool} {r : Fin 3} :
    Sum.inr (Sum.inr (Sum.inl (c', b))) ∈ extLinearCycleEdge k m t c r ↔
      c' = c ∧ cond b (r = 1 ∨ r = 2) (r = 0 ∨ r = 1) := by
  fin_cases r <;> cases b <;> simp [extLinearCycleEdge]

/-- The extremal linear `k`-cactus `ℒ_{m,t}^{(k)}` with `m - 3t` pendant edges and `t` linear
`3`-cycles sharing `extLinearHub k m t`. -/
@[nolint defsWithUnderscore]
def extLinearCactus (k m t : ℕ) : Hypergraph (ExtLinearCactusVert k m t) where
  vertexSet := Set.univ
  edgeSet := Set.range (extLinearPendEdge k m t) ∪
    Set.range (fun p : Fin t × Fin 3 ↦ extLinearCycleEdge k m t p.1 p.2)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma extLinearCactus_def (k m t : ℕ) :
    V(extLinearCactus k m t) = Set.univ ∧ E(extLinearCactus k m t) =
      Set.range (extLinearPendEdge k m t) ∪
        Set.range (fun p : Fin t × Fin 3 ↦ extLinearCycleEdge k m t p.1 p.2) := ⟨by rfl, by rfl⟩

@[simp] theorem extLinearCactus_vertexSet (k m t : ℕ) :
    V(extLinearCactus k m t) = Set.univ := by rfl

@[simp] theorem extLinearCactus_edgeSet (k m t : ℕ) :
    E(extLinearCactus k m t) = Set.range (extLinearPendEdge k m t) ∪
      Set.range (fun p : Fin t × Fin 3 ↦ extLinearCycleEdge k m t p.1 p.2) := by rfl

@[grind =] theorem mem_extLinearCactus_edgeSet_iff {k m t : ℕ}
    {e : Set (ExtLinearCactusVert k m t)} :
    e ∈ E(extLinearCactus k m t) ↔
      (∃ i : Fin (m - 3 * t), extLinearPendEdge k m t i = e) ∨
        ∃ c : Fin t, ∃ r : Fin 3, extLinearCycleEdge k m t c r = e := by
  rw [extLinearCactus_edgeSet, Set.mem_union, Set.mem_range, Set.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨⟨c, r⟩, h⟩ ↦ ⟨c, r, h⟩, fun ⟨c, r, h⟩ ↦ ⟨(c, r), h⟩⟩

private lemma extLinearPendEdge_inj {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) :
    Function.Injective (extLinearPendEdge k m t) := fun i₁ i₂ heq ↦ by
  have hm := congrArg (Sum.inr (Sum.inl (i₁, ⟨0, by omega⟩)) ∈ ·) heq
  simpa using hm

private lemma extLinearCycleEdge_inj (k m t : ℕ) :
    Function.Injective (fun p : Fin t × Fin 3 ↦ extLinearCycleEdge k m t p.1 p.2) := by
  rintro ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ heq
  fin_cases r₁ <;> fin_cases r₂
  · obtain rfl : c₁ = c₂ := by
      simpa using congrArg (Sum.inr (Sum.inr (Sum.inl (c₁, false))) ∈ ·) heq
    rfl
  · have hm := congrArg (Sum.inl () ∈ ·) heq; simp at hm
  · have hm := congrArg (Sum.inr (Sum.inr (Sum.inl (c₁, false))) ∈ ·) heq; simp at hm
  · have hm := congrArg (Sum.inl () ∈ ·) heq; simp at hm
  · obtain rfl : c₁ = c₂ := by
      simpa using congrArg (Sum.inr (Sum.inr (Sum.inl (c₁, false))) ∈ ·) heq
    rfl
  · have hm := congrArg (Sum.inl () ∈ ·) heq; simp at hm
  · have hm := congrArg (Sum.inr (Sum.inr (Sum.inl (c₁, true))) ∈ ·) heq; simp at hm
  · have hm := congrArg (Sum.inl () ∈ ·) heq; simp at hm
  · obtain rfl : c₁ = c₂ := by simpa using congrArg (Sum.inr (Sum.inr (Sum.inl (c₁, true))) ∈ ·) heq
    rfl

private lemma extLinearPendEdge_ne_cycleEdge {k : ℕ} (hk : 2 ≤ k) (m t : ℕ)
    (i : Fin (m - 3 * t)) (c : Fin t) (r : Fin 3) :
    extLinearPendEdge k m t i ≠ extLinearCycleEdge k m t c r := fun heq ↦ by
  have hm := congrArg (Sum.inr (Sum.inl (i, ⟨0, by omega⟩)) ∈ ·) heq; simp at hm

/-- Order of `extLinearCactus k m t` when `2 ≤ k` and `3 * t ≤ m`: `(k - 1) * m + 1 - t`. -/
theorem extLinearCactus_order {k m t : ℕ} (hk : 2 ≤ k) (hmt : 3 * t ≤ m) :
    (extLinearCactus k m t).order = (k - 1) * m + 1 - t := by
  rw [order_def, extLinearCactus_vertexSet, Set.ncard_univ, Nat.card_sum, Nat.card_unique,
    Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_sum, Nat.card_prod,
    Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_prod, Nat.card_fin,
    Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hmul : 3 * t * (k - 1) = 3 * t + t * (3 * (k - 2)) := by
    rw [show k - 1 = (k - 2) + 1 by omega, mul_add, mul_one]; ring
  have hle : 3 * t + t * (3 * (k - 2)) ≤ m * (k - 1) :=
    hmul ▸ Nat.mul_le_mul_right (k - 1) hmt
  rw [Nat.sub_mul, mul_comm (k - 1) m]; omega

/-- For `2 ≤ k`, `extLinearCactus k m t` is `k`-uniform. -/
theorem isUniform_extLinearCactus {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) :
    (extLinearCactus k m t).IsUniform k := by
  rw [isUniform_def]; rintro _ he
  rcases mem_extLinearCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, r, rfl⟩
  · let g : Fin (k - 1) → ExtLinearCactusVert k m t := fun j ↦ Sum.inr (Sum.inl (i, j))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : ExtLinearCactusVert k m t | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    rw [extLinearPendEdge_def, hS]
    refine ⟨(Set.finite_univ.image g).insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by rintro ⟨j, hj⟩; simp [g] at hj) (Set.finite_univ.image g),
      Set.ncard_image_of_injective Set.univ hg, Set.ncard_univ, Nat.card_fin]; omega
  · let g : Fin (k - 2) → ExtLinearCactusVert k m t :=
      fun j ↦ Sum.inr (Sum.inr (Sum.inr (c, r, j)))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : ExtLinearCactusVert k m t | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    have hcard2 : ∀ {a b : ExtLinearCactusVert k m t}, a ≠ b →
        a ∉ g '' Set.univ → b ∉ g '' Set.univ →
        ({a, b} ∪ g '' Set.univ).Finite ∧ ({a, b} ∪ g '' Set.univ).ncard = k :=
      fun {a b} hab ha hb ↦ by
        have hdisj : Disjoint ({a, b} : Set _) (g '' Set.univ) :=
          Set.disjoint_left.mpr fun x hx ↦ hx.elim (· ▸ ha) (· ▸ hb)
        refine ⟨((Set.finite_singleton b).insert a).union (Set.finite_univ.image g), ?_⟩
        rw [Set.ncard_union_eq hdisj ((Set.finite_singleton b).insert a) (Set.finite_univ.image g),
          Set.ncard_pair hab, Set.ncard_image_of_injective Set.univ hg, Set.ncard_univ,
          Nat.card_fin]; omega
    fin_cases r <;> dsimp only [extLinearCycleEdge] <;> rw [hS]
    · exact hcard2 (by simp) (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact hcard2 (by simp) (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact hcard2 (by simp) (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)

/-- For `2 ≤ k`, `graphPower k (extLinearCactus 2 m t)` is canonically isomorphic to
`extLinearCactus k m t`. -/
@[nolint defsWithUnderscore]
noncomputable def graphPowerExtLinearCactusTwoIso {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) :
    (graphPower k (extLinearCactus 2 m t)).Iso (extLinearCactus k m t) := by
  let toRaw : ExtLinearCactusVert k m t →
      ExtLinearCactusVert 2 m t ⊕ (Set (ExtLinearCactusVert 2 m t) × Fin (k - 2))
    | Sum.inl () => Sum.inl (Sum.inl ())
    | Sum.inr (Sum.inl (i, j)) =>
      if hj : j.1 = 0 then Sum.inl (Sum.inr (Sum.inl (i, ⟨0, by decide⟩)))
      else Sum.inr (extLinearPendEdge 2 m t i, ⟨j.1 - 1, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inl (c, b))) => Sum.inl (Sum.inr (Sum.inr (Sum.inl (c, b))))
    | Sum.inr (Sum.inr (Sum.inr (c, r, j))) => Sum.inr (extLinearCycleEdge 2 m t c r, j)
  have hmem : ∀ p, toRaw p ∈ V(graphPower k (extLinearCactus 2 m t)) := by
    rintro (⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨c, b⟩ | ⟨c, r, j⟩)
    · exact mem_graphPower_vertexSet_inl.mpr (Set.mem_univ _)
    · dsimp only [toRaw]; split_ifs
      · exact mem_graphPower_vertexSet_inl.mpr (Set.mem_univ _)
      · exact mem_graphPower_vertexSet_inr.mpr
          (mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩))
    · exact mem_graphPower_vertexSet_inl.mpr (Set.mem_univ _)
    · exact mem_graphPower_vertexSet_inr.mpr
        (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩))
  let toFun : V(extLinearCactus k m t) → V(graphPower k (extLinearCactus 2 m t)) :=
    fun p ↦ ⟨toRaw p.1, hmem p.1⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun ⟨p₁, _⟩ ⟨p₂, _⟩ heq ↦ Subtype.ext ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have h : toRaw p₁ = toRaw p₂ := congrArg Subtype.val heq
      rcases p₁ with ⟨⟨⟩⟩ | ⟨i₁, j₁⟩ | ⟨c₁, b₁⟩ | ⟨c₁, r₁, j₁⟩ <;>
        rcases p₂ with ⟨⟨⟩⟩ | ⟨i₂, j₂⟩ | ⟨c₂, b₂⟩ | ⟨c₂, r₂, j₂⟩ <;>
        dsimp only [toRaw] at h
      · rfl
      · by_cases h₂ : j₂.1 = 0 <;> simp [h₂] at h
      · simp at h
      · simp at h
      · by_cases h₁ : j₁.1 = 0 <;> simp [h₁] at h
      · by_cases h₁ : j₁.1 = 0 <;> by_cases h₂ : j₂.1 = 0 <;> simp only [h₁, h₂, ↓reduceDIte] at h
        · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
          exact congrArg (fun p ↦ Sum.inr (Sum.inl p)) (Prod.ext h.1 (Fin.ext (h₁.trans h₂.symm)))
        · cases h
        · cases h
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          obtain rfl := extLinearPendEdge_inj (by decide) m t h.1
          have hval : j₁.1 - 1 = j₂.1 - 1 := by
            have := congrArg Fin.val h.2; dsimp at this; exact this
          have hj : j₁ = j₂ := Fin.ext (by omega)
          subst hj; rfl
      · by_cases h₁ : j₁.1 = 0 <;> simp [h₁] at h
      · by_cases h₁ : j₁.1 = 0
        · simp [h₁] at h
        · simp only [h₁, ↓reduceDIte] at h
          exact absurd (Prod.mk.inj (Sum.inr_injective h)).1
            (extLinearPendEdge_ne_cycleEdge (by decide) m t i₁ c₂ r₂)
      · simp at h
      · by_cases h₂ : j₂.1 = 0 <;> simp [h₂] at h
      · simpa using h
      · simp at h
      · simp at h
      · by_cases h₂ : j₂.1 = 0
        · simp [h₂] at h
        · simp only [h₂, ↓reduceDIte] at h
          exact absurd (Prod.mk.inj (Sum.inr_injective h)).1.symm
            (extLinearPendEdge_ne_cycleEdge (by decide) m t i₂ c₁ r₁)
      · simp at h
      · obtain ⟨he, hj⟩ := Prod.mk.inj (Sum.inr_injective h)
        have hcr := Prod.mk.inj (extLinearCycleEdge_inj 2 m t he)
        obtain rfl := hcr.1; obtain rfl := hcr.2; subst hj; rfl
    · rcases q with v | ⟨e, j⟩
      · rcases v with ⟨⟨⟩⟩ | ⟨i, j₀⟩ | ⟨c, b⟩ | ⟨_, _, j₀⟩
        · exact ⟨⟨Sum.inl (), Set.mem_univ _⟩, rfl⟩
        · obtain rfl : j₀ = ⟨0, by decide⟩ := Fin.ext (by omega)
          exact ⟨⟨Sum.inr (Sum.inl (i, ⟨0, by omega⟩)), Set.mem_univ _⟩,
            Subtype.ext (by simp [toFun, toRaw])⟩
        · exact ⟨⟨Sum.inr (Sum.inr (Sum.inl (c, b))), Set.mem_univ _⟩, rfl⟩
        · exact Fin.elim0 j₀
      · rcases mem_extLinearCactus_edgeSet_iff.mp (mem_graphPower_vertexSet_inr.mp hq) with
            ⟨i, rfl⟩ | ⟨c, r, rfl⟩
        · refine ⟨⟨Sum.inr (Sum.inl (i, ⟨j.1 + 1, by omega⟩)), Set.mem_univ _⟩,
            Subtype.ext (by simp [toFun, toRaw])⟩
        · exact ⟨⟨Sum.inr (Sum.inr (Sum.inr (c, r, j))), Set.mem_univ _⟩, rfl⟩
  let eqv : V(extLinearCactus k m t) ≃ V(graphPower k (extLinearCactus 2 m t)) :=
    Equiv.ofBijective toFun hbij
  have hK2 : IsKGraph 2 (extLinearCactus 2 m t) :=
    isKGraph_iff.mpr ⟨Set.finite_univ, isUniform_extLinearCactus (by decide) m t⟩
  have hmap_p : ∀ i, Hypergraph.mapSet eqv (extLinearPendEdge k m t i) =
      graphPowerEdge k (extLinearPendEdge 2 m t i) := fun i ↦ by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
      ((hK2.graphPower hk).isUniform.finite_of_mem
        (mem_graphPower_edgeSet_iff.mpr
          ⟨_, mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩), rfl⟩))
    · intro q hq; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hq
      rcases p with ⟨⟨⟩⟩ | ⟨i', j'⟩ | ⟨c, b⟩ | ⟨c, r, j'⟩
      · simp [eqv, toFun, toRaw]
      · simp only [mem_extLinearPendEdge_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
          Prod.mk.injEq, exists_eq_right', false_or] at hp
        subst hp; simp [eqv, toFun, toRaw]; split_ifs <;> simp
      · simp at hp
      · simp at hp
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_extLinearCactus hk m t).ncard_eq
          (mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩)),
        (hK2.graphPower hk).isUniform.ncard_eq (mem_graphPower_edgeSet_iff.mpr
          ⟨_, mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩), rfl⟩)]
  have hmap_c : ∀ c r, Hypergraph.mapSet eqv (extLinearCycleEdge k m t c r) =
      graphPowerEdge k (extLinearCycleEdge 2 m t c r) := fun c r ↦ by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
      ((hK2.graphPower hk).isUniform.finite_of_mem
        (mem_graphPower_edgeSet_iff.mpr
          ⟨_, mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩), rfl⟩))
    · intro q hq; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hq
      rcases p with ⟨⟨⟩⟩ | ⟨i', j'⟩ | ⟨c', b⟩ | ⟨c', r', j'⟩ <;>
        simp [eqv, toFun, toRaw] at hp ⊢ <;> simp_all
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_extLinearCactus hk m t).ncard_eq
          (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩)),
        (hK2.graphPower hk).isUniform.ncard_eq
          (mem_graphPower_edgeSet_iff.mpr
            ⟨_, mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩), rfl⟩)]
  refine (Iso.ofBijectiveEdges eqv ?_ ?_).symm
  · rintro e he; rcases mem_extLinearCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, r, rfl⟩
    · rw [hmap_p]; exact mem_graphPower_edgeSet_iff.mpr
        ⟨_, mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩), rfl⟩
    · rw [hmap_c]; exact mem_graphPower_edgeSet_iff.mpr
        ⟨_, mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩), rfl⟩
  · rintro _ hf; obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf
    rcases mem_extLinearCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, r, rfl⟩
    · rw [← hmap_p i, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩)
    · rw [← hmap_c c r, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩)

private def mapIncGP (k : ℕ) (I : Set (V × Set V)) :
    Set ((V ⊕ (Set V × Fin (k - 2))) × Set (V ⊕ (Set V × Fin (k - 2)))) :=
  {q | ∃ v e, (v, e) ∈ I ∧ q = (Sum.inl v, graphPowerEdge k e)}

private lemma isLeft_of_mem_walkVertices_graphPower {k : ℕ} {G : Hypergraph V}
    {p x : V ⊕ (Set V × Fin (k - 2))} {w' : (graphPower k G).Walk p p} (hw' : w'.IsCycle)
    (hx : x ∈ w'.vertices) : ∃ v : V, x = Sum.inl v := by
  cases x with
  | inl v => exact ⟨v, rfl⟩
  | inr q =>
    rcases q with ⟨e, i⟩
    obtain ⟨f₁, hf₁, f₂, hf₂, hne, hx₁, hx₂⟩ :=
      exists_two_mem_edges_of_mem_isCycle_vertices hw' hx
    obtain ⟨e₁, _, rfl⟩ := mem_graphPower_edgeSet_iff.mp (w'.mem_edgeSet_of_mem_edges hf₁)
    obtain ⟨e₂, _, rfl⟩ := mem_graphPower_edgeSet_iff.mp (w'.mem_edgeSet_of_mem_edges hf₂)
    exact (hne (congrArg (graphPowerEdge k)
      ((mem_graphPowerEdge_inr.mp hx₁).symm.trans (mem_graphPowerEdge_inr.mp hx₂)))).elim

private lemma mem_inc_graphPower_iff {k : ℕ} {G : Hypergraph V} (hu : G.IsUniform 2)
    (D : BergeCycle (graphPower k G))
    {x : V ⊕ (Set V × Fin (k - 2))} {f : Set (V ⊕ (Set V × Fin (k - 2)))} :
    (x, f) ∈ D.inc ↔ f ∈ D.edgeSet ∧ ∃ v : V, v ∈ Sum.inl ⁻¹' f ∧ x = Sum.inl v := by
  constructor
  · intro h
    have hmem := D.mem_of_mem_inc h
    refine ⟨hmem.2.2, ?_⟩
    rcases D.exists_eq_ofWalk with ⟨p, w', hw', rfl⟩
    have hxtr : x ∈ w'.vertices := by
      simpa [BergeCycle.traceVerts_ofWalk] using hmem.2.1
    obtain ⟨v, rfl⟩ := isLeft_of_mem_walkVertices_graphPower hw' hxtr
    exact ⟨v, hmem.1, rfl⟩
  · rintro ⟨hf, v, hvf, rfl⟩
    obtain ⟨e, heG, rfl⟩ := mem_graphPower_edgeSet_iff.mp (D.edgeSet_subset hf)
    rcases D.exists_eq_ofWalk with ⟨p, w', hw', rfl⟩
    rw [BergeCycle.edgeSet_ofWalk] at hf
    obtain ⟨x₁, x₂, hx₁, hx₂, hne, hv₁, hv₂, hi₁, hi₂⟩ := exists_two_inc_of_mem_edges w' hf
    obtain ⟨v₁, rfl⟩ := isLeft_of_mem_walkVertices_graphPower hw' hv₁
    obtain ⟨v₂, rfl⟩ := isLeft_of_mem_walkVertices_graphPower hw' hv₂
    have hpair : e = {v₁, v₂} := eq_pair_of_isUniform_two hu heG
      (mem_graphPowerEdge_inl.mp hx₁) (mem_graphPowerEdge_inl.mp hx₂)
      (fun h ↦ hne (congrArg Sum.inl h))
    have hve : v ∈ e := by simpa using hvf
    rw [hpair] at hve; rcases hve with rfl | rfl <;> simpa

private lemma bergeCycle_ext_graphPower {k : ℕ} {G : Hypergraph V} (hu : G.IsUniform 2)
    {D₁ D₂ : BergeCycle (graphPower k G)} : D₁ = D₂ ↔ D₁.edgeSet = D₂.edgeSet :=
  ⟨congrArg BergeCycle.edgeSet, fun hed ↦ BergeCycle.ext (Set.ext fun ⟨_, _⟩ ↦ by
    simp only [mem_inc_graphPower_iff hu, hed])⟩

/-- Explicit equivalence `BergeCycle G ≃ BergeCycle (graphPower k G)` when `G` is `2`-uniform. -/
@[nolint defsWithUnderscore]
noncomputable def bergeCycleGraphPowerEquiv (k : ℕ) {G : Hypergraph V} (hu : G.IsUniform 2) :
    BergeCycle G ≃ BergeCycle (graphPower k G) := by
  refine Equiv.ofBijective (fun C ↦ ⟨mapIncGP k C.inc, ?_⟩) ⟨fun C₁ C₂ heq ↦ ?_, fun D ↦ ?_⟩
  · rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
    let D₀ := BergeCycle.ofWalk (walkToGraphPower k w) (isCycle_walkToGraphPower_iff.mpr hw)
    refine ⟨Sum.inl u, walkToGraphPower k w, isCycle_walkToGraphPower_iff.mpr hw, ?_⟩
    change D₀.inc = mapIncGP k (BergeCycle.ofWalk w hw).inc
    ext ⟨x, f⟩
    rw [mem_inc_graphPower_iff hu D₀]
    have hD₀_ed : D₀.edgeSet = graphPowerEdge k '' (BergeCycle.ofWalk w hw).edgeSet := by
      simp [D₀, BergeCycle.edgeSet_ofWalk, Set.image, Set.ext_iff]
    simp only [hD₀_ed, mapIncGP, Set.mem_ofPred_eq, Set.mem_image,
      walkCycleInc_mem_iff_of_isUniform_two hu]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, v, hv, rfl⟩
      exact ⟨v, e, ⟨he, by simpa using hv⟩, rfl⟩
    · rintro ⟨v, e, ⟨he, hv⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨e, he, rfl⟩, v, by simpa using hv, rfl⟩
  · ext ⟨v, e⟩; have hmem := Set.ext_iff.mp (congrArg BergeCycle.inc heq)
      (Sum.inl v, graphPowerEdge k e)
    simpa [mapIncGP, Sum.inl_injective.eq_iff, (graphPowerEdge_injective k).eq_iff] using hmem
  · rcases D.exists_eq_ofWalk with ⟨p, w', hw', rfl⟩
    obtain ⟨S, ⟨u, w, hw, rfl⟩, hS⟩ := (isCycleEdgeSet_graphPower_iff (k := k) (G := G)).mp
      ⟨p, w', hw', (BergeCycle.edgeSet_ofWalk w' hw').symm⟩
    refine ⟨BergeCycle.ofWalk w hw, (bergeCycle_ext_graphPower hu).mpr ?_⟩
    rw [BergeCycle.edgeSet_ofWalk] at hS ⊢
    rw [← hS]; ext f
    simp only [BergeCycle.mem_edgeSet_iff, mapIncGP, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, v, e, hve, hq⟩
      have he : e ∈ (BergeCycle.ofWalk w hw).edgeSet := ⟨v, hve⟩
      rw [BergeCycle.edgeSet_ofWalk] at he
      exact ⟨e, he, (Prod.mk.inj hq).2.symm⟩
    · rintro ⟨e, he, rfl⟩
      have he' : e ∈ (BergeCycle.ofWalk w hw).edgeSet := by rwa [BergeCycle.edgeSet_ofWalk]
      obtain ⟨v, hve⟩ := he'
      exact ⟨Sum.inl v, v, e, hve, rfl⟩

@[simp] theorem bergeCycleGraphPowerEquiv_edgeSet (k : ℕ) {G : Hypergraph V} (hu : G.IsUniform 2)
    (C : BergeCycle G) :
    (bergeCycleGraphPowerEquiv k hu C).edgeSet = graphPowerEdge k '' C.edgeSet := by
  ext f; simp only [BergeCycle.mem_edgeSet_iff, bergeCycleGraphPowerEquiv,
    Equiv.ofBijective_apply, mapIncGP, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, v, e, hve, hq⟩; exact ⟨e, ⟨v, hve⟩, (Prod.mk.inj hq).2.symm⟩
  · rintro ⟨e, ⟨v, hve⟩, rfl⟩; exact ⟨Sum.inl v, v, e, hve, rfl⟩

@[simp] theorem bergeCycleGraphPowerEquiv_vertexSet (k : ℕ) {G : Hypergraph V} (hu : G.IsUniform 2)
    (C : BergeCycle G) :
    (bergeCycleGraphPowerEquiv k hu C).vertexSet = ⋃₀ (graphPowerEdge k '' C.edgeSet) := by
  rw [BergeCycle.vertexSet_def, bergeCycleGraphPowerEquiv_edgeSet k hu C]

/-- Taking the `k`-th power of a `2`-uniform hypergraph preserves `cycleCount`. -/
@[simp] theorem cycleCount_graphPower (k : ℕ) {G : Hypergraph V} (hu : G.IsUniform 2) :
    cycleCount (graphPower k G) = cycleCount G :=
  (Nat.card_congr (bergeCycleGraphPowerEquiv k hu)).symm

/-- For `2 ≤ k` and a `2`-graph `G`, `graphPower k G` is a `k`-cactus iff `G` is a `2`-cactus. -/
theorem isKCactus_graphPower_iff {k : ℕ} (hk : 2 ≤ k) {G : Hypergraph V} (hG : IsKGraph 2 G) :
    IsKCactus k (graphPower k G) ↔ IsKCactus 2 G := by
  have hcyc : (∀ D₁ D₂ : BergeCycle (graphPower k G), D₁ ≠ D₂ →
      (D₁.vertexSet ∩ D₂.vertexSet).ncard ≤ 1) ↔
      (∀ C₁ C₂ : BergeCycle G, C₁ ≠ C₂ → (C₁.vertexSet ∩ C₂.vertexSet).ncard ≤ 1) := by
    let e := bergeCycleGraphPowerEquiv k hG.isUniform
    refine ⟨fun h C₁ C₂ hne ↦ ?_, fun h D₁ D₂ hne ↦ ?_⟩
    · have hle := h (e C₁) (e C₂) (e.injective.ne hne)
      rwa [bergeCycleGraphPowerEquiv_vertexSet, bergeCycleGraphPowerEquiv_vertexSet,
        ncard_inter_sUnion_graphPowerEdge_le_one_iff hk hG C₁.edgeSet_subset,
        ← BergeCycle.vertexSet_def, ← BergeCycle.vertexSet_def] at hle
    · obtain ⟨C₁, rfl⟩ := e.surjective D₁; obtain ⟨C₂, rfl⟩ := e.surjective D₂
      have hle := h C₁ C₂ (fun heq ↦ hne (congrArg e heq))
      rw [bergeCycleGraphPowerEquiv_vertexSet, bergeCycleGraphPowerEquiv_vertexSet,
        ncard_inter_sUnion_graphPowerEdge_le_one_iff hk hG C₁.edgeSet_subset,
        ← BergeCycle.vertexSet_def, ← BergeCycle.vertexSet_def]
      exact hle
  rw [isKCactus_iff, isKCactus_iff]
  exact ⟨fun h ↦ ⟨hG.finite_vertexSet, hG.isUniform,
      (isConnected_graphPower_iff hG).mp h.2.2.1, hcyc.mp h.2.2.2⟩,
    fun h ↦ ⟨(hG.graphPower hk).finite_vertexSet, (hG.graphPower hk).isUniform,
      (isConnected_graphPower_iff hG).mpr h.2.2.1, hcyc.mpr h.2.2.2⟩⟩

/-- For `2 ≤ k` and a `2`-graph `G`, `graphPower k G` is a linear `k`-cactus iff `G` is a linear
`2`-cactus. -/
theorem isLinearKCactus_graphPower_iff {k : ℕ} (hk : 2 ≤ k) {G : Hypergraph V}
    (hG : IsKGraph 2 G) : IsLinearKCactus k (graphPower k G) ↔ IsLinearKCactus 2 G := by
  rw [isLinearKCactus_iff, isLinearKCactus_iff, isKCactus_graphPower_iff hk hG]
  exact ⟨fun h ↦ ⟨h.1, isLinear_of_isUniform_two hG.isUniform⟩,
    fun h ↦ ⟨h.1, isLinear_graphPower hG⟩⟩

theorem isKGraph_extLinearCactus_two (m t : ℕ) : IsKGraph 2 (extLinearCactus 2 m t) :=
  isKGraph_iff.mpr ⟨Set.finite_univ, isUniform_extLinearCactus (by decide) m t⟩

private lemma extLinearCactus_two_size {m t : ℕ} (hmt : 3 * t ≤ m) :
    (extLinearCactus 2 m t).size = m := by
  have hdisj : Disjoint (Set.range (extLinearPendEdge 2 m t))
      (Set.range (fun p : Fin t × Fin 3 ↦ extLinearCycleEdge 2 m t p.1 p.2)) :=
    Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨⟨c, r⟩, hc⟩ ↦
      extLinearPendEdge_ne_cycleEdge (by decide) m t i c r (hi.trans hc.symm)
  rw [size_def, extLinearCactus_edgeSet,
    Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective (extLinearPendEdge_inj (by decide) m t),
    Set.ncard_range_of_injective (extLinearCycleEdge_inj 2 m t),
    Nat.card_fin, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  omega

private def extLinearTwoCycle (m t : ℕ) (c : Fin t) : BergeCycle (extLinearCactus 2 m t) :=
  let u : ExtLinearCactusVert 2 m t := Sum.inl ()
  let a : ExtLinearCactusVert 2 m t := Sum.inr (Sum.inr (Sum.inl (c, false)))
  let b : ExtLinearCactusVert 2 m t := Sum.inr (Sum.inr (Sum.inl (c, true)))
  have huV : u ∈ V(extLinearCactus 2 m t) := by simp [u]
  have hne : ∀ {r₁ r₂ : Fin 3}, r₁ ≠ r₂ →
      extLinearCycleEdge 2 m t c r₁ ≠ extLinearCycleEdge 2 m t c r₂ :=
    fun hr he ↦ hr (Prod.mk.inj (extLinearCycleEdge_inj 2 m t he)).2
  BergeCycle.ofWalk
    (Walk.cons (u := u) (v := a) (extLinearCycleEdge 2 m t c 0)
      (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 0, rfl⟩))
      (by simp [u]) (by simp [a]) (by simp [u, a])
      (Walk.cons (u := a) (v := b) (extLinearCycleEdge 2 m t c 1)
        (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 1, rfl⟩))
        (by simp [a]) (by simp [b]) (by simp [a, b])
        (Walk.cons (u := b) (v := u) (extLinearCycleEdge 2 m t c 2)
          (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 2, rfl⟩))
          (by simp [b]) (by simp [u]) (by simp [b, u])
          (Walk.nil (u := u) huV))))
    (Walk.isCycle_iff.mpr ⟨by simp, by simp [u, a, b], by
      simp [hne (by decide : (0 : Fin 3) ≠ 1), hne (by decide : (0 : Fin 3) ≠ 2),
        hne (by decide : (1 : Fin 3) ≠ 2)]⟩)

private lemma extLinearCactus_two_degree_pendLeaf (m t : ℕ) (i : Fin (m - 3 * t))
    (j : Fin 1) : (extLinearCactus 2 m t).degree (Sum.inr (Sum.inl (i, j))) = 1 := by
  have heq : (extLinearCactus 2 m t).incEdges (Sum.inr (Sum.inl (i, j))) =
      {extLinearPendEdge 2 m t i} := by
    ext f; rw [mem_incEdges_iff, mem_extLinearCactus_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl ⟨i, rfl⟩, by simp⟩⟩
    rintro ⟨⟨i', rfl⟩ | ⟨c, r, rfl⟩, hm⟩
    · simp only [mem_extLinearPendEdge_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq, false_or] at hm
      obtain ⟨_, rfl, _⟩ := hm; rfl
    · simp at hm
  rw [degree_def, heq, Set.ncard_singleton]

private lemma extLinearCycleEdge_two_mem_iff {m t : ℕ} {c : Fin t} {r : Fin 3}
    {x : ExtLinearCactusVert 2 m t} (hx : x ∈ extLinearCycleEdge 2 m t c r) :
    x = Sum.inl () ∨ ∃ b : Bool, x = Sum.inr (Sum.inr (Sum.inl (c, b))) := by
  rcases mem_extLinearCycleEdge_iff.mp hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨j, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨false, rfl⟩
  · exact Or.inr ⟨true, rfl⟩
  · exact Fin.elim0 j

private lemma walk_no_inl_same_comp {m t : ℕ} {c₁ : Fin t} {b₁ : Bool}
    {x y : ExtLinearCactusVert 2 m t} (q : (extLinearCactus 2 m t).Walk x y) :
    ∀ {c₀ : Fin t} {b₀ : Bool},
      (∀ e ∈ q.edges, ∃ c r, e = extLinearCycleEdge 2 m t c r) →
      Sum.inl () ∉ q.vertices →
      x = Sum.inr (Sum.inr (Sum.inl (c₀, b₀))) →
      y = Sum.inr (Sum.inr (Sum.inl (c₁, b₁))) →
      c₀ = c₁ ∧ ∀ e ∈ q.edges, ∃ r, e = extLinearCycleEdge 2 m t c₀ r := by
  induction q with
  | nil _ =>
    intro c₀ b₀ _ _ hx hy
    have h := hx.symm.trans hy
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, fun _ hmem ↦ by simp at hmem⟩
  | @cons _ v _ e he hx hv _ r ih =>
    intro c₀ b₀ hce hno hx0 hy0
    simp only [Walk.vertices_cons, List.mem_cons, not_or] at hno
    obtain ⟨c, r₀, rfl⟩ := hce e (by simp)
    have hc : c = c₀ := (mem_extLinearCycleEdge_corner.mp (hx0 ▸ hx)).1.symm
    rcases extLinearCycleEdge_two_mem_iff hv with rfl | ⟨b', hv'⟩
    · exact (hno.2 r.start_mem_vertices).elim
    · obtain ⟨hc01, hr⟩ := ih (fun f hf ↦ hce f (List.mem_cons_of_mem _ hf)) hno.2 hv' hy0
      refine ⟨hc.symm.trans hc01, fun f hf ↦ ?_⟩
      rcases List.mem_cons.mp hf with rfl | hfr
      · exact ⟨r₀, hc ▸ rfl⟩
      · obtain ⟨r₁, rfl⟩ := hr f hfr; exact ⟨r₁, hc ▸ rfl⟩

private lemma walk_end_inl_same_comp {m t : ℕ}
    {x z : ExtLinearCactusVert 2 m t} (q : (extLinearCactus 2 m t).Walk x z) :
    ∀ {c₀ : Fin t} {b₀ : Bool}, z = Sum.inl () →
      (∀ e ∈ q.edges, ∃ c r, e = extLinearCycleEdge 2 m t c r) →
      q.vertices.Nodup →
      x = Sum.inr (Sum.inr (Sum.inl (c₀, b₀))) →
      ∀ e ∈ q.edges, ∃ r, e = extLinearCycleEdge 2 m t c₀ r := by
  induction q with
  | nil _ => intro _ _ hz _ _ hx; simp [hz] at hx
  | @cons _ v _ e he hx hv _ r ih =>
    intro c₀ b₀ hz hce hnd hx0
    obtain ⟨c, r₀, rfl⟩ := hce e (by simp)
    have hc : c = c₀ := (mem_extLinearCycleEdge_corner.mp (hx0 ▸ hx)).1.symm
    have hnd_r : r.vertices.Nodup := (List.nodup_cons.mp hnd).2
    rcases extLinearCycleEdge_two_mem_iff hv with rfl | ⟨b', hv'⟩
    · have hr_nil : r.edges = [] := by
        cases r with
        | nil _ => rfl
        | cons _ _ _ _ _ r' =>
          rw [Walk.vertices_cons, List.nodup_cons] at hnd_r
          exact (hnd_r.1 (hz ▸ r'.end_mem_vertices)).elim
      intro f hf; rcases List.mem_cons.mp hf with rfl | hfr
      · exact ⟨r₀, hc ▸ rfl⟩
      · simp [hr_nil] at hfr
    · have hr := ih hz (fun f hf ↦ hce f (List.mem_cons_of_mem _ hf)) hnd_r hv'
      intro f hf; rcases List.mem_cons.mp hf with rfl | hfr
      · exact ⟨r₀, hc ▸ rfl⟩
      · obtain ⟨r₁, rfl⟩ := hr f hfr; exact ⟨r₁, hc ▸ rfl⟩

private lemma walk_to_corner_same_comp {m t : ℕ} {c₀ : Fin t} {b₀ : Bool}
    {x z : ExtLinearCactusVert 2 m t} (q : (extLinearCactus 2 m t).Walk x z) :
    z = Sum.inr (Sum.inr (Sum.inl (c₀, b₀))) →
    (∀ e ∈ q.edges, ∃ c r, e = extLinearCycleEdge 2 m t c r) →
    q.vertices.Nodup →
    (x = Sum.inl () ∨ ∃ b', x = Sum.inr (Sum.inr (Sum.inl (c₀, b')))) →
    ∀ e ∈ q.edges, ∃ r, e = extLinearCycleEdge 2 m t c₀ r := by
  induction q with
  | nil _ => intro _ _ _ _ _ h; simp at h
  | @cons _ v _ e he hx hv hne r ih =>
    intro hz hce hnd hstart
    have hnd_r : r.vertices.Nodup := (List.nodup_cons.mp hnd).2
    have hnot_x : _ ∉ r.vertices := (List.nodup_cons.mp hnd).1
    obtain ⟨c, r₀, rfl⟩ := hce e (by simp)
    rcases hstart with rfl | ⟨b', rfl⟩
    · rcases extLinearCycleEdge_two_mem_iff hv with rfl | ⟨b', hv'⟩
      · exact (hne rfl).elim
      · obtain ⟨hc, hr⟩ := walk_no_inl_same_comp r
          (fun f hf ↦ hce f (List.mem_cons_of_mem _ hf)) hnot_x hv' hz
        intro f hf; rcases List.mem_cons.mp hf with rfl | hfr
        · exact ⟨r₀, hc ▸ rfl⟩
        · exact hc ▸ hr f hfr
    · have hc : c = c₀ := (mem_extLinearCycleEdge_corner.mp hx).1.symm
      have hr := ih hz (fun f hf ↦ hce f (List.mem_cons_of_mem _ hf)) hnd_r
        (hc ▸ extLinearCycleEdge_two_mem_iff hv)
      intro f hf; rcases List.mem_cons.mp hf with rfl | hfr
      · exact ⟨r₀, hc ▸ rfl⟩
      · exact hr f hfr

private lemma extLinearCactus_two_cycle_eq (m t : ℕ)
    (C : BergeCycle (extLinearCactus 2 m t)) : ∃ c : Fin t, C = extLinearTwoCycle m t c := by
  have hu2 := (isKGraph_extLinearCactus_two m t).isUniform
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  have hce : ∀ e ∈ w.edges, ∃ c : Fin t, ∃ r : Fin 3, e = extLinearCycleEdge 2 m t c r := by
    intro e he
    obtain ⟨x, hxw, y, hyw, hxy, hxe, hye⟩ := w.exists_mem_vertices_of_mem_edges he
    have hx2 := two_le_degree_of_mem_isCycle_vertices Set.finite_univ hw hxw
    have hy2 := two_le_degree_of_mem_isCycle_vertices Set.finite_univ hw hyw
    rcases mem_extLinearCactus_edgeSet_iff.mp (w.mem_edgeSet_of_mem_edges he) with
        ⟨i, rfl⟩ | ⟨c, r, rfl⟩
    · simp only [mem_extLinearPendEdge_iff] at hxe hye
      rcases hxe with rfl | ⟨j₁, rfl⟩ <;> rcases hye with rfl | ⟨j₂, rfl⟩
      · exact (hxy rfl).elim
      · rw [extLinearCactus_two_degree_pendLeaf] at hy2; omega
      · rw [extLinearCactus_two_degree_pendLeaf] at hx2; omega
      · rw [extLinearCactus_two_degree_pendLeaf] at hy2; omega
    · exact ⟨c, r, rfl⟩
  have ⟨c, hc_all⟩ : ∃ c : Fin t, ∀ e ∈ w.edges, ∃ r : Fin 3, e = extLinearCycleEdge 2 m t c r := by
    cases w with
    | nil _ => simp at hw
    | @cons _ v _ e₀ _ hu₀ hv₀ huv₀ p =>
      obtain ⟨c, r₀, rfl⟩ := hce e₀ (by simp)
      have hnd_p : p.vertices.Nodup := hw.2.1
      have hce_p : ∀ f ∈ p.edges, ∃ c' r', f = extLinearCycleEdge 2 m t c' r' :=
        fun f hf ↦ hce f (List.mem_cons_of_mem _ hf)
      refine ⟨c, fun f hf ↦ ?_⟩
      rcases List.mem_cons.mp hf with rfl | hfp
      · exact ⟨r₀, rfl⟩
      · rcases extLinearCycleEdge_two_mem_iff hu₀ with rfl | ⟨b₀, rfl⟩
        · rcases extLinearCycleEdge_two_mem_iff hv₀ with rfl | ⟨b₁, rfl⟩
          · exact (huv₀ rfl).elim
          · exact walk_end_inl_same_comp p rfl hce_p hnd_p rfl f hfp
        · exact walk_to_corner_same_comp p rfl hce_p hnd_p
            (extLinearCycleEdge_two_mem_iff hv₀) f hfp
  refine ⟨c, (bergeCycle_ext_of_isUniform_two hu2).mpr ?_⟩
  have hsub : (BergeCycle.ofWalk w hw).edgeSet ⊆
      {extLinearCycleEdge 2 m t c 0, extLinearCycleEdge 2 m t c 1,
        extLinearCycleEdge 2 m t c 2} := fun f hf ↦ by
    rw [BergeCycle.edgeSet_ofWalk] at hf
    obtain ⟨r, rfl⟩ := hc_all f hf
    fin_cases r <;> simp
  have hlen3 : 3 ≤ (BergeCycle.ofWalk w hw).edgeSet.ncard := by
    rw [← BergeCycle.length_def, BergeCycle.length_ofWalk]
    exact le_egirth.mp (three_le_egirth_iff_isLinear.mpr (isLinear_of_isUniform_two hu2)) u w hw
  have hcard3 : ({extLinearCycleEdge 2 m t c 0, extLinearCycleEdge 2 m t c 1,
      extLinearCycleEdge 2 m t c 2} : Set (Set (ExtLinearCactusVert 2 m t))).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
      (by rw [Set.ncard_singleton])))
  have heq := Set.eq_of_subset_of_ncard_le hsub (hcard3.trans hlen3)
    ((Set.finite_singleton _).insert _ |>.insert _)
  refine heq.trans ?_
  ext f; simp [extLinearTwoCycle, BergeCycle.edgeSet_ofWalk]

private lemma isLinearKCactus_extLinearCactus_two (m t : ℕ) :
    IsLinearKCactus 2 (extLinearCactus 2 m t) := by
  refine ⟨⟨Set.finite_univ, (isKGraph_extLinearCactus_two m t).isUniform,
    ⟨⟨Sum.inl (), Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩, fun C₁ C₂ hne ↦ ?_⟩,
    isLinear_of_isUniform_two (isKGraph_extLinearCactus_two m t).isUniform⟩
  · have hreach : ∀ z : ExtLinearCactusVert 2 m t,
        (extLinearCactus 2 m t).VertReachable (Sum.inl ()) z := by
      rintro (⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨c, b⟩ | ⟨_, _, j⟩)
      · exact VertReachable.refl (Set.mem_univ _)
      · exact VertReachable.of_mem_edgeSet (mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩))
          (by simp) (by simp)
      · cases b
        · exact VertReachable.of_mem_edgeSet
            (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 0, rfl⟩)) (by simp) (by simp)
        · exact VertReachable.of_mem_edgeSet
            (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 2, rfl⟩)) (by simp) (by simp)
      · exact Fin.elim0 j
    exact (hreach x).symm.trans (hreach y)
  · obtain ⟨c₁, rfl⟩ := extLinearCactus_two_cycle_eq m t C₁
    obtain ⟨c₂, rfl⟩ := extLinearCactus_two_cycle_eq m t C₂
    have hc : c₁ ≠ c₂ := fun h ↦ hne (h ▸ rfl)
    have hsub : (extLinearTwoCycle m t c₁).vertexSet ∩
        (extLinearTwoCycle m t c₂).vertexSet ⊆ {Sum.inl ()} := by
      intro x ⟨hx₁, hx₂⟩
      simp only [extLinearTwoCycle, BergeCycle.vertexSet_def, BergeCycle.edgeSet_ofWalk,
        Set.mem_sUnion, Set.mem_ofPred_eq] at hx₁ hx₂
      rcases x with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨c, b⟩ | ⟨_, _, j⟩
      · rfl
      · rcases hx₁ with ⟨e, he₁, hm⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
          at he₁
        rcases he₁ with rfl | rfl | rfl <;> simp at hm
      · rcases hx₁ with ⟨e₁, he₁, hm₁⟩; rcases hx₂ with ⟨e₂, he₂, hm₂⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
          at he₁ he₂
        have hc₁ : c = c₁ := by
          rcases he₁ with rfl | rfl | rfl <;> exact (mem_extLinearCycleEdge_corner.mp hm₁).1
        have hc₂ : c = c₂ := by
          rcases he₂ with rfl | rfl | rfl <;> exact (mem_extLinearCycleEdge_corner.mp hm₂).1
        exact absurd (hc₁.symm.trans hc₂) hc
      · exact Fin.elim0 j
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private lemma extLinearCactus_two_cycleCount (m t : ℕ) :
    cycleCount (extLinearCactus 2 m t) = t := by
  have hbij : Function.Bijective (extLinearTwoCycle m t) := by
    refine ⟨fun c₁ c₂ heq ↦ ?_, fun C ↦ ?_⟩
    · have hmem : Sum.inr (Sum.inr (Sum.inl (c₁, false))) ∈
          (extLinearTwoCycle m t c₂).traceVerts := by
        rw [← heq, extLinearTwoCycle, BergeCycle.traceVerts_ofWalk]; simp
      simpa [extLinearTwoCycle, BergeCycle.traceVerts_ofWalk] using hmem
    · obtain ⟨c, hc⟩ := extLinearCactus_two_cycle_eq m t C; exact ⟨c, hc.symm⟩
  rw [cycleCount_def, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

/-- For `2 ≤ k`, `extLinearCactus k m t` is a linear `k`-cactus. -/
theorem isLinearKCactus_extLinearCactus {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) :
    IsLinearKCactus k (extLinearCactus k m t) :=
  (Iso.isLinearKCactus_iff (graphPowerExtLinearCactusTwoIso hk m t)).mp
    ((isLinearKCactus_graphPower_iff hk (isKGraph_extLinearCactus_two m t)).mpr
      (isLinearKCactus_extLinearCactus_two m t))

/-- For `2 ≤ k`, `extLinearCactus k m t` is a `k`-cactus. -/
theorem isKCactus_extLinearCactus {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) :
    IsKCactus k (extLinearCactus k m t) :=
  (isLinearKCactus_extLinearCactus hk m t).isKCactus

/-- Size of `extLinearCactus k m t` when `2 ≤ k` and `3 * t ≤ m`: `m`. -/
@[simp] theorem extLinearCactus_size {k m t : ℕ} (hk : 2 ≤ k) (hmt : 3 * t ≤ m) :
    (extLinearCactus k m t).size = m := by
  rw [← (graphPowerExtLinearCactusTwoIso hk m t).size_eq, size_graphPower,
    extLinearCactus_two_size hmt]

/-- Cycle count of `extLinearCactus k m t` when `2 ≤ k`: `t`. -/
@[simp] theorem extLinearCactus_cycleCount {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) :
    cycleCount (extLinearCactus k m t) = t := by
  rw [← Iso.cycleCount_eq (graphPowerExtLinearCactusTwoIso hk m t),
    cycleCount_graphPower k (isKGraph_extLinearCactus_two m t).isUniform,
    extLinearCactus_two_cycleCount]

/-- For `t = 0`, `kStar k m` is canonically isomorphic to `extLinearCactus k m 0`. -/
@[nolint defsWithUnderscore]
noncomputable def isoKStarExtLinearCactusZero (k m : ℕ) :
    (kStar k m).Iso (extLinearCactus k m 0) := by
  let eqv : V(kStar k m) ≃ V(extLinearCactus k m 0) :=
    { toFun := fun x ↦ match x.1 with
        | Sum.inl () => ⟨Sum.inl (), Set.mem_univ _⟩
        | Sum.inr (i, j) => ⟨Sum.inr (Sum.inl (⟨i.1, by simp⟩, j)), Set.mem_univ _⟩
      invFun := fun y ↦ match y.1 with
        | Sum.inl () => ⟨Sum.inl (), (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩
        | Sum.inr (Sum.inl (i, j)) =>
          ⟨Sum.inr (⟨i.1, by have h := i.2; omega⟩, j),
            (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩
        | Sum.inr (Sum.inr (Sum.inl (c, _))) => Fin.elim0 c
        | Sum.inr (Sum.inr (Sum.inr (c, _, _))) => Fin.elim0 c
      left_inv := fun ⟨x, _⟩ ↦ by rcases x with ⟨⟩ | ⟨i, j⟩ <;> rfl
      right_inv := fun ⟨y, _⟩ ↦ by
        rcases y with ⟨⟩ | ⟨i, j⟩ | ⟨c, _⟩ | ⟨c, _, _⟩ <;>
          first | rfl | exact Fin.elim0 c }
  have hmap : ∀ i : Fin m, Hypergraph.mapSet eqv (kStarEdge k m i) =
      extLinearPendEdge k m 0 ⟨i.1, by simp⟩ := fun i ↦ by
    ext p; rcases p with ⟨⟩ | ⟨i', j'⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
    · simp only [Hypergraph.mem_mapSet_iff, mem_extLinearPendEdge_iff, iff_true, true_or]
      exact ⟨⟨Sum.inl (), (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩,
        mem_kStarEdge_inl k m i, rfl⟩
    · simp only [Hypergraph.mem_mapSet_iff, mem_extLinearPendEdge_iff, reduceCtorEq,
        Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, false_or]
      constructor
      · rintro ⟨⟨⟨⟩ | ⟨a, b⟩, _⟩, ha, hval⟩
        · simp [eqv] at hval
        · simp only [eqv, Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hval
          have ha' : a = i := (mem_kStarEdge_inr k m i a b).mp ha
          exact ⟨b, Fin.ext (by simp [← hval.1, ha']), hval.2.symm⟩
      · rintro ⟨j, hi, hj⟩
        exact ⟨⟨Sum.inr (i, j), (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩,
          (mem_kStarEdge_inr k m i i j).mpr rfl, by simp [eqv, hi, hj]⟩
    · exact Fin.elim0 c
    · exact Fin.elim0 c
  refine Iso.ofBijectiveEdges eqv ?_ ?_
  · intro e he; obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp he
    rw [hmap i]; exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨_, rfl⟩)
  · intro e' he'; rcases mem_extLinearCactus_edgeSet_iff.mp he' with ⟨i, rfl⟩ | ⟨c, _, _⟩
    · rw [← hmap ⟨i.1, by have h := i.2; omega⟩,
        Hypergraph.mapSet_symm_mapSet eqv ((kStar_vertexSet k m).symm ▸ Set.subset_univ _)]
      exact mem_kStar_edgeSet_iff.mpr ⟨_, rfl⟩
    · exact Fin.elim0 c

/-- Uniqueness characterization of `extLinearCactus 2 m t`: any linear `2`-cactus `H` of size `m`
and cycle count `t` with a vertex `u` lying in `m - 3t` pendant edges and having `C.length = 3`
and `C.toHypergraph.degree u = 2` for every cycle `C` is isomorphic to `extLinearCactus 2 m t`. -/
theorem iso_extLinearCactus_two_of_prop {m t : ℕ} {H : Hypergraph V} (hL : IsLinearKCactus 2 H)
    (hsz : H.size = m) (hcyc : cycleCount H = t) {u : V} (hu : u ∈ V(H))
    (hpend : {e ∈ E(H) | IsPendantEdge 2 H e ∧ u ∈ e}.ncard = m - 3 * t)
    (hC : ∀ C : BergeCycle H, C.length = 3 ∧ C.toHypergraph.degree u = 2) :
    Nonempty (H.Iso (extLinearCactus 2 m t)) := by
  classical
  have hK := hL.isKCactus
  have hmt : 3 * t ≤ m := by rw [← hsz, ← hcyc]; exact hL.three_mul_cycleCount_le_size
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  let _ : Finite (BergeCycle H) := BergeCycle.finite hK.finite_vertexSet
  let P : Set (Set V) := {e ∈ E(H) | IsPendantEdge 2 H e ∧ u ∈ e}
  have hnot_pend_cyc : ∀ (C : BergeCycle H) (e : Set V), e ∈ C.edgeSet → ¬ IsPendantEdge 2 H e :=
    fun C e heC hpe ↦ by
      have hdeg1 : {v ∈ e | H.degree v = 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
        have htr : v ∈ w.vertices := by
          have hmem : v ∈ (BergeCycle.ofWalk w hw).traceVerts :=
            (BergeCycle.ofWalk w hw).mem_traceVerts_iff.mpr
              ⟨e, (walkCycleInc_mem_iff_of_isUniform_two hK.isUniform).mpr ⟨heC, hv.1⟩⟩
          rwa [BergeCycle.traceVerts_ofWalk] at hmem
        have := two_le_degree_of_mem_isCycle_vertices hK.finite_vertexSet hw htr
        linarith [hv.2]
      have hp := (isPendantEdge_iff.mp hpe).2; rw [hdeg1, Set.ncard_empty] at hp; omega
  obtain ⟨hdisj_PE, hE_eq⟩ := edgeSet_partition_of_pendant hK hsz hcyc hmt hpend
    (fun C ↦ (hC C).1) hnot_pend_cyc
  have hcyc_tr : ∀ C : BergeCycle H, u ∈ C.traceVerts ∧ C.vertexSet = C.traceVerts := fun C ↦ by
    refine ⟨mem_traceVerts_of_degree_toHypergraph_eq_two hK (hC C).2,
      Set.Subset.antisymm (fun x ⟨e, heC, hxe⟩ ↦ ?_) C.traceVerts_subset_vertexSet⟩
    exact ⟨e, (walkCycleInc_mem_iff_of_isUniform_two hK.isUniform).mpr ⟨heC, hxe⟩⟩
  obtain ⟨cycEquiv⟩ := equivFin_of_card (cycleCount_def H ▸ hcyc)
  obtain ⟨pendEquiv⟩ := equivFin_of_ncard (hEfin.subset fun _ (h : _ ∈ P) ↦ h.1) hpend
  let cornerEquiv : ∀ c : Fin t, Bool ≃ ↥((cycEquiv.symm c).traceVerts \ {u}) := fun c ↦
    boolEquivFinTwo.trans (Classical.choice <| equivFin_of_ncard
      (cycEquiv.symm c).finite_traceVerts.sdiff (by
        have hadd := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr (hcyc_tr _).1) (cycEquiv.symm c).finite_traceVerts
        rw [Set.ncard_singleton, BergeCycle.ncard_traceVerts, (hC _).1] at hadd; omega)).symm
  let pendLeafEquiv : ∀ i : Fin (m - 3 * t), ↥((pendEquiv.symm i).1 \ {u}) ≃ Fin 1 := fun i ↦
    Classical.choice <| equivFin_of_ncard (hK.isUniform.finite_of_mem (pendEquiv.symm i).2.1).sdiff
      (by
        have hadd := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr (pendEquiv.symm i).2.2.2)
          (hK.isUniform.finite_of_mem (pendEquiv.symm i).2.1)
        rw [Set.ncard_singleton, hK.isUniform.ncard_eq (pendEquiv.symm i).2.1] at hadd; omega)
  let aOf : Fin t → V := fun c ↦ (cornerEquiv c false).1
  let bOf : Fin t → V := fun c ↦ (cornerEquiv c true).1
  let cycEdge : Fin t → Fin 3 → Set V := fun c r ↦
    match r.1 with | 0 => {u, aOf c} | 1 => {aOf c, bOf c} | _ => {bOf c, u}
  have hcyc_edges : ∀ c : Fin t,
      (cycEquiv.symm c).edgeSet = {cycEdge c 0, cycEdge c 1, cycEdge c 2} := fun c ↦ by
    let C := cycEquiv.symm c
    have hsub : C.edgeSet ⊆ {cycEdge c 0, cycEdge c 1, cycEdge c 2} := fun e heC ↦ by
      rcases C.exists_eq_ofWalk with ⟨x₀, w, hw, hCw⟩
      have hew : e ∈ w.edges := by simpa [hCw, BergeCycle.edgeSet_ofWalk] using heC
      obtain ⟨x, hxw, y, hyw, hxy, hxe, hye⟩ := w.exists_mem_vertices_of_mem_edges hew
      have htr : ∀ z ∈ w.vertices, z = u ∨ z = aOf c ∨ z = bOf c := fun z hz ↦ by
        have hzc : z ∈ C.traceVerts := by rw [hCw, BergeCycle.traceVerts_ofWalk]; exact hz
        by_cases hzu : z = u
        · exact Or.inl hzu
        · right
          have hzb : z = (cornerEquiv c ((cornerEquiv c).symm ⟨z, hzc, hzu⟩)).1 :=
            (congrArg Subtype.val ((cornerEquiv c).apply_symm_apply ⟨z, hzc, hzu⟩)).symm
          cases hb : (cornerEquiv c).symm ⟨z, hzc, hzu⟩ <;> rw [hb] at hzb
          · exact Or.inl hzb
          · exact Or.inr hzb
      have he_eq := eq_pair_of_isUniform_two hK.isUniform (C.edgeSet_subset heC) hxe hye hxy
      rcases htr x hxw with rfl | rfl | rfl <;> rcases htr y hyw with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl he_eq
      · exact Or.inr (Or.inr (he_eq.trans (Set.pair_comm _ _)))
      · exact Or.inl (he_eq.trans (Set.pair_comm _ _))
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inl he_eq)
      · exact Or.inr (Or.inr he_eq)
      · exact Or.inr (Or.inl (he_eq.trans (Set.pair_comm _ _)))
      · exact (hxy rfl).elim
    have hua : u ≠ aOf c := fun h ↦ (cornerEquiv c false).2.2 h.symm
    have hub : u ≠ bOf c := fun h ↦ (cornerEquiv c true).2.2 h.symm
    have hab : aOf c ≠ bOf c := fun h ↦ by cases (cornerEquiv c).injective (Subtype.ext h)
    have hne01 : cycEdge c 0 ≠ cycEdge c 1 := fun h ↦ by
      have hm : u ∈ cycEdge c 1 := h ▸ (by simp [cycEdge])
      simp [cycEdge] at hm; exact hm.elim hua hub
    have hne02 : cycEdge c 0 ≠ cycEdge c 2 := fun h ↦ by
      have hm : aOf c ∈ cycEdge c 2 := h ▸ (by simp [cycEdge])
      simp [cycEdge] at hm; exact hm.elim hab hua.symm
    have hne12 : cycEdge c 1 ≠ cycEdge c 2 := fun h ↦ by
      have hm : aOf c ∈ cycEdge c 2 := h ▸ (by simp [cycEdge])
      simp [cycEdge] at hm; exact hm.elim hab hua.symm
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_singleton _ |>.insert _ |>.insert _)
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02])
        ((Set.finite_singleton _).insert _),
      Set.ncard_pair hne12, ← BergeCycle.length_def, (hC C).1]
  have hdisj_cyc : ∀ {c₁ c₂ : Fin t}, c₁ ≠ c₂ →
      ((cycEquiv.symm c₁).traceVerts \ {u}) ∩ ((cycEquiv.symm c₂).traceVerts \ {u}) = ∅ :=
    fun {c₁ c₂} hne ↦ Set.eq_empty_iff_forall_notMem.mpr fun x ⟨⟨hx₁, hxu⟩, ⟨hx₂, _⟩⟩ ↦ by
      have hle := hK.ncard_inter_vertexSet_le_one (cycEquiv.symm.injective.ne hne)
      have hsub : ({u, x} : Set V) ⊆
          (cycEquiv.symm c₁).vertexSet ∩ (cycEquiv.symm c₂).vertexSet := by
        rintro z (rfl | rfl)
        · exact ⟨(cycEquiv.symm c₁).traceVerts_subset_vertexSet (hcyc_tr _).1,
            (cycEquiv.symm c₂).traceVerts_subset_vertexSet (hcyc_tr _).1⟩
        · exact ⟨(cycEquiv.symm c₁).traceVerts_subset_vertexSet hx₁,
            (cycEquiv.symm c₂).traceVerts_subset_vertexSet hx₂⟩
      have hle2 := Set.ncard_le_ncard hsub
        (hK.finite_vertexSet.subset
          (Set.inter_subset_left.trans (cycEquiv.symm c₁).vertexSet_subset))
      rw [Set.ncard_pair (Ne.symm hxu)] at hle2; omega
  have hleaf_not_cyc : ∀ (i : Fin (m - 3 * t)) (c : Fin t),
      ((pendLeafEquiv i).symm ⟨0, by decide⟩).1 ∉ (cycEquiv.symm c).traceVerts := fun i c hx ↦ by
    have hpe := (pendEquiv.symm i).2
    have hdeg1 : H.degree ((pendLeafEquiv i).symm ⟨0, by decide⟩).1 = 1 := by
      have hpair := eq_pair_of_isUniform_two hK.isUniform hpe.1 hpe.2.2
        ((pendLeafEquiv i).symm ⟨0, by decide⟩).2.1
        (fun h ↦ ((pendLeafEquiv i).symm ⟨0, by decide⟩).2.2 h.symm)
      have hge1 := (isPendantEdge_iff.mp hpe.2.1).2
      have hfin_p : {v ∈ (pendEquiv.symm i).1 | H.degree v = 1}.Finite :=
        (hK.isUniform.finite_of_mem hpe.1).subset fun _ h ↦ h.1
      obtain ⟨w, hw1, hwd⟩ := (Set.ncard_pos hfin_p).mp
        (by omega : 0 < {v ∈ (pendEquiv.symm i).1 | H.degree v = 1}.ncard)
      have hwu : w ≠ u := by
        intro hwu'; rw [hwu'] at hwd
        have hsub_u : (cycEquiv.symm c).toHypergraph.incEdges u ⊆ H.incEdges u := fun f hf ↦ by
          have hf' := mem_incEdges_iff.mp hf
          exact mem_incEdges_iff.mpr
            ⟨(cycEquiv.symm c).isSubhypergraph_toHypergraph.2 hf'.1, hf'.2⟩
        have hle := Set.ncard_le_ncard hsub_u (H.finite_incEdges hK.finite_vertexSet u)
        rw [← degree_def, ← degree_def, (hC (cycEquiv.symm c)).2, hwd] at hle; omega
      have hweq : w = ((pendLeafEquiv i).symm ⟨0, by decide⟩).1 := by
        rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
        exact hw1.resolve_left hwu
      exact hweq ▸ hwd
    rcases (cycEquiv.symm c).exists_eq_ofWalk with ⟨_, w, hw, hCw⟩
    have htr' : ((pendLeafEquiv i).symm ⟨0, by decide⟩).1 ∈ w.vertices := by
      rw [hCw, BergeCycle.traceVerts_ofWalk] at hx; exact hx
    have := two_le_degree_of_mem_isCycle_vertices hK.finite_vertexSet hw htr'
    omega
  let f : ExtLinearCactusVert 2 m t → V(H)
    | Sum.inl () => ⟨u, hu⟩
    | Sum.inr (Sum.inl (i, _)) => ⟨((pendLeafEquiv i).symm ⟨0, by decide⟩).1,
        H.mem_vertexSet_of_mem_edgeSet (pendEquiv.symm i).2.1
          ((pendLeafEquiv i).symm ⟨0, by decide⟩).2.1⟩
    | Sum.inr (Sum.inr (Sum.inl (c, b))) => ⟨(cornerEquiv c b).1,
        H.mem_vertexSet_of_mem_edgeSet
          ((cycEquiv.symm c).edgeSet_subset (a := cond b (cycEdge c 2) (cycEdge c 0))
            (by rw [hcyc_edges c]; cases b <;> simp))
          (by cases b <;> simp [cycEdge, aOf, bOf])⟩
    | Sum.inr (Sum.inr (Sum.inr (_, _, j))) => Fin.elim0 j
  have hinj : Function.Injective f := fun p₁ p₂ heq ↦ by
    have hval : (f p₁).1 = (f p₂).1 := congrArg Subtype.val heq
    have hne_u : ∀ (i : Fin (m - 3 * t)) (j : Fin 1),
        (f (Sum.inr (Sum.inl (i, j)))).1 ≠ u := fun i _ ↦
      ((pendLeafEquiv i).symm ⟨0, by decide⟩).2.2
    have hne_cu : ∀ c b, (f (Sum.inr (Sum.inr (Sum.inl (c, b))))).1 ≠ u :=
      fun c b ↦ (cornerEquiv c b).2.2
    rcases p₁ with ⟨⟨⟩⟩ | ⟨i₁, j₁⟩ | ⟨c₁, b₁⟩ | ⟨_, _, j₁⟩ <;>
      rcases p₂ with ⟨⟨⟩⟩ | ⟨i₂, j₂⟩ | ⟨c₂, b₂⟩ | ⟨_, _, j₂⟩ <;>
      try first | rfl | exact Fin.elim0 j₁ | exact Fin.elim0 j₂
    · exact (hne_u i₂ j₂ hval.symm).elim
    · exact (hne_cu c₂ b₂ hval.symm).elim
    · exact (hne_u i₁ j₁ hval).elim
    · have hpair₁ := eq_pair_of_isUniform_two hK.isUniform (pendEquiv.symm i₁).2.1
        (pendEquiv.symm i₁).2.2.2 ((pendLeafEquiv i₁).symm ⟨0, by decide⟩).2.1
        (fun h ↦ ((pendLeafEquiv i₁).symm ⟨0, by decide⟩).2.2 h.symm)
      have hpair₂ := eq_pair_of_isUniform_two hK.isUniform (pendEquiv.symm i₂).2.1
        (pendEquiv.symm i₂).2.2.2 ((pendLeafEquiv i₂).symm ⟨0, by decide⟩).2.1
        (fun h ↦ ((pendLeafEquiv i₂).symm ⟨0, by decide⟩).2.2 h.symm)
      obtain rfl : i₁ = i₂ := pendEquiv.symm.injective (Subtype.ext
        (hpair₁.trans (by rw [show ((pendLeafEquiv i₁).symm ⟨0, by decide⟩).1 =
          ((pendLeafEquiv i₂).symm ⟨0, by decide⟩).1 from hval, ← hpair₂])))
      obtain rfl : j₁ = j₂ := Fin.ext (by omega); rfl
    · exact (hleaf_not_cyc i₁ c₂ (hval ▸ (cornerEquiv c₂ b₂).2.1)).elim
    · exact (hne_cu c₁ b₁ hval).elim
    · exact (hleaf_not_cyc i₂ c₁ (hval.symm ▸ (cornerEquiv c₁ b₁).2.1)).elim
    · obtain rfl : c₁ = c₂ := by_contra fun hc ↦ (Set.eq_empty_iff_forall_notMem.mp
        (hdisj_cyc hc)) _ ⟨(cornerEquiv c₁ b₁).2, hval ▸ (cornerEquiv c₂ b₂).2⟩
      obtain rfl : b₁ = b₂ := (cornerEquiv c₁).injective (Subtype.ext hval); rfl
  have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    by_cases hxu : x = u
    · subst hxu; exact ⟨Sum.inl (), rfl⟩
    · obtain ⟨e, he, hxe⟩ := exists_mem_edgeSet_of_mem_vertexSet hK.isConnected
        (hK.isUniform.hasNonemptyEdges (by decide)) (by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hV1 : V(H) = {u} := Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun y hy ↦ by
            by_contra hyu
            obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hK.isConnected).2 hy hu
            cases w with
            | nil _ => exact hyu rfl
            | cons _ he' _ _ _ _ => rw [hemp] at he'; cases he'⟩
          rw [hV1] at hx; exact hxu hx) hx
      rcases (hE_eq ▸ he) with heP | heC
      · let i := pendEquiv ⟨e, heP⟩
        have hpair := eq_pair_of_isUniform_two hK.isUniform (pendEquiv.symm i).2.1
          (pendEquiv.symm i).2.2.2 ((pendLeafEquiv i).symm ⟨0, by decide⟩).2.1
          (fun h ↦ ((pendLeafEquiv i).symm ⟨0, by decide⟩).2.2 h.symm)
        have hxe' : x ∈ (pendEquiv.symm i).1 := by simpa [i] using hxe
        rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hxe'
        exact ⟨Sum.inr (Sum.inl (i, ⟨0, by decide⟩)), Subtype.ext (hxe'.resolve_left hxu).symm⟩
      · obtain ⟨C, heC'⟩ := Set.mem_iUnion.mp heC; let c := cycEquiv C
        have hxtr : x ∈ (cycEquiv.symm c).traceVerts := by
          rw [← (hcyc_tr _).2]; exact ⟨e, (cycEquiv.symm_apply_apply C).symm ▸ heC', hxe⟩
        let b := (cornerEquiv c).symm ⟨x, hxtr, hxu⟩
        exact ⟨Sum.inr (Sum.inr (Sum.inl (c, b))), Subtype.ext (by
          dsimp [f, b]; exact congrArg Subtype.val ((cornerEquiv c).apply_symm_apply _))⟩
  let eqv : V(extLinearCactus 2 m t) ≃ V(H) := Equiv.ofBijective (fun p ↦ f p.1)
    ⟨fun _ _ h ↦ Subtype.ext (hinj h), fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨⟨x, Set.mem_univ _⟩, hx⟩⟩
  have hmap_p : ∀ i, Hypergraph.mapSet eqv (extLinearPendEdge 2 m t i) = (pendEquiv.symm i).1 :=
    fun i ↦ by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hK.isUniform.finite_of_mem (pendEquiv.symm i).2.1)
      · intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
        rcases p with ⟨⟨⟩⟩ | ⟨i', j'⟩ | ⟨c, b⟩ | ⟨_, _, j'⟩
        · exact (pendEquiv.symm i).2.2.2
        · simp only [mem_extLinearPendEdge_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, exists_eq_right', false_or] at hp
          subst hp; exact ((pendLeafEquiv i').symm ⟨0, by decide⟩).2.1
        · simp at hp
        · exact Fin.elim0 j'
      · rw [ncard_mapSet eqv (Set.subset_univ _),
          (isKGraph_extLinearCactus_two m t).isUniform.ncard_eq
            (mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩)),
          hK.isUniform.ncard_eq (pendEquiv.symm i).2.1]
  have hmap_c : ∀ c (r : Fin 3),
      Hypergraph.mapSet eqv (extLinearCycleEdge 2 m t c r) = cycEdge c r := fun c r ↦ by
    have hin : Hypergraph.mapSet eqv (extLinearCycleEdge 2 m t c r) ⊆ cycEdge c r := by
      intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
      rcases p with ⟨⟨⟩⟩ | ⟨i', j'⟩ | ⟨c', b'⟩ | ⟨_, _, j'⟩
      · simp only [mem_extLinearCycleEdge_iff] at hp
        rcases hp with ⟨_, hr⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> try cases h
        rcases hr with rfl | rfl <;> simp [eqv, f, cycEdge]
      · simp at hp
      · simp only [mem_extLinearCycleEdge_iff] at hp
        rcases hp with ⟨h, _⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨_, h⟩ <;> cases h
        · rcases hr with rfl | rfl <;> simp [eqv, f, cycEdge, aOf]
        · rcases hr with rfl | rfl <;> simp [eqv, f, cycEdge, bOf]
      · exact Fin.elim0 j'
    have heE : cycEdge c r ∈ (cycEquiv.symm c).edgeSet := by
      rw [hcyc_edges c]; fin_cases r <;> simp
    refine Set.eq_of_subset_of_ncard_le hin ?_
      (hK.isUniform.finite_of_mem ((cycEquiv.symm c).edgeSet_subset heE))
    rw [ncard_mapSet eqv (Set.subset_univ _),
      (isKGraph_extLinearCactus_two m t).isUniform.ncard_eq
        (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, r, rfl⟩)),
      hK.isUniform.ncard_eq ((cycEquiv.symm c).edgeSet_subset heE)]
  refine ⟨(Iso.ofBijectiveEdges eqv ?_ ?_).symm⟩
  · rintro e he; rcases mem_extLinearCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, r, rfl⟩
    · rw [hmap_p]; exact (pendEquiv.symm i).2.1
    · rw [hmap_c]; refine (cycEquiv.symm c).edgeSet_subset ?_
      rw [hcyc_edges c]; fin_cases r <;> simp
  · intro e he; rcases (hE_eq ▸ he) with heP | heC
    · let i := pendEquiv ⟨e, heP⟩
      rw [show e = Hypergraph.mapSet eqv (extLinearPendEdge 2 m t i) by rw [hmap_p i]; simp [i],
        Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩)
    · obtain ⟨C, heC'⟩ := Set.mem_iUnion.mp heC; let c := cycEquiv C
      have heC'' : e ∈ (cycEquiv.symm c).edgeSet :=
        (cycEquiv.symm_apply_apply C).symm ▸ heC'
      rw [hcyc_edges c] at heC''
      rcases heC'' with rfl | rfl | rfl
      · rw [show cycEdge c 0 = Hypergraph.mapSet eqv (extLinearCycleEdge 2 m t c 0) by
            rw [hmap_c c 0], Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 0, rfl⟩)
      · rw [show cycEdge c 1 = Hypergraph.mapSet eqv (extLinearCycleEdge 2 m t c 1) by
            rw [hmap_c c 1], Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 1, rfl⟩)
      · rw [show cycEdge c 2 = Hypergraph.mapSet eqv (extLinearCycleEdge 2 m t c 2) by
            rw [hmap_c c 2], Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨c, 2, rfl⟩)

end ExtremalLinearKCactus

end Papers.arxiv_2605_14882
