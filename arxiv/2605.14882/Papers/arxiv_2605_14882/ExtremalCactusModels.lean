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

public import Papers.arxiv_2605_14882.CactusStructure
public import Papers.arxiv_2605_14882.StarAndPendant

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_14882.GraphPowerCycles

/-!
# Extremal `k`-Cactus Model `ℋ_{m,t}^{(k)}`

This module constructs the canonical extremal `k`-cactus `extCactus k m t` (`ℋ_{m,t}^{(k)}`,
Figure 1 of `arXiv:2605.14882v1`) and establishes its cactus membership, size, cycle count, and
uniqueness up to hypergraph isomorphism (`iso_extCactus_of_prop`), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `edgeSet_partition_of_pendant`, `mem_traceVerts_of_degree_toHypergraph_eq_two`,
- `ExtCactusVert`, `extCactusCenter`, `extCactusPendEdge`, `extCactusCycleEdge`, `extCactus`,
  `extCactus_order`, `extCactus_size`, `isUniform_extCactus`, `isKCactus_extCactus`,
  `extCactus_cycleCount`, `isoKStarExtCactusZero`, `iso_extCactus_of_prop`.

## Source correspondence

- `arXiv:2605.14882v1`, Figure 1 (lines 227–486) and Section 4 (lines 1497–1507).

## Formalization notes

None in this module.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section SharedCactusHelpers

private lemma cycle_union_ncard_eq {V : Type*} {k t len : ℕ} {H : Hypergraph V}
    (hK : IsKCactus k H) (hcyc : cycleCount H = t)
    (hlen : ∀ C : BergeCycle H, C.length = len) :
    (⋃ C : BergeCycle H, C.edgeSet).ncard = len * t := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  let _ : Finite (BergeCycle H) := BergeCycle.finite hK.finite_vertexSet
  let _ : Fintype (BergeCycle H) := Fintype.ofFinite _
  let ECyc : Set (Set V) := ⋃ C : BergeCycle H, C.edgeSet
  let ef : BergeCycle H → Finset (Set V) := fun C ↦ C.finite_edgeSet.toFinset
  have hfin_ECyc : ECyc.Finite := hEfin.subset (Set.iUnion_subset fun C ↦ C.edgeSet_subset)
  have hdisj : ((Finset.univ : Finset (BergeCycle H)) : Set (BergeCycle H)).PairwiseDisjoint ef :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      Set.disjoint_left.mp (hK.disjoint_edgeSet_of_ne hne)
        ((Set.Finite.mem_toFinset _).mp h₁) ((Set.Finite.mem_toFinset _).mp h₂)
  have hbij : hfin_ECyc.toFinset = Finset.univ.biUnion ef := Finset.ext fun e ↦ by
    simp [ECyc, ef, Set.Finite.mem_toFinset]
  rw [Set.ncard_eq_toFinset_card ECyc hfin_ECyc, hbij, Finset.card_biUnion hdisj]
  have hconst : ∀ C : BergeCycle H, (ef C).card = len := fun C ↦ by
    rw [← Set.ncard_eq_toFinset_card _ C.finite_edgeSet, ← BergeCycle.length_def, hlen C]
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← cycleCount_def, hcyc, mul_comm]

/-- Partition the edge set of a `k`-cactus into pendant edges at `u` and cycle edges. -/
theorem edgeSet_partition_of_pendant {V : Type*} {k m t len : ℕ} {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) (hle : len * t ≤ m)
    {u : V} (hpend : {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e}.ncard = m - len * t)
    (hlen : ∀ C : BergeCycle H, C.length = len)
    (hnot_pend : ∀ (C : BergeCycle H) (e : Set V), e ∈ C.edgeSet → ¬ IsPendantEdge k H e) :
    Disjoint {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e} (⋃ C : BergeCycle H, C.edgeSet) ∧
      E(H) = {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e} ∪ ⋃ C : BergeCycle H, C.edgeSet := by
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  let P : Set (Set V) := {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e}
  have hdisj : Disjoint P (⋃ C : BergeCycle H, C.edgeSet) :=
    Set.disjoint_left.mpr fun e (heP : e ∈ P) heC ↦ by
      obtain ⟨C, heC'⟩ := Set.mem_iUnion.mp heC; exact hnot_pend C e heC' heP.2.1
  refine ⟨hdisj, (Set.eq_of_subset_of_ncard_le (Set.union_subset (fun _ (h : _ ∈ P) ↦ h.1)
    (Set.iUnion_subset fun C ↦ C.edgeSet_subset)) ?_ hEfin).symm⟩
  rw [Set.ncard_union_eq hdisj (hEfin.subset fun _ (h : _ ∈ P) ↦ h.1)
      (hEfin.subset (Set.iUnion_subset fun C ↦ C.edgeSet_subset)),
    hpend, cycle_union_ncard_eq hK hcyc hlen, ← size_def, hsz]; omega

/-- Any vertex of degree `2` in a cycle of a `k`-cactus lies in its trace vertices. -/
theorem mem_traceVerts_of_degree_toHypergraph_eq_two {V : Type*} {k : ℕ} {H : Hypergraph V}
    (hK : IsKCactus k H) {C : BergeCycle H} {u : V} (hdeg : C.toHypergraph.degree u = 2) :
    u ∈ C.traceVerts := by_contra fun hnot ↦ by
  have hdeg_pos : 0 < C.toHypergraph.degree u := by rw [hdeg]; omega
  obtain ⟨e, heu⟩ := (Set.ncard_pos (C.toHypergraph.finite_incEdges
    (hK.finite_vertexSet.subset (C.toHypergraph_vertexSet ▸ C.vertexSet_subset)) u)).mp hdeg_pos
  have huV : u ∈ C.vertexSet := C.toHypergraph_vertexSet ▸
    C.toHypergraph.mem_vertexSet_of_mem_edgeSet (mem_incEdges_iff.mp heu).1
      (mem_incEdges_iff.mp heu).2
  have := hK.degree_toHypergraph_eq_one ⟨huV, hnot⟩; rw [hdeg] at this; omega

end SharedCactusHelpers

section ExtremalKCactus

variable {V : Type*}

/-- Canonical vertex type of the extremal `k`-cactus `extCactus k m t` (`ℋ_{m,t}^{(k)}`). -/
@[nolint defsWithUnderscore]
abbrev ExtCactusVert (k m t : ℕ) : Type :=
  Unit ⊕ (Fin (m - 2 * t) × Fin (k - 1)) ⊕ Fin t ⊕ (Fin t × Bool × Fin (k - 2))

/-- The universal center vertex `u` of `extCactus k m t`. -/
@[nolint defsWithUnderscore]
def extCactusCenter (k m t : ℕ) : ExtCactusVert k m t := Sum.inl ()

lemma extCactusCenter_def (k m t : ℕ) : extCactusCenter k m t = Sum.inl () := by rfl

/-- The `i`-th pendant hyperedge of `extCactus k m t`. -/
@[nolint defsWithUnderscore]
def extCactusPendEdge (k m t : ℕ) (i : Fin (m - 2 * t)) : Set (ExtCactusVert k m t) :=
  insert (Sum.inl ()) {p | ∃ j : Fin (k - 1), p = Sum.inr (Sum.inl (i, j))}

/-- Edge `b` (`false` or `true`) of the `c`-th `2`-cycle of `extCactus k m t`. -/
@[nolint defsWithUnderscore]
def extCactusCycleEdge (k m t : ℕ) (c : Fin t) (b : Bool) : Set (ExtCactusVert k m t) :=
  insert (Sum.inl ())
    (insert (Sum.inr (Sum.inr (Sum.inl c)))
      {p | ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (c, b, j)))})

lemma extCactusPendEdge_def (k m t : ℕ) (i : Fin (m - 2 * t)) :
    extCactusPendEdge k m t i =
      insert (Sum.inl ()) {p | ∃ j : Fin (k - 1), p = Sum.inr (Sum.inl (i, j))} := by rfl

lemma extCactusCycleEdge_def (k m t : ℕ) (c : Fin t) (b : Bool) :
    extCactusCycleEdge k m t c b = insert (Sum.inl ())
      (insert (Sum.inr (Sum.inr (Sum.inl c)))
        {p | ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (c, b, j)))}) := by rfl

@[simp] theorem mem_extCactusPendEdge_iff {k m t : ℕ} {i : Fin (m - 2 * t)}
    {p : ExtCactusVert k m t} :
    p ∈ extCactusPendEdge k m t i ↔
      p = Sum.inl () ∨ ∃ j : Fin (k - 1), p = Sum.inr (Sum.inl (i, j)) := by
  rw [extCactusPendEdge_def]; rfl

@[simp] theorem mem_extCactusCycleEdge_iff {k m t : ℕ} {c : Fin t} {b : Bool}
    {p : ExtCactusVert k m t} :
    p ∈ extCactusCycleEdge k m t c b ↔
      p = Sum.inl () ∨ p = Sum.inr (Sum.inr (Sum.inl c)) ∨
        ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (c, b, j))) := by
  rw [extCactusCycleEdge_def]; rfl

/-- The extremal `k`-cactus `ℋ_{m,t}^{(k)}` with `m - 2t` pendant edges and `t` `2`-cycles
sharing `extCactusCenter k m t`. -/
@[nolint defsWithUnderscore]
def extCactus (k m t : ℕ) : Hypergraph (ExtCactusVert k m t) where
  vertexSet := Set.univ
  edgeSet := Set.range (extCactusPendEdge k m t) ∪
    Set.range (fun p : Fin t × Bool ↦ extCactusCycleEdge k m t p.1 p.2)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma extCactus_def (k m t : ℕ) :
    V(extCactus k m t) = Set.univ ∧ E(extCactus k m t) = Set.range (extCactusPendEdge k m t) ∪
      Set.range (fun p : Fin t × Bool ↦ extCactusCycleEdge k m t p.1 p.2) := ⟨by rfl, by rfl⟩

@[simp] theorem extCactus_vertexSet (k m t : ℕ) : V(extCactus k m t) = Set.univ := by rfl
@[simp] theorem extCactus_edgeSet (k m t : ℕ) :
    E(extCactus k m t) = Set.range (extCactusPendEdge k m t) ∪
      Set.range (fun p : Fin t × Bool ↦ extCactusCycleEdge k m t p.1 p.2) := by rfl

@[grind =] theorem mem_extCactus_edgeSet_iff {k m t : ℕ} {e : Set (ExtCactusVert k m t)} :
    e ∈ E(extCactus k m t) ↔
      (∃ i : Fin (m - 2 * t), extCactusPendEdge k m t i = e) ∨
        ∃ c : Fin t, ∃ b : Bool, extCactusCycleEdge k m t c b = e := by
  rw [extCactus_edgeSet, Set.mem_union, Set.mem_range, Set.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨⟨c, b⟩, h⟩ ↦ ⟨c, b, h⟩, fun ⟨c, b, h⟩ ↦ ⟨(c, b), h⟩⟩

private lemma extCactusPendEdge_inj {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) :
    Function.Injective (extCactusPendEdge k m t) := fun i₁ i₂ heq ↦ by
  have hm := congrArg (Sum.inr (Sum.inl (i₁, ⟨0, by omega⟩)) ∈ ·) heq
  simpa using hm

private lemma extCactusCycleEdge_inj {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) :
    Function.Injective (fun p : Fin t × Bool ↦ extCactusCycleEdge k m t p.1 p.2) := by
  rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ heq
  have hm := congrArg (Sum.inr (Sum.inr (Sum.inr (c₁, b₁, ⟨0, by omega⟩))) ∈ ·) heq
  simp only [mem_extCactusCycleEdge_iff, eq_iff_iff] at hm
  obtain ⟨rfl, rfl⟩ : c₁ = c₂ ∧ b₁ = b₂ := by simpa using hm.mp (Or.inr (Or.inr ⟨_, rfl⟩))
  rfl

private lemma extCactusPendEdge_ne_cycleEdge {k : ℕ} (hk : 3 ≤ k) (m t : ℕ)
    (i : Fin (m - 2 * t)) (c : Fin t) (b : Bool) :
    extCactusPendEdge k m t i ≠ extCactusCycleEdge k m t c b := fun heq ↦ by
  have hm := congrArg (Sum.inr (Sum.inl (i, ⟨0, by omega⟩)) ∈ ·) heq
  simp at hm

/-- Order of `extCactus k m t` when `3 ≤ k` and `2 * t ≤ m`: `(k - 1) * m + 1 - t`. -/
theorem extCactus_order {k m t : ℕ} (hk : 3 ≤ k) (hmt : 2 * t ≤ m) :
    (extCactus k m t).order = (k - 1) * m + 1 - t := by
  rw [order_def, extCactus_vertexSet, Set.ncard_univ, Nat.card_sum, Nat.card_unique,
    Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_sum, Nat.card_fin,
    Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_fin]
  have hmul : 2 * t * (k - 1) = 2 * t + t * (2 * (k - 2)) := by
    rw [show k - 1 = (k - 2) + 1 by omega, mul_add, mul_one]; ring
  have hle : 2 * t + t * (2 * (k - 2)) ≤ m * (k - 1) :=
    hmul ▸ Nat.mul_le_mul_right (k - 1) hmt
  rw [Nat.sub_mul, mul_comm (k - 1) m]; omega

/-- Size of `extCactus k m t` when `3 ≤ k` and `2 * t ≤ m`: `m`. -/
@[simp] theorem extCactus_size {k m t : ℕ} (hk : 3 ≤ k) (hmt : 2 * t ≤ m) :
    (extCactus k m t).size = m := by
  have hdisj : Disjoint (Set.range (extCactusPendEdge k m t))
      (Set.range (fun p : Fin t × Bool ↦ extCactusCycleEdge k m t p.1 p.2)) :=
    Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨⟨c, b⟩, hc⟩ ↦
      extCactusPendEdge_ne_cycleEdge hk m t i c b (hi.trans hc.symm)
  rw [size_def, extCactus_edgeSet,
    Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective (extCactusPendEdge_inj hk m t),
    Set.ncard_range_of_injective (extCactusCycleEdge_inj hk m t),
    Nat.card_fin, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

/-- For `3 ≤ k`, `extCactus k m t` is `k`-uniform. -/
theorem isUniform_extCactus {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) : (extCactus k m t).IsUniform k := by
  rw [isUniform_def]; rintro _ he
  rcases mem_extCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, b, rfl⟩
  · let g : Fin (k - 1) → ExtCactusVert k m t := fun j ↦ Sum.inr (Sum.inl (i, j))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : ExtCactusVert k m t | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    rw [extCactusPendEdge_def, hS]
    refine ⟨(Set.finite_univ.image g).insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by rintro ⟨j, hj⟩; simp [g] at hj) (Set.finite_univ.image g),
      Set.ncard_image_of_injective Set.univ hg, Set.ncard_univ, Nat.card_fin]; omega
  · let g : Fin (k - 2) → ExtCactusVert k m t := fun j ↦ Sum.inr (Sum.inr (Sum.inr (c, b, j)))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : ExtCactusVert k m t | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    rw [extCactusCycleEdge_def, hS]
    refine ⟨((Set.finite_univ.image g).insert _).insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by rintro (h | ⟨_, h⟩) <;> simp [g] at h)
        ((Set.finite_univ.image g).insert _),
      Set.ncard_insert_of_notMem (by rintro ⟨_, h⟩; simp [g] at h) (Set.finite_univ.image g),
      Set.ncard_image_of_injective Set.univ hg, Set.ncard_univ, Nat.card_fin]; omega

@[simp] theorem extCactus_degree_pendLeaf (k m t : ℕ) (i : Fin (m - 2 * t))
    (j : Fin (k - 1)) : (extCactus k m t).degree (Sum.inr (Sum.inl (i, j))) = 1 := by
  have heq : (extCactus k m t).incEdges (Sum.inr (Sum.inl (i, j))) =
      {extCactusPendEdge k m t i} := by
    ext f; rw [mem_incEdges_iff, mem_extCactus_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl ⟨i, rfl⟩, by simp⟩⟩
    rintro ⟨⟨i', rfl⟩ | ⟨c, b, rfl⟩, hm⟩ <;> simp_all
  rw [degree_def, heq, Set.ncard_singleton]

@[simp] theorem extCactus_degree_cycleLeaf (k m t : ℕ) (c : Fin t) (b : Bool)
    (j : Fin (k - 2)) : (extCactus k m t).degree (Sum.inr (Sum.inr (Sum.inr (c, b, j)))) = 1 := by
  have heq : (extCactus k m t).incEdges (Sum.inr (Sum.inr (Sum.inr (c, b, j)))) =
      {extCactusCycleEdge k m t c b} := by
    ext f; rw [mem_incEdges_iff, mem_extCactus_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr ⟨c, b, rfl⟩, by simp⟩⟩
    rintro ⟨⟨i, rfl⟩ | ⟨c', b', rfl⟩, hm⟩ <;> simp_all
  rw [degree_def, heq, Set.ncard_singleton]

@[simp] theorem extCactus_degree_cycleHub {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) (c : Fin t) :
    (extCactus k m t).degree (Sum.inr (Sum.inr (Sum.inl c))) = 2 := by
  have heq : (extCactus k m t).incEdges (Sum.inr (Sum.inr (Sum.inl c))) =
      {extCactusCycleEdge k m t c false, extCactusCycleEdge k m t c true} := by
    ext f; rw [mem_incEdges_iff, mem_extCactus_edgeSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, by rintro (rfl | rfl) <;> exact ⟨Or.inr ⟨c, _, rfl⟩, by simp⟩⟩
    rintro ⟨⟨i, rfl⟩ | ⟨c', b', rfl⟩, hm⟩
    · simp at hm
    · obtain rfl : c' = c := by simpa [eq_comm] using hm
      cases b' <;> simp
  have hne : extCactusCycleEdge k m t c false ≠ extCactusCycleEdge k m t c true := fun h ↦ by
    cases (Prod.mk.inj (extCactusCycleEdge_inj hk m t h)).2
  rw [degree_def, heq, Set.ncard_pair hne]

@[simp] theorem extCactus_degree_center {k m t : ℕ} (hk : 3 ≤ k) (hmt : 2 * t ≤ m) :
    (extCactus k m t).degree (extCactusCenter k m t) = m := by
  have heq : (extCactus k m t).incEdges (extCactusCenter k m t) = E(extCactus k m t) := by
    ext e; simp only [mem_incEdges_iff, mem_extCactus_edgeSet_iff, and_iff_left_iff_imp,
      extCactusCenter_def]
    rintro (⟨i, rfl⟩ | ⟨c, b, rfl⟩) <;> simp
  rw [degree_def, heq, ← size_def, extCactus_size hk hmt]

/-- The canonical `c`-th `2`-cycle of `extCactus k m t` (`3 ≤ k`). -/
@[nolint defsWithUnderscore]
def extCactusCycle {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) (c : Fin t) : BergeCycle (extCactus k m t) :=
  BergeCycle.twoCycle (u := Sum.inl ()) (v := Sum.inr (Sum.inr (Sum.inl c)))
    (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨c, false, rfl⟩))
    (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨c, true, rfl⟩))
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun h ↦ by cases (Prod.mk.inj (extCactusCycleEdge_inj hk m t h)).2)

private lemma extCactus_step {k m t : ℕ} {x y : ExtCactusVert k m t}
    {e : Set (ExtCactusVert k m t)} (he : e ∈ E(extCactus k m t)) (hxe : x ∈ e) (hye : y ∈ e)
    (hxy : x ≠ y) (hx : 2 ≤ (extCactus k m t).degree x) (hy : 2 ≤ (extCactus k m t).degree y) :
    (x = Sum.inl () ∧ ∃ c b, y = Sum.inr (Sum.inr (Sum.inl c)) ∧
        e = extCactusCycleEdge k m t c b) ∨
      (y = Sum.inl () ∧ ∃ c b, x = Sum.inr (Sum.inr (Sum.inl c)) ∧
        e = extCactusCycleEdge k m t c b) := by
  have hdeg : ∀ z : ExtCactusVert k m t, 2 ≤ (extCactus k m t).degree z →
      z = Sum.inl () ∨ ∃ c, z = Sum.inr (Sum.inr (Sum.inl c)) := by
    rintro (⟨⟩ | ⟨i, j⟩ | c | ⟨c, b, j⟩) hz
    · exact Or.inl rfl
    · rw [extCactus_degree_pendLeaf] at hz; omega
    · exact Or.inr ⟨c, rfl⟩
    · rw [extCactus_degree_cycleLeaf] at hz; omega
  rcases mem_extCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, b, rfl⟩
  · rcases hdeg x hx with rfl | ⟨c, rfl⟩ <;> rcases hdeg y hy with rfl | ⟨c', rfl⟩ <;> simp_all
  · rcases hdeg x hx with rfl | ⟨c₁, rfl⟩ <;> rcases hdeg y hy with rfl | ⟨c₂, rfl⟩
    · exact (hxy rfl).elim
    · have hc₂ : c = c₂ := by simpa [eq_comm] using hye
      exact Or.inl ⟨rfl, c₂, b, rfl, hc₂ ▸ rfl⟩
    · have hc₁ : c = c₁ := by simpa [eq_comm] using hxe
      exact Or.inr ⟨rfl, c₁, b, rfl, hc₁ ▸ rfl⟩
    · have hc₁ : c = c₁ := by simpa [eq_comm] using hxe
      have hc₂ : c = c₂ := by simpa [eq_comm] using hye
      exact (hxy (by rw [← hc₁, ← hc₂])).elim

private lemma extCactus_cycle_eq {k : ℕ} (hk : 3 ≤ k) (m t : ℕ)
    (C : BergeCycle (extCactus k m t)) : ∃ c : Fin t, C = extCactusCycle hk m t c := by
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ v _ e₀ he₀ hu₀ hv₀ huv₀ p => cases p with
    | nil _ => simp at hw
    | @cons _ v₂ _ e₁ he₁ hv₁ hv₂ huv₁ q =>
      have hdv : ∀ {x : ExtCactusVert k m t},
          x ∈ (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ (Walk.cons e₁ he₁ hv₁ hv₂ huv₁ q)).vertices →
          2 ≤ (extCactus k m t).degree x := fun hx ↦
        two_le_degree_of_mem_isCycle_vertices Set.finite_univ hw hx
      have hs0 := extCactus_step he₀ hu₀ hv₀ huv₀
        (hdv List.mem_cons_self) (hdv (List.mem_cons_of_mem _ (Walk.start_mem_vertices _)))
      have hs1 := extCactus_step he₁ hv₁ hv₂ huv₁
        (hdv (List.mem_cons_of_mem _ (Walk.start_mem_vertices _)))
        (hdv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q.start_mem_vertices)))
      cases q with
      | @cons _ v₃ _ e₂ he₂ hv₂' hv₃ huv₂ r =>
        exfalso
        have hnd := hw.2.1
        simp only [Walk.vertices_cons, List.tail_cons] at hnd
        rcases hs0 with ⟨rfl, c₁, _, rfl, _⟩ | ⟨rfl, c₁, _, rfl, _⟩
        · rcases hs1 with ⟨h, _⟩ | ⟨rfl, _⟩
          · cases h
          · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 r.end_mem_vertices
        · rcases hs1 with ⟨_, c₂, _, rfl, _⟩ | ⟨rfl, _, _, h, _⟩
          · have hs2 := extCactus_step he₂ hv₂' hv₃ huv₂
              (hdv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              (hdv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ r.start_mem_vertices))))
            rcases hs2 with ⟨h, _⟩ | ⟨rfl, _⟩
            · cases h
            · exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ r.start_mem_vertices)
          · cases h
      | nil _ =>
        have he_ne : e₀ ≠ e₁ := by
          have h := hw.2.2
          simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton] at h
          exact h.1
        rcases hs0 with ⟨rfl, c, b₀, rfl, rfl⟩ | ⟨rfl, c, b₀, rfl, rfl⟩
        · rcases hs1 with ⟨h, _⟩ | ⟨_, c₁, b₁, hc, rfl⟩
          · cases h
          · obtain rfl : c = c₁ := by simpa using hc
            have hbb : b₀ ≠ b₁ := fun h ↦ he_ne (h ▸ rfl)
            refine ⟨c, ?_⟩; ext ⟨x, e⟩
            cases b₀ <;> cases b₁ <;>
              simp [extCactusCycle, walkCycleInc_cons, BergeCycle.twoCycle_inc] at hbb ⊢ <;> tauto
        · rcases hs1 with ⟨_, c₁, b₁, hc, rfl⟩ | ⟨h, _⟩
          · obtain rfl : c = c₁ := by simpa using hc
            have hbb : b₀ ≠ b₁ := fun h ↦ he_ne (h ▸ rfl)
            refine ⟨c, ?_⟩; ext ⟨x, e⟩
            cases b₀ <;> cases b₁ <;>
              simp [extCactusCycle, walkCycleInc_cons, BergeCycle.twoCycle_inc] at hbb ⊢ <;> tauto
          · cases h

/-- For `3 ≤ k`, `extCactus k m t` is a `k`-cactus. -/
theorem isKCactus_extCactus {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) : IsKCactus k (extCactus k m t) := by
  refine ⟨Set.finite_univ, isUniform_extCactus hk m t,
    ⟨⟨Sum.inl (), Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩, fun C₁ C₂ hne ↦ ?_⟩
  · have hreach : ∀ z : ExtCactusVert k m t, (extCactus k m t).VertReachable (Sum.inl ()) z := by
      rintro (⟨⟩ | ⟨i, j⟩ | c | ⟨c, b, j⟩)
      · exact VertReachable.refl (Set.mem_univ _)
      · exact VertReachable.of_mem_edgeSet (mem_extCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩))
          (by simp) (by simp)
      · exact VertReachable.of_mem_edgeSet (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨c, false, rfl⟩))
          (by simp) (by simp)
      · exact VertReachable.of_mem_edgeSet (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨c, b, rfl⟩))
          (by simp) (by simp)
    exact (hreach x).symm.trans (hreach y)
  · obtain ⟨c₁, rfl⟩ := extCactus_cycle_eq hk m t C₁
    obtain ⟨c₂, rfl⟩ := extCactus_cycle_eq hk m t C₂
    have hc : c₁ ≠ c₂ := fun h ↦ hne (h ▸ rfl)
    have hsub : (extCactusCycle hk m t c₁).vertexSet ∩
        (extCactusCycle hk m t c₂).vertexSet ⊆ {Sum.inl ()} := by
      intro x ⟨hx₁, hx₂⟩
      rw [extCactusCycle, BergeCycle.twoCycle_vertexSet, Set.mem_union] at hx₁ hx₂
      rcases hx₁ with h₁ | h₁ <;> rcases hx₂ with h₂ | h₂ <;>
        rcases x with ⟨⟩ | ⟨i, j⟩ | c | ⟨c, b, j⟩ <;> simp_all
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- For `3 ≤ k`, `cycleCount (extCactus k m t) = t`. -/
@[simp] theorem extCactus_cycleCount {k : ℕ} (hk : 3 ≤ k) (m t : ℕ) :
    cycleCount (extCactus k m t) = t := by
  have hbij : Function.Bijective (extCactusCycle hk m t) := by
    refine ⟨fun c₁ c₂ heq ↦ ?_, fun C ↦ ?_⟩
    · have hmem : Sum.inr (Sum.inr (Sum.inl c₁)) ∈ (extCactusCycle hk m t c₂).traceVerts := by
        rw [← heq, extCactusCycle, BergeCycle.twoCycle_traceVerts]; simp
      simpa [extCactusCycle] using hmem
    · obtain ⟨c, hc⟩ := extCactus_cycle_eq hk m t C; exact ⟨c, hc.symm⟩
  rw [cycleCount_def, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

/-- For `t = 0`, `kStar k m` is canonically isomorphic to `extCactus k m 0`. -/
@[nolint defsWithUnderscore]
noncomputable def isoKStarExtCactusZero (k m : ℕ) : (kStar k m).Iso (extCactus k m 0) := by
  let eqv : V(kStar k m) ≃ V(extCactus k m 0) :=
    { toFun := fun x ↦ match x.1 with
        | Sum.inl () => ⟨Sum.inl (), Set.mem_univ _⟩
        | Sum.inr (i, j) => ⟨Sum.inr (Sum.inl (⟨i.1, by simp⟩, j)), Set.mem_univ _⟩
      invFun := fun y ↦ match y.1 with
        | Sum.inl () => ⟨Sum.inl (), (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩
        | Sum.inr (Sum.inl (i, j)) =>
          ⟨Sum.inr (⟨i.1, by have h := i.2; omega⟩, j),
            (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩
        | Sum.inr (Sum.inr (Sum.inl c)) => Fin.elim0 c
        | Sum.inr (Sum.inr (Sum.inr (c, _, _))) => Fin.elim0 c
      left_inv := fun ⟨x, _⟩ ↦ by rcases x with ⟨⟩ | ⟨i, j⟩ <;> rfl
      right_inv := fun ⟨y, _⟩ ↦ by
        rcases y with ⟨⟩ | ⟨i, j⟩ | c | ⟨c, _, _⟩
        · rfl
        · rfl
        · exact Fin.elim0 c
        · exact Fin.elim0 c }
  have hmap : ∀ i : Fin m, Hypergraph.mapSet eqv (kStarEdge k m i) =
      extCactusPendEdge k m 0 ⟨i.1, by simp⟩ := fun i ↦ by
    ext p; rcases p with ⟨⟩ | ⟨i', j'⟩ | c | ⟨c, b, j'⟩
    · simp only [Hypergraph.mem_mapSet_iff, mem_extCactusPendEdge_iff, iff_true, true_or]
      exact ⟨⟨Sum.inl (), (kStar_vertexSet k m).symm ▸ Set.mem_univ _⟩,
        mem_kStarEdge_inl k m i, rfl⟩
    · simp only [Hypergraph.mem_mapSet_iff, mem_extCactusPendEdge_iff, reduceCtorEq,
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
    rw [hmap i]; exact mem_extCactus_edgeSet_iff.mpr (Or.inl ⟨_, rfl⟩)
  · intro e' he'; rcases mem_extCactus_edgeSet_iff.mp he' with ⟨i, rfl⟩ | ⟨c, _, _⟩
    · rw [← hmap ⟨i.1, by have h := i.2; omega⟩,
        Hypergraph.mapSet_symm_mapSet eqv ((kStar_vertexSet k m).symm ▸ Set.subset_univ _)]
      exact mem_kStar_edgeSet_iff.mpr ⟨_, rfl⟩
    · exact Fin.elim0 c

private lemma two_cycle_traceVerts_subset {H : Hypergraph V} {C : BergeCycle H}
    (hlen : C.length = 2) {e : Set V} (he : e ∈ C.edgeSet) : C.traceVerts ⊆ e := by
  rcases C.exists_eq_ofWalk with ⟨x₀, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ y₀ _ e₀ he₀ hx₀ hy₀ hxy₀ p => cases p with
    | nil _ => simp at hw
    | @cons _ z₀ _ e₁ he₁ hy₁ hz₀ hyz₀ q => cases q with
      | cons _ _ _ _ _ _ => simp [BergeCycle.length_ofWalk] at hlen
      | nil _ =>
        rw [BergeCycle.edgeSet_ofWalk] at he; rw [BergeCycle.traceVerts_ofWalk]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, Set.mem_ofPred_eq] at he
        intro z hz
        simp only [Walk.vertices_cons, Walk.vertices_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hz
        rcases he with rfl | rfl | h <;> rcases hz with rfl | rfl | rfl <;> first
          | exact hx₀ | exact hy₀ | exact hz₀ | exact hy₁ | exact absurd h (by simp)

/-- Uniqueness characterization of `extCactus k m t` (`3 ≤ k`): any `k`-cactus `H` of size `m`
and cycle count `t` with a vertex `u` lying in `m - 2t` pendant edges and having `C.length = 2`
and `C.toHypergraph.degree u = 2` for every cycle `C` is isomorphic to `extCactus k m t`. -/
theorem iso_extCactus_of_prop {k m t : ℕ} {H : Hypergraph V} (hk : 3 ≤ k) (hK : IsKCactus k H)
    (hsz : H.size = m) (hcyc : cycleCount H = t) {u : V} (hu : u ∈ V(H))
    (hpend : {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e}.ncard = m - 2 * t)
    (hC : ∀ C : BergeCycle H, C.length = 2 ∧ C.toHypergraph.degree u = 2) :
    Nonempty (H.Iso (extCactus k m t)) := by
  classical
  have hmt : 2 * t ≤ m := by rw [← hsz, ← hcyc]; exact hK.two_mul_cycleCount_le_size
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  let _ : Finite (BergeCycle H) := BergeCycle.finite hK.finite_vertexSet
  let P : Set (Set V) := {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e}
  have hnot_pend_cyc : ∀ (C : BergeCycle H) (e : Set V), e ∈ C.edgeSet → ¬ IsPendantEdge k H e :=
    fun C e heC hpe ↦ by
      have hlen2 := (hC C).1
      have hsub_tr := two_cycle_traceVerts_subset hlen2 heC
      have hsub_one : {v ∈ e | H.degree v = 1} ⊆ e \ C.traceVerts := fun v ⟨hve, hdv⟩ ↦
        ⟨hve, fun htr ↦ by
          rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
          rw [BergeCycle.traceVerts_ofWalk] at htr
          have := two_le_degree_of_mem_isCycle_vertices hK.finite_vertexSet hw htr; omega⟩
      have hef := hK.isUniform.finite_of_mem (C.edgeSet_subset heC)
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_tr hef
      rw [BergeCycle.ncard_traceVerts, hlen2, hK.isUniform.ncard_eq (C.edgeSet_subset heC)] at hadd
      have hle := Set.ncard_le_ncard hsub_one hef.sdiff
      have hp := (isPendantEdge_iff.mp hpe).2; omega
  obtain ⟨hdisj_PE, hE_eq⟩ := edgeSet_partition_of_pendant hK hsz hcyc hmt hpend
    (fun C ↦ (hC C).1) hnot_pend_cyc
  have hu_all : ∀ e ∈ E(H), u ∈ e := fun e he ↦ by
    rcases (hE_eq ▸ he) with heP | heC
    · exact heP.2.2
    · obtain ⟨C, heC'⟩ := Set.mem_iUnion.mp heC
      have hinc_eq : C.toHypergraph.incEdges u = C.edgeSet :=
        Set.eq_of_subset_of_ncard_le (fun f hf ↦ by
            rw [← C.toHypergraph_edgeSet]; exact (mem_incEdges_iff.mp hf).1)
          (by rw [← degree_def, (hC C).2, ← BergeCycle.length_def, (hC C).1]) C.finite_edgeSet
      exact (mem_incEdges_iff.mp (hinc_eq ▸ heC')).2
  have hex_hub : ∀ C : BergeCycle H, ∃ a : V, a ≠ u ∧
      C.traceVerts = {u, a} ∧ ∀ e ∈ C.edgeSet, a ∈ e := fun C ↦ by
    have huC : u ∈ C.traceVerts := mem_traceVerts_of_degree_toHypergraph_eq_two hK (hC C).2
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr huC)
      C.finite_traceVerts
    rw [Set.ncard_singleton, BergeCycle.ncard_traceVerts, (hC C).1] at hadd
    obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp (by omega : (C.traceVerts \ {u}).ncard = 1)
    have ha_diff : a ∈ C.traceVerts \ {u} := ha_eq ▸ Set.mem_singleton a
    refine ⟨a, ha_diff.2, Set.ext fun x ↦ ⟨fun hx ↦ (eq_or_ne x u).imp id fun hne ↦
        Set.mem_singleton_iff.mp (ha_eq ▸ ⟨hx, hne⟩),
        fun hx ↦ hx.elim (fun h ↦ h ▸ huC) (fun h ↦ h ▸ ha_diff.1)⟩,
      fun e heC ↦ two_cycle_traceVerts_subset (hC C).1 heC ha_diff.1⟩
  let hubOf : BergeCycle H → V := fun C ↦ Classical.choose (hex_hub C)
  have hhub_spec : ∀ C : BergeCycle H,
      hubOf C ≠ u ∧ C.traceVerts = {u, hubOf C} ∧ ∀ e ∈ C.edgeSet, hubOf C ∈ e :=
    fun C ↦ Classical.choose_spec (hex_hub C)
  have hhub_inc : ∀ C : BergeCycle H, H.incEdges (hubOf C) = C.edgeSet := fun C ↦ by
    ext e; simp only [mem_incEdges_iff]
    refine ⟨fun ⟨he, hmem⟩ ↦ by_contra fun heC ↦ ?_, fun heC ↦ ⟨C.edgeSet_subset heC,
      (hhub_spec C).2.2 e heC⟩⟩
    obtain ⟨f, hfC⟩ := (Set.ncard_pos C.finite_edgeSet).mp (by
      rw [← BergeCycle.length_def, (hC C).1]; omega)
    let D := BergeCycle.twoCycle (C.edgeSet_subset hfC) he (hu_all f (C.edgeSet_subset hfC))
      ((hhub_spec C).2.2 f hfC) (hu_all e he) hmem (hhub_spec C).1.symm (fun h ↦ heC (h ▸ hfC))
    have hDC : D ≠ C := fun h ↦ heC (h ▸ (by simp [D] : e ∈ D.edgeSet))
    exact Set.disjoint_left.mp (hK.disjoint_edgeSet_of_ne hDC) (by simp [D] : f ∈ D.edgeSet) hfC
  have hleaf_inc : ∀ {e : Set V} (he : e ∈ E(H)) {x : V} (hx : x ∈ e) (hxu : x ≠ u)
      (hx_not_hub : ∀ C : BergeCycle H, e ∈ C.edgeSet → x ≠ hubOf C),
      H.incEdges x = {e} := fun {e} he {x} hx hxu hx_not_hub ↦ by
    ext f; simp only [mem_incEdges_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hf, hxf⟩ ↦ by_contra fun hfe ↦ ?_, fun h ↦ h ▸ ⟨he, hx⟩⟩
    let D := BergeCycle.twoCycle he hf (hu_all e he) hx (hu_all f hf) hxf (Ne.symm hxu)
      (Ne.symm hfe)
    have htr : x ∈ D.traceVerts := by simp [D]
    rw [(hhub_spec D).2.1, Set.mem_insert_iff, Set.mem_singleton_iff] at htr
    exact hx_not_hub D (by simp [D]) (htr.resolve_left hxu)
  obtain ⟨cycEquiv⟩ := equivFin_of_card (cycleCount_def H ▸ hcyc)
  obtain ⟨pendEquiv⟩ := equivFin_of_ncard (hEfin.subset fun _ (h : _ ∈ P) ↦ h.1) hpend
  let edgeBoolEquiv : ∀ c : Fin t, Bool ≃ ↥(cycEquiv.symm c).edgeSet := fun c ↦
    boolEquivFinTwo.trans (Classical.choice <| equivFin_of_ncard
      (cycEquiv.symm c).finite_edgeSet (by rw [← BergeCycle.length_def, (hC _).1])).symm
  let pendLeafEquiv : ∀ i : Fin (m - 2 * t), ↥((pendEquiv.symm i).1 \ {u}) ≃ Fin (k - 1) :=
    fun i ↦ Classical.choice <| equivFin_of_ncard
      (hK.isUniform.finite_of_mem (pendEquiv.symm i).2.1).sdiff (by
        have hadd := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr (pendEquiv.symm i).2.2.2)
          (hK.isUniform.finite_of_mem (pendEquiv.symm i).2.1)
        rw [Set.ncard_singleton, hK.isUniform.ncard_eq (pendEquiv.symm i).2.1] at hadd; omega)
  let cycLeafEquiv : ∀ (c : Fin t) (b : Bool),
      ↥((edgeBoolEquiv c b).1 \ {u, hubOf (cycEquiv.symm c)}) ≃ Fin (k - 2) := fun c b ↦
    Classical.choice <| equivFin_of_ncard
      (hK.isUniform.finite_of_mem ((cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c b).2)).sdiff
      (by
        have heE : (edgeBoolEquiv c b).1 ∈ E(H) :=
          (cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c b).2
        have hadd := Set.ncard_sdiff_add_ncard_of_subset
          (Set.insert_subset (hu_all _ heE) (Set.singleton_subset_iff.mpr
            ((hhub_spec (cycEquiv.symm c)).2.2 _ (edgeBoolEquiv c b).2)))
          (hK.isUniform.finite_of_mem heE)
        rw [Set.ncard_pair (hhub_spec (cycEquiv.symm c)).1.symm,
          hK.isUniform.ncard_eq heE] at hadd
        have hk3 : 3 ≤ k := hk; omega)
  let f : ExtCactusVert k m t → V(H)
    | Sum.inl () => ⟨u, hu⟩
    | Sum.inr (Sum.inl (i, j)) => ⟨((pendLeafEquiv i).symm j).1,
        H.mem_vertexSet_of_mem_edgeSet (pendEquiv.symm i).2.1 ((pendLeafEquiv i).symm j).2.1⟩
    | Sum.inr (Sum.inr (Sum.inl c)) =>
      ⟨hubOf (cycEquiv.symm c), H.mem_vertexSet_of_mem_edgeSet
        ((cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c false).2)
        ((hhub_spec (cycEquiv.symm c)).2.2 _ (edgeBoolEquiv c false).2)⟩
    | Sum.inr (Sum.inr (Sum.inr (c, b, j))) =>
      ⟨((cycLeafEquiv c b).symm j).1, H.mem_vertexSet_of_mem_edgeSet
        ((cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c b).2) ((cycLeafEquiv c b).symm j).2.1⟩
  have hf_ne_u : ∀ p : ExtCactusVert k m t, p ≠ Sum.inl () → (f p).1 ≠ u := by
    rintro (⟨⟨⟩⟩ | ⟨i, j⟩ | c | ⟨c, b, j⟩) h
    · exact (h rfl).elim
    · exact ((pendLeafEquiv i).symm j).2.2
    · exact (hhub_spec (cycEquiv.symm c)).1
    · exact fun hu' ↦ ((cycLeafEquiv c b).symm j).2.2 (Or.inl hu')
  have hf_inc_p : ∀ i j, H.incEdges (f (Sum.inr (Sum.inl (i, j)))).1 =
      {(pendEquiv.symm i).1} := fun i j ↦ hleaf_inc (pendEquiv.symm i).2.1
    ((pendLeafEquiv i).symm j).2.1 ((pendLeafEquiv i).symm j).2.2
    fun C heC _ ↦ Set.disjoint_left.mp hdisj_PE (pendEquiv.symm i).2 (Set.mem_iUnion.mpr ⟨C, heC⟩)
  have hf_inc_c : ∀ c, H.incEdges (f (Sum.inr (Sum.inr (Sum.inl c)))).1 =
      (cycEquiv.symm c).edgeSet := fun c ↦ hhub_inc (cycEquiv.symm c)
  have hf_inc_l : ∀ c b j, H.incEdges (f (Sum.inr (Sum.inr (Sum.inr (c, b, j))))).1 =
      {(edgeBoolEquiv c b).1} := fun c b j ↦
    hleaf_inc ((cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c b).2)
      ((cycLeafEquiv c b).symm j).2.1 (fun h ↦ ((cycLeafEquiv c b).symm j).2.2 (Or.inl h))
      fun C heC hhub ↦ ((cycLeafEquiv c b).symm j).2.2 (Or.inr ((by_contra fun hne ↦
        Set.disjoint_left.mp (hK.disjoint_edgeSet_of_ne hne) heC (edgeBoolEquiv c b).2 :
        C = cycEquiv.symm c) ▸ hhub))
  have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦ by
    have hval : (f p₁).1 = (f p₂).1 := congrArg Subtype.val heq
    have hinc : H.incEdges (f p₁).1 = H.incEdges (f p₂).1 := congrArg H.incEdges hval
    have h2 : ∀ (s : Set V) (c : Fin t), {s} ≠ (cycEquiv.symm c).edgeSet := fun s c h ↦ by
      have := congrArg Set.ncard h
      rw [Set.ncard_singleton, ← BergeCycle.length_def, (hC _).1] at this; omega
    have hPE : ∀ i c b, {(pendEquiv.symm i).1} ≠ {(edgeBoolEquiv c b).1} := fun i c b h ↦
      Set.disjoint_left.mp hdisj_PE (pendEquiv.symm i).2 (Set.mem_iUnion.mpr ⟨cycEquiv.symm c,
        (Set.singleton_eq_singleton_iff.mp h) ▸ (edgeBoolEquiv c b).2⟩)
    rcases p₁ with ⟨⟨⟩⟩ | x <;> rcases p₂ with ⟨⟨⟩⟩ | y
    · rfl
    · exact (hf_ne_u (Sum.inr y) (by simp) hval.symm).elim
    · exact (hf_ne_u (Sum.inr x) (by simp) hval).elim
    · rcases x with ⟨i₁, j₁⟩ | c₁ | ⟨c₁, b₁, j₁⟩ <;>
        rcases y with ⟨i₂, j₂⟩ | c₂ | ⟨c₂, b₂, j₂⟩
      · rw [hf_inc_p, hf_inc_p, Set.singleton_eq_singleton_iff] at hinc
        obtain rfl : i₁ = i₂ := pendEquiv.symm.injective (Subtype.ext hinc)
        exact congrArg (fun j ↦ Sum.inr (Sum.inl (i₁, j)))
          ((pendLeafEquiv i₁).symm.injective (Subtype.ext hval))
      · exact absurd (hf_inc_p i₁ j₁ ▸ hf_inc_c c₂ ▸ hinc) (h2 _ _)
      · exact absurd (hf_inc_p i₁ j₁ ▸ hf_inc_l c₂ b₂ j₂ ▸ hinc) (hPE _ _ _)
      · exact absurd (hf_inc_c c₁ ▸ hf_inc_p i₂ j₂ ▸ hinc.symm) (h2 _ _)
      · rw [hf_inc_c, hf_inc_c] at hinc
        exact congrArg (fun c ↦ Sum.inr (Sum.inr (Sum.inl c)))
          (cycEquiv.symm.injective (hK.ext_edgeSet.mpr hinc))
      · exact absurd (hf_inc_c c₁ ▸ hf_inc_l c₂ b₂ j₂ ▸ hinc.symm) (h2 _ _)
      · exact absurd (hf_inc_l c₁ b₁ j₁ ▸ hf_inc_p i₂ j₂ ▸ hinc.symm) (hPE _ _ _)
      · exact absurd (hf_inc_l c₁ b₁ j₁ ▸ hf_inc_c c₂ ▸ hinc) (h2 _ _)
      · rw [hf_inc_l, hf_inc_l, Set.singleton_eq_singleton_iff] at hinc
        obtain rfl : c₁ = c₂ := by_contra fun hc ↦ Set.disjoint_left.mp
          (hK.disjoint_edgeSet_of_ne fun h ↦ hc (cycEquiv.symm.injective h))
          (edgeBoolEquiv c₁ b₁).2 (hinc ▸ (edgeBoolEquiv c₂ b₂).2)
        obtain rfl : b₁ = b₂ := (edgeBoolEquiv c₁).injective (Subtype.ext hinc)
        exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inr (c₁, b₁, j))))
          ((cycLeafEquiv c₁ b₁).symm.injective (Subtype.ext hval))
  have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    by_cases hxu : x = u
    · subst hxu; exact ⟨Sum.inl (), rfl⟩
    · obtain ⟨e, he, hxe⟩ : ∃ e ∈ E(H), x ∈ e := by
        obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hK.isConnected).2 hx hu
        cases w with | nil _ => exact (hxu rfl).elim | cons e he hx' _ _ _ => exact ⟨e, he, hx'⟩
      rcases (hE_eq ▸ he) with heP | heC
      · let i := pendEquiv ⟨e, heP⟩
        have hxd : x ∈ (pendEquiv.symm i).1 \ {u} := by simpa [i] using ⟨hxe, hxu⟩
        exact ⟨Sum.inr (Sum.inl (i, pendLeafEquiv i ⟨x, hxd⟩)), Subtype.ext (by dsimp [f]; simp)⟩
      · obtain ⟨C, heC'⟩ := Set.mem_iUnion.mp heC; let c := cycEquiv C
        by_cases hxhub : x = hubOf C
        · subst hxhub; exact ⟨Sum.inr (Sum.inr (Sum.inl c)), Subtype.ext (by dsimp [f]; simp [c])⟩
        · have he_c : e ∈ (cycEquiv.symm c).edgeSet := by
            rwa [show cycEquiv.symm c = C from cycEquiv.symm_apply_apply C]
          let b := (edgeBoolEquiv c).symm ⟨e, he_c⟩
          have hxd : x ∈ (edgeBoolEquiv c b).1 \ {u, hubOf (cycEquiv.symm c)} := by
            have heq : (edgeBoolEquiv c b).1 = e :=
              congrArg Subtype.val ((edgeBoolEquiv c).apply_symm_apply _)
            rw [heq, cycEquiv.symm_apply_apply C]
            exact ⟨hxe, by rintro (rfl | rfl) <;> contradiction⟩
          exact ⟨Sum.inr (Sum.inr (Sum.inr (c, b, cycLeafEquiv c b ⟨x, hxd⟩))),
            Subtype.ext (by dsimp [f]; simp)⟩
  let eqv : V(extCactus k m t) ≃ V(H) := Equiv.ofBijective (fun p ↦ f p.1)
    ⟨fun _ _ h ↦ Subtype.ext (hf_inj h),
      fun y ↦ let ⟨x, hx⟩ := hf_surj y; ⟨⟨x, Set.mem_univ _⟩, hx⟩⟩
  have hmap_pend : ∀ i : Fin (m - 2 * t),
      Hypergraph.mapSet eqv (extCactusPendEdge k m t i) = (pendEquiv.symm i).1 := fun i ↦ by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hK.isUniform.finite_of_mem (pendEquiv.symm i).2.1)
    · intro x hx
      obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
      rcases p with ⟨⟩ | ⟨i', j'⟩ | c | ⟨c, b, j'⟩
      · exact (pendEquiv.symm i).2.2.2
      · simp only [mem_extCactusPendEdge_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
          Prod.mk.injEq, exists_eq_right', false_or] at hp
        subst hp; exact ((pendLeafEquiv i').symm j').2.1
      · simp at hp
      · simp at hp
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_extCactus hk m t).ncard_eq (mem_extCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩)),
        hK.isUniform.ncard_eq (pendEquiv.symm i).2.1]
  have hmap_cyc : ∀ (c : Fin t) (b : Bool),
      Hypergraph.mapSet eqv (extCactusCycleEdge k m t c b) = (edgeBoolEquiv c b).1 := fun c b ↦ by
    have heE := (cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c b).2
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hK.isUniform.finite_of_mem heE)
    · intro x hx
      obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
      rcases p with ⟨⟩ | ⟨i', j'⟩ | c' | ⟨c', b', j'⟩
      · exact hu_all _ heE
      · simp at hp
      · simp only [mem_extCactusCycleEdge_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
          exists_false, false_or, or_false] at hp
        subst hp; exact (hhub_spec (cycEquiv.symm c')).2.2 _ (edgeBoolEquiv c' b).2
      · simp only [mem_extCactusCycleEdge_iff, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          false_or] at hp
        obtain ⟨_, rfl, rfl, _⟩ := hp; exact ((cycLeafEquiv c' b').symm j').2.1
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_extCactus hk m t).ncard_eq (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨c, b, rfl⟩)),
        hK.isUniform.ncard_eq heE]
  refine ⟨(Iso.ofBijectiveEdges eqv ?_ ?_).symm⟩
  · rintro e he; rcases mem_extCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, b, rfl⟩
    · rw [hmap_pend i]; exact (pendEquiv.symm i).2.1
    · rw [hmap_cyc c b]; exact (cycEquiv.symm c).edgeSet_subset (edgeBoolEquiv c b).2
  · intro e he; rcases (hE_eq ▸ he) with heP | heC
    · let i := pendEquiv ⟨e, heP⟩
      rw [show e = Hypergraph.mapSet eqv (extCactusPendEdge k m t i) by rw [hmap_pend i]; simp [i],
        Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_extCactus_edgeSet_iff.mpr (Or.inl ⟨i, rfl⟩)
    · obtain ⟨C, heC'⟩ := Set.mem_iUnion.mp heC; let c := cycEquiv C
      let b := (edgeBoolEquiv c).symm ⟨e, (cycEquiv.symm_apply_apply C).symm ▸ heC'⟩
      rw [show e = Hypergraph.mapSet eqv (extCactusCycleEdge k m t c b) by
          rw [hmap_cyc c b]; simp [b],
        Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨c, b, rfl⟩)

end ExtremalKCactus

end Papers.arxiv_2605_14882
