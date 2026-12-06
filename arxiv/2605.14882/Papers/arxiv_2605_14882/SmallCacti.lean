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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2605_14882.ExtremalLinearModels

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_14882.GraphPowerCycles

/-!
# Small-Size `k`-Cactus Classifications and Explicit `(3, 1)` Matching Roots

This module formalizes the small-size (`m ∈ {1, 2, 3}`) classifications of `k`-cacti and linear
`k`-cacti, constructs the non-extremal `(3, 1)` `k`-cactus `pendantTwoCycle k` (`𝒢`), and computes
the explicit matching polynomials and largest matching roots of `extCactus k 3 1`,
`extLinearCactus k 3 1`, and `pendantTwoCycle k`, under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- **Feasibility bounds**: `two_mul_cycleCount_le_size`, `three_mul_cycleCount_le_size`.
- **`m = 1, 2` classifications**: `isKTree_of_isKCactus_cycleCount_zero`, `iso_kStar_of_size_one`,
  `iso_kStar_of_isKCactus_size_one`, `iso_kStar_of_size_two`,
  `iso_extCactus_of_size_two_cycle_one`.
- **Non-extremal `(3, 1)` model `𝒢`**: `PendantTwoCycleVert`, `pendantTwoCycleEdge0`,
  `pendantTwoCycleEdge1`, `pendantTwoCycleEdge2`, `pendantTwoCycle`, `pendantTwoCycle_order`,
  `pendantTwoCycle_size`, `isUniform_pendantTwoCycle`, `isKCactus_pendantTwoCycle`,
  `pendantTwoCycle_cycleCount`.
- **`(3, 1)` classifications & non-isomorphisms**: `iso_extLinearCactus_of_size_three_cycle_one`,
  `classify_kCactus_size_three_cycle_one`, `not_iso_extCactus_extLinearCactus_three_one`,
  `not_iso_pendantTwoCycle_extLinearCactus_three_one`, `not_iso_extCactus_pendantTwoCycle`.
- **Explicit `(3, 1)` matching polynomials & roots**: `matchingPoly_extCactus_three_one`,
  `matchingPoly_extLinearCactus_three_one`, `matchingPoly_pendantTwoCycle`,
  `largestMatchingRoot_extCactus_three_one`, `largestMatchingRoot_extLinearCactus_three_one`,
  `largestMatchingRoot_pendantTwoCycle`, `largestMatchingRoot_pendantTwoCycle_lt_extCactus`,
  `largestMatchingRoot_extCactus_three_one_eq_linear`.

## Source correspondence

- `arXiv:2605.14882v1`, Theorem 1.1 (lines 492–508) and its small-size
  proof analysis in Section 4 (lines 1698–1714).

## Formalization notes

None in this module.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section FeasibilityAndSmallSizes

variable {V : Type*}

/-- Every `k`-cactus `H` satisfies `2 * cycleCount H ≤ H.size`. -/
theorem two_mul_cycleCount_le_size {k : ℕ} {H : Hypergraph V} (hK : IsKCactus k H) :
    2 * cycleCount H ≤ H.size := hK.two_mul_cycleCount_le_size

/-- Every linear `k`-cactus `H` satisfies `3 * cycleCount H ≤ H.size`. -/
theorem three_mul_cycleCount_le_size {k : ℕ} {H : Hypergraph V} (hL : IsLinearKCactus k H) :
    3 * cycleCount H ≤ H.size := hL.three_mul_cycleCount_le_size

/-- A `k`-cactus (`1 ≤ k`) with `cycleCount H = 0` is a `k`-tree. -/
theorem isKTree_of_isKCactus_cycleCount_zero {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (h0 : cycleCount H = 0) : IsKTree k H :=
  isKTree_iff.mpr ⟨isKGraph_iff.mpr ⟨hK.finite_vertexSet, hK.isUniform⟩, hK.isConnected,
    hK.isUniform.hasNonemptyEdges hk,
    (cycleCount_eq_zero_iff_isAcyclic hK.finite_vertexSet).mp h0⟩

/-- Every `k`-tree (`2 ≤ k`) of size `1` is isomorphic to `kStar k 1`. -/
theorem iso_kStar_of_size_one {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hT : IsKTree k H)
    (hsz : H.size = 1) : Nonempty (H.Iso (kStar k 1)) := by
  obtain ⟨e₀, hE⟩ := Set.ncard_eq_one.mp (size_def H ▸ hsz)
  have he₀ : e₀ ∈ E(H) := hE.symm ▸ Set.mem_singleton e₀
  obtain ⟨v, hv⟩ := hT.isKGraph.hasNonemptyEdges (by omega) e₀ he₀
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₀ hv
  obtain ⟨φ, _⟩ := (isKStarWithCenter_iff_exists_iso hk hvV).mp
    ⟨hT, fun e he ↦ (Set.mem_singleton_iff.mp (hE ▸ he)) ▸ hv⟩
  rw [hsz] at φ; exact ⟨φ⟩

/-- Every `k`-cactus (`2 ≤ k`) of size `1` has `cycleCount H = 0` and is isomorphic to
`kStar k 1`. -/
theorem iso_kStar_of_isKCactus_size_one {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = 1) :
    cycleCount H = 0 ∧ Nonempty (H.Iso (kStar k 1)) := by
  have h0 : cycleCount H = 0 := by have := two_mul_cycleCount_le_size hK; omega
  exact ⟨h0, iso_kStar_of_size_one hk (isKTree_of_isKCactus_cycleCount_zero (by omega) hK h0) hsz⟩

private lemma walk_mem_of_two_disjoint_edges {H : Hypergraph V} {e₁ e₂ : Set V}
    (hE : E(H) = {e₁, e₂}) (hdisj : Disjoint e₁ e₂) :
    ∀ {x y : V}, H.Walk x y → x ∈ e₁ → y ∈ e₁
  | _, _, .nil _, hx => hx
  | _, _, .cons e he ha hb _ p, hx => by
    have he1 : e = e₁ := (hE ▸ he).resolve_right fun h ↦
      Set.disjoint_left.mp hdisj hx (h ▸ ha)
    exact walk_mem_of_two_disjoint_edges hE hdisj p (he1 ▸ hb)

/-- Every `k`-tree (`2 ≤ k`) of size `2` is isomorphic to `kStar k 2`. -/
theorem iso_kStar_of_size_two {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hT : IsKTree k H)
    (hsz : H.size = 2) : Nonempty (H.Iso (kStar k 2)) := by
  obtain ⟨e₁, e₂, _, hE⟩ := Set.ncard_eq_two.mp (size_def H ▸ hsz)
  have he₁ : e₁ ∈ E(H) := hE.symm ▸ Set.mem_insert e₁ {e₂}
  have he₂ : e₂ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂)
  obtain ⟨x₁, hx₁⟩ := hT.isKGraph.hasNonemptyEdges (by omega) e₁ he₁
  obtain ⟨x₂, hx₂⟩ := hT.isKGraph.hasNonemptyEdges (by omega) e₂ he₂
  have hinter : (e₁ ∩ e₂).Nonempty := by
    by_contra hemp
    have hdisj : Disjoint e₁ e₂ := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hemp)
    obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hT.isConnected).2
      (H.mem_vertexSet_of_mem_edgeSet he₁ hx₁) (H.mem_vertexSet_of_mem_edgeSet he₂ hx₂)
    exact Set.disjoint_left.mp hdisj (walk_mem_of_two_disjoint_edges hE hdisj w hx₁) hx₂
  obtain ⟨v, hv₁, hv₂⟩ := hinter
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₁ hv₁
  obtain ⟨φ, _⟩ := (isKStarWithCenter_iff_exists_iso hk hvV).mp
    ⟨hT, fun e he ↦ (hE ▸ he).elim (· ▸ hv₁) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hv₂)⟩
  rw [hsz] at φ; exact ⟨φ⟩

private lemma unique_cycle_of_cycleCount_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    (hcyc : cycleCount H = 1) : ∃ C₀ : BergeCycle H, ∀ C : BergeCycle H, C = C₀ := by
  have hpos : 0 < cycleCount H := by omega
  obtain ⟨C₀⟩ := (cycleCount_pos_iff_nonempty hV).mp hpos
  let _ : Finite (BergeCycle H) := BergeCycle.finite hV
  have hsub : Subsingleton (BergeCycle H) :=
    (Nat.card_eq_one_iff_unique.mp (cycleCount_def H ▸ hcyc)).1
  exact ⟨C₀, fun C ↦ Subsingleton.elim C C₀⟩

private lemma two_cycle_traceVerts_subset_edge {H : Hypergraph V} {C : BergeCycle H}
    (hlen : C.length = 2) {e : Set V} (he : e ∈ C.edgeSet) : C.traceVerts ⊆ e := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ _ _ e₀ _ hx₀ hy₀ _ p => cases p with
    | nil _ => simp at hw
    | @cons _ _ _ e₁ _ hy₁ hz₀ _ q => cases q with
      | cons _ _ _ _ _ _ => simp [BergeCycle.length_ofWalk] at hlen
      | nil _ =>
        rw [BergeCycle.edgeSet_ofWalk] at he; rw [BergeCycle.traceVerts_ofWalk]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, Set.mem_ofPred_eq] at he
        intro z hz
        simp only [Walk.vertices_cons, Walk.vertices_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hz
        rcases he with rfl | rfl | h <;> rcases hz with rfl | rfl | rfl <;> first
          | exact hx₀ | exact hy₀ | exact hz₀ | exact hy₁ | exact absurd h (by simp)

private lemma not_isPendantEdge_of_mem_two_cycle {k : ℕ} {H : Hypergraph V} (hK : IsKCactus k H)
    {C : BergeCycle H} (hlen : C.length = 2) {e : Set V} (heC : e ∈ C.edgeSet) :
    ¬ IsPendantEdge k H e := fun hpe ↦ by
  have hsub_tr := two_cycle_traceVerts_subset_edge hlen heC
  have hsub_one : {v ∈ e | H.degree v = 1} ⊆ e \ C.traceVerts := fun v ⟨hve, hdv⟩ ↦
    ⟨hve, fun htr ↦ by
      rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
      rw [BergeCycle.traceVerts_ofWalk] at htr
      have := two_le_degree_of_mem_isCycle_vertices hK.finite_vertexSet hw htr; omega⟩
  have hef := hK.isUniform.finite_of_mem (C.edgeSet_subset heC)
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_tr hef
  rw [BergeCycle.ncard_traceVerts, hlen, hK.isUniform.ncard_eq (C.edgeSet_subset heC)] at hadd
  have hle := Set.ncard_le_ncard hsub_one hef.sdiff
  have hp := (isPendantEdge_iff.mp hpe).2; omega

/-- Every `k`-cactus (`3 ≤ k`) of size `2` and cycle count `1` is isomorphic to
`extCactus k 2 1`. -/
theorem iso_extCactus_of_size_two_cycle_one {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = 2) (hcyc : cycleCount H = 1) :
    Nonempty (H.Iso (extCactus k 2 1)) := by
  obtain ⟨C₀, huniq⟩ := unique_cycle_of_cycleCount_eq_one hK.finite_vertexSet hcyc
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  have hlen_le : C₀.length ≤ 2 := by
    rw [BergeCycle.length_def, ← hsz, size_def]; exact Set.ncard_le_ncard C₀.edgeSet_subset hEfin
  have hlen : C₀.length = 2 := le_antisymm hlen_le C₀.two_le_length
  have hE_eq : C₀.edgeSet = E(H) := Set.eq_of_subset_of_ncard_le C₀.edgeSet_subset
    (by rw [← BergeCycle.length_def, hlen, ← size_def, hsz]) hEfin
  obtain ⟨u, hu_tr⟩ := (Set.ncard_pos C₀.finite_traceVerts).mp
    (by rw [BergeCycle.ncard_traceVerts, hlen]; omega)
  have huV : u ∈ V(H) := C₀.vertexSet_subset (C₀.traceVerts_subset_vertexSet hu_tr)
  have hpend : {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e}.ncard = 2 - 2 * 1 := by
    have hemp : {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun e ⟨he, hpe, _⟩ ↦
        not_isPendantEdge_of_mem_two_cycle hK hlen (hE_eq.symm ▸ he) hpe
    rw [hemp, Set.ncard_empty]
  exact iso_extCactus_of_prop hk hK hsz hcyc huV hpend fun C ↦ by
    rw [huniq C]; exact ⟨hlen, hK.degree_toHypergraph_eq_two hu_tr⟩

end FeasibilityAndSmallSizes

section PendantTwoCycleModel

/-- Canonical vertex type of the non-extremal `(3, 1)` `k`-cactus `pendantTwoCycle k` (`𝒢`):
`2` cycle trace vertices (`Bool`), `1` attachment vertex (`Unit`), `k - 3` leaves on `e₀`,
`k - 2` leaves on `e₁`, and `k - 1` leaves on the pendant edge `e₂`. -/
@[nolint defsWithUnderscore]
abbrev PendantTwoCycleVert (k : ℕ) : Type :=
  Bool ⊕ Unit ⊕ Fin (k - 3) ⊕ Fin (k - 2) ⊕ Fin (k - 1)

/-- Cycle hyperedge `e₀` of `pendantTwoCycle k` containing both trace vertices and the
attachment vertex `Sum.inr (Sum.inl ())`. -/
@[nolint defsWithUnderscore]
def pendantTwoCycleEdge0 (k : ℕ) : Set (PendantTwoCycleVert k) :=
  {Sum.inl false, Sum.inl true, Sum.inr (Sum.inl ())} ∪
    {p | ∃ j : Fin (k - 3), p = Sum.inr (Sum.inr (Sum.inl j))}

/-- Cycle hyperedge `e₁` of `pendantTwoCycle k` containing both trace vertices and `k - 2`
private leaves. -/
@[nolint defsWithUnderscore]
def pendantTwoCycleEdge1 (k : ℕ) : Set (PendantTwoCycleVert k) :=
  {Sum.inl false, Sum.inl true} ∪
    {p | ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))}

/-- Pendant hyperedge `e₂` of `pendantTwoCycle k` attached at `Sum.inr (Sum.inl ())` with
`k - 1` private leaves. -/
@[nolint defsWithUnderscore]
def pendantTwoCycleEdge2 (k : ℕ) : Set (PendantTwoCycleVert k) :=
  insert (Sum.inr (Sum.inl ()))
    {p | ∃ j : Fin (k - 1), p = Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))}

lemma pendantTwoCycleEdge0_def (k : ℕ) :
    pendantTwoCycleEdge0 k = {Sum.inl false, Sum.inl true, Sum.inr (Sum.inl ())} ∪
      {p | ∃ j : Fin (k - 3), p = Sum.inr (Sum.inr (Sum.inl j))} := by rfl

lemma pendantTwoCycleEdge1_def (k : ℕ) :
    pendantTwoCycleEdge1 k = {Sum.inl false, Sum.inl true} ∪
      {p | ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))} := by rfl

lemma pendantTwoCycleEdge2_def (k : ℕ) :
    pendantTwoCycleEdge2 k = insert (Sum.inr (Sum.inl ()))
      {p | ∃ j : Fin (k - 1), p = Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))} := by rfl

@[simp, grind =] theorem mem_pendantTwoCycleEdge0_iff {k : ℕ} {p : PendantTwoCycleVert k} :
    p ∈ pendantTwoCycleEdge0 k ↔
      p = Sum.inl false ∨ p = Sum.inl true ∨ p = Sum.inr (Sum.inl ()) ∨
        ∃ j : Fin (k - 3), p = Sum.inr (Sum.inr (Sum.inl j)) := by
  rw [pendantTwoCycleEdge0_def]; simp [or_assoc]

@[simp, grind =] theorem mem_pendantTwoCycleEdge1_iff {k : ℕ} {p : PendantTwoCycleVert k} :
    p ∈ pendantTwoCycleEdge1 k ↔
      p = Sum.inl false ∨ p = Sum.inl true ∨
        ∃ j : Fin (k - 2), p = Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) := by
  rw [pendantTwoCycleEdge1_def]; simp [or_assoc]

@[simp, grind =] theorem mem_pendantTwoCycleEdge2_iff {k : ℕ} {p : PendantTwoCycleVert k} :
    p ∈ pendantTwoCycleEdge2 k ↔
      p = Sum.inr (Sum.inl ()) ∨
        ∃ j : Fin (k - 1), p = Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) := by
  rw [pendantTwoCycleEdge2_def]; rfl

/-- The non-extremal `(3, 1)` `k`-cactus `𝒢` consisting of a `2`-cycle `{e₀, e₁}` with one
pendant edge `e₂` attached at a degree-`1` vertex of the cycle. -/
@[nolint defsWithUnderscore]
def pendantTwoCycle (k : ℕ) : Hypergraph (PendantTwoCycleVert k) where
  vertexSet := Set.univ
  edgeSet := {pendantTwoCycleEdge0 k, pendantTwoCycleEdge1 k, pendantTwoCycleEdge2 k}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma pendantTwoCycle_def (k : ℕ) :
    V(pendantTwoCycle k) = Set.univ ∧
      E(pendantTwoCycle k) =
        {pendantTwoCycleEdge0 k, pendantTwoCycleEdge1 k, pendantTwoCycleEdge2 k} :=
  ⟨by rfl, by rfl⟩

@[simp] theorem pendantTwoCycle_vertexSet (k : ℕ) : V(pendantTwoCycle k) = Set.univ := by rfl

@[simp] theorem pendantTwoCycle_edgeSet (k : ℕ) :
    E(pendantTwoCycle k) =
      {pendantTwoCycleEdge0 k, pendantTwoCycleEdge1 k, pendantTwoCycleEdge2 k} := by rfl

@[grind =] theorem mem_pendantTwoCycle_edgeSet_iff {k : ℕ}
    {e : Set (PendantTwoCycleVert k)} :
    e ∈ E(pendantTwoCycle k) ↔
      e = pendantTwoCycleEdge0 k ∨ e = pendantTwoCycleEdge1 k ∨
        e = pendantTwoCycleEdge2 k := by
  rw [pendantTwoCycle_edgeSet]; simp

private lemma pendantTwoCycleEdge0_ne_edge1 (k : ℕ) :
    pendantTwoCycleEdge0 k ≠ pendantTwoCycleEdge1 k := fun h ↦ by
  have hm := congrArg (Sum.inr (Sum.inl ()) ∈ ·) h; simp at hm

private lemma pendantTwoCycleEdge0_ne_edge2 (k : ℕ) :
    pendantTwoCycleEdge0 k ≠ pendantTwoCycleEdge2 k := fun h ↦ by
  have hm := congrArg (Sum.inl false ∈ ·) h; simp at hm

private lemma pendantTwoCycleEdge1_ne_edge2 (k : ℕ) :
    pendantTwoCycleEdge1 k ≠ pendantTwoCycleEdge2 k := fun h ↦ by
  have hm := congrArg (Sum.inl false ∈ ·) h; simp at hm

/-- Order of `pendantTwoCycle k` for `3 ≤ k`: `3 * k - 3`. -/
@[simp] theorem pendantTwoCycle_order {k : ℕ} (hk : 3 ≤ k) :
    (pendantTwoCycle k).order = 3 * k - 3 := by
  rw [order_def, pendantTwoCycle_vertexSet, Set.ncard_univ, Nat.card_sum,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_sum, Nat.card_unique,
    Nat.card_sum, Nat.card_fin, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  omega

/-- Size of `pendantTwoCycle k`: `3`. -/
@[simp] theorem pendantTwoCycle_size (k : ℕ) : (pendantTwoCycle k).size = 3 := by
  rw [size_def, pendantTwoCycle_edgeSet,
    Set.ncard_insert_of_notMem (by simp [pendantTwoCycleEdge0_ne_edge1,
      pendantTwoCycleEdge0_ne_edge2]) ((Set.finite_singleton _).insert _),
    Set.ncard_pair (pendantTwoCycleEdge1_ne_edge2 k)]

/-- For `3 ≤ k`, `pendantTwoCycle k` is `k`-uniform. -/
theorem isUniform_pendantTwoCycle {k : ℕ} (hk : 3 ≤ k) : (pendantTwoCycle k).IsUniform k := by
  rw [isUniform_def]; rintro e he
  rcases mem_pendantTwoCycle_edgeSet_iff.mp he with rfl | rfl | rfl
  · let g : Fin (k - 3) → PendantTwoCycleVert k := fun j ↦ Sum.inr (Sum.inr (Sum.inl j))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : PendantTwoCycleVert k | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    have hdisj : Disjoint ({Sum.inl false, Sum.inl true, Sum.inr (Sum.inl ())} :
        Set (PendantTwoCycleVert k)) (g '' Set.univ) :=
      Set.disjoint_left.mpr fun _ hx ⟨_, _, h⟩ ↦ by rcases hx with rfl | rfl | rfl <;> simp [g] at h
    rw [pendantTwoCycleEdge0_def, hS]
    refine ⟨(((Set.finite_singleton _).insert _).insert _).union (Set.finite_univ.image g), ?_⟩
    rw [Set.ncard_union_eq hdisj (((Set.finite_singleton _).insert _).insert _)
        (Set.finite_univ.image g),
      Set.ncard_insert_of_notMem (by simp) ((Set.finite_singleton _).insert _),
      Set.ncard_pair (by simp), Set.ncard_image_of_injective Set.univ hg,
      Set.ncard_univ, Nat.card_fin]; omega
  · let g : Fin (k - 2) → PendantTwoCycleVert k :=
      fun j ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : PendantTwoCycleVert k | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    have hdisj : Disjoint ({Sum.inl false, Sum.inl true} : Set (PendantTwoCycleVert k))
        (g '' Set.univ) :=
      Set.disjoint_left.mpr fun _ hx ⟨_, _, h⟩ ↦ by rcases hx with rfl | rfl <;> simp [g] at h
    rw [pendantTwoCycleEdge1_def, hS]
    refine ⟨((Set.finite_singleton _).insert _).union (Set.finite_univ.image g), ?_⟩
    rw [Set.ncard_union_eq hdisj ((Set.finite_singleton _).insert _) (Set.finite_univ.image g),
      Set.ncard_pair (by simp), Set.ncard_image_of_injective Set.univ hg,
      Set.ncard_univ, Nat.card_fin]; omega
  · let g : Fin (k - 1) → PendantTwoCycleVert k :=
      fun j ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))
    have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hS : {p : PendantTwoCycleVert k | ∃ j, p = g j} = g '' Set.univ := by
      ext p; simp [g, eq_comm]
    rw [pendantTwoCycleEdge2_def, hS]
    refine ⟨(Set.finite_univ.image g).insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; simp [g] at h) (Set.finite_univ.image g),
      Set.ncard_image_of_injective Set.univ hg, Set.ncard_univ, Nat.card_fin]; omega

private lemma pendantTwoCycle_degree_leaf2 (k : ℕ) (j : Fin (k - 1)) :
    (pendantTwoCycle k).degree (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) = 1 := by
  have heq : (pendantTwoCycle k).incEdges (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) =
      {pendantTwoCycleEdge2 k} := by
    ext e; simp only [mem_incEdges_iff, mem_pendantTwoCycle_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨he, hm⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Or.inr (Or.inr rfl), by simp⟩⟩
    rcases he with rfl | rfl | rfl
    · simp at hm
    · simp at hm
    · rfl
  rw [degree_def, heq, Set.ncard_singleton]

private def pendantTwoCycleCycle (k : ℕ) : BergeCycle (pendantTwoCycle k) :=
  BergeCycle.twoCycle (u := Sum.inl false) (v := Sum.inl true)
    (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl))
    (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inl rfl)))
    (by simp) (by simp) (by simp) (by simp) (by simp) (pendantTwoCycleEdge0_ne_edge1 k)

private lemma pendantTwoCycle_cycle_eq (k : ℕ) (C : BergeCycle (pendantTwoCycle k)) :
    C = pendantTwoCycleCycle k := by
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  have hno_e2 : pendantTwoCycleEdge2 k ∉ w.edges := fun he2 ↦ by
    obtain ⟨x, hxw, y, hyw, hxy, hxe, hye⟩ := w.exists_mem_vertices_of_mem_edges he2
    have hx2 := two_le_degree_of_mem_isCycle_vertices Set.finite_univ hw hxw
    have hy2 := two_le_degree_of_mem_isCycle_vertices Set.finite_univ hw hyw
    rcases mem_pendantTwoCycleEdge2_iff.mp hxe with rfl | ⟨j, rfl⟩
    · rcases mem_pendantTwoCycleEdge2_iff.mp hye with rfl | ⟨j', rfl⟩
      · exact hxy rfl
      · rw [pendantTwoCycle_degree_leaf2] at hy2; omega
    · rw [pendantTwoCycle_degree_leaf2] at hx2; omega
  have he_01 : ∀ e ∈ w.edges, e = pendantTwoCycleEdge0 k ∨ e = pendantTwoCycleEdge1 k :=
    fun e he ↦ by
      rcases mem_pendantTwoCycle_edgeSet_iff.mp (w.mem_edgeSet_of_mem_edges he) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hno_e2 he).elim
  cases w with
  | nil _ => simp at hw
  | @cons _ v _ f₀ _ hu₀ hv₀ huv₀ p => cases p with
    | nil _ => simp at hw
    | @cons _ z _ f₁ _ hv₁ hz₁ hvz₁ q => cases q with
      | @cons _ _ _ f₂ _ _ _ _ _ =>
        have hnd := hw.2.2
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        have h0 := he_01 f₀ (by simp)
        have h1 := he_01 f₁ (by simp)
        have h2 := he_01 f₂ (by simp)
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          simp_all
      | nil _ =>
        have hne : f₀ ≠ f₁ := by
          have h := hw.2.2; simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons,
            List.mem_singleton] at h; exact h.1
        have h01 : (f₀ = pendantTwoCycleEdge0 k ∧ f₁ = pendantTwoCycleEdge1 k) ∨
            (f₀ = pendantTwoCycleEdge1 k ∧ f₁ = pendantTwoCycleEdge0 k) := by
          rcases he_01 f₀ (by simp) with rfl | rfl <;> rcases he_01 f₁ (by simp) with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne rfl).elim
        have hpair : ∀ x, x ∈ pendantTwoCycleEdge0 k → x ∈ pendantTwoCycleEdge1 k →
            x = Sum.inl false ∨ x = Sum.inl true := fun x hx₀ hx₁ ↦ by
          rcases x with b | ⟨⟩ | j | j | j <;> simp at hx₀ hx₁
          cases b <;> simp
        have h_uv : (u = Sum.inl false ∧ v = Sum.inl true) ∨
            (u = Sum.inl true ∧ v = Sum.inl false) := by
          have hu' : u = Sum.inl false ∨ u = Sum.inl true :=
            h01.elim (fun ⟨h0, h1⟩ ↦ hpair u (h0 ▸ hu₀) (h1 ▸ hz₁))
              (fun ⟨h0, h1⟩ ↦ hpair u (h1 ▸ hz₁) (h0 ▸ hu₀))
          have hv' : v = Sum.inl false ∨ v = Sum.inl true :=
            h01.elim (fun ⟨h0, h1⟩ ↦ hpair v (h0 ▸ hv₀) (h1 ▸ hv₁))
              (fun ⟨h0, h1⟩ ↦ hpair v (h1 ▸ hv₁) (h0 ▸ hv₀))
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact (huv₀ rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (huv₀ rfl).elim
        ext ⟨x, e⟩
        rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [pendantTwoCycleCycle, walkCycleInc_cons, BergeCycle.twoCycle_inc] <;> tauto

/-- For `3 ≤ k`, `pendantTwoCycle k` is a `k`-cactus. -/
theorem isKCactus_pendantTwoCycle {k : ℕ} (hk : 3 ≤ k) : IsKCactus k (pendantTwoCycle k) := by
  refine ⟨Set.finite_univ, isUniform_pendantTwoCycle hk,
    ⟨⟨Sum.inl false, Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩, fun C₁ C₂ hne ↦ ?_⟩
  · have hreach : ∀ z : PendantTwoCycleVert k,
        (pendantTwoCycle k).VertReachable (Sum.inl false) z := by
      have ha : (pendantTwoCycle k).VertReachable (Sum.inl false) (Sum.inr (Sum.inl ())) :=
        VertReachable.of_mem_edgeSet (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl))
          (by simp) (by simp)
      rintro (b | ⟨⟩ | j | j | j)
      · exact VertReachable.of_mem_edgeSet (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl))
          (by simp) (by cases b <;> simp)
      · exact ha
      · exact VertReachable.of_mem_edgeSet (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl))
          (by simp) (by simp)
      · exact VertReachable.of_mem_edgeSet
          (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inl rfl))) (by simp) (by simp)
      · exact ha.trans (VertReachable.of_mem_edgeSet
          (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inr rfl))) (by simp) (by simp))
    exact (hreach x).symm.trans (hreach y)
  · exact (hne ((pendantTwoCycle_cycle_eq k C₁).trans (pendantTwoCycle_cycle_eq k C₂).symm)).elim

/-- Cycle count of `pendantTwoCycle k`: `1`. -/
@[simp] theorem pendantTwoCycle_cycleCount (k : ℕ) : cycleCount (pendantTwoCycle k) = 1 := by
  have heqv : BergeCycle (pendantTwoCycle k) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ pendantTwoCycleCycle k
      left_inv := fun C ↦ (pendantTwoCycle_cycle_eq k C).symm
      right_inv := fun ⟨⟩ ↦ rfl }
  rw [cycleCount_def, Nat.card_congr heqv, Nat.card_unique]

end PendantTwoCycleModel

section SizeThreeCycleOneClassifications

variable {V : Type*}

/-- Every linear `k`-cactus (`2 ≤ k`) of size `3` and cycle count `1` is isomorphic to
`extLinearCactus k 3 1`. -/
theorem iso_extLinearCactus_of_size_three_cycle_one {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hL : IsLinearKCactus k H) (hsz : H.size = 3) (hcyc : cycleCount H = 1) :
    Nonempty (H.Iso (extLinearCactus k 3 1)) := by
  classical
  have hK := hL.isKCactus
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  obtain ⟨C, _⟩ := unique_cycle_of_cycleCount_eq_one hK.finite_vertexSet hcyc
  have hlen_le : C.length ≤ 3 := by
    rw [BergeCycle.length_def, ← hsz, size_def]; exact Set.ncard_le_ncard C.edgeSet_subset hEfin
  have hlen_ge : 3 ≤ C.length := by
    rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩; rw [BergeCycle.length_ofWalk]
    exact le_egirth.mp (three_le_egirth_iff_isLinear.mpr hL.isLinear) u w hw
  have hlen : C.length = 3 := le_antisymm hlen_le hlen_ge
  have hE_eq : C.edgeSet = E(H) := Set.eq_of_subset_of_ncard_le C.edgeSet_subset
    (by rw [← BergeCycle.length_def, hlen, ← size_def, hsz]) hEfin
  rcases C.exists_eq_ofWalk with ⟨v₀, w, hw, hCw⟩
  have hwlen : w.length = 3 := by rw [← BergeCycle.length_ofWalk w hw, ← hCw, hlen]
  cases w with
  | nil _ => simp at hwlen
  | @cons _ v₁ _ e₀ he₀ hv₀₀ hv₁₀ h01 p₁ => cases p₁ with
    | nil _ => simp at hwlen
    | @cons _ v₂ _ e₁ he₁ hv₁₁ hv₂₁ h12 p₂ => cases p₂ with
      | nil _ => simp at hwlen
      | @cons _ v₃ _ e₂ he₂ hv₂₂ hv₀₂ h20 p₃ => cases p₃ with
        | cons _ _ _ _ _ _ => simp at hwlen
        | nil _ =>
          have hvt : [v₁, v₂, v₀].Nodup := hw.2.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvt
          have hne_v : v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₀ ≠ v₂ := ⟨h01, h12, Ne.symm hvt.2.1⟩
          have hed : [e₀, e₁, e₂].Nodup := hw.2.2
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hed
          have hne_e : e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ := ⟨hed.1.1, hed.1.2, hed.2.1⟩
          have hE3 : E(H) = {e₀, e₁, e₂} := by
            rw [← hE_eq, hCw, BergeCycle.edgeSet_ofWalk]
            ext e; simp
          have hint01 : ∀ x ∈ e₀, x ∈ e₁ → x = v₁ := fun x hx₀ hx₁ ↦
            hL.isLinear.inter_subsingleton he₀ he₁ hne_e.1 ⟨hx₀, hx₁⟩ ⟨hv₁₀, hv₁₁⟩
          have hint12 : ∀ x ∈ e₁, x ∈ e₂ → x = v₂ := fun x hx₁ hx₂ ↦
            hL.isLinear.inter_subsingleton he₁ he₂ hne_e.2.2 ⟨hx₁, hx₂⟩ ⟨hv₂₁, hv₂₂⟩
          have hint20 : ∀ x ∈ e₂, x ∈ e₀ → x = v₀ := fun x hx₂ hx₀ ↦
            hL.isLinear.inter_subsingleton he₂ he₀ hne_e.2.1.symm ⟨hx₂, hx₀⟩ ⟨hv₀₂, hv₀₀⟩
          have hcard_sdiff : ∀ {e : Set V} {a b : V}, e ∈ E(H) → a ∈ e → b ∈ e → a ≠ b →
              (e \ {a, b}).Finite ∧ (e \ {a, b}).ncard = k - 2 := fun {e a b} he ha hb hab ↦ by
            have hef := hK.isUniform.finite_of_mem he
            have hadd := Set.ncard_sdiff_add_ncard_of_subset
              (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hef
            rw [Set.ncard_pair hab, hK.isUniform.ncard_eq he] at hadd
            exact ⟨hef.sdiff, by omega⟩
          let le0 : ↥(e₀ \ {v₀, v₁}) ≃ Fin (k - 2) := Classical.choice <|
            equivFin_of_ncard (hcard_sdiff he₀ hv₀₀ hv₁₀ hne_v.1).1
              (hcard_sdiff he₀ hv₀₀ hv₁₀ hne_v.1).2
          let le1 : ↥(e₁ \ {v₁, v₂}) ≃ Fin (k - 2) := Classical.choice <|
            equivFin_of_ncard (hcard_sdiff he₁ hv₁₁ hv₂₁ hne_v.2.1).1
              (hcard_sdiff he₁ hv₁₁ hv₂₁ hne_v.2.1).2
          let le2 : ↥(e₂ \ {v₂, v₀}) ≃ Fin (k - 2) := Classical.choice <|
            equivFin_of_ncard (hcard_sdiff he₂ hv₂₂ hv₀₂ hne_v.2.2.symm).1
              (hcard_sdiff he₂ hv₂₂ hv₀₂ hne_v.2.2.symm).2
          let f : ExtLinearCactusVert k 3 1 → V(H)
            | Sum.inl () => ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he₀ hv₀₀⟩
            | Sum.inr (Sum.inl (i, _)) => Fin.elim0 i
            | Sum.inr (Sum.inr (Sum.inl (_, false))) =>
              ⟨v₁, H.mem_vertexSet_of_mem_edgeSet he₀ hv₁₀⟩
            | Sum.inr (Sum.inr (Sum.inl (_, true))) =>
              ⟨v₂, H.mem_vertexSet_of_mem_edgeSet he₁ hv₂₁⟩
            | Sum.inr (Sum.inr (Sum.inr (_, r, j))) =>
              match r.1 with
              | 0 => ⟨(le0.symm j).1, H.mem_vertexSet_of_mem_edgeSet he₀ (le0.symm j).2.1⟩
              | 1 => ⟨(le1.symm j).1, H.mem_vertexSet_of_mem_edgeSet he₁ (le1.symm j).2.1⟩
              | _ => ⟨(le2.symm j).1, H.mem_vertexSet_of_mem_edgeSet he₂ (le2.symm j).2.1⟩
          have hv2_not_e0 : v₂ ∉ e₀ := fun h ↦ hne_v.2.1 (hint01 v₂ h hv₂₁).symm
          have hv0_not_e1 : v₀ ∉ e₁ := fun h ↦ hne_v.1 (hint01 v₀ hv₀₀ h)
          have hv1_not_e2 : v₁ ∉ e₂ := fun h ↦ hne_v.2.1 (hint12 v₁ hv₁₁ h)
          have hdisj_l01 : ∀ j₁ j₂, (le0.symm j₁).1 ≠ (le1.symm j₂).1 := fun j₁ j₂ h ↦
            (le0.symm j₁).2.2 (Or.inr (hint01 _ (le0.symm j₁).2.1 (h ▸ (le1.symm j₂).2.1)))
          have hdisj_l02 : ∀ j₁ j₂, (le0.symm j₁).1 ≠ (le2.symm j₂).1 := fun j₁ j₂ h ↦
            (le0.symm j₁).2.2 (Or.inl (hint20 _ (h ▸ (le2.symm j₂).2.1) (le0.symm j₁).2.1))
          have hdisj_l12 : ∀ j₁ j₂, (le1.symm j₁).1 ≠ (le2.symm j₂).1 := fun j₁ j₂ h ↦
            (le1.symm j₁).2.2 (Or.inr (hint12 _ (le1.symm j₁).2.1 (h ▸ (le2.symm j₂).2.1)))
          have hne_l0 : ∀ j, (le0.symm j).1 ≠ v₀ ∧ (le0.symm j).1 ≠ v₁ ∧ (le0.symm j).1 ≠ v₂ :=
            fun j ↦ ⟨fun h ↦ (le0.symm j).2.2 (Or.inl h), fun h ↦ (le0.symm j).2.2 (Or.inr h),
              fun h ↦ hv2_not_e0 (h ▸ (le0.symm j).2.1)⟩
          have hne_l1 : ∀ j, (le1.symm j).1 ≠ v₀ ∧ (le1.symm j).1 ≠ v₁ ∧ (le1.symm j).1 ≠ v₂ :=
            fun j ↦ ⟨fun h ↦ hv0_not_e1 (h ▸ (le1.symm j).2.1),
              fun h ↦ (le1.symm j).2.2 (Or.inl h), fun h ↦ (le1.symm j).2.2 (Or.inr h)⟩
          have hne_l2 : ∀ j, (le2.symm j).1 ≠ v₀ ∧ (le2.symm j).1 ≠ v₁ ∧ (le2.symm j).1 ≠ v₂ :=
            fun j ↦ ⟨fun h ↦ (le2.symm j).2.2 (Or.inr h),
              fun h ↦ hv1_not_e2 (h ▸ (le2.symm j).2.1), fun h ↦ (le2.symm j).2.2 (Or.inl h)⟩
          have hinj : Function.Injective f := fun p₁ p₂ heq ↦ by
            have hval : (f p₁).1 = (f p₂).1 := congrArg Subtype.val heq
            rcases p₁ with ⟨⟨⟩⟩ | ⟨i₁, _⟩ | ⟨c₁, b₁⟩ | ⟨c₁, r₁, j₁⟩ <;>
              rcases p₂ with ⟨⟨⟩⟩ | ⟨i₂, _⟩ | ⟨c₂, b₂⟩ | ⟨c₂, r₂, j₂⟩ <;>
              try first | rfl | exact Fin.elim0 i₁ | exact Fin.elim0 i₂
            · cases b₂
              · exact (hne_v.1 hval).elim
              · exact (hne_v.2.2 hval).elim
            · fin_cases r₂
              · exact ((hne_l0 j₂).1 hval.symm).elim
              · exact ((hne_l1 j₂).1 hval.symm).elim
              · exact ((hne_l2 j₂).1 hval.symm).elim
            · cases b₁
              · exact (hne_v.1 hval.symm).elim
              · exact (hne_v.2.2 hval.symm).elim
            · obtain rfl : c₁ = c₂ := Subsingleton.elim c₁ c₂
              cases b₁ <;> cases b₂
              · rfl
              · exact (hne_v.2.1 hval).elim
              · exact (hne_v.2.1 hval.symm).elim
              · rfl
            · cases b₁ <;> fin_cases r₂
              · exact ((hne_l0 j₂).2.1 hval.symm).elim
              · exact ((hne_l1 j₂).2.1 hval.symm).elim
              · exact ((hne_l2 j₂).2.1 hval.symm).elim
              · exact ((hne_l0 j₂).2.2 hval.symm).elim
              · exact ((hne_l1 j₂).2.2 hval.symm).elim
              · exact ((hne_l2 j₂).2.2 hval.symm).elim
            · fin_cases r₁
              · exact ((hne_l0 j₁).1 hval).elim
              · exact ((hne_l1 j₁).1 hval).elim
              · exact ((hne_l2 j₁).1 hval).elim
            · fin_cases r₁ <;> cases b₂
              · exact ((hne_l0 j₁).2.1 hval).elim
              · exact ((hne_l0 j₁).2.2 hval).elim
              · exact ((hne_l1 j₁).2.1 hval).elim
              · exact ((hne_l1 j₁).2.2 hval).elim
              · exact ((hne_l2 j₁).2.1 hval).elim
              · exact ((hne_l2 j₁).2.2 hval).elim
            · obtain rfl : c₁ = c₂ := Subsingleton.elim c₁ c₂
              fin_cases r₁ <;> fin_cases r₂
              · exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inr (c₁, 0, j))))
                  (le0.symm.injective (Subtype.ext hval))
              · exact (hdisj_l01 j₁ j₂ hval).elim
              · exact (hdisj_l02 j₁ j₂ hval).elim
              · exact (hdisj_l01 j₂ j₁ hval.symm).elim
              · exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inr (c₁, 1, j))))
                  (le1.symm.injective (Subtype.ext hval))
              · exact (hdisj_l12 j₁ j₂ hval).elim
              · exact (hdisj_l02 j₂ j₁ hval.symm).elim
              · exact (hdisj_l12 j₂ j₁ hval.symm).elim
              · exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inr (c₁, 2, j))))
                  (le2.symm.injective (Subtype.ext hval))
          have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
            by_cases hx0 : x = v₀
            · subst hx0; exact ⟨Sum.inl (), rfl⟩
            · by_cases hx1 : x = v₁
              · subst hx1; exact ⟨Sum.inr (Sum.inr (Sum.inl (0, false))), rfl⟩
              · by_cases hx2 : x = v₂
                · subst hx2; exact ⟨Sum.inr (Sum.inr (Sum.inl (0, true))), rfl⟩
                · obtain ⟨e, he, hxe⟩ := exists_mem_edgeSet_of_mem_vertexSet hK.isConnected
                    (hK.isUniform.hasNonemptyEdges (by omega)) ⟨e₀, he₀⟩ hx
                  rcases (hE3 ▸ he) with rfl | rfl | rfl
                  · refine ⟨Sum.inr (Sum.inr (Sum.inr (0, 0,
                      le0 ⟨x, hxe, by rintro (rfl | rfl) <;> contradiction⟩))), Subtype.ext ?_⟩
                    dsimp [f]; exact congrArg Subtype.val (le0.symm_apply_apply _)
                  · refine ⟨Sum.inr (Sum.inr (Sum.inr (0, 1,
                      le1 ⟨x, hxe, by rintro (rfl | rfl) <;> contradiction⟩))), Subtype.ext ?_⟩
                    dsimp [f]; exact congrArg Subtype.val (le1.symm_apply_apply _)
                  · refine ⟨Sum.inr (Sum.inr (Sum.inr (0, 2,
                      le2 ⟨x, hxe, by rintro (rfl | rfl) <;> contradiction⟩))), Subtype.ext ?_⟩
                    dsimp [f]; exact congrArg Subtype.val (le2.symm_apply_apply _)
          let eqv : V(extLinearCactus k 3 1) ≃ V(H) := Equiv.ofBijective (fun p ↦ f p.1)
            ⟨fun _ _ h ↦ Subtype.ext (hinj h),
              fun y ↦ let ⟨x, hx⟩ := hsurj y
                ⟨⟨x, (extLinearCactus_vertexSet k 3 1).symm ▸ Set.mem_univ _⟩, hx⟩⟩
          have hsub_univ : ∀ s : Set (ExtLinearCactusVert k 3 1), s ⊆ V(extLinearCactus k 3 1) :=
            fun _ ↦ (extLinearCactus_vertexSet k 3 1).symm ▸ Set.subset_univ _
          have hmap_r : ∀ r : Fin 3,
              Hypergraph.mapSet eqv (extLinearCycleEdge k 3 1 0 r) =
                match r.1 with | 0 => e₀ | 1 => e₁ | _ => e₂ := fun r ↦ by
            have hin : Hypergraph.mapSet eqv (extLinearCycleEdge k 3 1 0 r) ⊆
                match r.1 with | 0 => e₀ | 1 => e₁ | _ => e₂ := by
              intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
              rcases p with ⟨⟨⟩⟩ | ⟨i, _⟩ | ⟨c, b⟩ | ⟨c, r', j⟩
              · simp only [mem_extLinearCycleEdge_iff] at hp
                rcases hp with ⟨_, hr⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> try cases h
                rcases hr with rfl | rfl
                · exact hv₀₀
                · exact hv₀₂
              · exact Fin.elim0 i
              · simp only [mem_extLinearCycleEdge_iff] at hp
                rcases hp with ⟨h, _⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨_, h⟩ <;> cases h
                · rcases hr with rfl | rfl
                  · exact hv₁₀
                  · exact hv₁₁
                · rcases hr with rfl | rfl
                  · exact hv₂₁
                  · exact hv₂₂
              · simp only [mem_extLinearCycleEdge_iff, reduceCtorEq, false_and, false_or,
                  Sum.inr.injEq, Prod.mk.injEq] at hp
                obtain ⟨_, _, rfl, _⟩ := hp
                fin_cases r'
                · exact (le0.symm j).2.1
                · exact (le1.symm j).2.1
                · exact (le2.symm j).2.1
            have heR : (match r.1 with | 0 => e₀ | 1 => e₁ | _ => e₂) ∈ E(H) := by
              fin_cases r <;> assumption
            refine Set.eq_of_subset_of_ncard_le hin ?_ (hK.isUniform.finite_of_mem heR)
            rw [ncard_mapSet eqv (hsub_univ _),
              (isUniform_extLinearCactus hk 3 1).ncard_eq
                (mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨0, r, rfl⟩)),
              hK.isUniform.ncard_eq heR]
          refine ⟨(Iso.ofBijectiveEdges eqv ?_ ?_).symm⟩
          · intro e he
            rcases mem_extLinearCactus_edgeSet_iff.mp he with ⟨i, _⟩ | ⟨c, r, rfl⟩
            · exact Fin.elim0 i
            · obtain rfl : c = 0 := Subsingleton.elim c 0
              rw [hmap_r r]; fin_cases r <;> assumption
          · have hmap0 : Hypergraph.mapSet eqv (extLinearCycleEdge k 3 1 0 0) = e₀ := hmap_r 0
            have hmap1 : Hypergraph.mapSet eqv (extLinearCycleEdge k 3 1 0 1) = e₁ := hmap_r 1
            have hmap2 : Hypergraph.mapSet eqv (extLinearCycleEdge k 3 1 0 2) = e₂ := hmap_r 2
            intro e he; rcases (hE3 ▸ he) with rfl | rfl | rfl
            · rw [← hmap0, Hypergraph.mapSet_symm_mapSet eqv (hsub_univ _)]
              exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨0, 0, rfl⟩)
            · rw [← hmap1, Hypergraph.mapSet_symm_mapSet eqv (hsub_univ _)]
              exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨0, 1, rfl⟩)
            · rw [← hmap2, Hypergraph.mapSet_symm_mapSet eqv (hsub_univ _)]
              exact mem_extLinearCactus_edgeSet_iff.mpr (Or.inr ⟨0, 2, rfl⟩)

private lemma iso_pendantTwoCycle_of_two_cycle_pendant {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) {e₀ e₁ e₂ : Set V} {u₀ u₁ w : V}
    (hE : E(H) = {e₀, e₁, e₂}) (hu01 : u₀ ≠ u₁) (hu0w : u₀ ≠ w) (hu1w : u₁ ≠ w)
    (he0_mem : u₀ ∈ e₀ ∧ u₁ ∈ e₀ ∧ w ∈ e₀) (he1_mem : u₀ ∈ e₁ ∧ u₁ ∈ e₁)
    (hw_e2 : w ∈ e₂) (hint01 : e₀ ∩ e₁ = {u₀, u₁}) (hint2 : e₂ ∩ (e₀ ∪ e₁) = {w}) :
    Nonempty (H.Iso (pendantTwoCycle k)) := by
  classical
  have he₀ : e₀ ∈ E(H) := hE.symm ▸ Set.mem_insert _ _
  have he₁ : e₁ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have he₂ : e₂ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hw_not_e1 : w ∉ e₁ := fun h ↦ by
    have hm : w ∈ ({u₀, u₁} : Set V) := hint01 ▸ ⟨he0_mem.2.2, h⟩
    rcases hm with rfl | rfl <;> contradiction
  have hu0_not_e2 : u₀ ∉ e₂ := fun h ↦ by
    have hm : u₀ ∈ ({w} : Set V) := hint2 ▸ ⟨h, Or.inl he0_mem.1⟩
    exact hu0w hm
  have hu1_not_e2 : u₁ ∉ e₂ := fun h ↦ by
    have hm : u₁ ∈ ({w} : Set V) := hint2 ▸ ⟨h, Or.inl he0_mem.2.1⟩
    exact hu1w hm
  have hc0 : (e₀ \ {u₀, u₁, w}).Finite ∧ (e₀ \ {u₀, u₁, w}).ncard = k - 3 := by
    have hef := hK.isUniform.finite_of_mem he₀
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (Set.insert_subset he0_mem.1 (Set.insert_subset he0_mem.2.1
        (Set.singleton_subset_iff.mpr he0_mem.2.2))) hef
    rw [Set.ncard_insert_of_notMem (by simp [hu01, hu0w]) ((Set.finite_singleton _).insert _),
      Set.ncard_pair hu1w, hK.isUniform.ncard_eq he₀] at hadd
    exact ⟨hef.sdiff, by omega⟩
  have hc1 : (e₁ \ {u₀, u₁}).Finite ∧ (e₁ \ {u₀, u₁}).ncard = k - 2 := by
    have hef := hK.isUniform.finite_of_mem he₁
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (Set.insert_subset he1_mem.1 (Set.singleton_subset_iff.mpr he1_mem.2)) hef
    rw [Set.ncard_pair hu01, hK.isUniform.ncard_eq he₁] at hadd
    exact ⟨hef.sdiff, by omega⟩
  have hc2 : (e₂ \ {w}).Finite ∧ (e₂ \ {w}).ncard = k - 1 := by
    have hef := hK.isUniform.finite_of_mem he₂
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hw_e2) hef
    rw [Set.ncard_singleton, hK.isUniform.ncard_eq he₂] at hadd
    exact ⟨hef.sdiff, by omega⟩
  let l0 : ↥(e₀ \ {u₀, u₁, w}) ≃ Fin (k - 3) := Classical.choice (equivFin_of_ncard hc0.1 hc0.2)
  let l1 : ↥(e₁ \ {u₀, u₁}) ≃ Fin (k - 2) := Classical.choice (equivFin_of_ncard hc1.1 hc1.2)
  let l2 : ↥(e₂ \ {w}) ≃ Fin (k - 1) := Classical.choice (equivFin_of_ncard hc2.1 hc2.2)
  let f : PendantTwoCycleVert k → V(H)
    | Sum.inl false => ⟨u₀, H.mem_vertexSet_of_mem_edgeSet he₀ he0_mem.1⟩
    | Sum.inl true => ⟨u₁, H.mem_vertexSet_of_mem_edgeSet he₀ he0_mem.2.1⟩
    | Sum.inr (Sum.inl ()) => ⟨w, H.mem_vertexSet_of_mem_edgeSet he₀ he0_mem.2.2⟩
    | Sum.inr (Sum.inr (Sum.inl j)) =>
      ⟨(l0.symm j).1, H.mem_vertexSet_of_mem_edgeSet he₀ (l0.symm j).2.1⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      ⟨(l1.symm j).1, H.mem_vertexSet_of_mem_edgeSet he₁ (l1.symm j).2.1⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
      ⟨(l2.symm j).1, H.mem_vertexSet_of_mem_edgeSet he₂ (l2.symm j).2.1⟩
  have hl0_ne : ∀ j, (l0.symm j).1 ≠ u₀ ∧ (l0.symm j).1 ≠ u₁ ∧ (l0.symm j).1 ≠ w := fun j ↦
    ⟨fun h ↦ (l0.symm j).2.2 (Or.inl h), fun h ↦ (l0.symm j).2.2 (Or.inr (Or.inl h)),
      fun h ↦ (l0.symm j).2.2 (Or.inr (Or.inr h))⟩
  have hl1_ne : ∀ j, (l1.symm j).1 ≠ u₀ ∧ (l1.symm j).1 ≠ u₁ ∧ (l1.symm j).1 ≠ w := fun j ↦
    ⟨fun h ↦ (l1.symm j).2.2 (Or.inl h), fun h ↦ (l1.symm j).2.2 (Or.inr h),
      fun h ↦ hw_not_e1 (h ▸ (l1.symm j).2.1)⟩
  have hl2_ne : ∀ j, (l2.symm j).1 ≠ u₀ ∧ (l2.symm j).1 ≠ u₁ ∧ (l2.symm j).1 ≠ w := fun j ↦
    ⟨fun h ↦ hu0_not_e2 (h ▸ (l2.symm j).2.1), fun h ↦ hu1_not_e2 (h ▸ (l2.symm j).2.1),
      fun h ↦ (l2.symm j).2.2 h⟩
  have hd01 : ∀ j₁ j₂, (l0.symm j₁).1 ≠ (l1.symm j₂).1 := fun j₁ j₂ h ↦ by
    have hm : (l0.symm j₁).1 ∈ ({u₀, u₁} : Set V) :=
      hint01 ▸ ⟨(l0.symm j₁).2.1, h ▸ (l1.symm j₂).2.1⟩
    rcases hm with h' | h'
    · exact (hl0_ne j₁).1 h'
    · exact (hl0_ne j₁).2.1 h'
  have hd02 : ∀ j₁ j₂, (l0.symm j₁).1 ≠ (l2.symm j₂).1 := fun j₁ j₂ h ↦ by
    have hm : (l2.symm j₂).1 ∈ e₂ ∩ (e₀ ∪ e₁) :=
      ⟨(l2.symm j₂).2.1, Or.inl (h ▸ (l0.symm j₁).2.1)⟩
    rw [hint2] at hm
    exact (hl2_ne j₂).2.2 hm
  have hd12 : ∀ j₁ j₂, (l1.symm j₁).1 ≠ (l2.symm j₂).1 := fun j₁ j₂ h ↦ by
    have hm : (l2.symm j₂).1 ∈ e₂ ∩ (e₀ ∪ e₁) :=
      ⟨(l2.symm j₂).2.1, Or.inr (h ▸ (l1.symm j₁).2.1)⟩
    rw [hint2] at hm
    exact (hl2_ne j₂).2.2 hm
  have hinj : Function.Injective f := fun p₁ p₂ heq ↦ by
    have hval : (f p₁).1 = (f p₂).1 := congrArg Subtype.val heq
    rcases p₁ with b₁ | ⟨⟩ | j₁ | j₁ | j₁ <;> rcases p₂ with b₂ | ⟨⟩ | j₂ | j₂ | j₂
    · cases b₁ <;> cases b₂ <;> first | rfl | exact (hu01 hval).elim | exact (hu01 hval.symm).elim
    · cases b₁
      · exact (hu0w hval).elim
      · exact (hu1w hval).elim
    · cases b₁
      · exact ((hl0_ne j₂).1 hval.symm).elim
      · exact ((hl0_ne j₂).2.1 hval.symm).elim
    · cases b₁
      · exact ((hl1_ne j₂).1 hval.symm).elim
      · exact ((hl1_ne j₂).2.1 hval.symm).elim
    · cases b₁
      · exact ((hl2_ne j₂).1 hval.symm).elim
      · exact ((hl2_ne j₂).2.1 hval.symm).elim
    · cases b₂
      · exact (hu0w hval.symm).elim
      · exact (hu1w hval.symm).elim
    · rfl
    · exact ((hl0_ne j₂).2.2 hval.symm).elim
    · exact ((hl1_ne j₂).2.2 hval.symm).elim
    · exact ((hl2_ne j₂).2.2 hval.symm).elim
    · cases b₂
      · exact ((hl0_ne j₁).1 hval).elim
      · exact ((hl0_ne j₁).2.1 hval).elim
    · exact ((hl0_ne j₁).2.2 hval).elim
    · exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inl j)))
        (l0.symm.injective (Subtype.ext hval))
    · exact (hd01 j₁ j₂ hval).elim
    · exact (hd02 j₁ j₂ hval).elim
    · cases b₂
      · exact ((hl1_ne j₁).1 hval).elim
      · exact ((hl1_ne j₁).2.1 hval).elim
    · exact ((hl1_ne j₁).2.2 hval).elim
    · exact (hd01 j₂ j₁ hval.symm).elim
    · exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        (l1.symm.injective (Subtype.ext hval))
    · exact (hd12 j₁ j₂ hval).elim
    · cases b₂
      · exact ((hl2_ne j₁).1 hval).elim
      · exact ((hl2_ne j₁).2.1 hval).elim
    · exact ((hl2_ne j₁).2.2 hval).elim
    · exact (hd02 j₂ j₁ hval.symm).elim
    · exact (hd12 j₂ j₁ hval.symm).elim
    · exact congrArg (fun j ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
        (l2.symm.injective (Subtype.ext hval))
  have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    by_cases hx0 : x = u₀
    · subst hx0; exact ⟨Sum.inl false, rfl⟩
    · by_cases hx1 : x = u₁
      · subst hx1; exact ⟨Sum.inl true, rfl⟩
      · by_cases hxw : x = w
        · subst hxw; exact ⟨Sum.inr (Sum.inl ()), rfl⟩
        · obtain ⟨e, he, hxe⟩ := exists_mem_edgeSet_of_mem_vertexSet hK.isConnected
            (hK.isUniform.hasNonemptyEdges (by omega)) ⟨e₀, he₀⟩ hx
          rcases (hE ▸ he) with rfl | rfl | rfl
          · refine ⟨Sum.inr (Sum.inr (Sum.inl
              (l0 ⟨x, hxe, by rintro (rfl | rfl | rfl) <;> contradiction⟩))), Subtype.ext ?_⟩
            dsimp [f]; exact congrArg Subtype.val (l0.symm_apply_apply _)
          · refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl
              (l1 ⟨x, hxe, by rintro (rfl | rfl) <;> contradiction⟩)))), Subtype.ext ?_⟩
            dsimp [f]; exact congrArg Subtype.val (l1.symm_apply_apply _)
          · refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (l2 ⟨x, hxe, hxw⟩)))), Subtype.ext ?_⟩
            dsimp [f]; exact congrArg Subtype.val (l2.symm_apply_apply _)
  let eqv : V(pendantTwoCycle k) ≃ V(H) := Equiv.ofBijective (fun p ↦ f p.1)
    ⟨fun _ _ h ↦ Subtype.ext (hinj h),
      fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨⟨x, Set.mem_univ _⟩, hx⟩⟩
  have hmap0 : Hypergraph.mapSet eqv (pendantTwoCycleEdge0 k) = e₀ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hK.isUniform.finite_of_mem he₀)
    · intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
      rcases p with b | ⟨⟩ | j | j | j
      · cases b
        · exact he0_mem.1
        · exact he0_mem.2.1
      · exact he0_mem.2.2
      · exact (l0.symm j).2.1
      · simp at hp
      · simp at hp
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_pendantTwoCycle hk).ncard_eq (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl)),
        hK.isUniform.ncard_eq he₀]
  have hmap1 : Hypergraph.mapSet eqv (pendantTwoCycleEdge1 k) = e₁ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hK.isUniform.finite_of_mem he₁)
    · intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
      rcases p with b | ⟨⟩ | j | j | j
      · cases b
        · exact he1_mem.1
        · exact he1_mem.2
      · simp at hp
      · simp at hp
      · exact (l1.symm j).2.1
      · simp at hp
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_pendantTwoCycle hk).ncard_eq
          (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inl rfl))),
        hK.isUniform.ncard_eq he₁]
  have hmap2 : Hypergraph.mapSet eqv (pendantTwoCycleEdge2 k) = e₂ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hK.isUniform.finite_of_mem he₂)
    · intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
      rcases p with b | ⟨⟩ | j | j | j
      · cases b <;> simp at hp
      · exact hw_e2
      · simp at hp
      · simp at hp
      · exact (l2.symm j).2.1
    · rw [ncard_mapSet eqv (Set.subset_univ _),
        (isUniform_pendantTwoCycle hk).ncard_eq
          (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inr rfl))),
        hK.isUniform.ncard_eq he₂]
  refine ⟨(Iso.ofBijectiveEdges eqv ?_ ?_).symm⟩
  · intro e he; rcases mem_pendantTwoCycle_edgeSet_iff.mp he with rfl | rfl | rfl
    · rwa [hmap0]
    · rwa [hmap1]
    · rwa [hmap2]
  · intro e he; rcases (hE ▸ he) with rfl | rfl | rfl
    · rw [← hmap0, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl)
    · rw [← hmap1, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inl rfl))
    · rw [← hmap2, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
      exact mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inr rfl))

private lemma exists_unique_eq_one_of_sum_eq_one {α : Type*} {s : Finset α}
    {g : α → ℕ} (hsum : ∑ x ∈ s, g x = 1) :
    ∃ w ∈ s, g w = 1 ∧ ∀ v ∈ s, v ≠ w → g v = 0 := by
  classical
  obtain ⟨w, hw, hgw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x ∈ s, g x ≠ 0)
  have hsplit := Finset.add_sum_erase s g hw
  rw [hsum] at hsplit
  have hgw1 : g w = 1 := by omega
  have hrem0 : ∑ x ∈ s.erase w, g x = 0 := by omega
  refine ⟨w, hw, hgw1, fun v hv hvw ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.mp hrem0 v (Finset.mem_erase.mpr ⟨hvw, hv⟩)

/-- Classification of `(3, 1)` `k`-cacti (`3 ≤ k`): every `k`-cactus of size `3` and cycle count
`1` is isomorphic to `extCactus k 3 1`, `extLinearCactus k 3 1`, or `pendantTwoCycle k`. -/
theorem classify_kCactus_size_three_cycle_one {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = 3) (hcyc : cycleCount H = 1) :
    Nonempty (H.Iso (extCactus k 3 1)) ∨ Nonempty (H.Iso (extLinearCactus k 3 1)) ∨
      Nonempty (H.Iso (pendantTwoCycle k)) := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  obtain ⟨C, huniq⟩ := unique_cycle_of_cycleCount_eq_one hK.finite_vertexSet hcyc
  have hlen_le : C.length ≤ 3 := by
    rw [BergeCycle.length_def, ← hsz, size_def]; exact Set.ncard_le_ncard C.edgeSet_subset hEfin
  have hlen_ge : 2 ≤ C.length := C.two_le_length
  rcases eq_or_lt_of_le hlen_ge with hlen2 | hlen3_lt
  · have hlen : C.length = 2 := hlen2.symm
    have hsum := hK.size_eq_length_add_sum_branchAt_size C
    rw [hsz, hlen] at hsum
    have hsum1 : ∑ v ∈ (hK.finite_vertexSet.subset C.vertexSet_subset).toFinset,
        (branchAt H C v).size = 1 := by omega
    obtain ⟨w, hw_fin, hwsz, hw_zero⟩ := exists_unique_eq_one_of_sum_eq_one hsum1
    have hwC : w ∈ C.vertexSet := (Set.Finite.mem_toFinset _).mp hw_fin
    obtain ⟨e₂, hBwE⟩ := Set.ncard_eq_one.mp (size_def (branchAt H C w) ▸ hwsz)
    have he₂_B : e₂ ∈ E(branchAt H C w) := hBwE.symm ▸ Set.mem_singleton e₂
    have he₂ : e₂ ∈ E(H) := (branchAt_isSubhypergraph H C w).2 he₂_B
    have he₂_notC : e₂ ∉ C.edgeSet := fun h ↦
      Set.disjoint_left.mp (disjoint_cycle_branchAt_edgeSet H C w) h he₂_B
    have hE_eq : E(H) = insert e₂ C.edgeSet := by
      rw [hK.edgeSet_eq_cycle_union_biUnion_branchAt C]
      ext e; simp only [Set.mem_union, Set.mem_iUnion₂, Set.mem_insert_iff]
      constructor
      · rintro (heC | ⟨v, hvC, hev⟩)
        · exact Or.inr heC
        · by_cases hvw : v = w
          · subst hvw; exact Or.inl (Set.mem_singleton_iff.mp (hBwE ▸ hev))
          · have hv0 : (branchAt H C v).size = 0 :=
              hw_zero v ((Set.Finite.mem_toFinset _).mpr hvC) hvw
            have hemp : E(branchAt H C v) = ∅ :=
              (Set.ncard_eq_zero (hEfin.subset (branchAt_isSubhypergraph H C v).2)).mp hv0
            rw [hemp] at hev; exact hev.elim
      · rintro (rfl | heC)
        · exact Or.inr ⟨w, hwC, he₂_B⟩
        · exact Or.inl heC
    have hw_e₂ : w ∈ e₂ := by
      have hBwK := hK.isKCactus_branchAt hwC
      obtain ⟨e, he, hwe⟩ := exists_mem_edgeSet_of_mem_vertexSet hBwK.isConnected
        (hBwK.isUniform.hasNonemptyEdges (by omega)) ⟨e₂, he₂_B⟩ (mem_branchAt_vertexSet_self hwC)
      exact (Set.mem_singleton_iff.mp (hBwE ▸ he)) ▸ hwe
    have hint_e₂ : e₂ ∩ C.vertexSet = {w} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hw_e₂, hwC⟩, fun x ⟨hxe₂, hxC⟩ ↦ Set.mem_singleton_iff.mp
        (hK.cycle_inter_branchAt_vertexSet hwC ▸
          ⟨hxC, (branchAt H C w).mem_vertexSet_of_mem_edgeSet he₂_B hxe₂⟩)⟩
    by_cases hw_tr : w ∈ C.traceVerts
    · left
      have hpe₂ : IsPendantEdge k H e₂ := by
        refine isPendantEdge_iff.mpr ⟨he₂, ?_⟩
        have hsub : e₂ \ {w} ⊆ {v ∈ e₂ | H.degree v = 1} := fun v ⟨hve₂, hvw⟩ ↦ by
          refine ⟨hve₂, ?_⟩
          have hv_notC : v ∉ C.vertexSet := fun hvC ↦
            hvw (Set.mem_singleton_iff.mp (hint_e₂ ▸ ⟨hve₂, hvC⟩))
          have hinc : H.incEdges v = {e₂} := Set.eq_singleton_iff_unique_mem.mpr
            ⟨mem_incEdges_iff.mpr ⟨he₂, hve₂⟩, fun f hf ↦ by
              obtain ⟨hfE, hvf⟩ := mem_incEdges_iff.mp hf
              exact (hE_eq ▸ hfE).resolve_right fun hfC ↦
                hv_notC (BergeCycle.mem_vertexSet_iff.mpr ⟨f, hfC, hvf⟩)⟩
          rw [degree_def, hinc, Set.ncard_singleton]
        have hef := hK.isUniform.finite_of_mem he₂
        have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hw_e₂) hef
        rw [Set.ncard_singleton, hK.isUniform.ncard_eq he₂] at hadd
        have hle := Set.ncard_le_ncard hsub (hef.subset fun _ h ↦ h.1); omega
      have hpend : {e ∈ E(H) | IsPendantEdge k H e ∧ w ∈ e}.ncard = 3 - 2 * 1 := by
        have hset : {e ∈ E(H) | IsPendantEdge k H e ∧ w ∈ e} = {e₂} :=
          Set.eq_singleton_iff_unique_mem.mpr ⟨⟨he₂, hpe₂, hw_e₂⟩, fun e ⟨he, hpe, _⟩ ↦
            (hE_eq ▸ he).resolve_right fun heC ↦ not_isPendantEdge_of_mem_two_cycle hK hlen heC hpe⟩
        rw [hset, Set.ncard_singleton]
      exact iso_extCactus_of_prop hk hK hsz hcyc (C.vertexSet_subset hwC) hpend fun D ↦ by
        rw [huniq D]; exact ⟨hlen, hK.degree_toHypergraph_eq_two hw_tr⟩
    · right; right
      rcases C.exists_eq_ofWalk with ⟨u₀, walk, hwalk, hCw⟩
      have hwlen : walk.length = 2 := by rw [← BergeCycle.length_ofWalk walk hwalk, ← hCw, hlen]
      cases walk with
      | nil _ => simp at hwlen
      | @cons _ u₁ _ f₀ hf₀ hu₀₀ hu₁₀ hu01 p => cases p with
        | nil _ => simp at hwlen
        | @cons _ _ _ f₁ hf₁ hu₁₁ hu₀₁ _ q => cases q with
          | cons _ _ _ _ _ _ => simp at hwlen
          | nil _ =>
            have hf01 : f₀ ≠ f₁ := by
              have h := hwalk.2.2; simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons,
                List.mem_singleton] at h; exact h.1
            have hC_edges : C.edgeSet = {f₀, f₁} := by
              rw [hCw, BergeCycle.edgeSet_ofWalk]; ext e; simp
            have hC_verts : C.vertexSet = f₀ ∪ f₁ := by
              rw [BergeCycle.vertexSet_def, hC_edges, Set.sUnion_pair]
            have hC_tr : C.traceVerts = {u₀, u₁} := by
              rw [hCw, BergeCycle.traceVerts_ofWalk]; ext x; simp [or_comm]
            have hu0w : u₀ ≠ w := fun h ↦ hw_tr (h ▸ hC_tr.symm ▸ Set.mem_insert u₀ {u₁})
            have hu1w : u₁ ≠ w := fun h ↦
              hw_tr (h ▸ hC_tr.symm ▸ Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁))
            have hint01 : f₀ ∩ f₁ = {u₀, u₁} := Eq.symm <| Set.eq_of_subset_of_ncard_le
              (Set.insert_subset ⟨hu₀₀, hu₀₁⟩ (Set.singleton_subset_iff.mpr ⟨hu₁₀, hu₁₁⟩))
              (by rw [Set.ncard_pair hu01]; exact hK.inter_ncard_le_two hf₀ hf₁ hf01)
              ((hK.isUniform.finite_of_mem hf₀).subset Set.inter_subset_left)
            rw [hC_verts] at hwC hint_e₂
            rcases hwC with hw0 | hw1
            · exact iso_pendantTwoCycle_of_two_cycle_pendant hk hK
                (by rw [hE_eq, hC_edges]; ext e; simp [or_comm, or_left_comm])
                hu01 hu0w hu1w ⟨hu₀₀, hu₁₀, hw0⟩ ⟨hu₀₁, hu₁₁⟩ hw_e₂ hint01 hint_e₂
            · exact iso_pendantTwoCycle_of_two_cycle_pendant hk hK
                (by rw [hE_eq, hC_edges]; ext e; simp [or_comm, or_left_comm])
                hu01 hu0w hu1w ⟨hu₀₁, hu₁₁, hw1⟩ ⟨hu₀₀, hu₁₀⟩ hw_e₂
                (by rw [Set.inter_comm, hint01]) (by rw [Set.union_comm, hint_e₂])
  · right; left
    have hlen : C.length = 3 := le_antisymm hlen_le hlen3_lt
    have hE_eq : C.edgeSet = E(H) := Set.eq_of_subset_of_ncard_le C.edgeSet_subset
      (by rw [← BergeCycle.length_def, hlen, ← size_def, hsz]) hEfin
    have hLinC := hK.isLinear_toHypergraph_of_three_le_length hlen.ge
    have hLin : H.IsLinear := isLinear_def.mpr fun e₁ he₁ e₂ he₂ hne ↦
      (isLinear_def.mp hLinC) (by rwa [BergeCycle.toHypergraph_edgeSet, hE_eq])
        (by rwa [BergeCycle.toHypergraph_edgeSet, hE_eq]) hne
    exact iso_extLinearCactus_of_size_three_cycle_one (by omega) ⟨hK, hLin⟩ hsz hcyc

/-- For `3 ≤ k`, `extCactus k 3 1` and `extLinearCactus k 3 1` are non-isomorphic. -/
theorem not_iso_extCactus_extLinearCactus_three_one {k : ℕ} (hk : 3 ≤ k) :
    ¬ Nonempty ((extCactus k 3 1).Iso (extLinearCactus k 3 1)) := by
  rintro ⟨φ⟩
  have hL : IsLinearKCactus k (extCactus k 3 1) :=
    (Iso.isLinearKCactus_iff φ).mpr (isLinearKCactus_extLinearCactus (by omega) 3 1)
  have hne : extCactusCycleEdge k 3 1 0 false ≠ extCactusCycleEdge k 3 1 0 true := fun h ↦ by
    let v : ExtCactusVert k 3 1 := Sum.inr (Sum.inr (Sum.inr ((0 : Fin 1), false, ⟨0, by omega⟩)))
    have hm : v ∈ extCactusCycleEdge k 3 1 0 true :=
      h ▸ mem_extCactusCycleEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))
    rw [mem_extCactusCycleEdge_iff] at hm
    simp [v] at hm
  have heq := hL.isLinear.inter_subsingleton
    (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨0, false, rfl⟩))
    (mem_extCactus_edgeSet_iff.mpr (Or.inr ⟨0, true, rfl⟩)) hne
    (x := Sum.inl ()) (y := Sum.inr (Sum.inr (Sum.inl 0)))
    ⟨mem_extCactusCycleEdge_iff.mpr (Or.inl rfl), mem_extCactusCycleEdge_iff.mpr (Or.inl rfl)⟩
    ⟨mem_extCactusCycleEdge_iff.mpr (Or.inr (Or.inl rfl)),
      mem_extCactusCycleEdge_iff.mpr (Or.inr (Or.inl rfl))⟩
  simp at heq

/-- For `3 ≤ k`, `pendantTwoCycle k` and `extLinearCactus k 3 1` are non-isomorphic. -/
theorem not_iso_pendantTwoCycle_extLinearCactus_three_one {k : ℕ} (hk : 3 ≤ k) :
    ¬ Nonempty ((pendantTwoCycle k).Iso (extLinearCactus k 3 1)) := by
  rintro ⟨φ⟩
  have hL : IsLinearKCactus k (pendantTwoCycle k) :=
    (Iso.isLinearKCactus_iff φ).mpr (isLinearKCactus_extLinearCactus (by omega) 3 1)
  have heq := hL.isLinear.inter_subsingleton
    (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inl rfl))
    (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inl rfl)))
    (pendantTwoCycleEdge0_ne_edge1 k)
    (x := Sum.inl false) (y := Sum.inl true)
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
  simp at heq

end SizeThreeCycleOneClassifications

section MatchingPolynomialsAndRoots

variable {V : Type*}

private lemma matchingCount_eq_zero_of_no_disjoint_pair {H : Hypergraph V}
    (hinter : ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ → ¬ Disjoint e₁ e₂) {r : ℕ} (hr : 2 ≤ r) :
    matchingCount H r = 0 := by
  have hemp : {M | IsRMatching H r M} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
    rw [Set.mem_ofPred_eq, isRMatching_def, isMatching_def] at hM
    obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := (Set.one_lt_ncard_iff hM.2.1).mp (by rw [hM.2.2]; omega)
    exact hinter e₁ (hM.1.1 he₁) e₂ (hM.1.1 he₂) hne (hM.1.2 he₁ he₂ hne)
  rw [matchingCount_def, hemp, Set.ncard_empty]

private lemma matchingPoly_three_one_no_two_matching {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hord : H.order = 3 * k - 3) (hsz : H.size = 3)
    (h0 : ∀ r, 2 ≤ r → matchingCount H r = 0) :
    matchingPoly k H = X ^ (3 * k - 3) - C 3 * X ^ (2 * k - 3) := by
  rw [matchingPoly_def, hord]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (3 * k - 3 + 1) := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_range]; rcases hr with rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have hk_le : k ≤ 3 * k - 3 := by omega
    have hsub1 : 3 * k - 3 - k = 2 * k - 3 := by omega
    simp only [mul_zero, Nat.zero_le, ↓reduceIte, pow_zero, matchingCount_zero, Nat.cast_one,
      mul_one, map_one, one_mul, Nat.sub_zero, hk_le, pow_one, matchingCount_one, hsz,
      Nat.cast_ofNat, hsub1, map_neg, neg_mul]
    ring
  · intro r _ hrnot
    have hr2 : 2 ≤ r := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot; omega
    simp [h0 r hr2]

/-- Matching polynomial of `extCactus k 3 1` (`3 ≤ k`): `X^(3k-3) - 3 X^(2k-3)`. -/
theorem matchingPoly_extCactus_three_one {k : ℕ} (hk : 3 ≤ k) :
    matchingPoly k (extCactus k 3 1) = X ^ (3 * k - 3) - C 3 * X ^ (2 * k - 3) := by
  refine matchingPoly_three_one_no_two_matching (by omega)
    (by rw [extCactus_order hk (by omega)]; omega) (extCactus_size hk (by omega))
    fun r hr ↦ matchingCount_eq_zero_of_no_disjoint_pair (fun e₁ he₁ e₂ he₂ _ hd ↦ ?_) hr
  have hu : ∀ e ∈ E(extCactus k 3 1), (Sum.inl () : ExtCactusVert k 3 1) ∈ e := fun e he ↦ by
    rcases mem_extCactus_edgeSet_iff.mp he with ⟨i, rfl⟩ | ⟨c, b, rfl⟩
    · exact mem_extCactusPendEdge_iff.mpr (Or.inl rfl)
    · exact mem_extCactusCycleEdge_iff.mpr (Or.inl rfl)
  exact Set.disjoint_left.mp hd (hu e₁ he₁) (hu e₂ he₂)

/-- Matching polynomial of `extLinearCactus k 3 1` (`2 ≤ k`): `X^(3k-3) - 3 X^(2k-3)`. -/
theorem matchingPoly_extLinearCactus_three_one {k : ℕ} (hk : 2 ≤ k) :
    matchingPoly k (extLinearCactus k 3 1) = X ^ (3 * k - 3) - C 3 * X ^ (2 * k - 3) := by
  refine matchingPoly_three_one_no_two_matching hk
    (by rw [extLinearCactus_order hk (by omega)]; omega) (extLinearCactus_size hk (by omega))
    fun r hr ↦ matchingCount_eq_zero_of_no_disjoint_pair (fun e₁ he₁ e₂ he₂ _ hd ↦ ?_) hr
  rcases mem_extLinearCactus_edgeSet_iff.mp he₁ with ⟨i, _⟩ | ⟨c₁, r₁, rfl⟩
  · exact Fin.elim0 i
  · rcases mem_extLinearCactus_edgeSet_iff.mp he₂ with ⟨i, _⟩ | ⟨c₂, r₂, rfl⟩
    · exact Fin.elim0 i
    · obtain rfl : c₁ = 0 := Subsingleton.elim c₁ 0
      obtain rfl : c₂ = 0 := Subsingleton.elim c₂ 0
      fin_cases r₁ <;> fin_cases r₂
      · exact Set.disjoint_left.mp hd (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
          (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      · exact Set.disjoint_left.mp hd
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
      · exact Set.disjoint_left.mp hd (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
          (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · exact Set.disjoint_left.mp hd
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
      · exact Set.disjoint_left.mp hd
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
      · exact Set.disjoint_left.mp hd
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
      · exact Set.disjoint_left.mp hd (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
          (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      · exact Set.disjoint_left.mp hd
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
          (mem_extLinearCycleEdge_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
      · exact Set.disjoint_left.mp hd (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
          (mem_extLinearCycleEdge_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))

/-- Matching polynomial of `pendantTwoCycle k` (`3 ≤ k`): `X^(3k-3) - 3 X^(2k-3) + X^(k-3)`. -/
theorem matchingPoly_pendantTwoCycle {k : ℕ} (hk : 3 ≤ k) :
    matchingPoly k (pendantTwoCycle k) =
      X ^ (3 * k - 3) - C 3 * X ^ (2 * k - 3) + X ^ (k - 3) := by
  have hd12 : Disjoint (pendantTwoCycleEdge1 k) (pendantTwoCycleEdge2 k) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases x with b | ⟨⟩ | j | j | j <;> simp at hx₁ hx₂
  have hmc2 : matchingCount (pendantTwoCycle k) 2 = 1 := by
    have hset : {M | IsRMatching (pendantTwoCycle k) 2 M} =
        {{pendantTwoCycleEdge1 k, pendantTwoCycleEdge2 k}} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun M hM ↦ ?_⟩
      · rw [Set.mem_ofPred_eq, isRMatching_def, isMatching_def]
        refine ⟨⟨?_, ?_⟩, (Set.finite_singleton _).insert _,
          Set.ncard_pair (pendantTwoCycleEdge1_ne_edge2 k)⟩
        · exact Set.insert_subset (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inl rfl)))
            (Set.singleton_subset_iff.mpr
              (mem_pendantTwoCycle_edgeSet_iff.mpr (Or.inr (Or.inr rfl))))
        · rw [Set.pairwiseDisjoint_insert]
          exact ⟨Set.pairwiseDisjoint_singleton _ _,
            fun _ h _ ↦ (Set.mem_singleton_iff.mp h) ▸ hd12⟩
      · rw [Set.mem_ofPred_eq, isRMatching_def, isMatching_def] at hM
        have hnot0 : pendantTwoCycleEdge0 k ∉ M := fun h0 ↦ by
          obtain ⟨e, heM, hene⟩ : ∃ e ∈ M, e ≠ pendantTwoCycleEdge0 k := by
            by_contra hall; push Not at hall
            have hle := (Set.ncard_le_ncard (fun e he ↦ Set.mem_singleton_iff.mpr (hall e he))
              (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
            rw [hM.2.2] at hle; omega
          have hd := hM.1.2 h0 heM hene.symm
          rcases mem_pendantTwoCycle_edgeSet_iff.mp (hM.1.1 heM) with rfl | rfl | rfl
          · exact hene rfl
          · exact Set.disjoint_left.mp hd (mem_pendantTwoCycleEdge0_iff.mpr (Or.inl rfl))
              (mem_pendantTwoCycleEdge1_iff.mpr (Or.inl rfl))
          · exact Set.disjoint_left.mp hd
              (mem_pendantTwoCycleEdge0_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
              (mem_pendantTwoCycleEdge2_iff.mpr (Or.inl rfl))
        have hsub : M ⊆ {pendantTwoCycleEdge1 k, pendantTwoCycleEdge2 k} := fun e heM ↦ by
          rcases mem_pendantTwoCycle_edgeSet_iff.mp (hM.1.1 heM) with rfl | rfl | rfl
          · exact (hnot0 heM).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_pair (pendantTwoCycleEdge1_ne_edge2 k), hM.2.2])
          ((Set.finite_singleton _).insert _)
    rw [matchingCount_def, hset, Set.ncard_singleton]
  have hmc_ge3 : ∀ r, 3 ≤ r → matchingCount (pendantTwoCycle k) r = 0 := fun r hr ↦ by
    refine matchingCount_eq_zero_of_order_lt
      (isKGraph_iff.mpr ⟨Set.finite_univ, isUniform_pendantTwoCycle hk⟩) ?_
    rw [pendantTwoCycle_order hk]
    have : k * 3 ≤ k * r := Nat.mul_le_mul_left k hr
    omega
  rw [matchingPoly_def, pendantTwoCycle_order hk]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (3 * k - 3 + 1) := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_range]; rcases hr with rfl | rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hk1 : k ≤ 3 * k - 3 := by omega
    have hk2 : k * 2 ≤ 3 * k - 3 := by omega
    have hs1 : 3 * k - 3 - k = 2 * k - 3 := by omega
    have hs2 : 3 * k - 3 - k * 2 = k - 3 := by omega
    simp only [mul_zero, Nat.zero_le, ↓reduceIte, pow_zero, matchingCount_zero, Nat.cast_one,
      mul_one, map_one, one_mul, Nat.sub_zero, hk1, pow_one, matchingCount_one,
      pendantTwoCycle_size, Nat.cast_ofNat, hs1, hk2, hmc2, hs2, map_neg, neg_mul]
    norm_num; ring
  · intro r _ hrnot
    have hr3 : 3 ≤ r := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot; omega
    simp [hmc_ge3 r hr3]

private lemma rpow_inv_nat_pow {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    (a ^ ((1 : ℝ) / k)) ^ k = a := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_cancel hk_ne, Real.rpow_one]

private lemma largestMatchingRoot_of_poly_three_one {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hpoly : matchingPoly k H = X ^ (3 * k - 3) - C 3 * X ^ (2 * k - 3)) :
    largestMatchingRoot k H = (3 : ℝ) ^ ((1 : ℝ) / k) := by
  set R : ℝ := (3 : ℝ) ^ ((1 : ℝ) / k)
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (by norm_num) _
  have hR_pow : R ^ k = 3 := rpow_inv_nat_pow (by norm_num) (by omega)
  have hexp : 3 * k - 3 = (2 * k - 3) + k := by omega
  have hrootR : (matchingPoly k H).eval R = 0 := by
    rw [hpoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X, hexp, pow_add,
      hR_pow]
    ring
  have hle : R ≤ largestMatchingRoot k H := by
    have := abs_le_largestMatchingRoot_of_eval_eq_zero (by omega) hrootR
    rwa [abs_of_nonneg hR_nonneg] at this
  have hge : largestMatchingRoot k H ≤ R := by
    rw [largestMatchingRoot_def]
    refine csSup_le ⟨‖(R : ℂ)‖, (R : ℂ), ?_, rfl⟩ ?_
    · rw [hpoly, map_sub, map_pow, aeval_X, map_mul, aeval_C, map_pow, aeval_X, hexp, pow_add]
      have hRc : (R : ℂ) ^ k = (3 : ℂ) := by exact_mod_cast hR_pow
      rw [hRc]; simp [mul_comm]
    · rintro _ ⟨z, hz, rfl⟩
      rw [hpoly, map_sub, map_pow, aeval_X, map_mul, aeval_C, map_pow, aeval_X, hexp, pow_add] at hz
      have hfac : z ^ (2 * k - 3) * (z ^ k - 3) = 0 := by
        simpa [algebraMap_eq] using (show z ^ (2 * k - 3) * (z ^ k - 3) =
          z ^ (2 * k - 3) * z ^ k - 3 * z ^ (2 * k - 3) by ring).trans hz
      rcases mul_eq_zero.mp hfac with hz0 | hzk
      · rw [eq_zero_of_pow_eq_zero hz0, norm_zero]; exact hR_nonneg
      · have hnorm_pow : ‖z‖ ^ k = R ^ k := by
          rw [← norm_pow, sub_eq_zero.mp hzk, hR_pow]; norm_num
        exact le_of_eq ((pow_left_inj₀ (norm_nonneg z) hR_nonneg (by omega)).mp hnorm_pow)
  exact le_antisymm hge hle

/-- Largest matching root of `extCactus k 3 1` (`3 ≤ k`): `3 ^ (1 / k)`. -/
theorem largestMatchingRoot_extCactus_three_one {k : ℕ} (hk : 3 ≤ k) :
    largestMatchingRoot k (extCactus k 3 1) = (3 : ℝ) ^ ((1 : ℝ) / k) :=
  largestMatchingRoot_of_poly_three_one (by omega) (matchingPoly_extCactus_three_one hk)

/-- Largest matching root of `extLinearCactus k 3 1` (`2 ≤ k`): `3 ^ (1 / k)`. -/
theorem largestMatchingRoot_extLinearCactus_three_one {k : ℕ} (hk : 2 ≤ k) :
    largestMatchingRoot k (extLinearCactus k 3 1) = (3 : ℝ) ^ ((1 : ℝ) / k) :=
  largestMatchingRoot_of_poly_three_one hk (matchingPoly_extLinearCactus_three_one hk)

/-- Largest matching root of `pendantTwoCycle k` (`3 ≤ k`): `((3 + √5) / 2) ^ (1 / k)`. -/
theorem largestMatchingRoot_pendantTwoCycle {k : ℕ} (hk : 3 ≤ k) :
    largestMatchingRoot k (pendantTwoCycle k) = ((3 + Real.sqrt 5) / 2) ^ ((1 : ℝ) / k) := by
  set α : ℝ := (3 + Real.sqrt 5) / 2
  set β : ℝ := (3 - Real.sqrt 5) / 2
  set R : ℝ := α ^ ((1 : ℝ) / k)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_lt3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_le_α : β ≤ α := by dsimp [α, β]; linarith
  have hα_eq : α ^ 2 - 3 * α + 1 = 0 := by dsimp [α]; nlinarith [hsq5]
  have hsum_αβ : α + β = 3 := by dsimp [α, β]; ring
  have hmul_αβ : α * β = 1 := by dsimp [α, β]; nlinarith [hsq5]
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg hα_pos.le _
  have hR_pow : R ^ k = α := rpow_inv_nat_pow hα_pos.le (by omega)
  have hexp1 : 2 * k - 3 = (k - 3) + k := by omega
  have hexp2 : 3 * k - 3 = (k - 3) + 2 * k := by omega
  have hpoly := matchingPoly_pendantTwoCycle hk
  have hrootR : (matchingPoly k (pendantTwoCycle k)).eval R = 0 := by
    rw [hpoly, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X,
      eval_pow, eval_X, hexp2, hexp1, pow_add, pow_add, pow_mul', hR_pow]
    calc R ^ (k - 3) * (α ^ 2) - 3 * (R ^ (k - 3) * α) + R ^ (k - 3)
        = R ^ (k - 3) * (α ^ 2 - 3 * α + 1) := by ring
      _ = 0 := by rw [hα_eq, mul_zero]
  have hle : R ≤ largestMatchingRoot k (pendantTwoCycle k) := by
    have := abs_le_largestMatchingRoot_of_eval_eq_zero (by omega) hrootR
    rwa [abs_of_nonneg hR_nonneg] at this
  have hge : largestMatchingRoot k (pendantTwoCycle k) ≤ R := by
    rw [largestMatchingRoot_def]
    refine csSup_le ⟨‖(R : ℂ)‖, (R : ℂ), ?_, rfl⟩ ?_
    · have heq : Polynomial.aeval (R : ℂ) (matchingPoly k (pendantTwoCycle k)) =
          (((matchingPoly k (pendantTwoCycle k)).eval R : ℝ) : ℂ) := by
        rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]; push_cast; rfl
      rw [heq, hrootR, Complex.ofReal_zero]
    · rintro _ ⟨z, hz, rfl⟩
      rw [hpoly, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C, map_pow, aeval_X,
        map_pow, aeval_X, hexp2, hexp1, pow_add, pow_add, pow_mul'] at hz
      have hsum_c : (α : ℂ) + (β : ℂ) = 3 := by exact_mod_cast hsum_αβ
      have hmul_c : (α : ℂ) * (β : ℂ) = 1 := by exact_mod_cast hmul_αβ
      have hfac : z ^ (k - 3) * ((z ^ k - (α : ℂ)) * (z ^ k - (β : ℂ))) = 0 := by
        have hid : z ^ (k - 3) * ((z ^ k - (α : ℂ)) * (z ^ k - (β : ℂ))) =
            z ^ (k - 3) * (z ^ k) ^ 2 - ((α : ℂ) + (β : ℂ)) * (z ^ (k - 3) * z ^ k) +
              (α : ℂ) * (β : ℂ) * z ^ (k - 3) := by ring
        rw [hid, hsum_c, hmul_c, one_mul]
        simpa [algebraMap_eq] using hz
      rcases mul_eq_zero.mp hfac with hz0 | hquad
      · rw [eq_zero_of_pow_eq_zero hz0, norm_zero]; exact hR_nonneg
      · rcases mul_eq_zero.mp hquad with hα_z | hβ_z
        · have hnorm_pow : ‖z‖ ^ k = R ^ k := by
            rw [← norm_pow, sub_eq_zero.mp hα_z, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
              hR_pow]
          exact le_of_eq ((pow_left_inj₀ (norm_nonneg z) hR_nonneg (by omega)).mp hnorm_pow)
        · have hnorm_pow : ‖z‖ ^ k ≤ R ^ k := by
            rw [← norm_pow, sub_eq_zero.mp hβ_z, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le,
              hR_pow]
            exact hβ_le_α
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt hR_nonneg (by omega : k ≠ 0)
          linarith
  exact le_antisymm hge hle

/-- Strict root inequality for `(3, 1)` `k`-cacti (`3 ≤ k`): `λ(𝒢) < λ(ℋ_{3,1}^{(k)})`. -/
theorem largestMatchingRoot_pendantTwoCycle_lt_extCactus {k : ℕ} (hk : 3 ≤ k) :
    largestMatchingRoot k (pendantTwoCycle k) < largestMatchingRoot k (extCactus k 3 1) := by
  rw [largestMatchingRoot_pendantTwoCycle hk, largestMatchingRoot_extCactus_three_one hk]
  have hsqrt_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbase : (3 + Real.sqrt 5) / 2 < 3 := by linarith
  have hnn : 0 ≤ (3 + Real.sqrt 5) / 2 := by have := Real.sqrt_nonneg 5; linarith
  have hexp : (0 : ℝ) < (1 : ℝ) / k := by positivity
  exact Real.rpow_lt_rpow hnn hbase hexp

/-- For `3 ≤ k`, `extCactus k 3 1` and `extLinearCactus k 3 1` share the same largest matching
root. -/
theorem largestMatchingRoot_extCactus_three_one_eq_linear {k : ℕ} (hk : 3 ≤ k) :
    largestMatchingRoot k (extCactus k 3 1) = largestMatchingRoot k (extLinearCactus k 3 1) := by
  rw [largestMatchingRoot_extCactus_three_one hk,
    largestMatchingRoot_extLinearCactus_three_one (by omega)]

/-- For `3 ≤ k`, `extCactus k 3 1` and `pendantTwoCycle k` are non-isomorphic. -/
theorem not_iso_extCactus_pendantTwoCycle {k : ℕ} (hk : 3 ≤ k) :
    ¬ Nonempty ((extCactus k 3 1).Iso (pendantTwoCycle k)) := by
  rintro ⟨φ⟩
  have hlt := largestMatchingRoot_pendantTwoCycle_lt_extCactus hk
  rw [Iso.largestMatchingRoot_eq φ] at hlt
  exact lt_irrefl _ hlt

end MatchingPolynomialsAndRoots

end Papers.arxiv_2605_14882
