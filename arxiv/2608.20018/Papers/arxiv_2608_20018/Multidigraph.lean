/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Order.Lattice.Nat

/-!
# Finite Directed Multigraphs, Weak Components, Trails, and Euler Tours

This module defines finite directed multigraphs without isolated vertices (`FinMultidigraph`),
weak components, directed trails, trail covers, degree-imbalance accounting, trail splicing, and
the directed Hierholzer theorem (bridged to `Cslib.Multidigraph.IsEulerianCircuit`), supporting
Lemma 2.3 (`lem:eulerian-optimum`) and Section 5 of `arXiv:2608.20018`.

## Main definitions

- `Papers.arxiv_2608_20018.FinMultidigraph`:
  a finite directed multigraph `(edges, src, tgt)`.
- `Papers.arxiv_2608_20018.FinMultidigraph.vertices`, `outDeg`, `inDeg`, `posImbalance`,
  `IsBalanced`, `WeakReach`, `IsWeaklyConnected`, `weakComponentEdgeSets`.
- `Papers.arxiv_2608_20018.FinMultidigraph.IsTrail`, `IsTrailCover`, `IsMaximalTrailCover`,
  `trailCoverNum`, `openTrails`.

## Main results

- `Papers.arxiv_2608_20018.FinMultidigraph.outDeg_sub_inDeg_eq_open_start_sub_end`:
  telescoping vertex degree balance for any trail cover.
- `Papers.arxiv_2608_20018.FinMultidigraph.card_openTrails_eq_posImbalance_of_maximal`:
  any maximal trail cover has exactly `posImbalance` open trails.
- `Papers.arxiv_2608_20018.FinMultidigraph.splice_closedTrail`:
  splicing a closed trail into another trail at a shared vertex.
- `Papers.arxiv_2608_20018.FinMultidigraph.exists_eulerTour`:
  every balanced, weakly connected, nonempty finite directed multigraph has an Euler tour.
- `Papers.arxiv_2608_20018.FinMultidigraph.exists_isEulerianCircuit_of_eulerTour`:
  bridge to `Cslib.Multidigraph.IsEulerianCircuit`.
-/

public section

namespace Papers.arxiv_2608_20018

/-- A finite directed multigraph with active edge finset `edges` and endpoint maps `src`, `tgt`.
Its active vertex set consists of all endpoints of edges in `edges` (no isolated vertices). -/
@[ext]
structure FinMultidigraph (V E : Type*) where
  /-- The finite set of directed edges. -/
  edges : Finset E
  /-- The source vertex of each edge. -/
  src : E → V
  /-- The target vertex of each edge. -/
  tgt : E → V

namespace FinMultidigraph

/-! ### Active vertices, degrees, balance, and weak components -/

section Basic

variable {V E : Type*} (G : FinMultidigraph V E)

/-- The active vertex set `V(G)`: all vertices incident to at least one edge of `G`. -/
noncomputable def vertices : Finset V := by
  classical
  exact G.edges.image G.src ∪ G.edges.image G.tgt

/-- Membership characterization for `G.vertices`. -/
theorem mem_vertices_iff {v : V} :
    v ∈ G.vertices ↔ ∃ e ∈ G.edges, G.src e = v ∨ G.tgt e = v := by
  classical
  unfold vertices
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

/-- If `e ∈ G.edges`, then `G.src e ∈ G.vertices`. -/
theorem src_mem_vertices {e : E} (he : e ∈ G.edges) : G.src e ∈ G.vertices :=
  G.mem_vertices_iff.mpr ⟨e, he, Or.inl rfl⟩

/-- If `e ∈ G.edges`, then `G.tgt e ∈ G.vertices`. -/
theorem tgt_mem_vertices {e : E} (he : e ∈ G.edges) : G.tgt e ∈ G.vertices :=
  G.mem_vertices_iff.mpr ⟨e, he, Or.inr rfl⟩

/-- `G.vertices` is nonempty iff `G.edges` is nonempty. -/
theorem vertices_nonempty_iff : G.vertices.Nonempty ↔ G.edges.Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨e, he, _⟩ := G.mem_vertices_iff.mp hv
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨G.src e, G.src_mem_vertices he⟩

/-- Out-degree `deg⁺(v)` of vertex `v` in `G`. -/
noncomputable def outDeg (v : V) : ℕ := by
  classical
  exact (G.edges.filter fun e ↦ G.src e = v).card

/-- In-degree `deg⁻(v)` of vertex `v` in `G`. -/
noncomputable def inDeg (v : V) : ℕ := by
  classical
  exact (G.edges.filter fun e ↦ G.tgt e = v).card

/-- Formula for `G.outDeg v` under any decidable equality on `V`. -/
theorem outDeg_eq_card_filter [DecidableEq V] (v : V) :
    G.outDeg v = (G.edges.filter fun e ↦ G.src e = v).card := by
  unfold outDeg
  congr 1
  ext e
  simp

/-- Formula for `G.inDeg v` under any decidable equality on `V`. -/
theorem inDeg_eq_card_filter [DecidableEq V] (v : V) :
    G.inDeg v = (G.edges.filter fun e ↦ G.tgt e = v).card := by
  unfold inDeg
  congr 1
  ext e
  simp

/-- Vertices outside `G.vertices` have out-degree `0`. -/
theorem outDeg_eq_zero_of_not_mem {v : V} (hv : v ∉ G.vertices) : G.outDeg v = 0 := by
  classical
  rw [G.outDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hsrc
  exact hv (hsrc ▸ G.src_mem_vertices he)

/-- Vertices outside `G.vertices` have in-degree `0`. -/
theorem inDeg_eq_zero_of_not_mem {v : V} (hv : v ∉ G.vertices) : G.inDeg v = 0 := by
  classical
  rw [G.inDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he htgt
  exact hv (htgt ▸ G.tgt_mem_vertices he)

/-- Sum of out-degrees over `G.vertices` equals `|E(G)|`. -/
theorem sum_outDeg : ∑ v ∈ G.vertices, G.outDeg v = G.edges.card := by
  classical
  simp_rw [G.outDeg_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨G.src e, G.src_mem_vertices he, he, rfl⟩⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun e heu hev ↦
      huv ((Finset.mem_filter.mp heu).2.symm.trans (Finset.mem_filter.mp hev).2)

/-- Sum of in-degrees over `G.vertices` equals `|E(G)|`. -/
theorem sum_inDeg : ∑ v ∈ G.vertices, G.inDeg v = G.edges.card := by
  classical
  simp_rw [G.inDeg_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨G.tgt e, G.tgt_mem_vertices he, he, rfl⟩⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun e heu hev ↦
      huv ((Finset.mem_filter.mp heu).2.symm.trans (Finset.mem_filter.mp hev).2)

/-- Total positive imbalance `β(G) = ∑_{v ∈ V(G)} max(deg⁺(v) - deg⁻(v), 0)`. -/
noncomputable def posImbalance : ℕ :=
  ∑ v ∈ G.vertices, (G.outDeg v - G.inDeg v)

/-- Total negative imbalance `∑_{v ∈ V(G)} max(deg⁻(v) - deg⁺(v), 0)`. -/
noncomputable def negImbalance : ℕ :=
  ∑ v ∈ G.vertices, (G.inDeg v - G.outDeg v)

/-- Formula for `G.posImbalance`. -/
theorem posImbalance_eq_sum : G.posImbalance = ∑ v ∈ G.vertices, (G.outDeg v - G.inDeg v) := by
  rfl

/-- Formula for `G.negImbalance`. -/
theorem negImbalance_eq_sum : G.negImbalance = ∑ v ∈ G.vertices, (G.inDeg v - G.outDeg v) := by
  rfl

/-- Total positive imbalance equals total negative imbalance. -/
theorem posImbalance_eq_negImbalance : G.posImbalance = G.negImbalance := by
  have hdiff : ∀ v ∈ G.vertices,
      (G.outDeg v : ℤ) - G.inDeg v =
        ((G.outDeg v - G.inDeg v : ℕ) : ℤ) - ((G.inDeg v - G.outDeg v : ℕ) : ℤ) := by
    intro v _
    omega
  have hsum_zero : ∑ v ∈ G.vertices, ((G.outDeg v : ℤ) - G.inDeg v) = 0 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, G.sum_outDeg, G.sum_inDeg,
      sub_self]
  have hsum_eq : ∑ v ∈ G.vertices, ((G.outDeg v : ℤ) - G.inDeg v) =
      (G.posImbalance : ℤ) - (G.negImbalance : ℤ) := by
    unfold posImbalance negImbalance
    rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

/-- A directed multigraph is balanced if `deg⁺(v) = deg⁻(v)` for every vertex `v`. -/
def IsBalanced : Prop :=
  ∀ v : V, G.outDeg v = G.inDeg v

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff : G.IsBalanced ↔ ∀ v : V, G.outDeg v = G.inDeg v :=
  Iff.rfl

/-- `G` is balanced iff `G.posImbalance = 0`. -/
theorem isBalanced_iff_posImbalance_eq_zero : G.IsBalanced ↔ G.posImbalance = 0 := by
  constructor
  · intro hbal
    unfold posImbalance
    exact Finset.sum_eq_zero fun v _ ↦ by rw [hbal v, Nat.sub_self]
  · intro hpos
    have hneg : G.negImbalance = 0 := G.posImbalance_eq_negImbalance.symm.trans hpos
    have hle : ∀ v ∈ G.vertices, G.outDeg v ≤ G.inDeg v := by
      intro v hv
      have := Finset.sum_eq_zero_iff.mp hpos v hv
      omega
    have hge : ∀ v ∈ G.vertices, G.inDeg v ≤ G.outDeg v := by
      intro v hv
      have := Finset.sum_eq_zero_iff.mp hneg v hv
      omega
    intro v
    by_cases hv : v ∈ G.vertices
    · exact le_antisymm (hle v hv) (hge v hv)
    · rw [G.outDeg_eq_zero_of_not_mem hv, G.inDeg_eq_zero_of_not_mem hv]

/-- Restrict `G` to a subset of edges `E'`. -/
def restrict (E' : Finset E) : FinMultidigraph V E where
  edges := E'
  src := G.src
  tgt := G.tgt

@[simp] theorem restrict_edges (E' : Finset E) : (G.restrict E').edges = E' := by rfl
@[simp] theorem restrict_src (E' : Finset E) : (G.restrict E').src = G.src := by rfl
@[simp] theorem restrict_tgt (E' : Finset E) : (G.restrict E').tgt = G.tgt := by rfl

/-- Underlying undirected adjacency relation of `G`. -/
def WeakAdj (u v : V) : Prop :=
  ∃ e ∈ G.edges, G.src e = u ∧ G.tgt e = v

/-- Weak reachability in `G`: the equivalence closure of `WeakAdj`. -/
def WeakReach (u v : V) : Prop :=
  Relation.EqvGen G.WeakAdj u v

/-- `G` is weakly connected if `V(G)` is nonempty and all active vertices are weakly reachable
from one another. -/
def IsWeaklyConnected : Prop :=
  G.vertices.Nonempty ∧ ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.WeakReach u v

/-- Characterization of `IsWeaklyConnected`. -/
theorem isWeaklyConnected_iff :
    G.IsWeaklyConnected ↔
      G.vertices.Nonempty ∧ ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.WeakReach u v :=
  Iff.rfl

/-- Every edge connects its source and target in `WeakReach`. -/
theorem weakReach_src_tgt {e : E} (he : e ∈ G.edges) : G.WeakReach (G.src e) (G.tgt e) :=
  Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

/-- `WeakReach` is reflexive. -/
theorem weakReach_refl (u : V) : G.WeakReach u u :=
  Relation.EqvGen.refl u

/-- `WeakReach` is symmetric. -/
theorem weakReach_symm {u v : V} (h : G.WeakReach u v) : G.WeakReach v u :=
  Relation.EqvGen.symm _ _ h

/-- `WeakReach` is transitive. -/
theorem weakReach_trans {u v w : V} (h1 : G.WeakReach u v) (h2 : G.WeakReach v w) :
    G.WeakReach u w :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- Weak reachability is monotonic under adding edges. -/
theorem weakReach_of_map {E₂ : Type*} (G₂ : FinMultidigraph V E₂)
    (hstep : ∀ e ∈ G.edges, ∃ e₂ ∈ G₂.edges, G₂.src e₂ = G.src e ∧ G₂.tgt e₂ = G.tgt e)
    {u v : V} (h : G.WeakReach u v) : G₂.WeakReach u v := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, rfl, rfl⟩ := hab
    obtain ⟨e₂, he₂, hs, ht⟩ := hstep e he
    exact Relation.EqvGen.rel _ _ ⟨e₂, he₂, hs, ht⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- If `u ∈ S`, `v ∉ S`, and `G.WeakReach u v`, then some edge of `G` has one endpoint in `S` and
the other outside `S`. -/
theorem exists_edge_crossing_of_weakReach {S : Finset V} {u v : V}
    (hr : G.WeakReach u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ G.edges, (G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.src e ∉ S ∧ G.tgt e ∈ S) := by
  have haux : ∀ x y, G.WeakReach x y → (x ∈ S ∧ y ∉ S ∨ x ∉ S ∧ y ∈ S) →
      ∃ e ∈ G.edges, (G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.src e ∉ S ∧ G.tgt e ∈ S) := by
    intro x y h
    induction h with
    | rel a b hab =>
      intro hsep
      obtain ⟨e, he, rfl, rfl⟩ := hab
      exact ⟨e, he, hsep⟩
    | refl a =>
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h1 h2
      · exact absurd h2 h1
    | symm a b _ ih =>
      intro hsep
      exact ih (hsep.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩))
    | trans a b c _ _ ih1 ih2 =>
      intro hsep
      by_cases hb : b ∈ S
      · rcases hsep with ⟨_, hnc⟩ | ⟨hna, _⟩
        · exact ih2 (Or.inl ⟨hb, hnc⟩)
        · exact ih1 (Or.inr ⟨hna, hb⟩)
      · rcases hsep with ⟨ha, _⟩ | ⟨_, hc⟩
        · exact ih1 (Or.inl ⟨ha, hb⟩)
        · exact ih2 (Or.inr ⟨hb, hc⟩)
  exact haux u v hr (Or.inl ⟨hu, hv⟩)

/-- Edges of the weak component of `G` containing vertex `v`. -/
noncomputable def componentEdges (v : V) : Finset E := by
  classical
  exact G.edges.filter fun e ↦ G.WeakReach v (G.src e)

/-- Membership in `G.componentEdges v`. -/
theorem mem_componentEdges_iff {v : V} {e : E} :
    e ∈ G.componentEdges v ↔ e ∈ G.edges ∧ G.WeakReach v (G.src e) := by
  classical
  simp [componentEdges]

/-- `componentEdges u = componentEdges v` whenever `G.WeakReach u v`. -/
theorem componentEdges_eq_of_weakReach {u v : V} (h : G.WeakReach u v) :
    G.componentEdges u = G.componentEdges v := by
  ext e
  simp only [mem_componentEdges_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hu ↦ G.weakReach_trans (G.weakReach_symm h) hu, fun hv ↦ G.weakReach_trans h hv⟩

/-- The finset of edge sets of the weak components of `G`. -/
noncomputable def weakComponentEdgeSets : Finset (Finset E) := by
  classical
  exact G.edges.image fun e ↦ G.componentEdges (G.src e)

/-- Membership characterization for `G.weakComponentEdgeSets`. -/
theorem mem_weakComponentEdgeSets_iff {E' : Finset E} :
    E' ∈ G.weakComponentEdgeSets ↔ ∃ e ∈ G.edges, G.componentEdges (G.src e) = E' := by
  classical
  simp [weakComponentEdgeSets]

/-- Every weak component edge set is nonempty and a subset of `G.edges`. -/
theorem mem_weakComponentEdgeSets_nonempty {E' : Finset E} (hE' : E' ∈ G.weakComponentEdgeSets) :
    E'.Nonempty ∧ E' ⊆ G.edges := by
  obtain ⟨e, he, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
  refine ⟨⟨e, G.mem_componentEdges_iff.mpr ⟨he, G.weakReach_refl _⟩⟩, ?_⟩
  intro e' he'
  exact (G.mem_componentEdges_iff.mp he').1

/-- Distinct weak component edge sets have disjoint vertex sets. -/
theorem disjoint_vertices_of_weakComponentEdgeSets {E₁ E₂ : Finset E}
    (h₁ : E₁ ∈ G.weakComponentEdgeSets) (h₂ : E₂ ∈ G.weakComponentEdgeSets) (hne : E₁ ≠ E₂) :
    Disjoint (G.restrict E₁).vertices (G.restrict E₂).vertices := by
  obtain ⟨e₁, he₁, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp h₁
  obtain ⟨e₂, he₂, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp h₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨a, ha, ha_eq⟩ := (G.restrict _).mem_vertices_iff.mp hv₁
  obtain ⟨b, hb, hb_eq⟩ := (G.restrict _).mem_vertices_iff.mp hv₂
  obtain ⟨haG, haR⟩ := G.mem_componentEdges_iff.mp ha
  obtain ⟨hbG, hbR⟩ := G.mem_componentEdges_iff.mp hb
  have hv_a : G.WeakReach (G.src a) v := by
    rcases ha_eq with rfl | rfl
    · exact G.weakReach_refl _
    · exact G.weakReach_src_tgt haG
  have hv_b : G.WeakReach (G.src b) v := by
    rcases hb_eq with rfl | rfl
    · exact G.weakReach_refl _
    · exact G.weakReach_src_tgt hbG
  have h12 : G.WeakReach (G.src e₁) (G.src e₂) :=
    G.weakReach_trans (G.weakReach_trans haR hv_a)
      (G.weakReach_symm (G.weakReach_trans hbR hv_b))
  exact hne (G.componentEdges_eq_of_weakReach h12)

/-- Distinct weak component edge sets are disjoint. -/
theorem disjoint_weakComponentEdgeSets {E₁ E₂ : Finset E}
    (h₁ : E₁ ∈ G.weakComponentEdgeSets) (h₂ : E₂ ∈ G.weakComponentEdgeSets) (hne : E₁ ≠ E₂) :
    Disjoint E₁ E₂ := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hdisj := G.disjoint_vertices_of_weakComponentEdgeSets h₁ h₂ hne
  exact Finset.disjoint_left.mp hdisj ((G.restrict E₁).src_mem_vertices he₁)
    ((G.restrict E₂).src_mem_vertices he₂)

/-- The weak component edge sets partition `G.edges`. -/
theorem biUnion_weakComponentEdgeSets [DecidableEq E] :
    G.weakComponentEdgeSets.biUnion id = G.edges := by
  classical
  ext e
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨E', hE', he⟩
    exact (G.mem_weakComponentEdgeSets_nonempty hE').2 he
  · intro he
    exact ⟨G.componentEdges (G.src e),
      G.mem_weakComponentEdgeSets_iff.mpr ⟨e, he, rfl⟩,
      G.mem_componentEdges_iff.mpr ⟨he, G.weakReach_refl _⟩⟩

/-- Each weak component `G.restrict E'` is weakly connected. -/
theorem isWeaklyConnected_restrict_component {E' : Finset E}
    (hE' : E' ∈ G.weakComponentEdgeSets) : (G.restrict E').IsWeaklyConnected := by
  obtain ⟨e₀, he₀, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
  have hsub_reach : ∀ u v, G.WeakReach u v → G.WeakReach (G.src e₀) u →
      (G.restrict (G.componentEdges (G.src e₀))).WeakReach u v := by
    intro u v h
    induction h with
    | rel a b hab =>
      intro ha
      obtain ⟨e, he, rfl, rfl⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨e, G.mem_componentEdges_iff.mpr ⟨he, ha⟩, rfl, rfl⟩
    | refl a => intro _; exact Relation.EqvGen.refl a
    | symm a b hab ih =>
      intro hb
      exact Relation.EqvGen.symm _ _ (ih (G.weakReach_trans hb (G.weakReach_symm hab)))
    | trans a b c hab hbc ih1 ih2 =>
      intro ha
      exact Relation.EqvGen.trans _ _ _ (ih1 ha) (ih2 (G.weakReach_trans ha hab))
  refine ⟨((G.restrict _).vertices_nonempty_iff).mpr
    ⟨e₀, G.mem_componentEdges_iff.mpr ⟨he₀, G.weakReach_refl _⟩⟩, ?_⟩
  intro u hu v hv
  obtain ⟨eu, heu, heu_eq⟩ := (G.restrict _).mem_vertices_iff.mp hu
  obtain ⟨ev, hev, hev_eq⟩ := (G.restrict _).mem_vertices_iff.mp hv
  obtain ⟨heuG, heuR⟩ := G.mem_componentEdges_iff.mp heu
  obtain ⟨hevG, hevR⟩ := G.mem_componentEdges_iff.mp hev
  have hru : G.WeakReach (G.src e₀) u := by
    rcases heu_eq with rfl | rfl
    · exact heuR
    · exact G.weakReach_trans heuR (G.weakReach_src_tgt heuG)
  have hrv : G.WeakReach (G.src e₀) v := by
    rcases hev_eq with rfl | rfl
    · exact hevR
    · exact G.weakReach_trans hevR (G.weakReach_src_tgt hevG)
  exact hsub_reach u v (G.weakReach_trans (G.weakReach_symm hru) hrv) hru

end Basic

/-! ### Directed trails, trail covers, and degree accounting -/

section Trails

variable {V E : Type*} (G : FinMultidigraph V E)

/-- A nonempty directed trail in `G`: a nonempty duplicate-free chain of edges in `G.edges`. -/
def IsTrail (P : List E) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ (∀ e ∈ P, e ∈ G.edges) ∧ P.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂)

/-- Characterization of `G.IsTrail`. -/
theorem isTrail_iff {P : List E} :
    G.IsTrail P ↔
      P ≠ [] ∧ P.Nodup ∧ (∀ e ∈ P, e ∈ G.edges) ∧ P.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) :=
  Iff.rfl

/-- Predicate stating that trail `P` starts at vertex `v`. -/
def IsTrailStart (P : List E) (v : V) : Prop :=
  ∃ e, P.head? = some e ∧ G.src e = v

/-- Characterization of `G.IsTrailStart`. -/
theorem isTrailStart_iff {P : List E} {v : V} :
    G.IsTrailStart P v ↔ ∃ e, P.head? = some e ∧ G.src e = v :=
  Iff.rfl

/-- Predicate stating that trail `P` ends at vertex `v`. -/
def IsTrailEnd (P : List E) (v : V) : Prop :=
  ∃ e, P.getLast? = some e ∧ G.tgt e = v

/-- Characterization of `G.IsTrailEnd`. -/
theorem isTrailEnd_iff {P : List E} {v : V} :
    G.IsTrailEnd P v ↔ ∃ e, P.getLast? = some e ∧ G.tgt e = v :=
  Iff.rfl

/-- A trail `P` is closed if it is nonempty and starts and ends at the same vertex. -/
def IsClosedTrail (P : List E) : Prop :=
  ∃ v, G.IsTrailStart P v ∧ G.IsTrailEnd P v

/-- Characterization of `G.IsClosedTrail`. -/
theorem isClosedTrail_iff {P : List E} :
    G.IsClosedTrail P ↔ ∃ v, G.IsTrailStart P v ∧ G.IsTrailEnd P v :=
  Iff.rfl

/-- A trail `P` is open if it is nonempty and starts and ends at distinct vertices. -/
def IsOpenTrail (P : List E) : Prop :=
  ∃ u v, G.IsTrailStart P u ∧ G.IsTrailEnd P v ∧ u ≠ v

/-- Characterization of `G.IsOpenTrail`. -/
theorem isOpenTrail_iff {P : List E} :
    G.IsOpenTrail P ↔ ∃ u v, G.IsTrailStart P u ∧ G.IsTrailEnd P v ∧ u ≠ v :=
  Iff.rfl

/-- Every nonempty list has start and end vertices. -/
theorem exists_start_end_of_ne_nil {P : List E} (hP : P ≠ []) :
    ∃ u v, G.IsTrailStart P u ∧ G.IsTrailEnd P v :=
  ⟨G.src (P.head hP), G.tgt (P.getLast hP),
    ⟨P.head hP, List.head?_eq_some_head hP, rfl⟩,
    ⟨P.getLast hP, List.getLast?_eq_some_getLast hP, rfl⟩⟩

/-- Start vertex of a trail is unique. -/
theorem trailStart_unique {P : List E} {u v : V}
    (hu : G.IsTrailStart P u) (hv : G.IsTrailStart P v) : u = v := by
  obtain ⟨e₁, h₁, rfl⟩ := hu
  obtain ⟨e₂, h₂, rfl⟩ := hv
  rw [h₁] at h₂
  cases h₂
  rfl

/-- End vertex of a trail is unique. -/
theorem trailEnd_unique {P : List E} {u v : V}
    (hu : G.IsTrailEnd P u) (hv : G.IsTrailEnd P v) : u = v := by
  obtain ⟨e₁, h₁, rfl⟩ := hu
  obtain ⟨e₂, h₂, rfl⟩ := hv
  rw [h₁] at h₂
  cases h₂
  rfl

/-- Every nonempty trail is open iff it is not closed. -/
theorem isOpenTrail_iff_not_isClosedTrail {P : List E} (hP : P ≠ []) :
    G.IsOpenTrail P ↔ ¬ G.IsClosedTrail P := by
  obtain ⟨u, v, hu, hv⟩ := G.exists_start_end_of_ne_nil hP
  constructor
  · rintro ⟨u', v', hu', hv', hne⟩ ⟨w, hwu, hwv⟩
    exact hne ((G.trailStart_unique hu' hwu).trans (G.trailEnd_unique hwv hv'))
  · intro hnot
    refine ⟨u, v, hu, hv, fun huv ↦ hnot ⟨u, hu, huv ▸ hv⟩⟩

/-- A single edge `e ∈ G.edges` forms a trail `[e]`. -/
theorem isTrail_singleton {e : E} (he : e ∈ G.edges) : G.IsTrail [e] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton e,
    fun _ h ↦ (List.mem_singleton.mp h) ▸ he, List.isChain_singleton e⟩

/-- Appending two edge-disjoint trails that share their meeting vertex yields a trail. -/
theorem isTrail_append {P Q : List E} {v : V} (hP : G.IsTrail P) (hQ : G.IsTrail Q)
    (hdisj : P.Disjoint Q) (hend : G.IsTrailEnd P v) (hstart : G.IsTrailStart Q v) :
    G.IsTrail (P ++ Q) := by
  obtain ⟨hPne, hPnd, hPmem, hPch⟩ := hP
  obtain ⟨_, hQnd, hQmem, hQch⟩ := hQ
  obtain ⟨e₁, he₁, htv⟩ := hend
  obtain ⟨e₂, he₂, hsv⟩ := hstart
  refine ⟨List.append_ne_nil_of_left_ne_nil hPne Q,
    List.nodup_append.mpr ⟨hPnd, hQnd, fun a ha b hb h ↦ hdisj ha (h ▸ hb)⟩,
    fun e he ↦ (List.mem_append.mp he).elim (hPmem e) (hQmem e), ?_⟩
  rw [List.isChain_append]
  refine ⟨hPch, hQch, fun a ha b hb ↦ ?_⟩
  rw [he₁, Option.mem_some_iff] at ha; rw [he₂, Option.mem_some_iff] at hb
  subst ha; subst hb
  exact htv.trans hsv.symm

/-- Start vertex of an appended trail `P ++ Q` (for `P ≠ []`) is the start vertex of `P`. -/
theorem isTrailStart_append {P Q : List E} {v : V} (hP : P ≠ []) (h : G.IsTrailStart P v) :
    G.IsTrailStart (P ++ Q) v := by
  obtain ⟨e, he, hsrc⟩ := h
  exact ⟨e, by rwa [List.head?_append_of_ne_nil _ hP], hsrc⟩

/-- End vertex of an appended trail `P ++ Q` (for `Q ≠ []`) is the end vertex of `Q`. -/
theorem isTrailEnd_append {P Q : List E} {v : V} (hQ : Q ≠ []) (h : G.IsTrailEnd Q v) :
    G.IsTrailEnd (P ++ Q) v := by
  obtain ⟨e, he, htgt⟩ := h
  exact ⟨e, by rwa [List.getLast?_append_of_ne_nil _ hQ], htgt⟩

/-- Every edge of a trail lies in the same weak component of `G`. -/
theorem weakReach_of_mem_isTrail {P : List E} (hP : G.IsTrail P) {e₁ e₂ : E}
    (h₁ : e₁ ∈ P) (h₂ : e₂ ∈ P) : G.WeakReach (G.src e₁) (G.src e₂) := by
  obtain ⟨_, _, hmem, hchain⟩ := hP
  have haux : ∀ (L : List E), (∀ e ∈ L, e ∈ G.edges) →
      L.IsChain (fun a b ↦ G.tgt a = G.src b) →
      ∀ a ∈ L, ∀ b ∈ L, G.WeakReach (G.src a) (G.src b) := by
    intro L
    induction L with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
      intro hL hc a ha b hb
      have hxG : x ∈ G.edges := hL x List.mem_cons_self
      have hxs : ∀ y ∈ xs, G.WeakReach (G.src x) (G.src y) := by
        cases xs with
        | nil => intro _ h; cases h
        | cons y ys =>
          have hxy : G.tgt x = G.src y := (List.isChain_cons_cons.mp hc).1
          have hc' : (y :: ys).IsChain (fun a b ↦ G.tgt a = G.src b) :=
            (List.isChain_cons_cons.mp hc).2
          have hL' : ∀ e ∈ y :: ys, e ∈ G.edges := fun e he ↦ hL e (List.mem_cons_of_mem x he)
          intro z hz
          have h1 : G.WeakReach (G.src x) (G.src y) := hxy ▸ G.weakReach_src_tgt hxG
          exact G.weakReach_trans h1 (ih hL' hc' y List.mem_cons_self z hz)
      have ha' : G.WeakReach (G.src x) (G.src a) := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact G.weakReach_refl _
        · exact hxs a ha
      have hb' : G.WeakReach (G.src x) (G.src b) := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact G.weakReach_refl _
        · exact hxs b hb
      exact G.weakReach_trans (G.weakReach_symm ha') hb'
  exact haux P hmem hchain e₁ h₁ e₂ h₂

/-- A trail cover of `G`: a finite set of pairwise edge-disjoint trails covering `G.edges`. -/
def IsTrailCover (C : Finset (List E)) : Prop :=
  (∀ P ∈ C, G.IsTrail P) ∧
  (∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → P.Disjoint Q) ∧
  (∀ e ∈ G.edges, ∃ P ∈ C, e ∈ P)

/-- Characterization of `G.IsTrailCover`. -/
theorem isTrailCover_iff {C : Finset (List E)} :
    G.IsTrailCover C ↔
      (∀ P ∈ C, G.IsTrail P) ∧
      (∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → P.Disjoint Q) ∧
      (∀ e ∈ G.edges, ∃ P ∈ C, e ∈ P) :=
  Iff.rfl

/-- A maximal (non-concatenatable) trail cover of `G`: no two distinct trails can be joined. -/
def IsMaximalTrailCover (C : Finset (List E)) : Prop :=
  G.IsTrailCover C ∧
  ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → ∀ v, G.IsTrailEnd P v → ¬ G.IsTrailStart Q v

/-- Characterization of `G.IsMaximalTrailCover`. -/
theorem isMaximalTrailCover_iff {C : Finset (List E)} :
    G.IsMaximalTrailCover C ↔
      G.IsTrailCover C ∧
      ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → ∀ v, G.IsTrailEnd P v → ¬ G.IsTrailStart Q v :=
  Iff.rfl

/-- Every finite directed multigraph has a trivial trail cover of size `|E(G)|`. -/
theorem exists_isTrailCover : ∃ C : Finset (List E), G.IsTrailCover C ∧ C.card = G.edges.card := by
  classical
  refine ⟨G.edges.image (fun e ↦ [e]), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
    exact G.isTrail_singleton he
  · intro P hP Q hQ hPQ
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hQ
    have hne : e₁ ≠ e₂ := fun h ↦ hPQ (congrArg (fun x ↦ [x]) h)
    rw [List.disjoint_left]
    intro e he1 he2
    exact hne ((List.mem_singleton.mp he1).symm.trans (List.mem_singleton.mp he2))
  · intro e he
    exact ⟨[e], Finset.mem_image_of_mem _ he, List.mem_singleton_self e⟩
  · exact Finset.card_image_of_injective _ (fun _ _ h ↦ List.singleton_injective h)

/-- Minimum size `τ(G)` of a trail cover of `G`. -/
noncomputable def trailCoverNum : ℕ :=
  sInf { n : ℕ | ∃ C : Finset (List E), G.IsTrailCover C ∧ C.card = n }

/-- Existence of a minimum trail cover achieving `G.trailCoverNum`. -/
theorem exists_isTrailCover_min :
    ∃ C : Finset (List E), G.IsTrailCover C ∧ C.card = G.trailCoverNum := by
  obtain ⟨C₀, hC₀, hcard⟩ := G.exists_isTrailCover
  exact Nat.sInf_mem
    (s := { n : ℕ | ∃ C : Finset (List E), G.IsTrailCover C ∧ C.card = n })
    ⟨G.edges.card, C₀, hC₀, hcard⟩

/-- Any trail cover has cardinality at least `τ(G)`. -/
theorem trailCoverNum_le_card {C : Finset (List E)} (hC : G.IsTrailCover C) :
    G.trailCoverNum ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- If `G.edges` is nonempty, `1 ≤ τ(G)`. -/
theorem one_le_trailCoverNum (hne : G.edges.Nonempty) : 1 ≤ G.trailCoverNum := by
  obtain ⟨C, hC, hcard⟩ := G.exists_isTrailCover_min
  obtain ⟨e, he⟩ := hne
  obtain ⟨P, hP, _⟩ := hC.2.2 e he
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨P, hP⟩

/-- The finset of open trails in `C`. -/
noncomputable def openTrails (C : Finset (List E)) : Finset (List E) := by
  classical
  exact C.filter G.IsOpenTrail

/-- Membership in `G.openTrails C`. -/
theorem mem_openTrails_iff {C : Finset (List E)} {P : List E} :
    P ∈ G.openTrails C ↔ P ∈ C ∧ G.IsOpenTrail P := by
  classical
  simp [openTrails]

/-- The finset of open trails in `C` starting at vertex `v`. -/
noncomputable def openTrailsStart (C : Finset (List E)) (v : V) : Finset (List E) := by
  classical
  exact C.filter fun P ↦ G.IsOpenTrail P ∧ G.IsTrailStart P v

/-- Membership in `G.openTrailsStart C v`. -/
theorem mem_openTrailsStart_iff {C : Finset (List E)} {v : V} {P : List E} :
    P ∈ G.openTrailsStart C v ↔ P ∈ C ∧ G.IsOpenTrail P ∧ G.IsTrailStart P v := by
  classical
  simp [openTrailsStart]

/-- The finset of open trails in `C` ending at vertex `v`. -/
noncomputable def openTrailsEnd (C : Finset (List E)) (v : V) : Finset (List E) := by
  classical
  exact C.filter fun P ↦ G.IsOpenTrail P ∧ G.IsTrailEnd P v

/-- Membership in `G.openTrailsEnd C v`. -/
theorem mem_openTrailsEnd_iff {C : Finset (List E)} {v : V} {P : List E} :
    P ∈ G.openTrailsEnd C v ↔ P ∈ C ∧ G.IsOpenTrail P ∧ G.IsTrailEnd P v := by
  classical
  simp [openTrailsEnd]

/-- Telescoping degree identity along any directed chain `P` of edges:
`(out-count in P at v) - (in-count in P at v) = [starts at v] - [ends at v]`. -/
theorem trail_degree_balance [DecidableEq V] {P : List E} (hP : P ≠ [])
    (hchain : P.IsChain (fun a b ↦ G.tgt a = G.src b)) (v : V) :
    ((P.countP fun e ↦ decide (G.src e = v)) : ℤ) -
      ((P.countP fun e ↦ decide (G.tgt e = v)) : ℤ) =
    (if G.src (P.head hP) = v then (1 : ℤ) else 0) -
      (if G.tgt (P.getLast hP) = v then (1 : ℤ) else 0) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.countP_cons, List.countP_nil, List.head_cons, List.getLast_singleton]
      by_cases h1 : G.src a = v <;> by_cases h2 : G.tgt a = v <;> simp [h1, h2]
    | cons b bs =>
      have hab : G.tgt a = G.src b := (List.isChain_cons_cons.mp hchain).1
      have hc' : (b :: bs).IsChain (fun x y ↦ G.tgt x = G.src y) :=
        (List.isChain_cons_cons.mp hchain).2
      have hih := ih (List.cons_ne_nil b bs) hc'
      have hget : (a :: b :: bs).getLast (List.cons_ne_nil _ _) =
          (b :: bs).getLast (List.cons_ne_nil _ _) := rfl
      simp only [List.countP_cons, List.head_cons, hget] at hih ⊢
      by_cases h1 : G.src a = v <;> by_cases h2 : G.tgt a = v <;>
        by_cases h3 : G.tgt ((b :: bs).getLast (List.cons_ne_nil _ _)) = v <;>
        simp [h1, h2, h3, ← hab] at hih ⊢ <;> omega

/-- For any trail cover `C` of `G` and any vertex `v`, `deg⁺(v) - deg⁻(v)` equals the number of
open trails in `C` starting at `v` minus the number of open trails in `C` ending at `v`. -/
theorem outDeg_sub_inDeg_eq_open_start_sub_end {C : Finset (List E)} (hC : G.IsTrailCover C)
    (v : V) :
    (G.outDeg v : ℤ) - (G.inDeg v : ℤ) =
      ((G.openTrailsStart C v).card : ℤ) - ((G.openTrailsEnd C v).card : ℤ) := by
  classical
  have hpart : G.edges = C.biUnion List.toFinset := by
    ext e
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨fun he ↦ hC.2.2 e he, fun ⟨P, hP, heP⟩ ↦ (hC.1 P hP).2.2.1 e heP⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (List E)) List.toFinset := by
    intro P hP Q hQ hPQ
    exact Finset.disjoint_left.mpr fun e heP heQ ↦
      List.disjoint_left.mp (hC.2.1 P hP Q hQ hPQ)
        (List.mem_toFinset.mp heP) (List.mem_toFinset.mp heQ)
  have hout : G.outDeg v = ∑ P ∈ C, P.countP (fun e ↦ decide (G.src e = v)) := by
    rw [G.outDeg_eq_card_filter, hpart, Finset.filter_biUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro P hP
      have hnd := (hC.1 P hP).2.1
      rw [List.countP_eq_length_filter]
      have hfin : (P.toFinset.filter fun e ↦ G.src e = v) =
          (P.filter fun e ↦ decide (G.src e = v)).toFinset := by ext e; simp
      rw [hfin, List.toFinset_card_of_nodup (hnd.filter _)]
    · intro P hP Q hQ hPQ
      exact (hdisj hP hQ hPQ).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hin : G.inDeg v = ∑ P ∈ C, P.countP (fun e ↦ decide (G.tgt e = v)) := by
    rw [G.inDeg_eq_card_filter, hpart, Finset.filter_biUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro P hP
      have hnd := (hC.1 P hP).2.1
      rw [List.countP_eq_length_filter]
      have hfin : (P.toFinset.filter fun e ↦ G.tgt e = v) =
          (P.filter fun e ↦ decide (G.tgt e = v)).toFinset := by ext e; simp
      rw [hfin, List.toFinset_card_of_nodup (hnd.filter _)]
    · intro P hP Q hQ hPQ
      exact (hdisj hP hQ hPQ).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hout, hin, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ P ∈ C,
      ((P.countP fun e ↦ decide (G.src e = v) : ℕ) : ℤ) -
        ((P.countP fun e ↦ decide (G.tgt e = v) : ℕ) : ℤ) =
      (if P ∈ G.openTrailsStart C v then (1 : ℤ) else 0) -
        (if P ∈ G.openTrailsEnd C v then (1 : ℤ) else 0) := by
    intro P hP
    have htr := hC.1 P hP
    rw [G.trail_degree_balance htr.1 htr.2.2.2 v]
    have hst : G.IsTrailStart P (G.src (P.head htr.1)) :=
      ⟨P.head htr.1, List.head?_eq_some_head htr.1, rfl⟩
    have hen : G.IsTrailEnd P (G.tgt (P.getLast htr.1)) :=
      ⟨P.getLast htr.1, List.getLast?_eq_some_getLast htr.1, rfl⟩
    simp only [mem_openTrailsStart_iff, mem_openTrailsEnd_iff, hP, true_and]
    by_cases heq : G.src (P.head htr.1) = G.tgt (P.getLast htr.1)
    · have hnot : ¬ G.IsOpenTrail P := by
        rw [G.isOpenTrail_iff_not_isClosedTrail htr.1]
        push Not
        exact ⟨G.src (P.head htr.1), hst, heq ▸ hen⟩
      simp [heq, hnot]
    · have hopen : G.IsOpenTrail P := ⟨_, _, hst, hen, heq⟩
      have hst_iff : G.IsTrailStart P v ↔ G.src (P.head htr.1) = v :=
        ⟨fun h ↦ G.trailStart_unique hst h, fun h ↦ h ▸ hst⟩
      have hen_iff : G.IsTrailEnd P v ↔ G.tgt (P.getLast htr.1) = v :=
        ⟨fun h ↦ G.trailEnd_unique hen h, fun h ↦ h ▸ hen⟩
      simp [hopen, hst_iff, hen_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hs1 : ∑ P ∈ C, (if P ∈ G.openTrailsStart C v then (1 : ℤ) else 0) =
      ((G.openTrailsStart C v).card : ℤ) := by
    rw [← Finset.sum_filter]
    have hsub : C.filter (fun P ↦ P ∈ G.openTrailsStart C v) = G.openTrailsStart C v := by
      ext P; simp [mem_openTrailsStart_iff]
    rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs2 : ∑ P ∈ C, (if P ∈ G.openTrailsEnd C v then (1 : ℤ) else 0) =
      ((G.openTrailsEnd C v).card : ℤ) := by
    rw [← Finset.sum_filter]
    have hsub : C.filter (fun P ↦ P ∈ G.openTrailsEnd C v) = G.openTrailsEnd C v := by
      ext P; simp [mem_openTrailsEnd_iff]
    rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hs1, hs2]

/-- For any trail cover `C` of `G`, the number of open trails in `C` is at least
`G.posImbalance`. -/
theorem posImbalance_le_card_openTrails {C : Finset (List E)} (hC : G.IsTrailCover C) :
    G.posImbalance ≤ (G.openTrails C).card := by
  classical
  have hle : ∀ v ∈ G.vertices, G.outDeg v - G.inDeg v ≤ (G.openTrailsStart C v).card := by
    intro v _
    have hbal := G.outDeg_sub_inDeg_eq_open_start_sub_end hC v
    omega
  calc G.posImbalance
      = ∑ v ∈ G.vertices, (G.outDeg v - G.inDeg v) := rfl
    _ ≤ ∑ v ∈ G.vertices, (G.openTrailsStart C v).card := Finset.sum_le_sum hle
    _ = (G.vertices.biUnion (G.openTrailsStart C)).card := by
        rw [Finset.card_biUnion]
        intro u _ v _ huv
        exact Finset.disjoint_left.mpr fun P hPu hPv ↦
          huv (G.trailStart_unique (G.mem_openTrailsStart_iff.mp hPu).2.2
            (G.mem_openTrailsStart_iff.mp hPv).2.2)
    _ ≤ (G.openTrails C).card := by
        apply Finset.card_le_card
        intro P hP
        obtain ⟨v, _, hPv⟩ := Finset.mem_biUnion.mp hP
        have h := G.mem_openTrailsStart_iff.mp hPv
        exact G.mem_openTrails_iff.mpr ⟨h.1, h.2.1⟩

/-- For any maximal (non-concatenatable) trail cover `C` of `G`, the number of open trails in `C`
equals `G.posImbalance` exactly. -/
theorem card_openTrails_eq_posImbalance_of_maximal {C : Finset (List E)}
    (hC : G.IsMaximalTrailCover C) :
    (G.openTrails C).card = G.posImbalance := by
  classical
  have hzero : ∀ v, (G.openTrailsStart C v).card = 0 ∨ (G.openTrailsEnd C v).card = 0 := by
    intro v
    by_contra h
    push Not at h
    obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨P, hP⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
    obtain ⟨hQC, hQopen, hQstart⟩ := G.mem_openTrailsStart_iff.mp hQ
    obtain ⟨hPC, hPopen, hPend⟩ := G.mem_openTrailsEnd_iff.mp hP
    have hPQ : P ≠ Q := by
      rintro rfl
      have hne := (hC.1.1 P hPC).1
      exact (G.isOpenTrail_iff_not_isClosedTrail hne).mp hPopen ⟨v, hQstart, hPend⟩
    exact hC.2 P hPC Q hQC hPQ v hPend hQstart
  have heq : ∀ v ∈ G.vertices, (G.openTrailsStart C v).card = G.outDeg v - G.inDeg v := by
    intro v _
    have hbal := G.outDeg_sub_inDeg_eq_open_start_sub_end hC.1 v
    rcases hzero v with h1 | h2 <;> omega
  have hcov : G.openTrails C = G.vertices.biUnion (G.openTrailsStart C) := by
    ext P
    simp only [mem_openTrails_iff, Finset.mem_biUnion, mem_openTrailsStart_iff]
    constructor
    · rintro ⟨hPC, hPopen⟩
      have ⟨u, _, hu, _, _⟩ := hPopen
      obtain ⟨e, he, rfl⟩ := hu
      have heG : e ∈ G.edges := (hC.1.1 P hPC).2.2.1 e (List.mem_of_head? he)
      exact ⟨G.src e, G.src_mem_vertices heG, hPC, hPopen, ⟨e, he, rfl⟩⟩
    · rintro ⟨_, _, hPC, hPopen, _⟩
      exact ⟨hPC, hPopen⟩
  rw [hcov, Finset.card_biUnion]
  · unfold posImbalance
    exact Finset.sum_congr rfl heq
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun P hPu hPv ↦
      huv (G.trailStart_unique (G.mem_openTrailsStart_iff.mp hPu).2.2
        (G.mem_openTrailsStart_iff.mp hPv).2.2)

/-- Lower bound: `G.posImbalance ≤ G.trailCoverNum`. -/
theorem posImbalance_le_trailCoverNum : G.posImbalance ≤ G.trailCoverNum := by
  obtain ⟨C, hC, hcard⟩ := G.exists_isTrailCover_min
  calc G.posImbalance
      ≤ (G.openTrails C).card := G.posImbalance_le_card_openTrails hC
    _ ≤ C.card := Finset.card_le_card fun P hP ↦ (G.mem_openTrails_iff.mp hP).1
    _ = G.trailCoverNum := hcard

end Trails

/-! ### Directed Hierholzer theorem and Euler tours -/

section Euler

variable {V E : Type*}

/-- Splicing a closed trail `T₂` into a trail `T₁` at a shared vertex produces a longer trail with
the same start and end vertices and edge set equal to `T₁ ∪ T₂`. -/
theorem splice_closedTrail (G : FinMultidigraph V E) {T₁ T₂ : List E}
    (hT₁ : G.IsTrail T₁) (hT₂ : G.IsTrail T₂) (hclosed : G.IsClosedTrail T₂)
    (hdisj : T₁.Disjoint T₂) {v : V}
    (hv₂ : G.IsTrailStart T₂ v)
    (hv₁ : G.IsTrailStart T₁ v ∨ ∃ e ∈ T₁, G.tgt e = v) :
    ∃ T : List E, G.IsTrail T ∧ T.length = T₁.length + T₂.length ∧
      (∀ e, e ∈ T ↔ e ∈ T₁ ∨ e ∈ T₂) ∧
      (∀ u, G.IsTrailStart T u ↔ G.IsTrailStart T₁ u) ∧
      (∀ w, G.IsTrailEnd T w ↔ G.IsTrailEnd T₁ w) := by
  obtain ⟨e₂s, he₂s, hv₂s⟩ := hv₂
  obtain ⟨v', hv₂s', hv₂e⟩ := hclosed
  have hvv' : v = v' := G.trailStart_unique ⟨e₂s, he₂s, hv₂s⟩ hv₂s'
  subst hvv'
  obtain ⟨e₂e, he₂e, hv₂e_eq⟩ := hv₂e
  rcases hv₁ with ⟨e₁s, he₁s, hv₁s⟩ | ⟨e, heT₁, hev⟩
  · -- Prepend `T₂` before `T₁`
    refine ⟨T₂ ++ T₁, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact List.append_ne_nil_of_left_ne_nil hT₂.1 _
    · exact List.nodup_append.mpr ⟨hT₂.2.1, hT₁.2.1, fun x hx y hy hxy ↦
        List.disjoint_left.mp hdisj (hxy ▸ hy) hx⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hT₂.2.2.1 x hx
      · exact hT₁.2.2.1 x hx
    · refine List.IsChain.append hT₂.2.2.2 hT₁.2.2.2 ?_
      intro x hx y hy
      rw [Option.mem_def, he₂e] at hx
      rw [Option.mem_def, he₁s] at hy
      cases hx; cases hy
      exact hv₂e_eq.trans hv₁s.symm
    · rw [List.length_append, Nat.add_comm]
    · intro x; rw [List.mem_append]; tauto
    · intro u
      simp only [IsTrailStart, List.head?_append, he₂s]
      constructor
      · rintro ⟨x, hx, rfl⟩
        cases hx
        exact ⟨e₁s, he₁s, hv₁s.trans hv₂s.symm⟩
      · rintro ⟨x, hx, rfl⟩
        rw [he₁s] at hx
        cases hx
        exact ⟨e₂s, rfl, hv₂s.trans hv₁s.symm⟩
    · intro w
      simp only [IsTrailEnd, List.getLast?_append_of_ne_nil _ hT₁.1]
  · -- Split `T₁ = A ++ e :: B` and form `(A ++ [e]) ++ T₂ ++ B`
    obtain ⟨A, B, hAB⟩ := List.append_of_mem heT₁
    have hsplit : T₁ = (A ++ [e]) ++ B := by simpa [List.append_assoc] using hAB
    have hA_ne : A ++ [e] ≠ [] := by simp
    have hT1_chain := hT₁.2.2.2
    rw [hsplit] at hT1_chain
    have hchain_A : (A ++ [e]).IsChain (fun a b ↦ G.tgt a = G.src b) := hT1_chain.left_of_append
    have hchain_B : B.IsChain (fun a b ↦ G.tgt a = G.src b) := hT1_chain.right_of_append
    refine ⟨(A ++ [e]) ++ T₂ ++ B, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp
    · have hnd1 : ((A ++ [e]) ++ B).Nodup := hsplit ▸ hT₁.2.1
      rw [List.nodup_append] at hnd1
      have hdisj_AB : ∀ x ∈ A ++ [e], ∀ y ∈ B, x ≠ y := hnd1.2.2
      have hdisj_A2 : ∀ x ∈ A ++ [e], ∀ y ∈ T₂, x ≠ y := fun x hx y hy hxy ↦
        List.disjoint_left.mp hdisj (by rw [hsplit]; exact List.mem_append_left _ hx) (hxy ▸ hy)
      have hdisj_2B : ∀ x ∈ T₂, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy ↦
        List.disjoint_left.mp hdisj (by rw [hsplit]; exact List.mem_append_right _ hy) (hxy ▸ hx)
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hnd1.1, hT₂.2.1, hdisj_A2⟩, hnd1.2.1, ?_⟩
      intro x hx y hy
      rcases List.mem_append.mp hx with hx | hx
      · exact hdisj_AB x hx y hy
      · exact hdisj_2B x hx y hy
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_append.mp hx1 with hxA | hxT2
        · exact hT₁.2.2.1 x (by rw [hsplit]; exact List.mem_append_left _ hxA)
        · exact hT₂.2.2.1 x hxT2
      · exact hT₁.2.2.1 x (by rw [hsplit]; exact List.mem_append_right _ hx2)
    · have hAT2 : ((A ++ [e]) ++ T₂).IsChain (fun a b ↦ G.tgt a = G.src b) := by
        refine List.IsChain.append hchain_A hT₂.2.2.2 ?_
        intro x hx y hy
        rw [Option.mem_def, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
        simp only [List.getLast?_singleton] at hx
        rw [Option.mem_def, he₂s] at hy
        cases hx; cases hy
        exact hev.trans hv₂s.symm
      refine List.IsChain.append hAT2 hchain_B ?_
      intro x hx y hy
      rw [Option.mem_def, List.getLast?_append_of_ne_nil _ hT₂.1, he₂e] at hx
      cases hx
      have hbridge : G.tgt e = G.src y := by
        cases B with
        | nil => cases hy
        | cons b bs =>
          rw [Option.mem_def, List.head?_cons] at hy
          cases hy
          have hc := hT₁.2.2.2
          rw [hAB] at hc
          exact (List.isChain_cons_cons.mp hc.right_of_append).1
      exact hv₂e_eq.trans (hev.symm.trans hbridge)
    · have hlen1 : T₁.length = (A ++ [e]).length + B.length := by rw [hsplit, List.length_append]
      rw [List.length_append, List.length_append]
      omega
    · intro x
      have hx1 : x ∈ T₁ ↔ x ∈ A ++ [e] ∨ x ∈ B := by rw [hsplit, List.mem_append]
      simp only [List.mem_append, hx1]
      tauto
    · intro u
      have hhd : ((A ++ [e]) ++ T₂ ++ B).head? = T₁.head? := by
        rw [List.append_assoc, List.head?_append_of_ne_nil (A ++ [e]) hA_ne,
          hsplit, List.head?_append_of_ne_nil (A ++ [e]) hA_ne]
      simp only [IsTrailStart, hhd]
    · intro w
      cases B with
      | nil =>
        have hT1e : T₁.getLast? = some e := by
          rw [hsplit, List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp
        simp only [IsTrailEnd, List.append_nil, List.getLast?_append_of_ne_nil _ hT₂.1, he₂e, hT1e]
        constructor
        · rintro ⟨x, hx, rfl⟩
          cases hx
          exact ⟨e, rfl, hev.trans hv₂e_eq.symm⟩
        · rintro ⟨x, hx, rfl⟩
          cases hx
          exact ⟨e₂e, rfl, hv₂e_eq.trans hev.symm⟩
      | cons b bs =>
        have hBne : b :: bs ≠ [] := List.cons_ne_nil _ _
        simp only [IsTrailEnd, List.getLast?_append_of_ne_nil _ hBne,
          show T₁.getLast? = (b :: bs).getLast? by
            rw [hsplit, List.getLast?_append_of_ne_nil _ hBne]]

/-- Removing the edges of a closed trail from a balanced multigraph leaves a balanced multigraph. -/
theorem isBalanced_sdiff_closedTrail [DecidableEq E] (G : FinMultidigraph V E)
    (hbal : G.IsBalanced) {T : List E} (hT : G.IsTrail T) (hclosed : G.IsClosedTrail T) :
    (G.restrict (G.edges \ T.toFinset)).IsBalanced := by
  classical
  intro v
  have hsub : T.toFinset ⊆ G.edges := fun e he ↦ hT.2.2.1 e (List.mem_toFinset.mp he)
  have hT_bal : (T.countP fun e ↦ decide (G.src e = v)) =
      (T.countP fun e ↦ decide (G.tgt e = v)) := by
    have h := G.trail_degree_balance hT.1 hT.2.2.2 v
    obtain ⟨w, hws, hwe⟩ := hclosed
    have hst : G.src (T.head hT.1) = w :=
      G.trailStart_unique ⟨T.head hT.1, List.head?_eq_some_head hT.1, rfl⟩ hws
    have hen : G.tgt (T.getLast hT.1) = w :=
      G.trailEnd_unique ⟨T.getLast hT.1, List.getLast?_eq_some_getLast hT.1, rfl⟩ hwe
    rw [hst, hen, sub_self] at h
    omega
  have hout_T : (T.toFinset.filter fun e ↦ G.src e = v).card =
      T.countP (fun e ↦ decide (G.src e = v)) := by
    rw [List.countP_eq_length_filter]
    have hfin : (T.toFinset.filter fun e ↦ G.src e = v) =
        (T.filter fun e ↦ decide (G.src e = v)).toFinset := by ext e; simp
    rw [hfin, List.toFinset_card_of_nodup (hT.2.1.filter _)]
  have hin_T : (T.toFinset.filter fun e ↦ G.tgt e = v).card =
      T.countP (fun e ↦ decide (G.tgt e = v)) := by
    rw [List.countP_eq_length_filter]
    have hfin : (T.toFinset.filter fun e ↦ G.tgt e = v) =
        (T.filter fun e ↦ decide (G.tgt e = v)).toFinset := by ext e; simp
    rw [hfin, List.toFinset_card_of_nodup (hT.2.1.filter _)]
  have hfilt_sdiff : ∀ (p : E → Prop) [DecidablePred p],
      (G.edges \ T.toFinset).filter p = (G.edges.filter p) \ (T.toFinset.filter p) := by
    intro p _; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [(G.restrict _).outDeg_eq_card_filter, (G.restrict _).inDeg_eq_card_filter]
  simp only [restrict_edges, restrict_src, restrict_tgt]
  rw [hfilt_sdiff, hfilt_sdiff,
    Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub),
    Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub)]
  have hv := hbal v
  rw [G.outDeg_eq_card_filter, G.inDeg_eq_card_filter] at hv
  rw [hout_T, hin_T, hT_bal, hv]

/-- In any balanced finite directed multigraph, every edge starts a closed trail. -/
theorem exists_closedTrail_of_mem (G : FinMultidigraph V E) (hbal : G.IsBalanced)
    {e₀ : E} (he₀ : e₀ ∈ G.edges) :
    ∃ T : List E, G.IsTrail T ∧ G.IsClosedTrail T ∧ T.head? = some e₀ := by
  classical
  let S : Set ℕ := { k : ℕ | ∃ T : List E, G.IsTrail T ∧ T.head? = some e₀ ∧ T.length = k }
  have hS_bdd : ∀ k ∈ S, k ≤ G.edges.card := by
    rintro k ⟨T, hT, _, rfl⟩
    rw [← List.toFinset_card_of_nodup hT.2.1]
    exact Finset.card_le_card fun e he ↦ hT.2.2.1 e (List.mem_toFinset.mp he)
  let F : Finset ℕ := (Finset.range (G.edges.card + 1)).filter fun k ↦ k ∈ S
  have hF_ne : F.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ?_, [e₀], G.isTrail_singleton he₀, rfl, rfl⟩⟩
    have := Finset.card_pos.mpr ⟨e₀, he₀⟩
    omega
  let m := F.max' hF_ne
  obtain ⟨T, hT, hhead, hlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem F hF_ne)).2
  refine ⟨T, hT, ?_, hhead⟩
  by_contra hnot
  set u := G.src (T.head hT.1)
  set v := G.tgt (T.getLast hT.1)
  have huv : u ≠ v := fun h ↦ hnot ⟨u,
    ⟨T.head hT.1, List.head?_eq_some_head hT.1, rfl⟩,
    ⟨T.getLast hT.1, List.getLast?_eq_some_getLast hT.1, h.symm⟩⟩
  have hbal_T := G.trail_degree_balance hT.1 hT.2.2.2 v
  have hcount_lt : (T.countP fun e ↦ decide (G.src e = v)) <
      (T.countP fun e ↦ decide (G.tgt e = v)) := by
    have h1 : G.src (T.head hT.1) ≠ v := huv
    have h2 : G.tgt (T.getLast hT.1) = v := rfl
    simp only [h1, h2, ↓reduceIte] at hbal_T
    omega
  have hsub : T.toFinset ⊆ G.edges := fun e he ↦ hT.2.2.1 e (List.mem_toFinset.mp he)
  have hout_T : (T.toFinset.filter fun e ↦ G.src e = v).card =
      T.countP (fun e ↦ decide (G.src e = v)) := by
    rw [List.countP_eq_length_filter]
    have hfin : (T.toFinset.filter fun e ↦ G.src e = v) =
        (T.filter fun e ↦ decide (G.src e = v)).toFinset := by ext e; simp
    rw [hfin, List.toFinset_card_of_nodup (hT.2.1.filter _)]
  have hin_T : (T.toFinset.filter fun e ↦ G.tgt e = v).card =
      T.countP (fun e ↦ decide (G.tgt e = v)) := by
    rw [List.countP_eq_length_filter]
    have hfin : (T.toFinset.filter fun e ↦ G.tgt e = v) =
        (T.filter fun e ↦ decide (G.tgt e = v)).toFinset := by ext e; simp
    rw [hfin, List.toFinset_card_of_nodup (hT.2.1.filter _)]
  have hin_le : (T.toFinset.filter fun e ↦ G.tgt e = v).card ≤ G.inDeg v := by
    rw [G.inDeg_eq_card_filter]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hout_lt : (T.toFinset.filter fun e ↦ G.src e = v).card < G.outDeg v := by
    rw [hbal v]
    omega
  have hex : ∃ e' ∈ G.edges, e' ∉ T ∧ G.src e' = v := by
    by_contra hnone
    push Not at hnone
    have hsub' : (G.edges.filter fun e ↦ G.src e = v) ⊆
        (T.toFinset.filter fun e ↦ G.src e = v) := by
      intro e he
      obtain ⟨heG, hsrc⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hsrc⟩
      by_contra hnotT
      exact hnone e heG hnotT hsrc
    have := Finset.card_le_card hsub'
    rw [G.outDeg_eq_card_filter] at hout_lt
    omega
  obtain ⟨e', he'G, he'T, he'src⟩ := hex
  have hT' : G.IsTrail (T ++ [e']) := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hT.2.1, List.nodup_singleton e', fun x hx y hy hxy ↦
        he'T ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hT.2.2.1 x hx
      · exact (List.mem_singleton.mp hx) ▸ he'G
    · refine List.IsChain.append hT.2.2.2 (List.isChain_singleton e') ?_
      intro x hx y hy
      rw [Option.mem_def, List.getLast?_eq_some_getLast hT.1] at hx
      rw [Option.mem_def, List.head?_cons] at hy
      cases hx; cases hy
      exact he'src.symm
  have hhead' : (T ++ [e']).head? = some e₀ := by
    rw [List.head?_append_of_ne_nil T hT.1, hhead]
  have hm1_mem : m + 1 ∈ F := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ?_, T ++ [e'], hT', hhead', by simp [hlen, m]⟩
    have := hS_bdd (m + 1) ⟨T ++ [e'], hT', hhead', by simp [hlen, m]⟩
    omega
  have := Finset.le_max' F (m + 1) hm1_mem
  omega

/-- **Directed Hierholzer Theorem**: Every balanced, weakly connected, nonempty finite directed
multigraph admits an Euler tour (a closed trail visiting every edge exactly once). -/
theorem exists_eulerTour (G : FinMultidigraph V E) (hbal : G.IsBalanced)
    (hconn : G.IsWeaklyConnected) (hne : G.edges.Nonempty) :
    ∃ T : List E, G.IsTrail T ∧ G.IsClosedTrail T ∧ ∀ e ∈ G.edges, e ∈ T := by
  classical
  let S : Set ℕ := { k : ℕ | ∃ T : List E, G.IsTrail T ∧ G.IsClosedTrail T ∧ T.length = k }
  have hS_bdd : ∀ k ∈ S, k ≤ G.edges.card := by
    rintro k ⟨T, hT, _, rfl⟩
    rw [← List.toFinset_card_of_nodup hT.2.1]
    exact Finset.card_le_card fun e he ↦ hT.2.2.1 e (List.mem_toFinset.mp he)
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨T₀, hT₀, hcl₀, _⟩ := G.exists_closedTrail_of_mem hbal he₀
  let F : Finset ℕ := (Finset.range (G.edges.card + 1)).filter fun k ↦ k ∈ S
  have hF_ne : F.Nonempty := by
    refine ⟨T₀.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, T₀, hT₀, hcl₀, rfl⟩⟩
    have := hS_bdd T₀.length ⟨T₀, hT₀, hcl₀, rfl⟩
    omega
  let m := F.max' hF_ne
  obtain ⟨T, hT, hcl, hlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem F hF_ne)).2
  refine ⟨T, hT, hcl, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨e_out, he_outG, he_outT⟩ := hnot
  let VT : Finset V := (G.restrict T.toFinset).vertices
  have hVT_ne : VT.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil T hT.1
    exact ⟨G.src a, (G.restrict T.toFinset).src_mem_vertices (List.mem_toFinset.mpr ha)⟩
  have hex_inc : ∃ e' ∈ G.edges \ T.toFinset, G.src e' ∈ VT ∨ G.tgt e' ∈ VT := by
    by_cases hsrc_in : G.src e_out ∈ VT
    · exact ⟨e_out, Finset.mem_sdiff.mpr ⟨he_outG, by simp [he_outT]⟩, Or.inl hsrc_in⟩
    · obtain ⟨u, hu⟩ := hVT_ne
      have huG : u ∈ G.vertices := by
        obtain ⟨a, ha, ha_eq⟩ := (G.restrict T.toFinset).mem_vertices_iff.mp hu
        exact G.mem_vertices_iff.mpr ⟨a, hT.2.2.1 a (List.mem_toFinset.mp ha), ha_eq⟩
      have hreach : G.WeakReach u (G.src e_out) := hconn.2 u huG (G.src e_out)
        (G.src_mem_vertices he_outG)
      obtain ⟨e', he'G, hcr⟩ := G.exists_edge_crossing_of_weakReach hreach hu hsrc_in
      have he'T : e' ∉ T.toFinset := by
        intro hmem
        rcases hcr with ⟨_, hnt⟩ | ⟨hns, _⟩
        · exact hnt ((G.restrict T.toFinset).tgt_mem_vertices hmem)
        · exact hns ((G.restrict T.toFinset).src_mem_vertices hmem)
      exact ⟨e', Finset.mem_sdiff.mpr ⟨he'G, he'T⟩, hcr.imp And.left And.right⟩
  obtain ⟨e', he'diff, hv_in⟩ := hex_inc
  let G' := G.restrict (G.edges \ T.toFinset)
  have hbal' : G'.IsBalanced := G.isBalanced_sdiff_closedTrail hbal hT hcl
  have hex_out : ∃ v ∈ VT, ∃ e₁ ∈ G'.edges, G.src e₁ = v := by
    rcases hv_in with hs | ht
    · exact ⟨G.src e', hs, e', he'diff, rfl⟩
    · have hin_pos : 0 < G'.inDeg (G.tgt e') := by
        rw [G'.inDeg_eq_card_filter]
        exact Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he'diff, rfl⟩⟩
      have hout_pos : 0 < G'.outDeg (G.tgt e') := by rw [hbal']; exact hin_pos
      rw [G'.outDeg_eq_card_filter] at hout_pos
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hout_pos
      obtain ⟨he₁G', he₁src⟩ := Finset.mem_filter.mp he₁
      exact ⟨G.tgt e', ht, e₁, he₁G', he₁src⟩
  obtain ⟨v, hvVT, e₁, he₁G', he₁src⟩ := hex_out
  obtain ⟨T₂, hT₂', hcl₂', hhead₂⟩ := G'.exists_closedTrail_of_mem hbal' he₁G'
  have hT₂ : G.IsTrail T₂ :=
    ⟨hT₂'.1, hT₂'.2.1, fun e he ↦ (Finset.mem_sdiff.mp (hT₂'.2.2.1 e he)).1, hT₂'.2.2.2⟩
  have hcl₂ : G.IsClosedTrail T₂ := hcl₂'
  have hdisj : T.Disjoint T₂ := by
    rw [List.disjoint_left]
    intro e heT heT₂
    exact (Finset.mem_sdiff.mp (hT₂'.2.2.1 e heT₂)).2 (List.mem_toFinset.mpr heT)
  have hv₂ : G.IsTrailStart T₂ v := ⟨e₁, hhead₂, he₁src⟩
  have hv₁ : G.IsTrailStart T v ∨ ∃ e ∈ T, G.tgt e = v := by
    obtain ⟨a, ha, ha_eq⟩ := (G.restrict T.toFinset).mem_vertices_iff.mp hvVT
    have haT : a ∈ T := List.mem_toFinset.mp ha
    rcases ha_eq with rfl | rfl
    · obtain ⟨A, B, hAB⟩ := List.append_of_mem haT
      cases hA : A.getLast? with
      | none =>
        have hAnil : A = [] := List.getLast?_eq_none_iff.mp hA
        left
        refine ⟨a, ?_, rfl⟩
        rw [hAB, hAnil, List.nil_append, List.head?_cons]
      | some prev =>
        right
        refine ⟨prev, ?_, ?_⟩
        · rw [hAB]
          exact List.mem_append_left _ (List.mem_of_getLast? hA)
        · have hc := hT.2.2.2
          rw [hAB] at hc
          have hAne : A ≠ [] := fun h ↦ by simp [h] at hA
          have hAlast : A.getLast hAne = prev := by
            rw [List.getLast?_eq_some_getLast hAne] at hA
            exact Option.some.inj hA
          have hAsplit : A = A.dropLast ++ [prev] := by
            rw [← hAlast, List.dropLast_append_getLast hAne]
          rw [hAsplit, List.append_assoc, List.singleton_append] at hc
          exact (List.isChain_cons_cons.mp hc.right_of_append).1
    · exact Or.inr ⟨a, haT, rfl⟩
  obtain ⟨Tnew, hTnew, hlen_new, _, hst_new, hen_new⟩ :=
    G.splice_closedTrail hT hT₂ hcl₂ hdisj hv₂ hv₁
  have hcl_new : G.IsClosedTrail Tnew := by
    obtain ⟨w, hws, hwe⟩ := hcl
    exact ⟨w, (hst_new w).mpr hws, (hen_new w).mpr hwe⟩
  have hT2_pos : 0 < T₂.length := List.length_pos_of_ne_nil hT₂.1
  have hmem_new : Tnew.length ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Tnew, hTnew, hcl_new, rfl⟩
    have := hS_bdd Tnew.length ⟨Tnew, hTnew, hcl_new, rfl⟩
    omega
  have := Finset.le_max' F Tnew.length hmem_new
  omega

/-- Bridge connecting `FinMultidigraph` Euler tours to `Cslib.Multidigraph.IsEulerianCircuit`. -/
theorem exists_isEulerianCircuit_of_eulerTour (G : FinMultidigraph V E) {T : List E}
    (hT : G.IsTrail T) (hcl : G.IsClosedTrail T) (hcov : ∀ e ∈ G.edges, e ∈ T) :
    ∃ (e₀ : {e // e ∈ G.edges}) (l : List {e // e ∈ G.edges}),
      l.map Subtype.val = T ∧
      Cslib.Multidigraph.IsEulerianCircuit
        (fun e : {e // e ∈ G.edges} ↦ G.src e.1)
        (fun e : {e // e ∈ G.edges} ↦ G.tgt e.1)
        e₀ l := by
  let e₀ : {e // e ∈ G.edges} := ⟨T.head hT.1, hT.2.2.1 _ (List.head_mem hT.1)⟩
  let l : List {e // e ∈ G.edges} := T.pmap (fun e he ↦ ⟨e, he⟩) hT.2.2.1
  have hmap : l.map Subtype.val = T := by
    simp [l, List.map_pmap]
  refine ⟨e₀, l, hmap, ?_⟩
  obtain ⟨w, hws, hwe⟩ := hcl
  have hst : G.src (T.head hT.1) = w :=
    G.trailStart_unique ⟨T.head hT.1, List.head?_eq_some_head hT.1, rfl⟩ hws
  have hen : G.tgt (T.getLast hT.1) = w :=
    G.trailEnd_unique ⟨T.getLast hT.1, List.getLast?_eq_some_getLast hT.1, rfl⟩ hwe
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h) hT.2.1
  · intro ⟨e, he⟩
    exact List.mem_pmap.mpr ⟨e, hcov e he, rfl⟩
  · cases T with
    | nil => exact absurd rfl hT.1
    | cons a as => rfl
  · have haux : ∀ (L : List E) (hL : ∀ e ∈ L, e ∈ G.edges),
        L.IsChain (fun a b ↦ G.tgt a = G.src b) →
        (L.pmap (fun e he ↦ (⟨e, he⟩ : {e // e ∈ G.edges})) hL).IsChain
          (fun a b ↦ G.tgt a.1 = G.src b.1) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.isChain_nil
      | cons a as ih =>
        intro hL hc
        cases as with
        | nil => exact List.isChain_singleton _
        | cons b bs =>
          rw [List.pmap_cons, List.pmap_cons, List.isChain_cons_cons]
          exact ⟨(List.isChain_cons_cons.mp hc).1,
            ih (fun e he ↦ hL e (List.mem_cons_of_mem a he)) (List.isChain_cons_cons.mp hc).2⟩
    exact haux T hT.2.2.1 hT.2.2.2
  · intro e he
    have hne : l ≠ [] := by
      intro hnil
      rw [hnil] at hmap
      exact hT.1 hmap.symm
    have hlast_val : (l.getLast hne).1 = T.getLast hT.1 := by
      have hgl := List.getLast_map (f := Subtype.val) (l := l) (by rw [hmap]; exact hT.1)
      simpa [hmap] using hgl.symm
    rw [Option.mem_def, List.getLast?_eq_some_getLast hne] at he
    cases he
    rw [hlast_val]
    exact hen.trans hst.symm

end Euler

end FinMultidigraph

end Papers.arxiv_2608_20018
