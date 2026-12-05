module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Beeley, "Lean-Certified Infinite
   Counterexamples to Written on the Wall II Conjecture 194", arXiv:2609.19195,
   https://arxiv.org/abs/2609.19195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Traceability, Neighborhood Independence, and Counterexample Graph Families

This module formalizes the foundational graph-theoretic invariants, conjecture statement, and
parametric counterexample constructions from Cameron Beeley's paper *Lean-Certified Infinite
Counterexamples to Written on the Wall II Conjecture 194* (`arXiv:2609.19195`, version 1.2) in
standard Lean axioms.

For a simple graph $G$, we define traceability (`IsTraceable`, existence of a Hamiltonian path),
the open-neighborhood independence number $\ell_G(v) = \alpha(G[N_G(v)])$ (`neighborIndepNum`),
the average neighborhood independence number $\ell_{\mathrm{avg}}(G)$ (`avgNeighborIndepNum`),
and the universe-polymorphic statement of Written on the Wall II Conjecture 194
(`WowIIConjecture194`), together with its equivalence to the concrete `Fin n` formulation. We
establish general structural evaluation lemmas for `neighborIndepNum` on empty neighborhoods,
clique neighborhoods, disjoint unions of nonadjacent cliques, and complete joins of cliques with
nonempty independent sets.

We then construct the four-parameter counterexample family $F^{(s)}_{m,r,t}$ (`FamilyVertex`,
`familyGraph`), its vertex-partition finsets (`cliquePart`, `indepPart`, `endBlockPart`), its
exact adjacency, neighborhood, cut-neighbor, vertex-degree, and minimum-degree APIs, the
clique-size threshold $M_s(r,t)$ (`thresholdM`), and the principal two-parameter equality
subfamily $G_{s,t} = F^{(s)}_{(s+1)t(t-1)-1,\,t+1,\,t}$ (`equalityCliqueSize`, `EqualityVertex`,
`equalityGraph`).

## Main declarations

* `Papers.arxiv_2609_19195.IsTraceable`: existence of a Hamiltonian path in a simple graph.
* `Papers.arxiv_2609_19195.neighborIndepNum`: independence number of the subgraph induced by the
  open neighborhood of a vertex.
* `Papers.arxiv_2609_19195.avgNeighborIndepNum`: average open-neighborhood independence number
  over all vertices of a finite simple graph.
* `Papers.arxiv_2609_19195.WowIIConjecture194`: Written on the Wall II Conjecture 194.
* `Papers.arxiv_2609_19195.FamilyVertex`, `Papers.arxiv_2609_19195.familyGraph`: vertex type
  and simple graph of the four-parameter family $F^{(s)}_{m,r,t}$.
* `Papers.arxiv_2609_19195.cliquePart`, `Papers.arxiv_2609_19195.indepPart`,
  `Papers.arxiv_2609_19195.endBlockPart`: vertex-partition finsets $C$, $H$, and $B_i$.
* `Papers.arxiv_2609_19195.thresholdM`: threshold $M_s(r,t) = r^2 - 2r + (s(r-2)-1)t$.
* `Papers.arxiv_2609_19195.equalityCliqueSize`, `Papers.arxiv_2609_19195.EqualityVertex`,
  `Papers.arxiv_2609_19195.equalityGraph`: clique size $(s+1)t(t-1)-1$, vertex type, and graph
  $G_{s,t}$ of the two-parameter equality subfamily.

## Source correspondence

Source file: `wowii194-counterexamples-v1.2.tex`
(`arXiv:2609.19195`, manuscript version 1.2):

* Section 1 (Introduction): `IsTraceable`, `neighborIndepNum`, `avgNeighborIndepNum`,
  `WowIIConjecture194`, `wowIIConjecture194_iff_fin`.
* Section 2: `FamilyVertex`,
  `familyGraph`, `cliquePart`, `indepPart`, `endBlockPart`, `adj_endBlockPart_outside`,
  `degree_familyGraph_clique`, `degree_familyGraph_indep_lt`, `degree_familyGraph_indep_ge`,
  `degree_familyGraph_block`, `minDegree_familyGraph`, `thresholdM`, `equalityCliqueSize`,
  `EqualityVertex`, `equalityGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

universe u

namespace Papers.arxiv_2609_19195

/-! ### Traceability of Simple Graphs -/

section Traceable

/-- A simple graph `G` is traceable if it admits a Hamiltonian path, i.e., a walk visiting every
vertex of `G` exactly once. -/
def IsTraceable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

theorem isTraceable_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsTraceable G = ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian :=
  rfl

/-- Logical characterization of `IsTraceable` as existence of a Hamiltonian walk. -/
@[grind =]
theorem isTraceable_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsTraceable G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian :=
  Iff.rfl

/-- A simple graph is traceable if and only if it admits a path whose support contains every
vertex. -/
theorem isTraceable_iff_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsTraceable G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, w ∈ p.support := by
  simp_rw [isTraceable_iff, SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]

/-- Every traceable simple graph is connected. -/
theorem IsTraceable.connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (h : IsTraceable G) : G.Connected := by
  rcases h with ⟨_, _, _, hp⟩
  exact hp.connected

/-- Every finite Hamiltonian graph is traceable. -/
theorem isTraceable_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : G.IsHamiltonian) : IsTraceable G := by
  have hne : Nonempty V := h.nonempty
  by_cases hcard : Fintype.card V = 1
  · have huniq : Unique V := Fintype.card_eq_one_iff_nonempty_unique.mp hcard |>.some
    exact ⟨default, default, .nil, SimpleGraph.Walk.IsHamiltonian.of_subsingleton⟩
  · obtain ⟨a, p, hp⟩ := h hcard
    exact ⟨_, a, p.tail, hp.isHamiltonian_tail⟩

/-- Traceability is invariant under graph isomorphism. -/
theorem isTraceable_iff_of_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsTraceable G ↔ IsTraceable G' := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    exact ⟨e u, e v, p.map e.toHom, hp.map e.bijective⟩
  · rintro ⟨u, v, p, hp⟩
    exact ⟨e.symm u, e.symm v, p.map e.symm.toHom, hp.map e.symm.bijective⟩

/-- Every nonempty finite complete graph is traceable. -/
theorem isTraceable_top {V : Type*} [Finite V] [DecidableEq V] [Nonempty V] :
    IsTraceable (⊤ : SimpleGraph V) := by
  cases nonempty_fintype V
  by_cases hcard : Fintype.card V = 2
  · obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hcard)
    have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    refine isTraceable_iff_isPath.mpr ⟨u, v, .cons hadj .nil, ?_, ?_⟩
    · exact SimpleGraph.Walk.IsPath.cons (.nil) (by simp [huv])
    · intro w
      have hw : w ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ w
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp
      · rw [Finset.mem_singleton.mp hw']
        simp
  · refine isTraceable_of_isHamiltonian (SimpleGraph.isHamiltonian_top_iff.mpr ?_)
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega

/-- An edgeless graph on at least two vertices is not traceable. -/
theorem not_isTraceable_bot {V : Type*} [Fintype V] [DecidableEq V]
    (h : 2 ≤ Fintype.card V) : ¬ IsTraceable (⊥ : SimpleGraph V) := by
  rintro ⟨u, v, p, hp⟩
  have hlen := hp.length_support
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.length_singleton] at hlen
    omega
  | cons hadj _ =>
    exact hadj

end Traceable

/-! ### Open-Neighborhood Independence and Average Neighborhood Independence -/

section NeighborIndep

private theorem indepNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.indepNum = G'.indepNum := by
  unfold SimpleGraph.indepNum
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs, hcard⟩
    refine ⟨s.map e.toEquiv.toEmbedding, ⟨?_, by simpa using hcard⟩⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    change ¬ G'.Adj (e a) (e b)
    rw [e.map_adj_iff]
    exact hs ha hb (e.injective.ne_iff.mp hne)
  · rintro ⟨s, hs, hcard⟩
    refine ⟨s.map e.symm.toEquiv.toEmbedding, ⟨?_, by simpa using hcard⟩⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    change ¬ G.Adj (e.symm a) (e.symm b)
    rw [e.symm.map_adj_iff]
    exact hs ha hb (e.symm.injective.ne_iff.mp hne)

private theorem connected_iff_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.Connected ↔ G'.Connected := by
  constructor
  · intro h
    have : Nonempty W := h.nonempty.map e
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected (e.symm u) (e.symm v)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  · intro h
    have : Nonempty V := h.nonempty.map e.symm
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected (e u) (e v)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

/-- The open-neighborhood independence number `ℓ_G(v) = α(G[N_G(v)])` of a vertex `v` in a simple
graph `G`. -/
noncomputable def neighborIndepNum {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

theorem neighborIndepNum_def {V : Type*} (G : SimpleGraph V) (v : V) :
    neighborIndepNum G v = (G.induce (G.neighborSet v)).indepNum :=
  rfl

/-- The open-neighborhood independence number is preserved under graph isomorphism. -/
theorem neighborIndepNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) : neighborIndepNum G v = neighborIndepNum G' (e v) := by
  have hbij : Set.BijOn e (G.neighborSet v) (G'.neighborSet (e v)) :=
    ⟨fun _ hw ↦ e.apply_mem_neighborSet_iff.mpr hw, e.injective.injOn,
      fun w hw ↦ ⟨e.symm w, by simpa using e.symm.apply_mem_neighborSet_iff.mpr hw,
        e.apply_symm_apply w⟩⟩
  exact indepNum_eq_of_iso (e.induce hbij)

private theorem indepNum_induce_eq_of_bounds {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (hub : ∀ t : Finset V, (t : Set V) ⊆ S → G.IsIndepSet (t : Set V) → #t ≤ k)
    (hlb : ∃ t : Finset V, (t : Set V) ⊆ S ∧ G.IsIndepSet (t : Set V) ∧ #t = k) :
    (G.induce S).indepNum = k := by
  classical
  have hmem : ∀ n ∈ {n | ∃ s, (G.induce S).IsNIndepSet n s}, n ≤ k := by
    rintro n ⟨s, hs, rfl⟩
    let s' : Finset V := s.map (Function.Embedding.subtype _)
    have hsub : (s' : Set V) ⊆ S := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_map] at hx
      rcases hx with ⟨y, -, rfl⟩
      exact y.2
    have hind : G.IsIndepSet (s' : Set V) := by
      intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hs ha hb (Subtype.coe_ne_coe.mp hne)
    simpa [s'] using hub s' hsub hind
  have hbdd : BddAbove {n | ∃ s, (G.induce S).IsNIndepSet n s} := ⟨k, hmem⟩
  rcases hlb with ⟨t, htS, htInd, htCard⟩
  let tSub : Finset S := t.subtype (· ∈ S)
  have htSubCard : #tSub = k := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ htS hx), htCard]
  have htSubInd : (G.induce S).IsIndepSet (tSub : Set S) := by
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_subtype] at hx hy
    exact htInd hx hy (Subtype.coe_ne_coe.mpr hne)
  have hkmem : k ∈ {n | ∃ s, (G.induce S).IsNIndepSet n s} :=
    ⟨tSub, htSubInd, htSubCard⟩
  exact le_antisymm (csSup_le ⟨k, hkmem⟩ hmem) (le_csSup hbdd hkmem)

/-- An isolated vertex (empty open neighborhood) has neighborhood independence number `0`. -/
theorem neighborIndepNum_eq_zero_of_neighborSet_eq_empty {V : Type*} {G : SimpleGraph V} {v : V}
    (h : G.neighborSet v = ∅) : neighborIndepNum G v = 0 := by
  rw [neighborIndepNum_def]
  refine indepNum_induce_eq_of_bounds (fun t ht _ ↦ ?_) ⟨∅, by simp, by simp, Finset.card_empty⟩
  rw [h, Set.subset_empty_iff, Finset.coe_eq_empty] at ht
  simp [ht]

/-- If the open neighborhood of `v` is nonempty and induces a clique, then its neighborhood
independence number is `1`. -/
theorem neighborIndepNum_eq_one_of_isClique {V : Type*} {G : SimpleGraph V} {v : V}
    (hne : (G.neighborSet v).Nonempty) (hclique : G.IsClique (G.neighborSet v)) :
    neighborIndepNum G v = 1 := by
  classical
  rcases hne with ⟨w, hw⟩
  rw [neighborIndepNum_def]
  refine indepNum_induce_eq_of_bounds (fun t ht hind ↦ ?_)
    ⟨{w}, by simpa using hw, by simp, Finset.card_singleton w⟩
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  exact hind ha hb hab (hclique (ht ha) (ht hb) hab)

/-- If the open neighborhood of `v` decomposes into two disjoint nonempty cliques `A` and `B` with
no edges between `A` and `B`, then `neighborIndepNum G v = 2`. -/
theorem neighborIndepNum_eq_two_of_clique_union {V : Type*} {G : SimpleGraph V} {v : V}
    {A B : Set V} (hN : G.neighborSet v = A ∪ B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (hcA : G.IsClique A) (hcB : G.IsClique B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    neighborIndepNum G v = 2 := by
  classical
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  have hab : a ≠ b := hdisj.ne_of_mem ha hb
  rw [neighborIndepNum_def]
  refine indepNum_induce_eq_of_bounds (fun t ht hind ↦ ?_) ⟨{a, b}, ?_, ?_, Finset.card_pair hab⟩
  · rw [hN] at ht
    let tA := t.filter (· ∈ A)
    let tB := t.filter (· ∈ B)
    have ht_sub : t ⊆ tA ∪ tB := by
      intro x hx
      rcases ht hx with hxA | hxB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hxB⟩)
    have htA_le : #tA ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hxy
      exact hind hx.1 hy.1 hxy (hcA hx.2 hy.2 hxy)
    have htB_le : #tB ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hxy
      exact hind hx.1 hy.1 hxy (hcB hx.2 hy.2 hxy)
    calc
      #t ≤ #(tA ∪ tB) := Finset.card_le_card ht_sub
      _ ≤ #tA + #tB := Finset.card_union_le tA tB
      _ ≤ 1 + 1 := Nat.add_le_add htA_le htB_le
  · rw [hN]
    rintro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb
  · rintro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hno x ha y hb
    · exact fun hadj ↦ hno y ha x hb hadj.symm
    · exact (hxy rfl).elim

/-- If the open neighborhood of `v` is the union of a clique `A` and a nonempty finite independent
set `B` such that every vertex of `A` is adjacent to every vertex of `B`, then
`neighborIndepNum G v = #B`. -/
theorem neighborIndepNum_eq_of_clique_join_indep {V : Type*} {G : SimpleGraph V} {v : V}
    {A : Set V} {B : Finset V} (hN : G.neighborSet v = A ∪ (B : Set V)) (hB : B.Nonempty)
    (hcA : G.IsClique A) (hiB : G.IsIndepSet (B : Set V))
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    neighborIndepNum G v = #B := by
  classical
  rw [neighborIndepNum_def]
  refine indepNum_induce_eq_of_bounds (fun t ht hind ↦ ?_)
    ⟨B, hN ▸ Set.subset_union_right, hiB, rfl⟩
  rw [hN] at ht
  by_cases hmeet : ∃ a ∈ t, a ∈ A
  · rcases hmeet with ⟨a, hat, haA⟩
    have ht_eq : ∀ x ∈ t, x = a := by
      intro x hxt
      rcases ht hxt with hxA | hxB
      · by_contra hxa
        exact hind hxt hat hxa (hcA hxA haA hxa)
      · exact (hind hat hxt (fun hax ↦ (hadj a haA x hxB).ne hax) (hadj a haA x hxB)).elim
    have ht_le_one : #t ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ (ht_eq x hx).trans (ht_eq y hy).symm
    exact ht_le_one.trans (Finset.card_pos.mpr hB)
  · push Not at hmeet
    have ht_sub : t ⊆ B := by
      intro x hxt
      rcases ht hxt with hxA | hxB
      · exact (hmeet x hxt hxA).elim
      · exact hxB
    exact Finset.card_le_card ht_sub

/-- The average open-neighborhood independence number
`ℓ_avg(G) = (∑ v, ℓ_G(v)) / |V(G)|` of a finite simple graph `G`. -/
noncomputable def avgNeighborIndepNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ v : V, (neighborIndepNum G v : ℝ)) / (Fintype.card V : ℝ)

theorem avgNeighborIndepNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    avgNeighborIndepNum G = (∑ v : V, (neighborIndepNum G v : ℝ)) / (Fintype.card V : ℝ) :=
  rfl

@[simp]
theorem avgNeighborIndepNum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    avgNeighborIndepNum G = 0 := by
  simp [avgNeighborIndepNum]

/-- On a nonempty finite simple graph, multiplying `avgNeighborIndepNum G` by `|V(G)|` recovers the
total sum of open-neighborhood independence numbers. -/
theorem card_mul_avgNeighborIndepNum {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) * avgNeighborIndepNum G = ∑ v : V, (neighborIndepNum G v : ℝ) := by
  rw [avgNeighborIndepNum_def, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The average open-neighborhood independence number is invariant under graph isomorphism. -/
theorem avgNeighborIndepNum_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    avgNeighborIndepNum G = avgNeighborIndepNum G' := by
  rw [avgNeighborIndepNum_def, avgNeighborIndepNum_def, e.card_eq]
  congr 1
  calc
    (∑ v : V, (neighborIndepNum G v : ℝ)) = ∑ v : V, (neighborIndepNum G' (e v) : ℝ) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [neighborIndepNum_eq_of_iso e v]
    _ = ∑ w : W, (neighborIndepNum G' w : ℝ) :=
      Equiv.sum_comp e.toEquiv fun w ↦ (neighborIndepNum G' w : ℝ)

@[simp]
theorem avgNeighborIndepNum_bot {V : Type*} [Fintype V] :
    avgNeighborIndepNum (⊥ : SimpleGraph V) = 0 := by
  rw [avgNeighborIndepNum_def]
  have hzero : ∀ v : V, neighborIndepNum (⊥ : SimpleGraph V) v = 0 := fun _ ↦
    neighborIndepNum_eq_zero_of_neighborSet_eq_empty SimpleGraph.neighborSet_bot
  simp [hzero]

/-- On a finite complete graph with at least two vertices, every open neighborhood is a nonempty
clique and hence `avgNeighborIndepNum ⊤ = 1`. -/
theorem avgNeighborIndepNum_top {V : Type*} [Fintype V] (h : 2 ≤ Fintype.card V) :
    avgNeighborIndepNum (⊤ : SimpleGraph V) = 1 := by
  rw [avgNeighborIndepNum_def]
  have hone : ∀ v : V, neighborIndepNum (⊤ : SimpleGraph V) v = 1 := by
    intro v
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    refine neighborIndepNum_eq_one_of_isClique ⟨w, hw.symm⟩ (SimpleGraph.IsClique.top _)
  simp only [hone, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  refine div_self (Nat.cast_ne_zero.mpr ?_)
  omega

/-- Written on the Wall II Conjecture 194 (DeLaViña, Graffiti.pc): every finite simple connected
graph `G` on more than one vertex satisfying `α(G) ≤ 1 + ℓ_avg(G)` has a Hamiltonian path. -/
def WowIIConjecture194 : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    1 < Fintype.card V → G.Connected →
      (G.indepNum : ℝ) ≤ 1 + avgNeighborIndepNum G → IsTraceable G

theorem wowIIConjecture194_def :
    WowIIConjecture194.{u} =
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        1 < Fintype.card V → G.Connected →
          (G.indepNum : ℝ) ≤ 1 + avgNeighborIndepNum G → IsTraceable G :=
  rfl

theorem wowIIConjecture194_iff :
    WowIIConjecture194.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        1 < Fintype.card V → G.Connected →
          (G.indepNum : ℝ) ≤ 1 + avgNeighborIndepNum G → IsTraceable G :=
  Iff.rfl

/-- Written on the Wall II Conjecture 194 at any universe level `u` is equivalent to its
formulation over canonical finite vertex types `Fin n`. -/
theorem wowIIConjecture194_iff_fin :
    WowIIConjecture194.{u} ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        1 < n → G.Connected →
          (G.indepNum : ℝ) ≤ 1 + avgNeighborIndepNum G → IsTraceable G := by
  constructor
  · intro h n G hn hconn hineq
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let iso : G.comap e ≃g G := SimpleGraph.Iso.comap e G
    have hcard : 1 < Fintype.card (ULift.{u} (Fin n)) := by
      simpa using hn
    have hconn' : (G.comap e).Connected := (connected_iff_of_iso iso).mpr hconn
    have hineq' : ((G.comap e).indepNum : ℝ) ≤ 1 + avgNeighborIndepNum (G.comap e) := by
      rwa [indepNum_eq_of_iso iso, avgNeighborIndepNum_eq_of_iso iso]
    exact (isTraceable_iff_of_iso iso).mp (h (G.comap e) hcard hconn' hineq')
  · intro hfin V _ _ G hcard hconn hineq
    let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := SimpleGraph.Iso.comap e.symm G
    have hconn' : (G.comap e.symm).Connected := (connected_iff_of_iso iso).mpr hconn
    have hineq' : ((G.comap e.symm).indepNum : ℝ) ≤ 1 + avgNeighborIndepNum (G.comap e.symm) := by
      rwa [indepNum_eq_of_iso iso, avgNeighborIndepNum_eq_of_iso iso]
    exact (isTraceable_iff_of_iso iso).mp (hfin n (G.comap e.symm) hcard hconn' hineq')

end NeighborIndep

/-! ### Four-Parameter Counterexample Family `F^(s)_{m,r,t}` -/

section Family

/-- Vertex type of the four-parameter graph family `F^(s)_{m,r,t}`, partitioned into an `m`-clique
`C`, an `r`-vertex independent set `H`, and `t` pairwise disjoint `s`-cliques `B_1, ..., B_t`. -/
inductive FamilyVertex (m r t s : ℕ) : Type
  /-- The `i`-th vertex `c_i` of the central clique `C`. -/
  | clique (i : Fin m) : FamilyVertex m r t s
  /-- The `j`-th vertex `h_j` of the independent set `H`. -/
  | indep (j : Fin r) : FamilyVertex m r t s
  /-- The `k`-th vertex of the `b`-th end block `B_b`. -/
  | block (b : Fin t) (k : Fin s) : FamilyVertex m r t s
  deriving DecidableEq

/-- Canonical equivalence decomposing `FamilyVertex m r t s` as the disjoint union
`Fin m ⊕ Fin r ⊕ (Fin t × Fin s)`. -/
def familyVertexEquiv (m r t s : ℕ) :
    FamilyVertex m r t s ≃ Fin m ⊕ Fin r ⊕ (Fin t × Fin s) where
  toFun
    | .clique i => Sum.inl i
    | .indep j => Sum.inr (Sum.inl j)
    | .block b k => Sum.inr (Sum.inr (b, k))
  invFun
    | Sum.inl i => .clique i
    | Sum.inr (Sum.inl j) => .indep j
    | Sum.inr (Sum.inr p) => .block p.1 p.2
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | (j | ⟨b, k⟩) <;> rfl

@[simp, grind =]
theorem familyVertexEquiv_clique {m r t s : ℕ} (i : Fin m) :
    familyVertexEquiv m r t s (.clique i) = Sum.inl i :=
  rfl

@[simp, grind =]
theorem familyVertexEquiv_indep {m r t s : ℕ} (j : Fin r) :
    familyVertexEquiv m r t s (.indep j) = Sum.inr (Sum.inl j) :=
  rfl

@[simp, grind =]
theorem familyVertexEquiv_block {m r t s : ℕ} (b : Fin t) (k : Fin s) :
    familyVertexEquiv m r t s (.block b k) = Sum.inr (Sum.inr (b, k)) :=
  rfl

@[simp, grind =]
theorem familyVertexEquiv_symm_inl {m r t s : ℕ} (i : Fin m) :
    (familyVertexEquiv m r t s).symm (Sum.inl i) = .clique i :=
  rfl

@[simp, grind =]
theorem familyVertexEquiv_symm_inr_inl {m r t s : ℕ} (j : Fin r) :
    (familyVertexEquiv m r t s).symm (Sum.inr (Sum.inl j)) = .indep j :=
  rfl

@[simp, grind =]
theorem familyVertexEquiv_symm_inr_inr {m r t s : ℕ} (p : Fin t × Fin s) :
    (familyVertexEquiv m r t s).symm (Sum.inr (Sum.inr p)) = .block p.1 p.2 :=
  rfl

/-- Computable `Fintype` instance on `FamilyVertex m r t s` transported along
`familyVertexEquiv`. -/
instance instFintypeFamilyVertex (m r t s : ℕ) : Fintype (FamilyVertex m r t s) :=
  Fintype.ofEquiv (Fin m ⊕ Fin r ⊕ (Fin t × Fin s)) (familyVertexEquiv m r t s).symm

@[simp]
theorem card_familyVertex (m r t s : ℕ) :
    Fintype.card (FamilyVertex m r t s) = m + r + s * t := by
  rw [Fintype.ofEquiv_card (familyVertexEquiv m r t s).symm]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Summation over `FamilyVertex m r t s` splits additively across the clique part `C`, the
independent part `H`, and the `t` end blocks `B_b`. -/
theorem sum_familyVertex {M : Type*} [AddCommMonoid M] {m r t s : ℕ}
    (f : FamilyVertex m r t s → M) :
    (∑ v : FamilyVertex m r t s, f v) =
      (∑ i : Fin m, f (.clique i)) + (∑ j : Fin r, f (.indep j)) +
        ∑ b : Fin t, ∑ k : Fin s, f (.block b k) := by
  rw [← Equiv.sum_comp (familyVertexEquiv m r t s).symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, familyVertexEquiv_symm_inl,
    familyVertexEquiv_symm_inr_inl, familyVertexEquiv_symm_inr_inr, add_assoc]

/-- The `m`-vertex clique part `C = {c_1, ..., c_m}` of `FamilyVertex m r t s`. -/
def cliquePart {m r t s : ℕ} : Finset (FamilyVertex m r t s) :=
  Finset.univ.map ⟨FamilyVertex.clique, fun _ _ h ↦ by cases h; rfl⟩

/-- The `r`-vertex independent part `H = {h_1, ..., h_r}` of `FamilyVertex m r t s`. -/
def indepPart {m r t s : ℕ} : Finset (FamilyVertex m r t s) :=
  Finset.univ.map ⟨FamilyVertex.indep, fun _ _ h ↦ by cases h; rfl⟩

/-- The `b`-th `s`-vertex end-block part `B_b` of `FamilyVertex m r t s`. -/
def endBlockPart {m r t s : ℕ} (b : Fin t) : Finset (FamilyVertex m r t s) :=
  Finset.univ.map ⟨FamilyVertex.block b, fun _ _ h ↦ by cases h; rfl⟩

theorem cliquePart_def {m r t s : ℕ} :
    cliquePart (m := m) (r := r) (t := t) (s := s) =
      Finset.univ.map ⟨FamilyVertex.clique, fun _ _ h ↦ by cases h; rfl⟩ :=
  rfl

theorem indepPart_def {m r t s : ℕ} :
    indepPart (m := m) (r := r) (t := t) (s := s) =
      Finset.univ.map ⟨FamilyVertex.indep, fun _ _ h ↦ by cases h; rfl⟩ :=
  rfl

theorem endBlockPart_def {m r t s : ℕ} (b : Fin t) :
    endBlockPart (m := m) (r := r) (s := s) b =
      Finset.univ.map ⟨FamilyVertex.block b, fun _ _ h ↦ by cases h; rfl⟩ :=
  rfl

@[simp, grind =]
theorem mem_cliquePart {m r t s : ℕ} {v : FamilyVertex m r t s} :
    v ∈ cliquePart ↔ ∃ i : Fin m, v = .clique i := by
  simp only [cliquePart, Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

@[simp, grind =]
theorem mem_indepPart {m r t s : ℕ} {v : FamilyVertex m r t s} :
    v ∈ indepPart ↔ ∃ j : Fin r, v = .indep j := by
  simp only [indepPart, Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

@[simp, grind =]
theorem mem_endBlockPart {m r t s : ℕ} {b : Fin t} {v : FamilyVertex m r t s} :
    v ∈ endBlockPart b ↔ ∃ k : Fin s, v = .block b k := by
  simp only [endBlockPart, Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

@[simp]
theorem card_cliquePart {m r t s : ℕ} :
    #(cliquePart (m := m) (r := r) (t := t) (s := s)) = m := by
  simp [cliquePart]

@[simp]
theorem card_indepPart {m r t s : ℕ} :
    #(indepPart (m := m) (r := r) (t := t) (s := s)) = r := by
  simp [indepPart]

@[simp]
theorem card_endBlockPart {m r t s : ℕ} (b : Fin t) :
    #(endBlockPart (m := m) (r := r) (s := s) b) = s := by
  simp [endBlockPart]

/-- The clique part `C` is nonempty whenever `1 ≤ m`. -/
theorem cliquePart_nonempty {m r t s : ℕ} (hm : 1 ≤ m) :
    (cliquePart (m := m) (r := r) (t := t) (s := s)).Nonempty := by
  rw [← Finset.card_pos, card_cliquePart]
  exact hm

/-- The independent part `H` is nonempty whenever `1 ≤ r`. -/
theorem indepPart_nonempty {m r t s : ℕ} (hr : 1 ≤ r) :
    (indepPart (m := m) (r := r) (t := t) (s := s)).Nonempty := by
  rw [← Finset.card_pos, card_indepPart]
  exact hr

/-- Each end-block part `B_b` is nonempty whenever `1 ≤ s`. -/
theorem endBlockPart_nonempty {m r t s : ℕ} (hs : 1 ≤ s) (b : Fin t) :
    (endBlockPart (m := m) (r := r) (s := s) b).Nonempty := by
  rw [← Finset.card_pos, card_endBlockPart]
  exact hs

/-- The clique part `C` and independent part `H` are disjoint. -/
theorem disjoint_cliquePart_indepPart {m r t s : ℕ} :
    Disjoint (cliquePart (m := m) (r := r) (t := t) (s := s)) indepPart := by
  rw [Finset.disjoint_left]
  rintro _ h₁ h₂
  rcases mem_cliquePart.mp h₁ with ⟨_, rfl⟩
  rcases mem_indepPart.mp h₂ with ⟨_, h⟩
  cases h

/-- The clique part `C` and each end-block part `B_b` are disjoint. -/
theorem disjoint_cliquePart_endBlockPart {m r t s : ℕ} (b : Fin t) :
    Disjoint (cliquePart (m := m) (r := r) (t := t) (s := s)) (endBlockPart b) := by
  rw [Finset.disjoint_left]
  rintro _ h₁ h₂
  rcases mem_cliquePart.mp h₁ with ⟨_, rfl⟩
  rcases mem_endBlockPart.mp h₂ with ⟨_, h⟩
  cases h

/-- The independent part `H` and each end-block part `B_b` are disjoint. -/
theorem disjoint_indepPart_endBlockPart {m r t s : ℕ} (b : Fin t) :
    Disjoint (indepPart (m := m) (r := r) (t := t) (s := s)) (endBlockPart b) := by
  rw [Finset.disjoint_left]
  rintro _ h₁ h₂
  rcases mem_indepPart.mp h₁ with ⟨_, rfl⟩
  rcases mem_endBlockPart.mp h₂ with ⟨_, h⟩
  cases h

/-- Distinct end-block parts `B_{b_1}` and `B_{b_2}` are disjoint. -/
theorem disjoint_endBlockPart {m r t s : ℕ} {b₁ b₂ : Fin t} (h : b₁ ≠ b₂) :
    Disjoint (endBlockPart (m := m) (r := r) (s := s) b₁) (endBlockPart b₂) := by
  rw [Finset.disjoint_left]
  rintro _ h₁ h₂
  rcases mem_endBlockPart.mp h₁ with ⟨_, rfl⟩
  rcases mem_endBlockPart.mp h₂ with ⟨_, heq⟩
  cases heq
  exact h rfl

/-- The family of end blocks `(endBlockPart b)_{b : Fin t}` is pairwise disjoint. -/
theorem pairwiseDisjoint_endBlockPart {m r t s : ℕ} :
    (Set.univ : Set (Fin t)).PairwiseDisjoint (endBlockPart (m := m) (r := r) (s := s)) :=
  fun _ _ _ _ hne ↦ disjoint_endBlockPart hne

/-- The four-parameter simple graph `F^(s)_{m,r,t}` on `FamilyVertex m r t s`: `C` induces a
clique completely joined to the independent set `H`, and each `s`-clique `B_b` is joined solely to
the matching vertex `h_b ∈ H` (`j.val = b.val`). -/
def familyGraph (m r t s : ℕ) : SimpleGraph (FamilyVertex m r t s) where
  Adj u v :=
    match u, v with
    | .clique i₁, .clique i₂ => i₁ ≠ i₂
    | .clique _, .indep _ => True
    | .clique _, .block _ _ => False
    | .indep _, .clique _ => True
    | .indep _, .indep _ => False
    | .indep j, .block b _ => j.val = b.val
    | .block _ _, .clique _ => False
    | .block b _, .indep j => b.val = j.val
    | .block b₁ k₁, .block b₂ k₂ => b₁ = b₂ ∧ k₁ ≠ k₂
  symm.symm u v := by
    cases u <;> cases v <;>
      first
      | exact id
      | exact Ne.symm
      | exact Eq.symm
      | exact fun ⟨hb, hk⟩ ↦ ⟨hb.symm, hk.symm⟩
  loopless.irrefl u := by
    cases u <;> simp

theorem familyGraph_def (m r t s : ℕ) :
    (familyGraph m r t s).Adj = fun u v ↦
      match u, v with
      | .clique i₁, .clique i₂ => i₁ ≠ i₂
      | .clique _, .indep _ => True
      | .clique _, .block _ _ => False
      | .indep _, .clique _ => True
      | .indep _, .indep _ => False
      | .indep j, .block b _ => j.val = b.val
      | .block _ _, .clique _ => False
      | .block b _, .indep j => b.val = j.val
      | .block b₁ k₁, .block b₂ k₂ => b₁ = b₂ ∧ k₁ ≠ k₂ :=
  rfl

/-- Computable decidability of adjacency in `familyGraph m r t s`. -/
instance instDecidableRelFamilyGraphAdj (m r t s : ℕ) :
    DecidableRel (familyGraph m r t s).Adj
  | .clique i₁, .clique i₂ => inferInstanceAs (Decidable (i₁ ≠ i₂))
  | .clique _, .indep _ => inferInstanceAs (Decidable True)
  | .clique _, .block _ _ => inferInstanceAs (Decidable False)
  | .indep _, .clique _ => inferInstanceAs (Decidable True)
  | .indep _, .indep _ => inferInstanceAs (Decidable False)
  | .indep j, .block b _ => inferInstanceAs (Decidable (j.val = b.val))
  | .block _ _, .clique _ => inferInstanceAs (Decidable False)
  | .block b _, .indep j => inferInstanceAs (Decidable (b.val = j.val))
  | .block b₁ k₁, .block b₂ k₂ => inferInstanceAs (Decidable (b₁ = b₂ ∧ k₁ ≠ k₂))

@[simp, grind =]
theorem familyGraph_adj_clique_clique {m r t s : ℕ} (i₁ i₂ : Fin m) :
    (familyGraph m r t s).Adj (.clique i₁) (.clique i₂) ↔ i₁ ≠ i₂ :=
  Iff.rfl

@[simp]
theorem familyGraph_adj_clique_indep {m r t s : ℕ} (i : Fin m) (j : Fin r) :
    (familyGraph m r t s).Adj (.clique i) (.indep j) :=
  trivial

@[simp]
theorem familyGraph_adj_indep_clique {m r t s : ℕ} (j : Fin r) (i : Fin m) :
    (familyGraph m r t s).Adj (.indep j) (.clique i) :=
  trivial

@[simp]
theorem familyGraph_adj_clique_block {m r t s : ℕ} (i : Fin m) (b : Fin t) (k : Fin s) :
    ¬ (familyGraph m r t s).Adj (.clique i) (.block b k) :=
  not_false

@[simp]
theorem familyGraph_adj_block_clique {m r t s : ℕ} (b : Fin t) (k : Fin s) (i : Fin m) :
    ¬ (familyGraph m r t s).Adj (.block b k) (.clique i) :=
  not_false

@[simp]
theorem familyGraph_adj_indep_indep {m r t s : ℕ} (j₁ j₂ : Fin r) :
    ¬ (familyGraph m r t s).Adj (.indep j₁) (.indep j₂) :=
  not_false

@[simp, grind =]
theorem familyGraph_adj_indep_block {m r t s : ℕ} (j : Fin r) (b : Fin t) (k : Fin s) :
    (familyGraph m r t s).Adj (.indep j) (.block b k) ↔ j.val = b.val :=
  Iff.rfl

@[simp, grind =]
theorem familyGraph_adj_block_indep {m r t s : ℕ} (b : Fin t) (k : Fin s) (j : Fin r) :
    (familyGraph m r t s).Adj (.block b k) (.indep j) ↔ b.val = j.val :=
  Iff.rfl

@[simp, grind =]
theorem familyGraph_adj_block_block {m r t s : ℕ} (b₁ b₂ : Fin t) (k₁ k₂ : Fin s) :
    (familyGraph m r t s).Adj (.block b₁ k₁) (.block b₂ k₂) ↔ b₁ = b₂ ∧ k₁ ≠ k₂ :=
  Iff.rfl

/-- The vertex set `cliquePart` induces a clique in `familyGraph m r t s`. -/
theorem isClique_cliquePart {m r t s : ℕ} :
    (familyGraph m r t s).IsClique
      ((cliquePart (m := m) (r := r) (t := t) (s := s)) : Set (FamilyVertex m r t s)) := by
  intro u hu v hv hne
  rcases mem_cliquePart.mp hu with ⟨i₁, rfl⟩
  rcases mem_cliquePart.mp hv with ⟨i₂, rfl⟩
  exact familyGraph_adj_clique_clique i₁ i₂ |>.mpr fun h ↦ hne (congrArg FamilyVertex.clique h)

/-- The vertex set `indepPart` induces an independent set in `familyGraph m r t s`. -/
theorem isIndepSet_indepPart {m r t s : ℕ} :
    (familyGraph m r t s).IsIndepSet
      ((indepPart (m := m) (r := r) (t := t) (s := s)) : Set (FamilyVertex m r t s)) := by
  intro u hu v hv _
  rcases mem_indepPart.mp hu with ⟨j₁, rfl⟩
  rcases mem_indepPart.mp hv with ⟨j₂, rfl⟩
  exact familyGraph_adj_indep_indep j₁ j₂

/-- Each end block `endBlockPart b` induces a clique in `familyGraph m r t s`. -/
theorem isClique_endBlockPart {m r t s : ℕ} (b : Fin t) :
    (familyGraph m r t s).IsClique
      ((endBlockPart (m := m) (r := r) (s := s) b) : Set (FamilyVertex m r t s)) := by
  intro u hu v hv hne
  rcases mem_endBlockPart.mp hu with ⟨k₁, rfl⟩
  rcases mem_endBlockPart.mp hv with ⟨k₂, rfl⟩
  exact ⟨rfl, fun hk ↦ hne (congrArg (FamilyVertex.block b) hk)⟩

/-- When `t ≤ r`, adjoining the attachment vertex `h_b` to `endBlockPart b` forms a clique in
`familyGraph m r t s`. -/
theorem isClique_insert_indep_endBlockPart {m r t s : ℕ} (htr : t ≤ r) (b : Fin t) :
    (familyGraph m r t s).IsClique
      (insert (.indep (Fin.castLE htr b))
        ((endBlockPart (m := m) (r := r) (s := s) b) : Set (FamilyVertex m r t s))) := by
  refine (isClique_endBlockPart b).insert fun w hw _ ↦ ?_
  rcases mem_endBlockPart.mp hw with ⟨k, rfl⟩
  simp

/-- When `t ≤ r`, the unique neighbor outside `endBlockPart b` of any vertex in `endBlockPart b` is
the attachment vertex `.indep (Fin.castLE htr b)`. -/
theorem adj_endBlockPart_outside {m r t s : ℕ} (htr : t ≤ r) {b : Fin t}
    {u w : FamilyVertex m r t s} (hu : u ∈ endBlockPart (m := m) (r := r) (s := s) b)
    (hw : w ∉ endBlockPart b) :
    (familyGraph m r t s).Adj u w ↔ w = .indep (Fin.castLE htr b) := by
  rcases mem_endBlockPart.mp hu with ⟨k, rfl⟩
  cases w with
  | clique i => simp
  | indep j =>
    simp only [familyGraph_adj_block_indep, FamilyVertex.indep.injEq, Fin.ext_iff,
      Fin.val_castLE, eq_comm]
  | block b' k' =>
    have hb : b ≠ b' := fun hbb ↦ hw (hbb ▸ mem_endBlockPart.mpr ⟨k', rfl⟩)
    simp [hb]

/-! ### Neighborhoods, Vertex Degrees, and Minimum Degree of `familyGraph` -/

/-- The open neighborhood finset of a clique vertex `.clique i` is `(C \ {c_i}) ∪ H`. -/
theorem neighborFinset_familyGraph_clique {m r t s : ℕ} (i : Fin m) :
    (familyGraph m r t s).neighborFinset (.clique i) =
      cliquePart.erase (.clique i) ∪ indepPart := by
  ext w
  cases w <;> simp [eq_comm]

/-- For `j < t`, the open neighborhood finset of `.indep j` is `C ∪ B_j`. -/
theorem neighborFinset_familyGraph_indep_lt {m r t s : ℕ} {j : Fin r} (hj : j.val < t) :
    (familyGraph m r t s).neighborFinset (.indep j) =
      cliquePart ∪ endBlockPart ⟨j.val, hj⟩ := by
  ext w
  cases w with
  | clique _ => simp
  | indep _ => simp
  | block b k => simp [Fin.ext_iff, eq_comm]

/-- For `t ≤ j`, the open neighborhood finset of `.indep j` is `C`. -/
theorem neighborFinset_familyGraph_indep_ge {m r t s : ℕ} {j : Fin r} (hj : t ≤ j.val) :
    (familyGraph m r t s).neighborFinset (.indep j) = cliquePart := by
  ext w
  cases w with
  | clique _ => simp
  | indep _ => simp
  | block b _ =>
    have hne : j.val ≠ b.val := by omega
    simp [hne]

/-- When `t ≤ r`, the open neighborhood finset of `.block b k` is `(B_b \ {b_k}) ∪ {h_b}`. -/
theorem neighborFinset_familyGraph_block {m r t s : ℕ} {b : Fin t} (htr : t ≤ r) (k : Fin s) :
    (familyGraph m r t s).neighborFinset (.block b k) =
      insert (.indep (Fin.castLE htr b)) ((endBlockPart b).erase (.block b k)) := by
  ext w
  cases w with
  | clique _ => simp
  | indep j => simp [Fin.ext_iff, eq_comm]
  | block b' k' =>
    by_cases hb : b = b'
    · subst hb
      simp [eq_comm]
    · have hb' : b' ≠ b := Ne.symm hb
      simp [hb, hb']

/-- Every clique vertex `.clique i` in `familyGraph m r t s` has degree `m - 1 + r`. -/
theorem degree_familyGraph_clique {m r t s : ℕ} (i : Fin m) :
    (familyGraph m r t s).degree (.clique i) = m - 1 + r := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_familyGraph_clique]
  have hdisj :
      Disjoint ((cliquePart (m := m) (r := r) (t := t) (s := s)).erase (.clique i)) indepPart :=
    disjoint_cliquePart_indepPart.mono_left (Finset.erase_subset _ _)
  have hmem : FamilyVertex.clique i ∈ cliquePart (r := r) (t := t) (s := s) :=
    mem_cliquePart.mpr ⟨i, rfl⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hmem,
    card_cliquePart, card_indepPart]

/-- Every attached independent vertex `.indep j` (`j < t`) in `familyGraph m r t s` has degree
`m + s`. -/
theorem degree_familyGraph_indep_lt {m r t s : ℕ} {j : Fin r} (hj : j.val < t) :
    (familyGraph m r t s).degree (.indep j) = m + s := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_familyGraph_indep_lt hj,
    Finset.card_union_of_disjoint (disjoint_cliquePart_endBlockPart ⟨j.val, hj⟩),
    card_cliquePart, card_endBlockPart]

/-- Every unattached independent vertex `.indep j` (`t ≤ j`) in `familyGraph m r t s` has degree
`m`. -/
theorem degree_familyGraph_indep_ge {m r t s : ℕ} {j : Fin r} (hj : t ≤ j.val) :
    (familyGraph m r t s).degree (.indep j) = m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_familyGraph_indep_ge hj,
    card_cliquePart]

/-- When `t ≤ r` and `1 ≤ s`, every end-block vertex `.block b k` in `familyGraph m r t s` has
degree `s`. -/
theorem degree_familyGraph_block {m r t s : ℕ} {b : Fin t} (htr : t ≤ r) (hs : 1 ≤ s)
    (k : Fin s) : (familyGraph m r t s).degree (.block b k) = s := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_familyGraph_block htr k]
  have hnotMem : FamilyVertex.indep (Fin.castLE htr b) ∉
      (endBlockPart (m := m) (r := r) (s := s) b).erase (.block b k) := by
    simp
  have hmem : FamilyVertex.block b k ∈ endBlockPart (m := m) (r := r) (s := s) b :=
    mem_endBlockPart.mpr ⟨k, rfl⟩
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem hmem,
    card_endBlockPart, Nat.sub_add_cancel hs]

/-- For `1 ≤ m`, `1 ≤ s`, `1 ≤ t`, and `t < r`, the minimum degree of `familyGraph m r t s` is
`min s m`. -/
theorem minDegree_familyGraph {m r t s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (htr : t < r) : (familyGraph m r t s).minDegree = min s m := by
  have hne : Nonempty (FamilyVertex m r t s) := ⟨.clique ⟨0, hm⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · calc
        (familyGraph m r t s).minDegree ≤
            (familyGraph m r t s).degree (.block ⟨0, ht⟩ ⟨0, hs⟩) :=
          SimpleGraph.minDegree_le_degree _ _
        _ = s := degree_familyGraph_block htr.le hs ⟨0, hs⟩
    · calc
        (familyGraph m r t s).minDegree ≤
            (familyGraph m r t s).degree (.indep ⟨t, htr⟩) :=
          SimpleGraph.minDegree_le_degree _ _
        _ = m := degree_familyGraph_indep_ge (le_rfl : t ≤ (⟨t, htr⟩ : Fin r).val)
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
    cases v with
    | clique i =>
      rw [degree_familyGraph_clique i]
      omega
    | indep j =>
      by_cases hj : j.val < t
      · rw [degree_familyGraph_indep_lt hj]
        omega
      · rw [degree_familyGraph_indep_ge (Nat.le_of_not_lt hj)]
        exact Nat.min_le_right s m
    | block b k =>
      rw [degree_familyGraph_block htr.le hs k]
      exact Nat.min_le_left s m

end Family

/-! ### Clique-Size Threshold `M_s(r,t)` and Two-Parameter Equality Subfamily `G_{s,t}` -/

section EqualitySubfamily

/-- The clique-size threshold `M_s(r, t) = r^2 - 2r + (s(r - 2) - 1)t` above which `F^(s)_{m,r,t}`
satisfies `α(G) ≤ 1 + ℓ_avg(G)` (with equality precisely at `m = M_s(r, t)`). -/
def thresholdM (s r t : ℕ) : ℕ :=
  r ^ 2 - 2 * r + (s * (r - 2) - 1) * t

theorem thresholdM_def (s r t : ℕ) :
    thresholdM s r t = r ^ 2 - 2 * r + (s * (r - 2) - 1) * t :=
  rfl

/-- For `1 ≤ s`, `3 ≤ t`, and `t < r`, no truncated subtraction occurs in `thresholdM s r t` when
cast to `ℤ`. -/
theorem coe_thresholdM_int {s r t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    (thresholdM s r t : ℤ) =
      (r : ℤ) ^ 2 - 2 * (r : ℤ) + ((s : ℤ) * ((r : ℤ) - 2) - 1) * (t : ℤ) := by
  have hr : 4 ≤ r := lt_of_le_of_lt ht htr
  have hr2 : 2 ≤ r := by omega
  have hsq : 2 * r ≤ r ^ 2 := by nlinarith
  have hsr : 1 ≤ s * (r - 2) := by
    have : 2 ≤ r - 2 := by omega
    nlinarith
  rw [thresholdM_def]
  zify [hr2, hsq, hsr]

/-- For `1 ≤ s`, `3 ≤ t`, and `t < r`, casting `thresholdM s r t` to `ℝ` agrees with the exact
polynomial formula `r^2 - 2r + (s(r - 2) - 1)t`. -/
theorem coe_thresholdM_real {s r t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    (thresholdM s r t : ℝ) =
      (r : ℝ) ^ 2 - 2 * (r : ℝ) + ((s : ℝ) * ((r : ℝ) - 2) - 1) * (t : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (coe_thresholdM_int hs ht htr)
  push_cast at h
  exact h

/-- For `1 ≤ s`, `3 ≤ t`, and `t < r`, the threshold `thresholdM s r t` is at least `11` (attained
at `(s, r, t) = (1, 4, 3)`). -/
theorem eleven_le_thresholdM {s r t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    11 ≤ thresholdM s r t := by
  have hr : 4 ≤ r := lt_of_le_of_lt ht htr
  have hsq : 2 * r + 8 ≤ r ^ 2 := by nlinarith
  have hsr : 2 ≤ s * (r - 2) := by
    have : 2 ≤ r - 2 := by omega
    nlinarith
  have hprod : 3 ≤ (s * (r - 2) - 1) * t := by
    have : 1 ≤ s * (r - 2) - 1 := by omega
    nlinarith
  rw [thresholdM_def]
  omega

/-- Clique size `|C| = (s + 1)t(t - 1) - 1` of the two-parameter equality subfamily `G_{s,t}`. -/
def equalityCliqueSize (s t : ℕ) : ℕ :=
  (s + 1) * t * (t - 1) - 1

theorem equalityCliqueSize_def (s t : ℕ) :
    equalityCliqueSize s t = (s + 1) * t * (t - 1) - 1 :=
  rfl

/-- Specializing `thresholdM s r t` at `r = t + 1` yields `equalityCliqueSize s t` for all `1 ≤ s`
and `2 ≤ t`. -/
theorem thresholdM_succ_left {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    thresholdM s (t + 1) t = equalityCliqueSize s t := by
  have ht1 : 1 ≤ t := by omega
  have hsq : 2 * (t + 1) ≤ (t + 1) ^ 2 := by nlinarith
  have hst : 1 ≤ s * (t - 1) := by
    have : 1 ≤ t - 1 := by omega
    nlinarith
  have hprod : 1 ≤ (s + 1) * t * (t - 1) := by
    have : 1 ≤ t - 1 := by omega
    nlinarith
  have hsub : t + 1 - 2 = t - 1 := by omega
  rw [thresholdM_def, equalityCliqueSize_def, hsub]
  zify [ht1, hsq, hst, hprod]
  ring

/-- For `1 ≤ s` and `3 ≤ t`, the clique size `equalityCliqueSize s t` strictly exceeds the
end-block size `s`. -/
theorem lt_equalityCliqueSize {s t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) :
    s < equalityCliqueSize s t := by
  have ht1 : 2 ≤ t - 1 := by omega
  have htt : 6 ≤ t * (t - 1) := Nat.mul_le_mul ht ht1
  have hprod : 6 * s + 6 ≤ (s + 1) * t * (t - 1) := by
    have := Nat.mul_le_mul_left (s + 1) htt
    linarith
  rw [equalityCliqueSize_def]
  calc
    s < s + 1 := Nat.lt_succ_self s
    _ ≤ 2 * s := by omega
    _ ≤ (s + 1) * t * (t - 1) - 1 := by omega

/-- Vertex type of the principal two-parameter equality subfamily
`G_{s,t} = F^(s)_{(s+1)t(t-1)-1, t+1, t}`. -/
abbrev EqualityVertex (s t : ℕ) : Type :=
  FamilyVertex (equalityCliqueSize s t) (t + 1) t s

/-- The principal two-parameter equality counterexample graph
`G_{s,t} = F^(s)_{(s+1)t(t-1)-1, t+1, t}`. -/
def equalityGraph (s t : ℕ) : SimpleGraph (EqualityVertex s t) :=
  familyGraph (equalityCliqueSize s t) (t + 1) t s

theorem equalityGraph_def (s t : ℕ) :
    equalityGraph s t = familyGraph (equalityCliqueSize s t) (t + 1) t s :=
  rfl

/-- Computable decidability of adjacency in `equalityGraph s t`. -/
instance instDecidableRelEqualityGraphAdj (s t : ℕ) :
    DecidableRel (equalityGraph s t).Adj :=
  instDecidableRelFamilyGraphAdj (equalityCliqueSize s t) (t + 1) t s

@[simp]
theorem equalityGraph_adj (s t : ℕ) (u v : EqualityVertex s t) :
    (equalityGraph s t).Adj u v ↔
      (familyGraph (equalityCliqueSize s t) (t + 1) t s).Adj u v :=
  Iff.rfl

@[simp]
theorem equalityGraph_indepNum (s t : ℕ) :
    (equalityGraph s t).indepNum =
      (familyGraph (equalityCliqueSize s t) (t + 1) t s).indepNum :=
  rfl

@[simp]
theorem neighborIndepNum_equalityGraph_eq (s t : ℕ) (v : EqualityVertex s t) :
    neighborIndepNum (equalityGraph s t) v =
      neighborIndepNum (familyGraph (equalityCliqueSize s t) (t + 1) t s) v :=
  rfl

@[simp]
theorem avgNeighborIndepNum_equalityGraph_eq (s t : ℕ) :
    avgNeighborIndepNum (equalityGraph s t) =
      avgNeighborIndepNum (familyGraph (equalityCliqueSize s t) (t + 1) t s) :=
  rfl

@[simp]
theorem neighborFinset_equalityGraph_eq (s t : ℕ) (v : EqualityVertex s t) :
    (equalityGraph s t).neighborFinset v =
      (familyGraph (equalityCliqueSize s t) (t + 1) t s).neighborFinset v :=
  rfl

@[simp]
theorem degree_equalityGraph_eq (s t : ℕ) (v : EqualityVertex s t) :
    (equalityGraph s t).degree v =
      (familyGraph (equalityCliqueSize s t) (t + 1) t s).degree v :=
  rfl

@[simp]
theorem minDegree_equalityGraph_eq (s t : ℕ) :
    (equalityGraph s t).minDegree =
      (familyGraph (equalityCliqueSize s t) (t + 1) t s).minDegree :=
  rfl

@[simp]
theorem connected_equalityGraph_iff (s t : ℕ) :
    (equalityGraph s t).Connected ↔
      (familyGraph (equalityCliqueSize s t) (t + 1) t s).Connected :=
  Iff.rfl

@[simp]
theorem isTraceable_equalityGraph_iff (s t : ℕ) :
    IsTraceable (equalityGraph s t) ↔
      IsTraceable (familyGraph (equalityCliqueSize s t) (t + 1) t s) :=
  Iff.rfl

end EqualitySubfamily

end Papers.arxiv_2609_19195
