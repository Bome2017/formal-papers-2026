module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Isolation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Hamiltonian Cycle Parameterized by Treedepth

This module formalizes Section 2 (`\label{section:preliminaries}`) of Stefan Kratsch,
*"A faster polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth"*
(`arXiv:2603.24492`):

* Incident edge sets `δ[U]`, vertex supports `V(E')`, edge-set matchings, consistent pairs of
  matchings, ordered pairs of consistent matchings `ℳ_{w, ℓ}`, and partial cycle covers `𝒞_{k, ℓ}`.
* Elimination forests and elimination trees on finite simple graphs, together with the treedepth
  notation `tree[v]`, `tree(v)`, `tail[v]`, `tail(v)`, `broom[v]`, `children(v)`, back-edges
  `E(v, tail(v))`, doubled vertex sets `W⁺`, and their partition and depth properties.
* The Isolation Lemma of Mulmuley, Vazirani, and Vazirani (1987), instantiated directly from
  `CslibFrontier.Probability.Isolation`.
-/

public section

namespace Papers.arxiv_2603_24492

open Finset

/-! ### Graphs, matchings, and partial cycle covers -/

section EdgeSetOps

variable {V : Type*}

/-- The set `V(E')` of vertices incident to at least one edge in `E'`. -/
def edgeVerts [DecidableEq V] (E' : Finset (Sym2 V)) : Finset V :=
  E'.biUnion Sym2.toFinset

/-- The number of edges in `E'` incident to a vertex `v`. -/
def edgeDeg [DecidableEq V] (E' : Finset (Sym2 V)) (v : V) : ℕ :=
  (E'.filter fun e => v ∈ e).card

/-- Total edge weight `w(E') = ∑ e ∈ E', w e`. -/
def edgeWeight (w : Sym2 V → ℕ) (E' : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ E', w e

/-- The simple graph induced by an edge set `C` on its covered vertices `V(C)`. -/
def coverGraph [DecidableEq V] (C : Finset (Sym2 V)) : SimpleGraph (edgeVerts C) :=
  (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce (edgeVerts C : Set V)

/-- The number of cycles (connected components on covered vertices) in a partial cycle cover `C`. -/
noncomputable def partialCycleCoverNumCycles [DecidableEq V] (C : Finset (Sym2 V)) : ℕ :=
  Nat.card (coverGraph C).ConnectedComponent

theorem mem_edgeVerts [DecidableEq V] {E' : Finset (Sym2 V)} {v : V} :
    v ∈ edgeVerts E' ↔ ∃ e ∈ E', v ∈ e := by
  simp [edgeVerts]

@[simp]
theorem edgeVerts_empty [DecidableEq V] : edgeVerts (∅ : Finset (Sym2 V)) = ∅ := by
  simp [edgeVerts]

theorem edgeVerts_union [DecidableEq V] (E₁ E₂ : Finset (Sym2 V)) :
    edgeVerts (E₁ ∪ E₂) = edgeVerts E₁ ∪ edgeVerts E₂ := by
  ext v
  simp only [mem_edgeVerts, mem_union]
  constructor
  · rintro ⟨e, he | he, hve⟩
    · exact Or.inl ⟨e, he, hve⟩
    · exact Or.inr ⟨e, he, hve⟩
  · rintro (⟨e, he, hve⟩ | ⟨e, he, hve⟩)
    · exact ⟨e, Or.inl he, hve⟩
    · exact ⟨e, Or.inr he, hve⟩

theorem edgeDeg_eq_zero_iff [DecidableEq V] {E' : Finset (Sym2 V)} {v : V} :
    edgeDeg E' v = 0 ↔ v ∉ edgeVerts E' := by
  simp [edgeDeg, mem_edgeVerts, Finset.filter_eq_empty_iff]

theorem edgeDeg_eq_card_filter [DecidableEq V] (E' : Finset (Sym2 V)) (v : V) :
    edgeDeg E' v = (E'.filter fun e => v ∈ e).card := by
  rfl

theorem edgeDeg_union_disjoint [DecidableEq V] {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂)
    (v : V) : edgeDeg (E₁ ∪ E₂) v = edgeDeg E₁ v + edgeDeg E₂ v := by
  simp only [edgeDeg, Finset.filter_union]
  exact Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem edgeWeight_eq_sum (w : Sym2 V → ℕ) (E' : Finset (Sym2 V)) :
    edgeWeight w E' = ∑ e ∈ E', w e := by
  rfl

theorem coverGraph_adj [DecidableEq V] {C : Finset (Sym2 V)} {u v : edgeVerts C} :
    (coverGraph C).Adj u v ↔ s(u.1, v.1) ∈ C ∧ u.1 ≠ v.1 := by
  simp [coverGraph, SimpleGraph.fromEdgeSet_adj]

theorem partialCycleCoverNumCycles_eq [DecidableEq V] (C : Finset (Sym2 V)) :
    partialCycleCoverNumCycles C = Nat.card (coverGraph C).ConnectedComponent := by
  rfl

theorem edgeWeight_empty (w : Sym2 V → ℕ) : edgeWeight w ∅ = 0 := by
  simp [edgeWeight]

theorem edgeWeight_singleton (w : Sym2 V → ℕ) (e : Sym2 V) : edgeWeight w {e} = w e := by
  simp [edgeWeight]

theorem edgeWeight_union_disjoint [DecidableEq V] (w : Sym2 V → ℕ) {E₁ E₂ : Finset (Sym2 V)}
    (h : Disjoint E₁ E₂) : edgeWeight w (E₁ ∪ E₂) = edgeWeight w E₁ + edgeWeight w E₂ :=
  Finset.sum_union h

end EdgeSetOps

section GraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `δ[U]` of edges of `G` having at least one endpoint in `U`. -/
def incidentEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ v ∈ U, v ∈ e

/-- An edge subset `M ⊆ E(G)` is a matching if its edges are pairwise vertex-disjoint. -/
@[expose]
def IsMatchingEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂

instance instDecidableIsMatchingEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Decidable (IsMatchingEdgeSet G M) := by
  unfold IsMatchingEdgeSet
  infer_instance

/-- Two edge sets `M₁` and `M₂` are consistent matchings in `G` if both are matchings,
`M₁ ∩ M₂ = ∅`, and `V(M₁) = V(M₂)`. -/
@[expose]
def IsConsistentMatchingPair (G : SimpleGraph V) [DecidableRel G.Adj]
    (M₁ M₂ : Finset (Sym2 V)) : Prop :=
  IsMatchingEdgeSet G M₁ ∧ IsMatchingEdgeSet G M₂ ∧ Disjoint M₁ M₂ ∧
    edgeVerts M₁ = edgeVerts M₂

instance instDecidableIsConsistentMatchingPair (G : SimpleGraph V) [DecidableRel G.Adj]
    (M₁ M₂ : Finset (Sym2 V)) : Decidable (IsConsistentMatchingPair G M₁ M₂) := by
  unfold IsConsistentMatchingPair
  infer_instance

/-- The family `ℳ_{W, ℓ}` of ordered pairs `(M₁, M₂)` of consistent matchings in `G` with
`|M₁| = |M₂| = ℓ / 2` (stated without floor division as `2 * |M₁| = ℓ ∧ 2 * |M₂| = ℓ`) and
total edge weight `w(M₁ ∪ M₂) = W`. -/
noncomputable def consistentMatchingPairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) : Finset (Finset (Sym2 V) × Finset (Sym2 V)) := by
  classical
  exact (G.edgeFinset.powerset ×ˢ G.edgeFinset.powerset).filter fun p =>
    IsConsistentMatchingPair G p.1 p.2 ∧ 2 * p.1.card = ℓ ∧ 2 * p.2.card = ℓ ∧
      edgeWeight w (p.1 ∪ p.2) = W

/-- A partial cycle cover in `G` is an edge set `C ⊆ E(G)` in which every vertex has degree `0`
or `2`. -/
@[expose]
def IsPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset ∧ ∀ v : V, edgeDeg C v = 0 ∨ edgeDeg C v = 2

instance instDecidableIsPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) : Decidable (IsPartialCycleCover G C) := by
  unfold IsPartialCycleCover
  infer_instance

/-- The family `𝒞_{k, ℓ}` of partial cycle covers in `G` with at most `k` cycles covering
exactly `ℓ` vertices. -/
noncomputable def partialCycleCovers (G : SimpleGraph V) [DecidableRel G.Adj]
    (k ℓ : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter fun C =>
    IsPartialCycleCover G C ∧ partialCycleCoverNumCycles C ≤ k ∧ (edgeVerts C).card = ℓ

/-- Decision predicate for Partial Cycle Cover: whether `G` has a partial cycle cover with at
most `k` cycles covering exactly `ℓ` vertices. -/
@[expose]
def HasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : ℕ) : Prop :=
  (partialCycleCovers G k ℓ).Nonempty

theorem mem_incidentEdges {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {e : Sym2 V} :
    e ∈ incidentEdges G U ↔ e ∈ G.edgeFinset ∧ ∃ v ∈ U, v ∈ e := by
  simp [incidentEdges]

@[simp]
theorem incidentEdges_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    incidentEdges G ∅ = ∅ := by
  ext e
  simp [incidentEdges]

theorem incidentEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    incidentEdges G Finset.univ = G.edgeFinset := by
  ext e
  simp only [mem_incidentEdges, mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  exact Sym2.ind (fun u _ => ⟨u, Sym2.mem_mk_left u _⟩) e

theorem incidentEdges_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    incidentEdges G U ⊆ G.edgeFinset :=
  filter_subset _ _

theorem incidentEdges_mono {G : SimpleGraph V} [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    (h : U₁ ⊆ U₂) : incidentEdges G U₁ ⊆ incidentEdges G U₂ := by
  intro e he
  rw [mem_incidentEdges] at he ⊢
  exact ⟨he.1, let ⟨v, hv, hve⟩ := he.2; ⟨v, h hv, hve⟩⟩

theorem incidentEdges_union (G : SimpleGraph V) [DecidableRel G.Adj] (U₁ U₂ : Finset V) :
    incidentEdges G (U₁ ∪ U₂) = incidentEdges G U₁ ∪ incidentEdges G U₂ := by
  ext e
  simp only [mem_incidentEdges, mem_union]
  constructor
  · rintro ⟨he, v, hv | hv, hve⟩
    · exact Or.inl ⟨he, v, hv, hve⟩
    · exact Or.inr ⟨he, v, hv, hve⟩
  · rintro (⟨he, v, hv, hve⟩ | ⟨he, v, hv, hve⟩)
    · exact ⟨he, v, Or.inl hv, hve⟩
    · exact ⟨he, v, Or.inr hv, hve⟩

theorem card_toFinset_of_mem_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
    simp [Sym2.toFinset_mk_eq, hne]

theorem card_edgeVerts_le_two_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {E' : Finset (Sym2 V)} (hE' : E' ⊆ G.edgeFinset) :
    (edgeVerts E').card ≤ 2 * E'.card := by
  calc (edgeVerts E').card
      = (E'.biUnion Sym2.toFinset).card := rfl
    _ ≤ ∑ e ∈ E', e.toFinset.card := card_biUnion_le
    _ = ∑ _e ∈ E', 2 := sum_congr rfl fun e he => card_toFinset_of_mem_edgeFinset (hE' he)
    _ = 2 * E'.card := by simp [Nat.mul_comm]

theorem isMatchingEdgeSet_iff_card_edgeVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsMatchingEdgeSet G M ↔ (edgeVerts M).card = 2 * M.card := by
  have hsum : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
    rw [sum_congr rfl fun e he => card_toFinset_of_mem_edgeFinset (hM he)]
    simp [Nat.mul_comm]
  constructor
  · intro ⟨_, hdisj⟩
    rw [edgeVerts, card_biUnion, hsum]
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hdisj e₁ he₁ e₂ he₂ hne v (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  · intro hcard
    refine ⟨hM, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    have hsplit : M = insert e₁ (insert e₂ ((M.erase e₁).erase e₂)) := by
      ext e
      simp only [mem_insert, mem_erase]
      by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2, he₁, he₂]
    have hnot1 : e₁ ∉ insert e₂ ((M.erase e₁).erase e₂) := by
      simp [hne]
    have hnot2 : e₂ ∉ (M.erase e₁).erase e₂ := notMem_erase _ _
    have hcardM : M.card = ((M.erase e₁).erase e₂).card + 2 := by
      conv_lhs => rw [hsplit]
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2]
    have hsub : ((M.erase e₁).erase e₂) ⊆ G.edgeFinset :=
      (erase_subset _ _).trans ((erase_subset _ _).trans hM)
    have hrest := card_edgeVerts_le_two_mul hsub
    have hunion_lt : (e₁.toFinset ∪ e₂.toFinset).card ≤ 3 := by
      have h12 := card_union_add_card_inter e₁.toFinset e₂.toFinset
      have hc1 := card_toFinset_of_mem_edgeFinset (hM he₁)
      have hc2 := card_toFinset_of_mem_edgeFinset (hM he₂)
      have hinter : 1 ≤ (e₁.toFinset ∩ e₂.toFinset).card :=
        card_pos.mpr ⟨v, mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hv₁, Sym2.mem_toFinset.mpr hv₂⟩⟩
      omega
    have hverts_eq : edgeVerts M =
        (e₁.toFinset ∪ e₂.toFinset) ∪ edgeVerts ((M.erase e₁).erase e₂) := by
      unfold edgeVerts
      conv_lhs => rw [hsplit]
      rw [biUnion_insert, biUnion_insert, Finset.union_assoc]
    have hle : (edgeVerts M).card ≤ 3 + 2 * ((M.erase e₁).erase e₂).card := by
      rw [hverts_eq]
      exact (card_union_le _ _).trans (Nat.add_le_add hunion_lt hrest)
    omega

theorem isMatchingEdgeSet_iff_edgeDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsMatchingEdgeSet G M ↔ ∀ v : V, edgeDeg M v ≤ 1 := by
  constructor
  · intro ⟨_, hdisj⟩ v
    rw [edgeDeg, card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [mem_filter] at he₁ he₂
    by_contra hne
    exact hdisj e₁ he₁.1 e₂ he₂.1 hne v he₁.2 he₂.2
  · intro hdeg
    refine ⟨hM, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    have hle := hdeg v
    have h1 : e₁ ∈ M.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he₁, hv₁⟩
    have h2 : e₂ ∈ M.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he₂, hv₂⟩
    exact hne (card_le_one.mp hle e₁ h1 e₂ h2)

theorem edgeDeg_eq_one_of_isMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) {v : V} (hv : v ∈ edgeVerts M) :
    edgeDeg M v = 1 := by
  have hle := (isMatchingEdgeSet_iff_edgeDeg hM.1).mp hM v
  have hne : edgeDeg M v ≠ 0 := mt edgeDeg_eq_zero_iff.mp (not_not.mpr hv)
  omega

/-- Connection to Mathlib's `SimpleGraph.Subgraph.IsMatching`: an edge-set matching `M` induces
a Mathlib matching subgraph on `V(M)`. -/
def IsMatchingEdgeSet.toSubgraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) : G.Subgraph where
  verts := (edgeVerts M : Set V)
  Adj u v := s(u, v) ∈ M
  adj_sub h := SimpleGraph.mem_edgeFinset.mp (hM.1 h)
  edge_vert h := mem_edgeVerts.mpr ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩

theorem IsMatchingEdgeSet.toSubgraph_isMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) : hM.toSubgraph.IsMatching := by
  intro v hv
  obtain ⟨e, heM, hve⟩ := mem_edgeVerts.mp hv
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · refine ⟨b, heM, fun w hw => ?_⟩
      by_cases heq : s(v, w) = s(v, b)
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · exact False.elim (hM.2 _ hw _ heM heq v (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v b))
    · refine ⟨a, show s(v, a) ∈ M by rwa [Sym2.eq_swap], fun w hw => ?_⟩
      by_cases heq : s(v, w) = s(a, v)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      · exact False.elim (hM.2 _ hw _ heM heq v (Sym2.mem_mk_left v w) (Sym2.mem_mk_right a v))

theorem sum_edgeDeg_eq_two_mul_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {E' : Finset (Sym2 V)} (hE' : E' ⊆ G.edgeFinset) :
    ∑ v : V, edgeDeg E' v = 2 * E'.card := by
  have h1 : ∑ v : V, edgeDeg E' v = ∑ e ∈ E', e.toFinset.card := by
    simp only [edgeDeg, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← card_eq_sum_ones]
    have hfilt : (univ.filter fun v : V => v ∈ e) = e.toFinset := by
      ext v; simp
    rw [← sum_filter, hfilt, card_eq_sum_ones]
  rw [h1, sum_congr rfl fun e he => card_toFinset_of_mem_edgeFinset (hE' he)]
  simp [Nat.mul_comm]

theorem card_eq_card_edgeVerts_of_isPartialCycleCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hC : IsPartialCycleCover G C) :
    C.card = (edgeVerts C).card := by
  have hhand := sum_edgeDeg_eq_two_mul_card hC.1
  have hsum : ∑ v : V, edgeDeg C v = 2 * (edgeVerts C).card := by
    rw [← sum_subset (subset_univ (edgeVerts C))]
    · have hcongr : ∑ v ∈ edgeVerts C, edgeDeg C v = ∑ _v ∈ edgeVerts C, 2 := by
        refine sum_congr rfl fun v hv => ?_
        rcases hC.2 v with h0 | h2
        · exact False.elim (edgeDeg_eq_zero_iff.mp h0 hv)
        · exact h2
      rw [hcongr]
      simp [Nat.mul_comm]
    · intro v _ hv
      exact edgeDeg_eq_zero_iff.mpr hv
  omega

theorem mem_consistentMatchingPairs {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {W ℓ : ℕ} {p : Finset (Sym2 V) × Finset (Sym2 V)} :
    p ∈ consistentMatchingPairs G w W ℓ ↔
      IsConsistentMatchingPair G p.1 p.2 ∧ 2 * p.1.card = ℓ ∧ 2 * p.2.card = ℓ ∧
        edgeWeight w (p.1 ∪ p.2) = W := by
  classical
  simp only [consistentMatchingPairs, mem_filter, mem_product, mem_powerset, and_iff_right_iff_imp]
  intro ⟨hcons, _⟩
  exact ⟨hcons.1.1, hcons.2.1.1⟩

theorem mem_partialCycleCovers {G : SimpleGraph V} [DecidableRel G.Adj]
    {k ℓ : ℕ} {C : Finset (Sym2 V)} :
    C ∈ partialCycleCovers G k ℓ ↔
      IsPartialCycleCover G C ∧ partialCycleCoverNumCycles C ≤ k ∧ (edgeVerts C).card = ℓ := by
  classical
  simp only [partialCycleCovers, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro ⟨hC, _⟩
  exact hC.1

omit [DecidableEq V] in
theorem isMatchingEdgeSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} :
    IsMatchingEdgeSet G M ↔
      M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂ := by
  rfl

theorem isConsistentMatchingPair_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} :
    IsConsistentMatchingPair G M₁ M₂ ↔
      IsMatchingEdgeSet G M₁ ∧ IsMatchingEdgeSet G M₂ ∧ Disjoint M₁ M₂ ∧
        edgeVerts M₁ = edgeVerts M₂ := by
  rfl

theorem isPartialCycleCover_iff {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)} :
    IsPartialCycleCover G C ↔
      C ⊆ G.edgeFinset ∧ ∀ v : V, edgeDeg C v = 0 ∨ edgeDeg C v = 2 := by
  rfl

theorem hasPartialCycleCover_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k ℓ : ℕ} :
    HasPartialCycleCover G k ℓ ↔ (partialCycleCovers G k ℓ).Nonempty := by
  rfl

end GraphDefs

/-! ### Doubled vertex sets `W⁺` -/

section DoubleVerts

variable {V : Type*}

/-- The doubled vertex set `W⁺ = {v, v + n | v ∈ W}`, represented canonically in `V ⊕ V`. -/
def doubleVerts (W : Finset V) : Finset (V ⊕ V) := W.disjSum W

theorem mem_doubleVerts_inl {W : Finset V} {v : V} :
    Sum.inl v ∈ doubleVerts W ↔ v ∈ W := by
  simp [doubleVerts]

theorem mem_doubleVerts_inr {W : Finset V} {v : V} :
    Sum.inr v ∈ doubleVerts W ↔ v ∈ W := by
  simp [doubleVerts]

@[simp]
theorem doubleVerts_empty : doubleVerts (∅ : Finset V) = ∅ := by
  simp [doubleVerts]

@[simp]
theorem doubleVerts_univ [Fintype V] : doubleVerts (Finset.univ : Finset V) = Finset.univ := by
  ext x
  cases x <;> simp [doubleVerts]

theorem doubleVerts_union [DecidableEq V] (W₁ W₂ : Finset V) :
    doubleVerts (W₁ ∪ W₂) = doubleVerts W₁ ∪ doubleVerts W₂ := by
  ext x
  cases x <;> simp [doubleVerts]

theorem doubleVerts_disjoint {W₁ W₂ : Finset V} (h : Disjoint W₁ W₂) :
    Disjoint (doubleVerts W₁) (doubleVerts W₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  cases x with
  | inl v =>
    exact Finset.disjoint_left.mp h (mem_doubleVerts_inl.mp hx1) (mem_doubleVerts_inl.mp hx2)
  | inr v =>
    exact Finset.disjoint_left.mp h (mem_doubleVerts_inr.mp hx1) (mem_doubleVerts_inr.mp hx2)

theorem doubleVerts_biUnion {ι : Type*} [DecidableEq V] (s : Finset ι) (f : ι → Finset V) :
    doubleVerts (s.biUnion f) = s.biUnion fun i => doubleVerts (f i) := by
  ext x
  cases x <;> simp [doubleVerts]

theorem doubleVerts_singleton [DecidableEq V] (v : V) :
    doubleVerts ({v} : Finset V) = {Sum.inl v, Sum.inr v} := by
  ext x
  cases x <;> simp [doubleVerts]

theorem card_doubleVerts (W : Finset V) : (doubleVerts W).card = 2 * W.card := by
  simp [doubleVerts, two_mul]

end DoubleVerts

/-! ### Elimination forests and treedepth notation -/

section ElimForest

/-- A rooted forest on a vertex type `V`, represented by its parent map `parent : V → V` where
roots are fixed points (`parent r = r`) and every vertex reaches a root in finitely many steps. -/
@[ext]
structure RootedForest (V : Type*) where
  /-- Parent of each node, with roots mapping to themselves. -/
  parent : V → V
  /-- Every node reaches a root by iterating `parent`. -/
  reachesRoot : ∀ v : V, ∃ k : ℕ, parent (parent^[k] v) = parent^[k] v

namespace RootedForest

section Basic

variable {V : Type*} (T : RootedForest V)

/-- Whether `v` is a root of `T`. -/
@[expose]
def IsRoot (v : V) : Prop := T.parent v = v

/-- Ancestor relation: `u` is an ancestor of `v` in `T` (including `u = v`). -/
@[expose]
def IsAncestor (u v : V) : Prop := ∃ k : ℕ, T.parent^[k] v = u

/-- Distance (number of edges) from `v` up to its root in `T`. -/
noncomputable def distToRoot (v : V) : ℕ := by
  classical
  exact Nat.find (T.reachesRoot v)

/-- Vertex-count depth of `v` in `T`: `1` at a root, `depthOf (parent v) + 1` otherwise. -/
noncomputable def depthOf (v : V) : ℕ := T.distToRoot v + 1

/-- The root of the tree of `T` containing `v`. -/
noncomputable def rootOf (v : V) : V := T.parent^[T.distToRoot v] v

/-- The underlying undirected simple graph of the rooted forest `T`. -/
def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ (T.parent u = v ∨ T.parent v = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem parent_rootOf (v : V) : T.parent (T.rootOf v) = T.rootOf v := by
  classical
  exact Nat.find_spec (T.reachesRoot v)

theorem iterate_parent_of_isRoot {r : V} (hr : T.IsRoot r) (k : ℕ) :
    T.parent^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hr]

theorem distToRoot_eq_zero_iff {v : V} : T.distToRoot v = 0 ↔ T.IsRoot v := by
  classical
  unfold distToRoot IsRoot
  rw [Nat.find_eq_zero]
  rfl

theorem distToRoot_le_of_iterate_eq {v : V} {k : ℕ}
    (hk : T.parent (T.parent^[k] v) = T.parent^[k] v) : T.distToRoot v ≤ k := by
  classical
  unfold distToRoot
  exact Nat.find_min' _ hk

theorem distToRoot_eq_add_one {v : V} (hv : ¬T.IsRoot v) :
    T.distToRoot v = T.distToRoot (T.parent v) + 1 := by
  classical
  have hpos : 0 < T.distToRoot v := Nat.pos_of_ne_zero (mt T.distToRoot_eq_zero_iff.mp hv)
  have hspec : T.parent (T.parent^[T.distToRoot v] v) = T.parent^[T.distToRoot v] v :=
    Nat.find_spec (T.reachesRoot v)
  have hle1 : T.distToRoot (T.parent v) ≤ T.distToRoot v - 1 := by
    refine Nat.find_min' _ ?_
    have hk : (T.distToRoot v - 1).succ = T.distToRoot v := by omega
    rw [← Function.iterate_succ_apply, hk]
    exact hspec
  have hle2 : T.distToRoot v ≤ T.distToRoot (T.parent v) + 1 := by
    refine Nat.find_min' _ ?_
    rw [Function.iterate_succ_apply]
    exact Nat.find_spec (T.reachesRoot (T.parent v))
  omega

theorem distToRoot_parent_lt {v : V} (hv : ¬T.IsRoot v) :
    T.distToRoot (T.parent v) < T.distToRoot v := by
  rw [T.distToRoot_eq_add_one hv]
  omega

theorem distToRoot_parent_le (v : V) : T.distToRoot (T.parent v) ≤ T.distToRoot v := by
  by_cases hv : T.IsRoot v
  · rw [hv]
  · exact (T.distToRoot_parent_lt hv).le

theorem distToRoot_iterate_eq (v : V) (k : ℕ) :
    T.distToRoot (T.parent^[k] v) = T.distToRoot v - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : T.IsRoot (T.parent^[k] v)
    · have h0 : T.distToRoot (T.parent^[k] v) = 0 := T.distToRoot_eq_zero_iff.mpr hr
      rw [hr, h0]
      omega
    · have hstep := T.distToRoot_eq_add_one hr
      omega

theorem rootOf_parent (v : V) : T.rootOf (T.parent v) = T.rootOf v := by
  by_cases hv : T.IsRoot v
  · rw [hv]
  · unfold rootOf
    rw [T.distToRoot_eq_add_one hv, Function.iterate_succ_apply]

theorem rootOf_iterate (v : V) (k : ℕ) : T.rootOf (T.parent^[k] v) = T.rootOf v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', T.rootOf_parent, ih]

theorem isAncestor_refl (v : V) : T.IsAncestor v v := ⟨0, rfl⟩

theorem isAncestor_parent (v : V) : T.IsAncestor (T.parent v) v := ⟨1, rfl⟩

theorem isAncestor_rootOf (v : V) : T.IsAncestor (T.rootOf v) v :=
  ⟨T.distToRoot v, rfl⟩

theorem isRoot_iff {v : V} : T.IsRoot v ↔ T.parent v = v := by rfl

theorem isAncestor_iff {u v : V} : T.IsAncestor u v ↔ ∃ k : ℕ, T.parent^[k] v = u := by rfl

theorem depthOf_eq (v : V) : T.depthOf v = T.distToRoot v + 1 := by rfl

theorem rootOf_eq (v : V) : T.rootOf v = T.parent^[T.distToRoot v] v := by rfl

theorem toSimpleGraph_adj {u v : V} :
    T.toSimpleGraph.Adj u v ↔ u ≠ v ∧ (T.parent u = v ∨ T.parent v = u) := by
  rfl

end Basic

section AncestorOrder

variable {V : Type*} {T : RootedForest V}

theorem IsAncestor.trans {u v w : V} (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) :
    T.IsAncestor u w := by
  rcases huv with ⟨k₁, rfl⟩
  rcases hvw with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, Function.iterate_add_apply _ k₁ k₂ w⟩

theorem IsAncestor.rootOf_eq {u v : V} (h : T.IsAncestor u v) : T.rootOf u = T.rootOf v := by
  rcases h with ⟨k, rfl⟩
  exact T.rootOf_iterate v k

theorem IsAncestor.distToRoot_le {u v : V} (h : T.IsAncestor u v) :
    T.distToRoot u ≤ T.distToRoot v := by
  rcases h with ⟨k, rfl⟩
  rw [T.distToRoot_iterate_eq]
  exact Nat.sub_le _ _

theorem IsAncestor.iterate_dist_sub_eq {u v : V} (h : T.IsAncestor u v) :
    T.parent^[T.distToRoot v - T.distToRoot u] v = u := by
  rcases h with ⟨k, rfl⟩
  rw [T.distToRoot_iterate_eq]
  by_cases hle : k ≤ T.distToRoot v
  · rw [show T.distToRoot v - (T.distToRoot v - k) = k by omega]
  · have hsub : T.distToRoot v - k = 0 := by omega
    rw [hsub, Nat.sub_zero]
    have hk : k = (k - T.distToRoot v) + T.distToRoot v := by omega
    conv_rhs => rw [hk, Function.iterate_add_apply]
    exact (T.iterate_parent_of_isRoot (T.parent_rootOf v) _).symm

theorem IsAncestor.antisymm {u v : V} (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) :
    u = v := by
  have hdeq : T.distToRoot u = T.distToRoot v := le_antisymm huv.distToRoot_le hvu.distToRoot_le
  have hit := huv.iterate_dist_sub_eq
  rw [hdeq, Nat.sub_self] at hit
  exact hit.symm

theorem IsAncestor.distToRoot_lt_of_ne {u v : V} (h : T.IsAncestor u v) (hne : u ≠ v) :
    T.distToRoot u < T.distToRoot v := by
  have hle := h.distToRoot_le
  refine lt_of_le_of_ne hle fun heq => hne ?_
  have hit := h.iterate_dist_sub_eq
  rw [heq, Nat.sub_self] at hit
  exact hit.symm

theorem IsAncestor.total {u₁ u₂ v : V} (h₁ : T.IsAncestor u₁ v) (h₂ : T.IsAncestor u₂ v) :
    T.IsAncestor u₁ u₂ ∨ T.IsAncestor u₂ u₁ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  rcases le_total k₁ k₂ with hle | hle
  · exact Or.inr ⟨k₂ - k₁, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩
  · exact Or.inl ⟨k₁ - k₂, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩

end AncestorOrder

/-- The underlying graph of a `RootedForest` is acyclic (`SimpleGraph.IsAcyclic`). -/
theorem toSimpleGraph_isAcyclic {V : Type*} (T : RootedForest V) : T.toSimpleGraph.IsAcyclic := by
  classical
  intro v c hc
  have hsupp_ne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image T.distToRoot hsupp_ne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hmax' : ∀ x ∈ c'.support, T.distToRoot x ≤ T.distToRoot m := fun x hx =>
    hm_max x (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp hx))
  have hpar_of_adj : ∀ {u}, T.toSimpleGraph.Adj m u → u ∈ c'.support → u = T.parent m := by
    intro u hadj hu
    rcases hadj with ⟨hne, hpm | hpu⟩
    · exact hpm.symm
    · exfalso
      have hnotroot : ¬T.IsRoot u := fun hr => hne (hpu.symm.trans hr)
      have hlt := T.distToRoot_parent_lt hnotroot
      rw [hpu] at hlt
      exact absurd (hmax' u hu) (not_le.mpr hlt)
  cases hcf : c' with
  | nil => simp [hcf] at hlen
  | cons hadj1 w1 =>
    rename_i u₁
    have hu₁_supp : u₁ ∈ c'.support := by
      rw [hcf, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ w1.start_mem_support
    have h1 : u₁ = T.parent m := hpar_of_adj hadj1 hu₁_supp
    cases hcr : c'.reverse with
    | nil =>
      have hlen_rev : c'.reverse.length = c'.length := SimpleGraph.Walk.length_reverse c'
      simp [hcr] at hlen_rev
      omega
    | cons hadj2 w2 =>
      rename_i u₂
      have hu₂_supp : u₂ ∈ c'.support := by
        have hmem : u₂ ∈ c'.reverse.support := by
          rw [hcr, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ w2.start_mem_support
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      have h2 : u₂ = T.parent m := hpar_of_adj hadj2 hu₂_supp
      have hnd : c'.edges.Nodup := hc'.edges_nodup
      have hedg_len : c'.edges.length = c'.length := SimpleGraph.Walk.length_edges c'
      have hfirst : c'.edges[0]'(by omega) = s(m, u₁) := by
        simp [hcf]
      have hlast : c'.edges[c'.edges.length - 1]'(by omega) = s(m, u₂) := by
        have hrev_eq : c'.reverse.edges = c'.edges.reverse := SimpleGraph.Walk.edges_reverse c'
        have hrev0 : c'.reverse.edges[0]'(by rw [hrev_eq, List.length_reverse]; omega) =
            s(m, u₂) := by simp [hcr]
        rw [← hrev0]
        simp [hrev_eq, List.getElem_reverse]
      have hne_idx : (0 : ℕ) ≠ c'.edges.length - 1 := by omega
      have hne_edge : c'.edges[0]'(by omega) ≠ c'.edges[c'.edges.length - 1]'(by omega) :=
        fun h => hne_idx ((List.Nodup.getElem_inj_iff hnd).mp h)
      rw [hfirst, hlast, h1, h2] at hne_edge
      exact hne_edge rfl

section FiniteForest

variable {V : Type*} [Fintype V] (T : RootedForest V)

/-- The depth `τ` of a finite rooted forest `T`: maximum number of vertices on a root-to-node
path (`0` when `V` is empty). -/
noncomputable def depth : ℕ := Finset.univ.sup T.depthOf

/-- The closed subtree `tree[v]` of descendants of `v` (including `v`). -/
noncomputable def subtreeClosed (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => T.IsAncestor v u

/-- The closed ancestor path `tail[v]` of ancestors of `v` (including `v`). -/
noncomputable def tailClosed (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => T.IsAncestor u v

theorem depthOf_le_depth (v : V) : T.depthOf v ≤ T.depth :=
  Finset.le_sup (f := T.depthOf) (Finset.mem_univ v)

theorem depth_le_iff {d : ℕ} : T.depth ≤ d ↔ ∀ v : V, T.depthOf v ≤ d := by
  simp [depth]

theorem distToRoot_lt_depth (v : V) : T.distToRoot v < T.depth := by
  have := T.depthOf_le_depth v
  unfold depthOf at this
  omega

theorem mem_subtreeClosed {v u : V} : u ∈ T.subtreeClosed v ↔ T.IsAncestor v u := by
  classical
  simp [subtreeClosed]

theorem mem_tailClosed {v u : V} : u ∈ T.tailClosed v ↔ T.IsAncestor u v := by
  classical
  simp [tailClosed]

theorem self_mem_subtreeClosed (v : V) : v ∈ T.subtreeClosed v :=
  T.mem_subtreeClosed.mpr (T.isAncestor_refl v)

theorem self_mem_tailClosed (v : V) : v ∈ T.tailClosed v :=
  T.mem_tailClosed.mpr (T.isAncestor_refl v)

theorem card_tailClosed (v : V) : (T.tailClosed v).card = T.depthOf v := by
  classical
  have hbij : T.tailClosed v = (Finset.range (T.distToRoot v + 1)).image fun k =>
      T.parent^[k] v := by
    ext u
    simp only [mem_tailClosed, mem_image, mem_range]
    constructor
    · intro hu
      have hle := hu.distToRoot_le
      exact ⟨T.distToRoot v - T.distToRoot u, by omega, hu.iterate_dist_sub_eq⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
  rw [hbij, card_image_of_injOn, card_range]
  · rfl
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, mem_range] at hk₁ hk₂
    have h1 := congrArg T.distToRoot heq
    rw [T.distToRoot_iterate_eq, T.distToRoot_iterate_eq] at h1
    omega

theorem card_tailClosed_le_depth (v : V) : (T.tailClosed v).card ≤ T.depth := by
  rw [T.card_tailClosed]
  exact T.depthOf_le_depth v

end FiniteForest

section DecidableFiniteForest

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedForest V)

/-- The set of roots of `T`. -/
def roots : Finset V := Finset.univ.filter fun v => T.parent v = v

/-- The set `children(v)` of children of node `v` in `T`. -/
def children (v : V) : Finset V := Finset.univ.filter fun u => u ≠ v ∧ T.parent u = v

/-- The strict subtree `tree(v) = tree[v] \ {v}`. -/
noncomputable def subtreeOpen (v : V) : Finset V := (T.subtreeClosed v).erase v

/-- The strict ancestor path `tail(v) = tail[v] \ {v}`. -/
noncomputable def tailOpen (v : V) : Finset V := (T.tailClosed v).erase v

/-- The broom `broom[v] = {v} ∪ tail(v) ∪ tree(v)`. -/
noncomputable def broomClosed (v : V) : Finset V := T.tailClosed v ∪ T.subtreeClosed v

theorem mem_roots {v : V} : v ∈ T.roots ↔ T.IsRoot v := by
  simp [roots, IsRoot]

theorem mem_children {v u : V} : u ∈ T.children v ↔ u ≠ v ∧ T.parent u = v := by
  simp [children]

theorem mem_subtreeOpen {v u : V} : u ∈ T.subtreeOpen v ↔ u ≠ v ∧ T.IsAncestor v u := by
  simp [subtreeOpen, mem_subtreeClosed]

theorem mem_tailOpen {v u : V} : u ∈ T.tailOpen v ↔ u ≠ v ∧ T.IsAncestor u v := by
  simp [tailOpen, mem_tailClosed]

theorem insert_subtreeOpen (v : V) : insert v (T.subtreeOpen v) = T.subtreeClosed v :=
  insert_erase (T.self_mem_subtreeClosed v)

theorem insert_tailOpen (v : V) : insert v (T.tailOpen v) = T.tailClosed v :=
  insert_erase (T.self_mem_tailClosed v)

theorem notMem_tailOpen_self (v : V) : v ∉ T.tailOpen v :=
  notMem_erase v (T.tailClosed v)

theorem notMem_subtreeOpen_self (v : V) : v ∉ T.subtreeOpen v :=
  notMem_erase v (T.subtreeClosed v)

theorem tailOpen_subset_tailClosed (v : V) : T.tailOpen v ⊆ T.tailClosed v :=
  erase_subset v (T.tailClosed v)

theorem disjoint_subtreeOpen_tailClosed (v : V) :
    Disjoint (T.subtreeOpen v) (T.tailClosed v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_subtreeOpen] at hu1
  rw [mem_tailClosed] at hu2
  exact hu1.1 (hu2.antisymm hu1.2)

theorem disjoint_subtreeClosed_tailOpen (v : V) :
    Disjoint (T.subtreeClosed v) (T.tailOpen v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_subtreeClosed] at hu1
  rw [mem_tailOpen] at hu2
  exact hu2.1 (hu2.2.antisymm hu1)

theorem tailOpen_of_child {v u : V} (hu : u ∈ T.children v) :
    T.tailOpen u = T.tailClosed v := by
  rw [mem_children] at hu
  ext w
  rw [mem_tailOpen, mem_tailClosed]
  constructor
  · rintro ⟨hne, hw⟩
    have hlt := hw.distToRoot_lt_of_ne hne
    have hiter := hw.iterate_dist_sub_eq
    have hstep : T.distToRoot u - T.distToRoot w = (T.distToRoot u - T.distToRoot w - 1) + 1 := by
      omega
    rw [hstep, Function.iterate_succ_apply, hu.2] at hiter
    exact ⟨_, hiter⟩
  · intro hw
    have hvu : T.IsAncestor v u := ⟨1, hu.2⟩
    have hanc : T.IsAncestor w u := hw.trans hvu
    have hnotroot : ¬T.IsRoot u := fun hr => hu.1 (hr.symm.trans hu.2)
    have hlt : T.distToRoot w < T.distToRoot u := by
      have h1 := hw.distToRoot_le
      have h2 := T.distToRoot_parent_lt hnotroot
      rw [hu.2] at h2
      omega
    exact ⟨fun heq => by subst heq; omega, hanc⟩

theorem children_disjoint_subtreeClosed (v : V) :
    (T.children v : Set V).PairwiseDisjoint T.subtreeClosed := by
  intro u₁ hu₁ u₂ hu₂ hne
  change Disjoint (T.subtreeClosed u₁) (T.subtreeClosed u₂)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_subtreeClosed] at hw₁ hw₂
  rw [Finset.mem_coe, mem_children] at hu₁ hu₂
  have hd1 : T.distToRoot u₁ = T.distToRoot v + 1 := by
    rw [T.distToRoot_eq_add_one (fun hr => hu₁.1 (hr.symm.trans hu₁.2)), hu₁.2]
  have hd2 : T.distToRoot u₂ = T.distToRoot v + 1 := by
    rw [T.distToRoot_eq_add_one (fun hr => hu₂.1 (hr.symm.trans hu₂.2)), hu₂.2]
  rcases hw₁.total hw₂ with h12 | h21
  · exact hne (by
      by_contra h
      have := h12.distToRoot_lt_of_ne h
      omega)
  · exact hne (by
      by_contra h
      have := h21.distToRoot_lt_of_ne (Ne.symm h)
      omega)

theorem biUnion_children_subtreeClosed (v : V) :
    (T.children v).biUnion T.subtreeClosed = T.subtreeOpen v := by
  ext w
  simp only [mem_biUnion, mem_children, mem_subtreeClosed, mem_subtreeOpen]
  constructor
  · rintro ⟨u, ⟨huv, hpu⟩, huw⟩
    have hvu : T.IsAncestor v u := ⟨1, hpu⟩
    have hvw : T.IsAncestor v w := hvu.trans huw
    have hnotroot : ¬T.IsRoot u := fun hr => huv (hr.symm.trans hpu)
    have hlt : T.distToRoot v < T.distToRoot w := by
      have h1 := huw.distToRoot_le
      have h2 := T.distToRoot_parent_lt hnotroot
      rw [hpu] at h2
      omega
    exact ⟨fun heq => by subst heq; omega, hvw⟩
  · rintro ⟨hwv, hvw⟩
    have hlt := hvw.distToRoot_lt_of_ne hwv.symm
    let d := T.distToRoot w - T.distToRoot v - 1
    refine ⟨T.parent^[d] w, ⟨?_, ?_⟩, ⟨d, rfl⟩⟩
    · intro heq
      have hdw : T.distToRoot (T.parent^[d] w) = T.distToRoot v + 1 := by
        rw [T.distToRoot_iterate_eq]
        omega
      rw [heq] at hdw
      omega
    · have hiter := hvw.iterate_dist_sub_eq
      have hstep : T.distToRoot w - T.distToRoot v = d + 1 := by omega
      rw [hstep, Function.iterate_succ_apply'] at hiter
      exact hiter

theorem subtreeOpen_eq_empty_iff (v : V) :
    T.subtreeOpen v = ∅ ↔ T.children v = ∅ := by
  rw [← T.biUnion_children_subtreeClosed]
  constructor
  · intro h
    ext u
    simp only [notMem_empty, iff_false]
    intro hu
    have hmem : u ∈ (T.children v).biUnion T.subtreeClosed :=
      mem_biUnion.mpr ⟨u, hu, T.self_mem_subtreeClosed u⟩
    rw [h] at hmem
    exact notMem_empty u hmem
  · intro h
    simp [h]

theorem roots_disjoint_subtreeClosed :
    (T.roots : Set V).PairwiseDisjoint T.subtreeClosed := by
  intro r₁ hr₁ r₂ hr₂ hne
  change Disjoint (T.subtreeClosed r₁) (T.subtreeClosed r₂)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_subtreeClosed] at hw₁ hw₂
  rw [Finset.mem_coe, mem_roots] at hr₁ hr₂
  have h1 : T.rootOf r₁ = T.rootOf w := hw₁.rootOf_eq
  have h2 : T.rootOf r₂ = T.rootOf w := hw₂.rootOf_eq
  have hr1 : T.rootOf r₁ = r₁ := by
    unfold rootOf
    rw [T.distToRoot_eq_zero_iff.mpr hr₁]
    rfl
  have hr2 : T.rootOf r₂ = r₂ := by
    unfold rootOf
    rw [T.distToRoot_eq_zero_iff.mpr hr₂]
    rfl
  exact hne (hr1.symm.trans (h1.trans (h2.symm.trans hr2)))

theorem biUnion_roots_subtreeClosed :
    T.roots.biUnion T.subtreeClosed = Finset.univ := by
  ext w
  simp only [mem_biUnion, mem_roots, mem_subtreeClosed, mem_univ, iff_true]
  exact ⟨T.rootOf w, T.parent_rootOf w, T.isAncestor_rootOf w⟩

theorem card_tailOpen (v : V) : (T.tailOpen v).card = T.distToRoot v := by
  have h := T.card_tailClosed v
  have hv_not : v ∉ T.tailOpen v := notMem_erase v (T.tailClosed v)
  rw [← T.insert_tailOpen v, card_insert_of_notMem hv_not] at h
  unfold depthOf at h
  omega

theorem card_tailOpen_lt_depth (v : V) : (T.tailOpen v).card < T.depth := by
  rw [T.card_tailOpen]
  exact T.distToRoot_lt_depth v

theorem tailOpen_of_isRoot {r : V} (hr : T.IsRoot r) : T.tailOpen r = ∅ := by
  rw [← Finset.card_eq_zero, T.card_tailOpen, T.distToRoot_eq_zero_iff]
  exact hr

end DecidableFiniteForest

end RootedForest

/-- An elimination forest `T` for a simple graph `G`: a rooted forest on the same vertex set
such that for every edge `{u, v}` of `G`, either `u` is an ancestor of `v` or `v` is an ancestor
of `u`. -/
@[ext]
structure EliminationForest {V : Type*} (G : SimpleGraph V) extends RootedForest V where
  /-- Every edge of `G` connects an ancestor-descendant pair in the forest. -/
  adj_comparable : ∀ ⦃u v : V⦄, G.Adj u v →
    toRootedForest.IsAncestor u v ∨ toRootedForest.IsAncestor v u

namespace EliminationForest

section Structural

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Whether an elimination forest is a single rooted tree with root `r`. -/
@[expose]
def IsEliminationTree (T : EliminationForest G) (r : V) : Prop :=
  ∀ v : V, T.toRootedForest.IsAncestor r v

theorem subtreeClosed_root_eq_univ {T : EliminationForest G} {r : V}
    (hT : T.IsEliminationTree r) : T.subtreeClosed r = Finset.univ := by
  ext v
  simp [RootedForest.mem_subtreeClosed, hT v]

omit [Fintype V] in
theorem isEliminationTree_iff {T : EliminationForest G} {r : V} :
    T.IsEliminationTree r ↔ ∀ v : V, T.toRootedForest.IsAncestor r v := by
  rfl

end Structural

section DecidableStructural

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem roots_eq_singleton_of_isEliminationTree {T : EliminationForest G} {r : V}
    (hT : T.IsEliminationTree r) : T.roots = {r} := by
  ext u
  simp only [RootedForest.mem_roots, mem_singleton]
  constructor
  · intro hu
    have hanc := hT u
    rcases hanc with ⟨k, hk⟩
    rw [T.iterate_parent_of_isRoot hu k] at hk
    exact hk
  · intro hur
    subst hur
    have hpar := hT (T.parent u)
    exact (hpar.antisymm (T.isAncestor_parent u)).symm

/-- No edge of `G` has endpoints in two distinct child subtrees `tree[u₁]` and `tree[u₂]`. -/
theorem not_adj_between_children (T : EliminationForest G) {v u₁ u₂ x y : V}
    (hu₁ : u₁ ∈ T.children v) (hu₂ : u₂ ∈ T.children v) (hne : u₁ ≠ u₂)
    (hx : x ∈ T.subtreeClosed u₁) (hy : y ∈ T.subtreeClosed u₂) : ¬G.Adj x y := by
  intro hadj
  rw [RootedForest.mem_subtreeClosed] at hx hy
  have hdisj := T.children_disjoint_subtreeClosed v hu₁ hu₂ hne
  rcases T.adj_comparable hadj with hxy | hyx
  · exact Finset.disjoint_left.mp hdisj
      (T.mem_subtreeClosed.mpr (hx.trans hxy)) (T.mem_subtreeClosed.mpr hy)
  · exact Finset.disjoint_left.mp hdisj
      (T.mem_subtreeClosed.mpr hx) (T.mem_subtreeClosed.mpr (hy.trans hyx))

/-- Every edge incident to `tree[u]` has both endpoints in `tree[u] ∪ tail(u)`. -/
theorem endpoint_mem_subtreeClosed_or_tailOpen (T : EliminationForest G) {u x y : V}
    (hadj : G.Adj x y) (hx : x ∈ T.subtreeClosed u) :
    y ∈ T.subtreeClosed u ∨ y ∈ T.tailOpen u := by
  rw [RootedForest.mem_subtreeClosed] at hx ⊢
  rw [RootedForest.mem_tailOpen]
  rcases T.adj_comparable hadj with hxy | hyx
  · exact Or.inl (hx.trans hxy)
  · rcases hyx.total hx with hyu | huy
    · by_cases heq : y = u
      · exact Or.inl (heq ▸ T.isAncestor_refl u)
      · exact Or.inr ⟨heq, hyu⟩
    · exact Or.inl huy

/-- No edge of `G` connects vertices in trees of two distinct roots of `T`. -/
theorem not_adj_between_roots (T : EliminationForest G) {r₁ r₂ x y : V}
    (hr₁ : r₁ ∈ T.roots) (hr₂ : r₂ ∈ T.roots) (hne : r₁ ≠ r₂)
    (hx : x ∈ T.subtreeClosed r₁) (hy : y ∈ T.subtreeClosed r₂) : ¬G.Adj x y := by
  intro hadj
  rw [RootedForest.mem_subtreeClosed] at hx hy
  have hroot_xy : T.rootOf x = T.rootOf y := by
    rcases T.adj_comparable hadj with hxy | hyx
    · exact hxy.rootOf_eq
    · exact hyx.rootOf_eq.symm
  have h1 : T.rootOf r₁ = r₁ := by
    unfold RootedForest.rootOf
    rw [T.distToRoot_eq_zero_iff.mpr (T.mem_roots.mp hr₁)]
    rfl
  have h2 : T.rootOf r₂ = r₂ := by
    unfold RootedForest.rootOf
    rw [T.distToRoot_eq_zero_iff.mpr (T.mem_roots.mp hr₂)]
    rfl
  exact hne (h1.symm.trans (hx.rootOf_eq.trans (hroot_xy.trans (hy.rootOf_eq.symm.trans h2))))

end DecidableStructural

section Edges

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The set `E(v, tail(v))` of edges of `G` connecting `v` to a strict ancestor in `tail(v)`. -/
noncomputable def backEdges (T : EliminationForest G) (v : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => v ∈ e ∧ ∃ u ∈ T.tailOpen v, e = s(u, v)

theorem mem_backEdges (T : EliminationForest G) {v : V} {e : Sym2 V} :
    e ∈ T.backEdges v ↔ e ∈ G.edgeFinset ∧ v ∈ e ∧ ∃ u ∈ T.tailOpen v, e = s(u, v) := by
  simp [backEdges]

theorem backEdges_subset_edgeFinset (T : EliminationForest G) (v : V) :
    T.backEdges v ⊆ G.edgeFinset :=
  filter_subset _ _

theorem backEdges_eq_image (T : EliminationForest G) (v : V) :
    T.backEdges v = ((T.tailOpen v).filter fun u => G.Adj u v).image (fun u => s(u, v)) := by
  ext e
  simp only [mem_backEdges, mem_image, mem_filter]
  constructor
  · rintro ⟨he, _, u, hu, rfl⟩
    exact ⟨u, ⟨hu, SimpleGraph.mem_edgeFinset.mp he⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hadj⟩, rfl⟩
    exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_right u v, u, hu, rfl⟩

/-- The sets `δ[tree[u]]` for `u ∈ children(v)` are pairwise disjoint. -/
theorem incidentEdges_children_disjoint (T : EliminationForest G) (v : V) :
    (T.children v : Set V).PairwiseDisjoint (fun u => incidentEdges G (T.subtreeClosed u)) := by
  intro u₁ hu₁ u₂ hu₂ hne
  change Disjoint (incidentEdges G (T.subtreeClosed u₁)) (incidentEdges G (T.subtreeClosed u₂))
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_incidentEdges] at he₁ he₂
  obtain ⟨x, hx, hxe⟩ := he₁.2
  obtain ⟨y, hy, hye⟩ := he₂.2
  have hxy_ne : x ≠ y := by
    intro hxy
    subst hxy
    exact Finset.disjoint_left.mp (T.children_disjoint_subtreeClosed v hu₁ hu₂ hne) hx hy
  have he_eq : e = s(x, y) := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact absurd rfl hxy_ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy_ne
  rw [he_eq, SimpleGraph.mem_edgeFinset] at he₁
  exact T.not_adj_between_children hu₁ hu₂ hne hx hy he₁.1

/-- `δ[tree(v)]` is the disjoint union of `δ[tree[u]]` over `u ∈ children(v)`. -/
theorem biUnion_incidentEdges_children (T : EliminationForest G) (v : V) :
    (T.children v).biUnion (fun u => incidentEdges G (T.subtreeClosed u)) =
      incidentEdges G (T.subtreeOpen v) := by
  ext e
  simp only [mem_biUnion, mem_incidentEdges, ← T.biUnion_children_subtreeClosed]
  constructor
  · rintro ⟨u, hu, he, x, hx, hxe⟩
    exact ⟨he, x, ⟨u, hu, hx⟩, hxe⟩
  · rintro ⟨he, x, ⟨u, hu, hxu⟩, hxe⟩
    exact ⟨u, hu, he, x, hxu, hxe⟩

/-- `δ[tree(v)]` and `E(v, tail(v))` are disjoint. -/
theorem disjoint_incidentEdges_subtreeOpen_backEdges (T : EliminationForest G) (v : V) :
    Disjoint (incidentEdges G (T.subtreeOpen v)) (T.backEdges v) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_incidentEdges] at he1
  rw [mem_backEdges] at he2
  obtain ⟨x, hx, hxe⟩ := he1.2
  obtain ⟨u, hu, rfl⟩ := he2.2.2
  rcases Sym2.mem_iff.mp hxe with hxu | hxv
  · subst hxu
    exact Finset.disjoint_left.mp (T.disjoint_subtreeOpen_tailClosed v) hx
      (Finset.erase_subset _ _ hu)
  · subst hxv
    exact (Finset.notMem_erase x (T.subtreeClosed x)) hx

/-- `δ[tree[v]] = δ[tree(v)] ∪ E(v, tail(v))`. -/
theorem incidentEdges_subtreeClosed_eq_union (T : EliminationForest G) (v : V) :
    incidentEdges G (T.subtreeClosed v) = incidentEdges G (T.subtreeOpen v) ∪ T.backEdges v := by
  ext e
  rw [mem_union, mem_incidentEdges, mem_incidentEdges, mem_backEdges]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    by_cases hsub : ∃ y ∈ T.subtreeOpen v, y ∈ e
    · exact Or.inl ⟨he, hsub⟩
    · refine Or.inr ⟨he, ?_, ?_⟩
      · have hxv : x = v := by
          by_contra hne
          exact hsub ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, hxe⟩
        exact hxv ▸ hxe
      · induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have hxv : x = v := by
            by_contra hne
            exact hsub ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, hxe⟩
          rw [hxv] at hxe
          rcases Sym2.mem_iff.mp hxe with hva | hvb
          · subst hva
            refine ⟨b, ?_, Sym2.eq_swap⟩
            rcases T.endpoint_mem_subtreeClosed_or_tailOpen hadj (T.self_mem_subtreeClosed v) with
              hb | hb
            · exact False.elim (hsub ⟨b, Finset.mem_erase.mpr ⟨hadj.ne.symm, hb⟩,
                Sym2.mem_mk_right v b⟩)
            · exact hb
          · subst hvb
            refine ⟨a, ?_, rfl⟩
            rcases T.endpoint_mem_subtreeClosed_or_tailOpen hadj.symm
                (T.self_mem_subtreeClosed v) with ha | ha
            · exact False.elim (hsub ⟨a, Finset.mem_erase.mpr ⟨hadj.ne, ha⟩,
                Sym2.mem_mk_left a v⟩)
            · exact ha
  · rintro (⟨he, x, hx, hxe⟩ | ⟨he, hve, _⟩)
    · exact ⟨he, x, Finset.erase_subset _ _ hx, hxe⟩
    · exact ⟨he, v, T.self_mem_subtreeClosed v, hve⟩

/-- The sets `δ[tree[r]]` for `r ∈ T.roots` are pairwise disjoint. -/
theorem incidentEdges_roots_disjoint (T : EliminationForest G) :
    (T.roots : Set V).PairwiseDisjoint (fun r => incidentEdges G (T.subtreeClosed r)) := by
  intro r₁ hr₁ r₂ hr₂ hne
  change Disjoint (incidentEdges G (T.subtreeClosed r₁)) (incidentEdges G (T.subtreeClosed r₂))
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_incidentEdges] at he₁ he₂
  obtain ⟨x, hx, hxe⟩ := he₁.2
  obtain ⟨y, hy, hye⟩ := he₂.2
  have hxy_ne : x ≠ y := by
    intro hxy
    subst hxy
    exact Finset.disjoint_left.mp (T.roots_disjoint_subtreeClosed hr₁ hr₂ hne) hx hy
  have he_eq : e = s(x, y) := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact absurd rfl hxy_ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy_ne
  rw [he_eq, SimpleGraph.mem_edgeFinset] at he₁
  exact T.not_adj_between_roots hr₁ hr₂ hne hx hy he₁.1

/-- The entire edge set `E(G)` is the disjoint union of `δ[tree[r]]` over `r ∈ T.roots`. -/
theorem biUnion_incidentEdges_roots (T : EliminationForest G) :
    T.roots.biUnion (fun r => incidentEdges G (T.subtreeClosed r)) = G.edgeFinset := by
  rw [← incidentEdges_univ G, ← T.biUnion_roots_subtreeClosed]
  ext e
  simp only [mem_biUnion, mem_incidentEdges]
  constructor
  · rintro ⟨r, hr, he, x, hx, hxe⟩
    exact ⟨he, x, ⟨r, hr, hx⟩, hxe⟩
  · rintro ⟨he, x, ⟨r, hr, hxr⟩, hxe⟩
    exact ⟨r, hr, he, x, hxr, hxe⟩

end Edges

end EliminationForest

end ElimForest

/-! ### Isolation Lemma (Section 2, Preliminaries) -/

section IsolationLemma

/-- **Isolation Lemma** (Mulmuley, Vazirani, and Vazirani, 1987; Section 2 of `arXiv:2603.24492`):
for any nonempty set family `F ⊆ 2^U` over a finite universe `U` and `N ≥ 1`, choosing
`w : U → {1, …, N}` uniformly and independently at random yields a unique minimum-weight set in
`F` with probability at least `1 - |U| / N`. Instantiated directly from
`Cslib.Probability.one_sub_le_dens_minWeightSets_card_eq_one`. -/
theorem isolation_lemma {U : Type*} [Fintype U] [DecidableEq U] {N : ℕ} [NeZero N]
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    1 - (Fintype.card U / N : NNRat) ≤
      Finset.dens (Finset.univ.filter fun w : U → Fin N =>
        (Cslib.Probability.minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1) := by
  classical
  have h := Cslib.Probability.one_sub_le_dens_minWeightSets_card_eq_one
    (val := fun x : Fin N => x.val + 1)
    (fun x y hxy => Fin.ext (by simpa using hxy)) hF
  simpa [Fintype.card_fin] using h

/-- Isolation Lemma at `N ≥ 2 |U|`: a unique minimum-weight set exists with probability at least
`1 / 2`. Instantiated directly from `Cslib.Probability.half_le_dens_minWeightSets_card_eq_one`. -/
theorem isolation_lemma_half {U : Type*} [Fintype U] [DecidableEq U] {N : ℕ} [NeZero N]
    (hN : 2 * Fintype.card U ≤ N) {F : Finset (Finset U)} (hF : F.Nonempty) :
    (1 / 2 : NNRat) ≤
      Finset.dens (Finset.univ.filter fun w : U → Fin N =>
        (Cslib.Probability.minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1) :=
  Cslib.Probability.half_le_dens_minWeightSets_card_eq_one hN hF

end IsolationLemma

end Papers.arxiv_2603_24492
