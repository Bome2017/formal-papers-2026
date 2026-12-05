module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Christian Schulz,
   Darren Strash, Antonie Wagner, "Data Reductions for the Strong Maximum Independent Set
   Problem in Hypergraphs", arXiv:2602.10781, https://arxiv.org/abs/2602.10781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.EdgeCover
public import PaperLib.Combinatorics.Hypergraph.Transversal

/-!
# Core Hypergraph Definitions and Strong Independence API

This module establishes the foundational definitions and semantic API for Section 2
(`sec:preliminaries`, `main.tex:459-506`) of *Data Reductions for the Strong Maximum Independent
Set Problem in Hypergraphs* (`arXiv:2602.10781`), built directly on the canonical edge-indexed
finite multi-hypergraph carrier `MultiHypergraph V E` from
`PaperLib.Combinatorics.Hypergraph.MultiHypergraph` (allowing parallel hyperedges while treating
each hyperedge as a finite set of vertices) together with a bridge to Mathlib's set-based
`Hypergraph V` and its `PaperLib.Combinatorics.Hypergraph.{Defs,EdgeCover,Transversal}` API.

## Main definitions

- `hypergraphSize`: total hypergraph size `|H| = ∑_{e ∈ E} |e|`.
- `Adj`, `neighborSet`, `closedNeighborSet`, `neighborSetOfSet`, `closedNeighborSetOfSet`:
  vertex adjacency, open and closed neighborhoods `N(v)`, `N[v]`, `N(S)`, `N[S]`.
- `trace`, `deleteVerts`, `deleteVert`, `deleteEdge`: subhypergraph restriction `H_{V'}`,
  vertex removals `H - X` and `H - v`, and hyperedge removal `(V, E \ {e})`.
- `IsClique`, `cliqueSize`, `cliqueExpansion`: hypergraph cliques, clique size `|H[C]|`, and
  the clique expansion simple graph on `H.verts`.
- `IsKIndepSet`, `IsWeakIndepSet`, `IsStrongIndepSet`, `strongIndepFinset`,
  `IsMaximalStrongIndepSet`, `IsMaximumStrongIndepSet`, `strongIndepNum`:
  `k`-independent sets, weak independent sets, strong (`2`-)independent sets, `IS(H)`,
  maximal/maximum strong independent sets, and the strong independence number `α(H)`.
- `toHypergraph`: forgetful bridge from `MultiHypergraph V E` to `Hypergraph V`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_10781

section HypergraphBasics

variable {V E : Type*}

/-- The total size `|H| = ∑_{e ∈ E(H)} |e|` of a hypergraph `H` (`main.tex:469`). -/
def hypergraphSize (H : MultiHypergraph V E) : ℕ :=
  ∑ e ∈ H.edges, #(H.inc e)

/-- The hypergraph size equals the sum of vertex degrees (`main.tex:468-469`). -/
theorem hypergraphSize_eq_sum_degree (H : MultiHypergraph V E) :
    hypergraphSize H = ∑ v ∈ H.verts, H.degree v :=
  H.sum_degree_eq_sum_card_inc.symm

/-- The hypergraph size equals the cardinality of the flag set `H.flags`. -/
theorem hypergraphSize_eq_card_flags (H : MultiHypergraph V E) :
    hypergraphSize H = #H.flags :=
  H.sum_card_inc_eq_card_flags

/-- Two distinct vertices `u` and `v` are *adjacent* in `H` if they share an incident hyperedge
(`main.tex:471-472`, matching `SimpleGraph` / `Hypergraph.primalGraph` irreflexive adjacency). -/
def Adj (H : MultiHypergraph V E) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e

/-- Characterization of hypergraph vertex adjacency via shared incident hyperedges. -/
theorem adj_iff {H : MultiHypergraph V E} {u v : V} :
    Adj H u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e := by rfl

/-- Equivalent characterization of adjacency via nonempty intersection of incident edge sets
`E(u) ∩ E(v)` (`main.tex:471`). -/
theorem adj_iff_incEdges_nonempty [DecidableEq E] {H : MultiHypergraph V E} {u v : V} :
    Adj H u v ↔ u ≠ v ∧ (H.incEdges u ∩ H.incEdges v).Nonempty := by
  constructor
  · rintro ⟨hne, e, he, hu, hv⟩
    exact ⟨hne, e, Finset.mem_inter.mpr
      ⟨MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hu⟩,
       MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩⟩⟩
  · rintro ⟨hne, e, he⟩
    rcases Finset.mem_inter.mp he with ⟨hu, hv⟩
    exact ⟨hne, e, (MultiHypergraph.mem_incEdges_iff.mp hu).1,
      (MultiHypergraph.mem_incEdges_iff.mp hu).2,
      (MultiHypergraph.mem_incEdges_iff.mp hv).2⟩

/-- Adjacency is irreflexive. -/
theorem Adj.ne {H : MultiHypergraph V E} {u v : V} (h : Adj H u v) : u ≠ v := h.1

/-- No vertex is adjacent to itself. -/
@[simp]
theorem not_adj_self (H : MultiHypergraph V E) (v : V) : ¬ Adj H v v :=
  fun h ↦ h.1 rfl

/-- Adjacency is symmetric. -/
theorem Adj.symm {H : MultiHypergraph V E} {u v : V} (h : Adj H u v) : Adj H v u :=
  ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩

/-- Adjacency is commutative. -/
theorem adj_comm {H : MultiHypergraph V E} {u v : V} : Adj H u v ↔ Adj H v u :=
  ⟨Adj.symm, Adj.symm⟩

/-- The left endpoint of an adjacent pair lies in `H.verts`. -/
theorem Adj.mem_verts_left {H : MultiHypergraph V E} {u v : V} (h : Adj H u v) : u ∈ H.verts := by
  rcases h.2 with ⟨e, he, hu, -⟩
  exact H.inc_subset_verts he hu

/-- The right endpoint of an adjacent pair lies in `H.verts`. -/
theorem Adj.mem_verts_right {H : MultiHypergraph V E} {u v : V} (h : Adj H u v) : v ∈ H.verts :=
  h.symm.mem_verts_left

/-- The open neighborhood `N(v)` of a vertex `v` in `H` (`main.tex:472`). -/
noncomputable def neighborSet (H : MultiHypergraph V E) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ Adj H v u) (Classical.decPred _) H.verts

/-- Membership characterization for `neighborSet H v`. -/
@[simp]
theorem mem_neighborSet_iff {H : MultiHypergraph V E} {v u : V} :
    u ∈ neighborSet H v ↔ Adj H v u := by
  unfold neighborSet
  rw [@Finset.mem_filter V (fun u ↦ Adj H v u) (Classical.decPred _) H.verts u]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_verts_right, h⟩⟩

/-- Every open neighborhood is a subset of `H.verts`. -/
theorem neighborSet_subset_verts (H : MultiHypergraph V E) (v : V) :
    neighborSet H v ⊆ H.verts :=
  fun _ hu ↦ (mem_neighborSet_iff.mp hu).mem_verts_right

/-- A vertex does not belong to its own open neighborhood. -/
theorem notMem_neighborSet_self (H : MultiHypergraph V E) (v : V) :
    v ∉ neighborSet H v := by
  simp

/-- Open neighborhood membership is symmetric. -/
theorem mem_neighborSet_comm {H : MultiHypergraph V E} {u v : V} :
    u ∈ neighborSet H v ↔ v ∈ neighborSet H u := by
  simp [adj_comm]

/-- A vertex of degree `0` has empty open neighborhood. -/
theorem neighborSet_eq_empty_of_degree_eq_zero {H : MultiHypergraph V E} {v : V}
    (hd : H.degree v = 0) : neighborSet H v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rcases (mem_neighborSet_iff.mp hu).2 with ⟨e, he, hv, -⟩
  have hmem : e ∈ H.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩
  have hpos : 0 < H.degree v := by
    rw [MultiHypergraph.degree_def]
    exact Finset.card_pos.mpr ⟨e, hmem⟩
  omega

/-- The closed neighborhood `N[v] = N(v) ∪ {v}` of a vertex `v` in `H` (`main.tex:474`). -/
noncomputable def closedNeighborSet (H : MultiHypergraph V E) (v : V) : Finset V :=
  Finset.cons v (neighborSet H v) (notMem_neighborSet_self H v)

/-- Membership characterization for `closedNeighborSet H v`. -/
theorem mem_closedNeighborSet_iff {H : MultiHypergraph V E} {v u : V} :
    u ∈ closedNeighborSet H v ↔ u = v ∨ Adj H v u := by
  unfold closedNeighborSet
  rw [Finset.mem_cons, mem_neighborSet_iff]

/-- Every vertex belongs to its own closed neighborhood. -/
@[simp]
theorem mem_closedNeighborSet_self (H : MultiHypergraph V E) (v : V) :
    v ∈ closedNeighborSet H v :=
  mem_closedNeighborSet_iff.mpr (Or.inl rfl)

/-- The open neighborhood is contained in the closed neighborhood. -/
theorem neighborSet_subset_closedNeighborSet (H : MultiHypergraph V E) (v : V) :
    neighborSet H v ⊆ closedNeighborSet H v :=
  fun _ hu ↦ mem_closedNeighborSet_iff.mpr (Or.inr (mem_neighborSet_iff.mp hu))

/-- If `v ∈ H.verts`, then `closedNeighborSet H v ⊆ H.verts`. -/
theorem closedNeighborSet_subset_verts {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    closedNeighborSet H v ⊆ H.verts := by
  intro u hu
  rcases mem_closedNeighborSet_iff.mp hu with rfl | hadj
  · exact hv
  · exact hadj.mem_verts_right

/-- Under decidable equality, `closedNeighborSet H v = insert v (neighborSet H v)`. -/
theorem closedNeighborSet_eq_insert [DecidableEq V] (H : MultiHypergraph V E) (v : V) :
    closedNeighborSet H v = insert v (neighborSet H v) := by
  ext u
  rw [mem_closedNeighborSet_iff, Finset.mem_insert, mem_neighborSet_iff]

/-- The open neighborhood `N(S) = (⋃_{v ∈ S} N(v)) \ S` of a vertex set `S` (`main.tex:473`). -/
noncomputable def neighborSetOfSet (H : MultiHypergraph V E) (S : Finset V) : Finset V :=
  @Finset.filter V (fun u ↦ u ∉ S ∧ ∃ v ∈ S, Adj H v u) (Classical.decPred _) H.verts

/-- Membership characterization for `neighborSetOfSet H S`. -/
theorem mem_neighborSetOfSet_iff {H : MultiHypergraph V E} {S : Finset V} {u : V} :
    u ∈ neighborSetOfSet H S ↔ u ∉ S ∧ ∃ v ∈ S, Adj H v u := by
  unfold neighborSetOfSet
  rw [@Finset.mem_filter V (fun u ↦ u ∉ S ∧ ∃ v ∈ S, Adj H v u) (Classical.decPred _) H.verts u]
  exact ⟨fun h ↦ h.2, fun h ↦ by rcases h.2 with ⟨_, _, hadj⟩; exact ⟨hadj.mem_verts_right, h⟩⟩

/-- Every set neighborhood is contained in `H.verts`. -/
theorem neighborSetOfSet_subset_verts (H : MultiHypergraph V E) (S : Finset V) :
    neighborSetOfSet H S ⊆ H.verts := by
  intro _ hu
  rcases (mem_neighborSetOfSet_iff.mp hu).2 with ⟨_, _, hadj⟩
  exact hadj.mem_verts_right

/-- `N(S)` is disjoint from `S`. -/
theorem neighborSetOfSet_disjoint (H : MultiHypergraph V E) (S : Finset V) :
    Disjoint (neighborSetOfSet H S) S :=
  Finset.disjoint_left.mpr fun _ hu ↦ (mem_neighborSetOfSet_iff.mp hu).1

/-- For a singleton `{v}`, `N({v}) = N(v)`. -/
@[simp]
theorem neighborSetOfSet_singleton (H : MultiHypergraph V E) (v : V) :
    neighborSetOfSet H {v} = neighborSet H v := by
  ext u
  simp only [mem_neighborSetOfSet_iff, Finset.mem_singleton, exists_eq_left, mem_neighborSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩

/-- The closed neighborhood `N[S] = N(S) ∪ S` of a vertex set `S` (`main.tex:474`). -/
noncomputable def closedNeighborSetOfSet (H : MultiHypergraph V E) (S : Finset V) : Finset V :=
  Finset.disjUnion (neighborSetOfSet H S) S (neighborSetOfSet_disjoint H S)

/-- Membership characterization for `closedNeighborSetOfSet H S`. -/
theorem mem_closedNeighborSetOfSet_iff {H : MultiHypergraph V E} {S : Finset V} {u : V} :
    u ∈ closedNeighborSetOfSet H S ↔ u ∈ S ∨ ∃ v ∈ S, Adj H v u := by
  unfold closedNeighborSetOfSet
  rw [Finset.mem_disjUnion, mem_neighborSetOfSet_iff]
  by_cases hu : u ∈ S <;> simp [hu]

/-- `S` is contained in its closed neighborhood `N[S]`. -/
theorem subset_closedNeighborSetOfSet (H : MultiHypergraph V E) (S : Finset V) :
    S ⊆ closedNeighborSetOfSet H S :=
  fun _ hu ↦ mem_closedNeighborSetOfSet_iff.mpr (Or.inl hu)

/-- `N(S)` is contained in `N[S]`. -/
theorem neighborSetOfSet_subset_closedNeighborSetOfSet (H : MultiHypergraph V E) (S : Finset V) :
    neighborSetOfSet H S ⊆ closedNeighborSetOfSet H S :=
  fun _ hu ↦ mem_closedNeighborSetOfSet_iff.mpr (Or.inr (mem_neighborSetOfSet_iff.mp hu).2)

/-- If `S ⊆ H.verts`, then `N[S] ⊆ H.verts`. -/
theorem closedNeighborSetOfSet_subset_verts {H : MultiHypergraph V E} {S : Finset V}
    (hS : S ⊆ H.verts) : closedNeighborSetOfSet H S ⊆ H.verts := by
  intro u hu
  rcases mem_closedNeighborSetOfSet_iff.mp hu with huS | ⟨_, -, hadj⟩
  · exact hS huS
  · exact hadj.mem_verts_right

/-- For a singleton `{v}`, `N[{v}] = N[v]`. -/
@[simp]
theorem closedNeighborSetOfSet_singleton (H : MultiHypergraph V E) (v : V) :
    closedNeighborSetOfSet H {v} = closedNeighborSet H v := by
  ext u
  simp [mem_closedNeighborSetOfSet_iff, mem_closedNeighborSet_iff]

/-- Monotonicity of closed neighborhoods `N[S]`. -/
@[gcongr]
theorem closedNeighborSetOfSet_mono {H : MultiHypergraph V E} {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) : closedNeighborSetOfSet H S₁ ⊆ closedNeighborSetOfSet H S₂ := by
  intro u hu
  rcases mem_closedNeighborSetOfSet_iff.mp hu with hu₁ | ⟨v, hv₁, hadj⟩
  · exact mem_closedNeighborSetOfSet_iff.mpr (Or.inl (h hu₁))
  · exact mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨v, h hv₁, hadj⟩)

end HypergraphBasics

section Operations

variable {V E : Type*}

/-- The subhypergraph (trace) `H_{V'} = (V ∩ V', {e ∩ V' | e ∈ E, e ∩ V' ≠ ∅})` obtained by
restricting `H` to a vertex subset `V'` (`main.tex:475`). -/
noncomputable def trace (H : MultiHypergraph V E) (V' : Finset V) : MultiHypergraph V E where
  verts := @Finset.filter V (· ∈ V') (Classical.decPred _) H.verts
  edges := @Finset.filter E (fun e ↦ ∃ v ∈ H.inc e, v ∈ V') (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ V') (Classical.dec _)
    (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)) ∅
  inc_subset_verts e he := by
    classical
    have he' : e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ V' :=
      (@Finset.mem_filter E (fun e ↦ ∃ v ∈ H.inc e, v ∈ V') (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ V')) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h he')]
    intro v hv
    have hv' := (@Finset.mem_filter V (· ∈ V') (Classical.decPred _) (H.inc e) v).mp hv
    exact (@Finset.mem_filter V (· ∈ V') (Classical.decPred _) H.verts v).mpr
      ⟨H.inc_subset_verts he'.1 hv'.1, hv'.2⟩
  inc_eq_empty_of_notMem e he := by
    classical
    have he' : ¬ (e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ V') := fun h ↦
      he ((@Finset.mem_filter E (fun e ↦ ∃ v ∈ H.inc e, v ∈ V')
        (Classical.decPred _) H.edges e).mpr h)
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ V')) inferInstance]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (he' h)

/-- Membership characterization for `(trace H V').verts`. -/
theorem mem_trace_verts_iff {H : MultiHypergraph V E} {V' : Finset V} {v : V} :
    v ∈ (trace H V').verts ↔ v ∈ H.verts ∧ v ∈ V' :=
  @Finset.mem_filter V (· ∈ V') (Classical.decPred _) H.verts v

/-- Membership characterization for `(trace H V').edges`. -/
theorem mem_trace_edges_iff {H : MultiHypergraph V E} {V' : Finset V} {e : E} :
    e ∈ (trace H V').edges ↔ e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ V' :=
  @Finset.mem_filter E (fun e ↦ ∃ v ∈ H.inc e, v ∈ V') (Classical.decPred _) H.edges e

/-- Membership characterization for `(trace H V').inc e`. -/
theorem mem_trace_inc_iff {H : MultiHypergraph V E} {V' : Finset V} {e : E} {v : V} :
    v ∈ (trace H V').inc e ↔ e ∈ H.edges ∧ v ∈ H.inc e ∧ v ∈ V' := by
  classical
  change v ∈ @ite _ (e ∈ H.edges ∧ ∃ w ∈ H.inc e, w ∈ V') (Classical.dec _)
    (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)) ∅ ↔ _
  rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ ∃ w ∈ H.inc e, w ∈ V')) inferInstance]
  split_ifs with h
  · rw [@Finset.mem_filter V (· ∈ V') (Classical.decPred _) (H.inc e) v]
    exact ⟨fun hv ↦ ⟨h.1, hv.1, hv.2⟩, fun hv ↦ ⟨hv.2.1, hv.2.2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨he, hv1, hv2⟩
    exact h ⟨he, v, hv1, hv2⟩

/-- Vertex set inclusion for `trace H V'`. -/
theorem trace_verts_subset (H : MultiHypergraph V E) (V' : Finset V) :
    (trace H V').verts ⊆ H.verts :=
  fun _ hv ↦ (mem_trace_verts_iff.mp hv).1

/-- Edge set inclusion for `trace H V'`. -/
theorem trace_edges_subset (H : MultiHypergraph V E) (V' : Finset V) :
    (trace H V').edges ⊆ H.edges :=
  fun _ he ↦ (mem_trace_edges_iff.mp he).1

/-- Adjacency in `trace H V'` holds iff both vertices lie in `V'` and are adjacent in `H`. -/
theorem adj_trace_iff {H : MultiHypergraph V E} {V' : Finset V} {u v : V} :
    Adj (trace H V') u v ↔ u ∈ V' ∧ v ∈ V' ∧ Adj H u v := by
  constructor
  · rintro ⟨hne, e, -, hu, hv⟩
    rcases mem_trace_inc_iff.mp hu with ⟨heH, huH, huV⟩
    rcases mem_trace_inc_iff.mp hv with ⟨-, hvH, hvV⟩
    exact ⟨huV, hvV, hne, e, heH, huH, hvH⟩
  · rintro ⟨huV, hvV, hne, e, heH, huH, hvH⟩
    exact ⟨hne, e, mem_trace_edges_iff.mpr ⟨heH, u, huH, huV⟩,
      mem_trace_inc_iff.mpr ⟨heH, huH, huV⟩,
      mem_trace_inc_iff.mpr ⟨heH, hvH, hvV⟩⟩

/-- Vertex deletion `H - X = (V \ X, {e \ X | e ∈ E, e \ X ≠ ∅})` (`main.tex:478`). -/
noncomputable def deleteVerts (H : MultiHypergraph V E) (X : Finset V) : MultiHypergraph V E :=
  trace H (@Finset.filter V (· ∉ X) (Classical.decPred _) H.verts)

/-- Membership characterization for `(deleteVerts H X).verts`. -/
theorem mem_deleteVerts_verts_iff {H : MultiHypergraph V E} {X : Finset V} {v : V} :
    v ∈ (deleteVerts H X).verts ↔ v ∈ H.verts ∧ v ∉ X := by
  unfold deleteVerts
  rw [mem_trace_verts_iff, @Finset.mem_filter V (· ∉ X) (Classical.decPred _) H.verts v]
  tauto

/-- Membership characterization for `(deleteVerts H X).edges`. -/
theorem mem_deleteVerts_edges_iff {H : MultiHypergraph V E} {X : Finset V} {e : E} :
    e ∈ (deleteVerts H X).edges ↔ e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∉ X := by
  unfold deleteVerts
  rw [mem_trace_edges_iff]
  refine and_congr_right fun he ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [@Finset.mem_filter V (· ∉ X) (Classical.decPred _) H.verts v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.inc_subset_verts he hv, h⟩⟩

/-- Membership characterization for `(deleteVerts H X).inc e`. -/
theorem mem_deleteVerts_inc_iff {H : MultiHypergraph V E} {X : Finset V} {e : E} {v : V} :
    v ∈ (deleteVerts H X).inc e ↔ e ∈ H.edges ∧ v ∈ H.inc e ∧ v ∉ X := by
  unfold deleteVerts
  rw [mem_trace_inc_iff, @Finset.mem_filter V (· ∉ X) (Classical.decPred _) H.verts v]
  exact ⟨fun ⟨he, hv, _, hX⟩ ↦ ⟨he, hv, hX⟩,
    fun ⟨he, hv, hX⟩ ↦ ⟨he, hv, H.inc_subset_verts he hv, hX⟩⟩

/-- Vertex deletion preserves the subset bound on vertices. -/
theorem deleteVerts_verts_subset (H : MultiHypergraph V E) (X : Finset V) :
    (deleteVerts H X).verts ⊆ H.verts :=
  fun _ hv ↦ (mem_deleteVerts_verts_iff.mp hv).1

/-- Vertex deletion preserves the subset bound on edge indices. -/
theorem deleteVerts_edges_subset (H : MultiHypergraph V E) (X : Finset V) :
    (deleteVerts H X).edges ⊆ H.edges :=
  fun _ he ↦ (mem_deleteVerts_edges_iff.mp he).1

/-- Deleting a nonempty subset of `H.verts` strictly decreases `#H.verts`. -/
theorem card_deleteVerts_verts_lt {H : MultiHypergraph V E} {X : Finset V}
    {v : V} (hv : v ∈ H.verts) (hvX : v ∈ X) :
    #(deleteVerts H X).verts < #H.verts := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨deleteVerts_verts_subset H X, ?_⟩)
  intro heq
  have := (mem_deleteVerts_verts_iff.mp (heq ▸ hv)).2
  exact this hvX

/-- Single-vertex deletion `H - v` (`main.tex:477`). -/
noncomputable def deleteVert (H : MultiHypergraph V E) (v : V) : MultiHypergraph V E :=
  deleteVerts H {v}

/-- Single-vertex deletion equals `deleteVerts H {v}`. -/
theorem deleteVert_eq_deleteVerts_singleton (H : MultiHypergraph V E) (v : V) :
    deleteVert H v = deleteVerts H {v} := by rfl

/-- Membership characterization for `(deleteVert H v).verts`. -/
theorem mem_deleteVert_verts_iff {H : MultiHypergraph V E} {v w : V} :
    w ∈ (deleteVert H v).verts ↔ w ∈ H.verts ∧ w ≠ v := by
  simp [deleteVert, mem_deleteVerts_verts_iff]

/-- Membership characterization for `(deleteVert H v).edges`. -/
theorem mem_deleteVert_edges_iff {H : MultiHypergraph V E} {v : V} {e : E} :
    e ∈ (deleteVert H v).edges ↔ e ∈ H.edges ∧ ∃ w ∈ H.inc e, w ≠ v := by
  simp [deleteVert, mem_deleteVerts_edges_iff]

/-- Membership characterization for `(deleteVert H v).inc e`. -/
theorem mem_deleteVert_inc_iff {H : MultiHypergraph V E} {v w : V} {e : E} :
    w ∈ (deleteVert H v).inc e ↔ e ∈ H.edges ∧ w ∈ H.inc e ∧ w ≠ v := by
  simp [deleteVert, mem_deleteVerts_inc_iff]

/-- Edge deletion `(V, E \ {e₀})` (`main.tex:609, 616`). -/
noncomputable def deleteEdge (H : MultiHypergraph V E) (e₀ : E) : MultiHypergraph V E where
  verts := H.verts
  edges := @Finset.filter E (· ≠ e₀) (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ H.edges ∧ e ≠ e₀) (Classical.dec _) (H.inc e) ∅
  inc_subset_verts e he := by
    classical
    have he' : e ∈ H.edges ∧ e ≠ e₀ :=
      (@Finset.mem_filter E (· ≠ e₀) (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ e ≠ e₀)) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h he')]
    exact H.inc_subset_verts he'.1
  inc_eq_empty_of_notMem e he := by
    classical
    have he' : ¬ (e ∈ H.edges ∧ e ≠ e₀) := fun h ↦
      he ((@Finset.mem_filter E (· ≠ e₀) (Classical.decPred _) H.edges e).mpr h)
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ e ≠ e₀)) inferInstance]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (he' h)

/-- Edge deletion preserves the vertex set. -/
@[simp]
theorem deleteEdge_verts (H : MultiHypergraph V E) (e₀ : E) :
    (deleteEdge H e₀).verts = H.verts := by rfl

/-- Membership characterization for `(deleteEdge H e₀).edges`. -/
theorem mem_deleteEdge_edges_iff {H : MultiHypergraph V E} {e₀ e : E} :
    e ∈ (deleteEdge H e₀).edges ↔ e ∈ H.edges ∧ e ≠ e₀ :=
  @Finset.mem_filter E (· ≠ e₀) (Classical.decPred _) H.edges e

/-- On retained edges `e ≠ e₀`, `deleteEdge H e₀` preserves `H.inc e`. -/
theorem deleteEdge_inc_of_mem {H : MultiHypergraph V E} {e₀ e : E}
    (he : e ∈ (deleteEdge H e₀).edges) : (deleteEdge H e₀).inc e = H.inc e := by
  classical
  change @ite _ (e ∈ H.edges ∧ e ≠ e₀) (Classical.dec _) (H.inc e) ∅ = H.inc e
  rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ e ≠ e₀)) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_deleteEdge_edges_iff.mp he))

/-- Deleting an edge `e₀ ∈ H.edges` strictly decreases `#H.edges`. -/
theorem card_deleteEdge_edges_lt {H : MultiHypergraph V E} {e₀ : E} (he₀ : e₀ ∈ H.edges) :
    #(deleteEdge H e₀).edges < #H.edges := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ he ↦ (mem_deleteEdge_edges_iff.mp he).1, ?_⟩)
  intro heq
  exact (mem_deleteEdge_edges_iff.mp (heq ▸ he₀)).2 rfl

end Operations

section CliquesAndExpansion

variable {V E : Type*}

/-- A *clique* in a hypergraph `H` is a vertex subset `C ⊆ H.verts` whose vertices are pairwise
adjacent (`main.tex:479`). -/
def IsClique (H : MultiHypergraph V E) (C : Finset V) : Prop :=
  C ⊆ H.verts ∧ (C : Set V).Pairwise (Adj H)

/-- Characterization of hypergraph cliques. -/
theorem isClique_iff {H : MultiHypergraph V E} {C : Finset V} :
    IsClique H C ↔ C ⊆ H.verts ∧ (C : Set V).Pairwise (Adj H) := by rfl

/-- Every clique is a subset of `H.verts`. -/
theorem IsClique.subset_verts {H : MultiHypergraph V E} {C : Finset V} (hC : IsClique H C) :
    C ⊆ H.verts := hC.1

/-- Distinct vertices of a clique are adjacent. -/
theorem IsClique.adj_of_ne {H : MultiHypergraph V E} {C : Finset V} (hC : IsClique H C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : Adj H u v :=
  hC.2 hu hv hne

/-- Every hyperedge `H.inc e` (`e ∈ H.edges`) forms a clique (`main.tex:479`). -/
theorem isClique_inc {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges) :
    IsClique H (H.inc e) :=
  ⟨H.inc_subset_verts he, fun _ hu _ hv hne ↦ ⟨hne, e, he, hu, hv⟩⟩

/-- Any subset of a clique is a clique. -/
theorem IsClique.subset {H : MultiHypergraph V E} {C₁ C₂ : Finset V}
    (hC : IsClique H C₂) (hsub : C₁ ⊆ C₂) : IsClique H C₁ :=
  ⟨hsub.trans hC.1, hC.2.mono (Finset.coe_subset.mpr hsub)⟩

/-- For hypergraphs, the *clique size* `|C|` is defined as the number of hyperedges in the induced
subhypergraph `H[C]` (`main.tex:707`). -/
noncomputable def cliqueSize (H : MultiHypergraph V E) (C : Finset V) : ℕ :=
  #(H.induce C).edges

/-- The *clique expansion* of a hypergraph `H`: the simple graph on `H.verts` in which two distinct
vertices are adjacent iff they belong to a common hyperedge (`main.tex:481-483, 589-591`). -/
def cliqueExpansion (H : MultiHypergraph V E) : SimpleGraph H.verts where
  Adj u v := Adj H u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `cliqueExpansion H` agrees with hypergraph adjacency `Adj H`. -/
@[simp]
theorem cliqueExpansion_adj_iff {H : MultiHypergraph V E} {u v : H.verts} :
    (cliqueExpansion H).Adj u v ↔ Adj H u.1 v.1 := by rfl

end CliquesAndExpansion

section Independence

variable {V E : Type*}

/-- A *`k`-independent set* in `H` is a vertex subset `I ⊆ H.verts` intersecting every hyperedge in
strictly fewer than `k` vertices (`main.tex:486`). -/
def IsKIndepSet [DecidableEq V] (H : MultiHypergraph V E) (k : ℕ) (I : Finset V) : Prop :=
  I ⊆ H.verts ∧ ∀ e ∈ H.edges, #(I ∩ H.inc e) < k

/-- A *weak independent set* in `H` is a vertex subset `I ⊆ H.verts` containing no hyperedge of `H`
(`main.tex:487`: `I ∩ e ≠ e` for all `e ∈ E`). -/
def IsWeakIndepSet (H : MultiHypergraph V E) (I : Finset V) : Prop :=
  I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ H.inc e ⊆ I

/-- Characterization of weak independent sets. -/
theorem isWeakIndepSet_iff {H : MultiHypergraph V E} {I : Finset V} :
    IsWeakIndepSet H I ↔ I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ H.inc e ⊆ I := by rfl

/-- Every weak independent set is a subset of `H.verts`. -/
theorem IsWeakIndepSet.subset_verts {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsWeakIndepSet H I) : I ⊆ H.verts := hI.1

/-- Equivalent formulation of `IsWeakIndepSet` via `I ∩ H.inc e ≠ H.inc e` (`main.tex:487`). -/
theorem isWeakIndepSet_iff_inter_ne [DecidableEq V] {H : MultiHypergraph V E} {I : Finset V} :
    IsWeakIndepSet H I ↔ I ⊆ H.verts ∧ ∀ e ∈ H.edges, I ∩ H.inc e ≠ H.inc e := by
  refine and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  rw [ne_eq, Finset.inter_eq_right]

/-- A *strong independent set* (`2`-independent set) in `H` is a vertex subset `I ⊆ H.verts`
containing at most one vertex from each hyperedge (`main.tex:486-490`). -/
def IsStrongIndepSet (H : MultiHypergraph V E) (I : Finset V) : Prop :=
  I ⊆ H.verts ∧ ∀ e ∈ H.edges, ∀ u ∈ I, ∀ v ∈ I, u ∈ H.inc e → v ∈ H.inc e → u = v

/-- Characterization of strong independent sets. -/
theorem isStrongIndepSet_iff {H : MultiHypergraph V E} {I : Finset V} :
    IsStrongIndepSet H I ↔
      I ⊆ H.verts ∧ ∀ e ∈ H.edges, ∀ u ∈ I, ∀ v ∈ I, u ∈ H.inc e → v ∈ H.inc e → u = v := by rfl

/-- Every strong independent set is a subset of `H.verts`. -/
theorem IsStrongIndepSet.subset_verts {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsStrongIndepSet H I) : I ⊆ H.verts := hI.1

/-- Any two vertices of a strong independent set lying in a common hyperedge are equal. -/
theorem IsStrongIndepSet.eq_of_mem_inc {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsStrongIndepSet H I) {e : E} (he : e ∈ H.edges) {u v : V}
    (hu : u ∈ I) (hv : v ∈ I) (hue : u ∈ H.inc e) (hve : v ∈ H.inc e) : u = v :=
  hI.2 e he u hu v hv hue hve

/-- Strong independent sets coincide with `2`-independent sets (`main.tex:488`). -/
theorem isStrongIndepSet_iff_isKIndepSet_two [DecidableEq V] {H : MultiHypergraph V E}
    {I : Finset V} : IsStrongIndepSet H I ↔ IsKIndepSet H 2 I := by
  refine and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  rw [Nat.lt_succ_iff, Finset.card_le_one]
  constructor
  · intro h u hu v hv
    exact h u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2
  · intro h u hu v hv hue hve
    exact h u (Finset.mem_inter.mpr ⟨hu, hue⟩) v (Finset.mem_inter.mpr ⟨hv, hve⟩)

/-- Strong independent sets are equivalently subsets of `H.verts` whose vertices are pairwise
non-adjacent. -/
theorem isStrongIndepSet_iff_pairwise_not_adj {H : MultiHypergraph V E} {I : Finset V} :
    IsStrongIndepSet H I ↔ I ⊆ H.verts ∧ (I : Set V).Pairwise fun u v ↦ ¬ Adj H u v := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h u hu v hv hne ⟨_, e, he, hue, hve⟩
    exact hne (h e he u hu v hv hue hve)
  · intro h e he u hu v hv hue hve
    by_contra hne
    exact h hu hv hne ⟨hne, e, he, hue, hve⟩

/-- In a strong independent set `I`, every edge `e ∈ H.edges` intersects `I` in at most one
vertex. -/
theorem IsStrongIndepSet.card_inter_inc_le_one [DecidableEq V] {H : MultiHypergraph V E}
    {I : Finset V} (hI : IsStrongIndepSet H I) {e : E} (he : e ∈ H.edges) :
    #(I ∩ H.inc e) ≤ 1 :=
  Nat.lt_succ_iff.mp ((isStrongIndepSet_iff_isKIndepSet_two.mp hI).2 e he)

/-- In a strong independent set `I`, every clique `C` intersects `I` in at most one vertex
(`main.tex:706, 720`). -/
theorem IsStrongIndepSet.card_inter_clique_le_one [DecidableEq V] {H : MultiHypergraph V E}
    {I C : Finset V} (hI : IsStrongIndepSet H I) (hC : IsClique H C) :
    #(I ∩ C) ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  have hadj : Adj H u v := hC.2 (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 hne
  exact (isStrongIndepSet_iff_pairwise_not_adj.mp hI).2
    (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 hne hadj

/-- No two vertices of a strong independent set are adjacent. -/
theorem IsStrongIndepSet.not_adj {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsStrongIndepSet H I) {u v : V} (hu : u ∈ I) (hv : v ∈ I) : ¬ Adj H u v := by
  intro hadj
  exact (isStrongIndepSet_iff_pairwise_not_adj.mp hI).2 hu hv hadj.ne hadj

/-- The empty set is always a strong independent set. -/
@[simp]
theorem empty_isStrongIndepSet (H : MultiHypergraph V E) : IsStrongIndepSet H ∅ :=
  ⟨Finset.empty_subset _, fun _ _ _ hu ↦ False.elim (Finset.notMem_empty _ hu)⟩

/-- Any singleton `{v}` with `v ∈ H.verts` is a strong independent set. -/
theorem singleton_isStrongIndepSet {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    IsStrongIndepSet H {v} := by
  refine ⟨Finset.singleton_subset_iff.mpr hv, fun _ _ u hu w hw _ _ ↦ ?_⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]

/-- Strong independent sets are downward-closed under subset inclusion. -/
theorem IsStrongIndepSet.subset {H : MultiHypergraph V E} {I J : Finset V}
    (hI : IsStrongIndepSet H I) (hsub : J ⊆ I) : IsStrongIndepSet H J :=
  ⟨hsub.trans hI.1, fun e he u hu v hv ↦ hI.2 e he u (hsub hu) v (hsub hv)⟩

/-- Inserting a vertex `v ∈ H.verts` with no neighbor in a strong independent set `I` preserves
strong independence. -/
theorem IsStrongIndepSet.insert [DecidableEq V] {H : MultiHypergraph V E} {I : Finset V} {v : V}
    (hI : IsStrongIndepSet H I) (hv : v ∈ H.verts) (hno : ∀ u ∈ I, ¬ Adj H v u) :
    IsStrongIndepSet H (insert v I) := by
  rw [isStrongIndepSet_iff_pairwise_not_adj]
  refine ⟨Finset.insert_subset hv hI.1, ?_⟩
  intro x hx y hy hne
  rcases Finset.mem_insert.mp hx with rfl | hxI
  · rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact absurd rfl hne
    · exact hno y hyI
  · rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact fun hadj ↦ hno x hxI hadj.symm
    · exact (isStrongIndepSet_iff_pairwise_not_adj.mp hI).2 hxI hyI hne

/-- The union of two strong independent sets with no cross-edges is a strong independent set. -/
theorem IsStrongIndepSet.union [DecidableEq V] {H : MultiHypergraph V E} {I₁ I₂ : Finset V}
    (hI₁ : IsStrongIndepSet H I₁) (hI₂ : IsStrongIndepSet H I₂)
    (hno : ∀ u ∈ I₁, ∀ v ∈ I₂, ¬ Adj H u v) :
    IsStrongIndepSet H (I₁ ∪ I₂) := by
  rw [isStrongIndepSet_iff_pairwise_not_adj]
  refine ⟨Finset.union_subset hI₁.1 hI₂.1, ?_⟩
  intro x hx y hy hne
  rcases Finset.mem_union.mp hx with hx₁ | hx₂ <;> rcases Finset.mem_union.mp hy with hy₁ | hy₂
  · exact (isStrongIndepSet_iff_pairwise_not_adj.mp hI₁).2 hx₁ hy₁ hne
  · exact hno x hx₁ y hy₂
  · exact fun hadj ↦ hno y hy₁ x hx₂ hadj.symm
  · exact (isStrongIndepSet_iff_pairwise_not_adj.mp hI₂).2 hx₂ hy₂ hne

/-- Strong independent sets of `trace H V'` are exactly strong independent sets of `H` contained
in `V'`. -/
theorem isStrongIndepSet_trace_iff {H : MultiHypergraph V E} {V' I : Finset V} :
    IsStrongIndepSet (trace H V') I ↔ IsStrongIndepSet H I ∧ I ⊆ V' := by
  rw [isStrongIndepSet_iff_pairwise_not_adj, isStrongIndepSet_iff_pairwise_not_adj]
  constructor
  · rintro ⟨hsub, hpw⟩
    have hV : I ⊆ H.verts := fun x hx ↦ (mem_trace_verts_iff.mp (hsub hx)).1
    have hV' : I ⊆ V' := fun x hx ↦ (mem_trace_verts_iff.mp (hsub hx)).2
    refine ⟨⟨hV, fun u hu v hv hne hadj ↦ hpw hu hv hne ?_⟩, hV'⟩
    exact adj_trace_iff.mpr ⟨hV' hu, hV' hv, hadj⟩
  · rintro ⟨⟨hV, hpw⟩, hV'⟩
    refine ⟨fun x hx ↦ mem_trace_verts_iff.mpr ⟨hV hx, hV' hx⟩, fun u hu v hv hne hadj ↦ ?_⟩
    exact hpw hu hv hne (adj_trace_iff.mp hadj).2.2

/-- Strong independent sets of `H - X` are exactly strong independent sets of `H` disjoint from
`X`. -/
theorem isStrongIndepSet_deleteVerts_iff {H : MultiHypergraph V E} {X I : Finset V} :
    IsStrongIndepSet (deleteVerts H X) I ↔ IsStrongIndepSet H I ∧ Disjoint I X := by
  unfold deleteVerts
  rw [isStrongIndepSet_trace_iff]
  refine and_congr_right fun hI ↦ ?_
  constructor
  · intro hsub
    exact Finset.disjoint_left.mpr fun v hv ↦
      ((@Finset.mem_filter V (· ∉ X) (Classical.decPred _) H.verts v).mp (hsub hv)).2
  · intro hdisj v hv
    exact (@Finset.mem_filter V (· ∉ X) (Classical.decPred _) H.verts v).mpr
      ⟨hI.1 hv, Finset.disjoint_left.mp hdisj hv⟩

/-- Strong independent sets of `H - v` are exactly strong independent sets of `H` not containing
`v`. -/
theorem isStrongIndepSet_deleteVert_iff {H : MultiHypergraph V E} {v : V} {I : Finset V} :
    IsStrongIndepSet (deleteVert H v) I ↔ IsStrongIndepSet H I ∧ v ∉ I := by
  unfold deleteVert
  rw [isStrongIndepSet_deleteVerts_iff, Finset.disjoint_singleton_right]

/-- The finite family `IS(H)` of all strong independent sets of `H` (`main.tex:491`). -/
noncomputable def strongIndepFinset (H : MultiHypergraph V E) : Finset (Finset V) :=
  @Finset.filter (Finset V) (IsStrongIndepSet H) (Classical.decPred _) H.verts.powerset

/-- Membership characterization for `strongIndepFinset H`. -/
@[simp]
theorem mem_strongIndepFinset_iff {H : MultiHypergraph V E} {I : Finset V} :
    I ∈ strongIndepFinset H ↔ IsStrongIndepSet H I := by
  unfold strongIndepFinset
  rw [@Finset.mem_filter (Finset V) (IsStrongIndepSet H) (Classical.decPred _) H.verts.powerset I,
    Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- `IS(H)` is always nonempty, since `∅ ∈ IS(H)`. -/
theorem strongIndepFinset_nonempty (H : MultiHypergraph V E) :
    (strongIndepFinset H).Nonempty :=
  ⟨∅, mem_strongIndepFinset_iff.mpr (empty_isStrongIndepSet H)⟩

/-- A strong independent set `I` is *maximal* if no strictly larger strong independent set contains
it (`main.tex:492`). -/
def IsMaximalStrongIndepSet (H : MultiHypergraph V E) (I : Finset V) : Prop :=
  IsStrongIndepSet H I ∧ ∀ J : Finset V, IsStrongIndepSet H J → I ⊆ J → J = I

/-- Characterization of maximal strong independent sets. -/
theorem isMaximalStrongIndepSet_iff {H : MultiHypergraph V E} {I : Finset V} :
    IsMaximalStrongIndepSet H I ↔
      IsStrongIndepSet H I ∧ ∀ J : Finset V, IsStrongIndepSet H J → I ⊆ J → J = I := by rfl

/-- A strong independent set `I` is *maximum* (an MIS) if its cardinality is at least that of every
strong independent set of `H` (`main.tex:493`). -/
def IsMaximumStrongIndepSet (H : MultiHypergraph V E) (I : Finset V) : Prop :=
  IsStrongIndepSet H I ∧ ∀ J : Finset V, IsStrongIndepSet H J → #J ≤ #I

/-- Characterization of maximum strong independent sets. -/
theorem isMaximumStrongIndepSet_iff {H : MultiHypergraph V E} {I : Finset V} :
    IsMaximumStrongIndepSet H I ↔
      IsStrongIndepSet H I ∧ ∀ J : Finset V, IsStrongIndepSet H J → #J ≤ #I := by rfl

/-- Every maximum strong independent set is a strong independent set. -/
theorem IsMaximumStrongIndepSet.isStrongIndepSet {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsMaximumStrongIndepSet H I) : IsStrongIndepSet H I := hI.1

/-- Every strong independent set has cardinality at most that of any maximum strong independent
set. -/
theorem IsMaximumStrongIndepSet.le_card {H : MultiHypergraph V E} {I J : Finset V}
    (hI : IsMaximumStrongIndepSet H I) (hJ : IsStrongIndepSet H J) : #J ≤ #I := hI.2 J hJ

/-- Every maximum strong independent set is maximal. -/
theorem IsMaximumStrongIndepSet.isMaximal {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsMaximumStrongIndepSet H I) : IsMaximalStrongIndepSet H I :=
  ⟨hI.1, fun J hJ hsub ↦ (Finset.eq_of_subset_of_card_le hsub (hI.2 J hJ)).symm⟩

/-- The *strong independence number* `α(H)` of a hypergraph `H` (`main.tex:494`). -/
noncomputable def strongIndepNum (H : MultiHypergraph V E) : ℕ :=
  (strongIndepFinset H).sup Finset.card

/-- Every strong independent set has cardinality at most `strongIndepNum H`. -/
theorem IsStrongIndepSet.card_le_strongIndepNum {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsStrongIndepSet H I) : #I ≤ strongIndepNum H :=
  Finset.le_sup (f := Finset.card) (mem_strongIndepFinset_iff.mpr hI)

/-- Every finite hypergraph admits a maximum strong independent set attaining `strongIndepNum H`. -/
theorem exists_isMaximumStrongIndepSet (H : MultiHypergraph V E) :
    ∃ I : Finset V, IsMaximumStrongIndepSet H I ∧ #I = strongIndepNum H := by
  obtain ⟨I, hImem, hIeq⟩ :=
    Finset.exists_mem_eq_sup (strongIndepFinset H) (strongIndepFinset_nonempty H) Finset.card
  have hI : IsStrongIndepSet H I := mem_strongIndepFinset_iff.mp hImem
  refine ⟨I, ⟨hI, fun J hJ ↦ ?_⟩, hIeq.symm⟩
  calc
    #J ≤ strongIndepNum H := hJ.card_le_strongIndepNum
    _ = #I := hIeq

/-- Every maximum strong independent set has cardinality equal to `strongIndepNum H`. -/
theorem IsMaximumStrongIndepSet.card_eq_strongIndepNum {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsMaximumStrongIndepSet H I) : #I = strongIndepNum H := by
  obtain ⟨J, hJ, hJcard⟩ := exists_isMaximumStrongIndepSet H
  exact le_antisymm hI.1.card_le_strongIndepNum (hJcard ▸ hI.2 J hJ.1)

/-- A strong independent set is maximum iff its cardinality equals `strongIndepNum H`. -/
theorem isMaximumStrongIndepSet_iff_card_eq {H : MultiHypergraph V E} {I : Finset V} :
    IsMaximumStrongIndepSet H I ↔ IsStrongIndepSet H I ∧ #I = strongIndepNum H :=
  ⟨fun h ↦ ⟨h.1, h.card_eq_strongIndepNum⟩,
   fun ⟨hI, hcard⟩ ↦ ⟨hI, fun _ hJ ↦ hcard ▸ hJ.card_le_strongIndepNum⟩⟩

/-- Upper-bound characterization of `strongIndepNum H`. -/
theorem strongIndepNum_le_iff {H : MultiHypergraph V E} {k : ℕ} :
    strongIndepNum H ≤ k ↔ ∀ I : Finset V, IsStrongIndepSet H I → #I ≤ k := by
  constructor
  · intro h I hI
    exact hI.card_le_strongIndepNum.trans h
  · intro h
    obtain ⟨I, hI, hcard⟩ := exists_isMaximumStrongIndepSet H
    exact hcard ▸ h I hI.1

/-- `strongIndepNum H ≤ #H.verts`. -/
theorem strongIndepNum_le_card_verts (H : MultiHypergraph V E) :
    strongIndepNum H ≤ #H.verts :=
  strongIndepNum_le_iff.mpr fun _ hI ↦ Finset.card_le_card hI.1

/-- Passing to `trace H V'` cannot increase `strongIndepNum`. -/
theorem strongIndepNum_trace_le (H : MultiHypergraph V E) (V' : Finset V) :
    strongIndepNum (trace H V') ≤ strongIndepNum H :=
  strongIndepNum_le_iff.mpr fun _ hI ↦
    (isStrongIndepSet_trace_iff.mp hI).1.card_le_strongIndepNum

/-- Deleting vertices cannot increase `strongIndepNum`. -/
theorem strongIndepNum_deleteVerts_le (H : MultiHypergraph V E) (X : Finset V) :
    strongIndepNum (deleteVerts H X) ≤ strongIndepNum H :=
  strongIndepNum_le_iff.mpr fun _ hI ↦
    (isStrongIndepSet_deleteVerts_iff.mp hI).1.card_le_strongIndepNum

/-- Deleting a single vertex cannot increase `strongIndepNum`. -/
theorem strongIndepNum_deleteVert_le (H : MultiHypergraph V E) (v : V) :
    strongIndepNum (deleteVert H v) ≤ strongIndepNum H :=
  strongIndepNum_deleteVerts_le H {v}

/-- General safe-exclusion lemma: if `H` admits a maximum strong independent set disjoint from `X`,
then `α(H) = α(H - X)` and every MIS of `H - X` is an MIS of `H`. -/
theorem safe_exclusion {H : MultiHypergraph V E} {X : Finset V}
    (hex : ∃ I : Finset V, IsMaximumStrongIndepSet H I ∧ Disjoint I X) :
    strongIndepNum H = strongIndepNum (deleteVerts H X) ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H X) I' →
        IsMaximumStrongIndepSet H I' := by
  obtain ⟨I, hI, hdisj⟩ := hex
  have hI' : IsStrongIndepSet (deleteVerts H X) I :=
    isStrongIndepSet_deleteVerts_iff.mpr ⟨hI.1, hdisj⟩
  have heq : strongIndepNum H = strongIndepNum (deleteVerts H X) :=
    le_antisymm (hI.card_eq_strongIndepNum ▸ hI'.card_le_strongIndepNum)
      (strongIndepNum_deleteVerts_le H X)
  refine ⟨heq, fun I' hI'mis ↦ ?_⟩
  rw [isMaximumStrongIndepSet_iff_card_eq]
  exact ⟨(isStrongIndepSet_deleteVerts_iff.mp hI'mis.1).1,
    hI'mis.card_eq_strongIndepNum.trans heq.symm⟩

/-- General safe-inclusion lemma: if `T ⊆ H.verts` is a strong independent set such that every
strong independent set `I` of `H` satisfies `#(I ∩ N[T]) ≤ #T`, then `α(H) = α(H - N[T]) + #T` and
for every MIS `I'` of `H - N[T]`, `I' ∪ T` is an MIS of `H`. -/
theorem safe_inclusion [DecidableEq V] {H : MultiHypergraph V E} {T : Finset V}
    (hT : IsStrongIndepSet H T)
    (hbound : ∀ I : Finset V, IsStrongIndepSet H I → #(I ∩ closedNeighborSetOfSet H T) ≤ #T) :
    strongIndepNum H = strongIndepNum (deleteVerts H (closedNeighborSetOfSet H T)) + #T ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H (closedNeighborSetOfSet H T)) I' →
        IsMaximumStrongIndepSet H (I' ∪ T) := by
  set NT := closedNeighborSetOfSet H T
  have hle : strongIndepNum H ≤ strongIndepNum (deleteVerts H NT) + #T := by
    rw [strongIndepNum_le_iff]
    intro I hI
    have hrest : IsStrongIndepSet (deleteVerts H NT) (I \ NT) :=
      isStrongIndepSet_deleteVerts_iff.mpr ⟨hI.subset Finset.sdiff_subset, Finset.sdiff_disjoint⟩
    have hsplit : #I = #(I \ NT) + #(I ∩ NT) := (Finset.card_sdiff_add_card_inter I NT).symm
    have h1 : #(I \ NT) ≤ strongIndepNum (deleteVerts H NT) := hrest.card_le_strongIndepNum
    have h2 : #(I ∩ NT) ≤ #T := hbound I hI
    omega
  have hlift_is : ∀ I' : Finset V, IsStrongIndepSet (deleteVerts H NT) I' →
      IsStrongIndepSet H (I' ∪ T) ∧ Disjoint I' T := by
    intro I' hI'
    rcases isStrongIndepSet_deleteVerts_iff.mp hI' with ⟨hI'H, hdisjNT⟩
    have hdisjT : Disjoint I' T :=
      hdisjNT.mono_right (subset_closedNeighborSetOfSet H T)
    refine ⟨hI'H.union hT fun u hu v hv hadj ↦ ?_, hdisjT⟩
    have huNT : u ∈ NT := mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨v, hv, hadj.symm⟩)
    exact Finset.disjoint_left.mp hdisjNT hu huNT
  have hge : strongIndepNum (deleteVerts H NT) + #T ≤ strongIndepNum H := by
    obtain ⟨I', hI'mis, hI'card⟩ := exists_isMaximumStrongIndepSet (deleteVerts H NT)
    obtain ⟨hunion, hdisjT⟩ := hlift_is I' hI'mis.1
    have hcard : #(I' ∪ T) = #I' + #T := Finset.card_union_of_disjoint hdisjT
    calc
      strongIndepNum (deleteVerts H NT) + #T = #I' + #T := by rw [hI'card]
      _ = #(I' ∪ T) := hcard.symm
      _ ≤ strongIndepNum H := hunion.card_le_strongIndepNum
  have heq : strongIndepNum H = strongIndepNum (deleteVerts H NT) + #T := le_antisymm hle hge
  refine ⟨heq, fun I' hI'mis ↦ ?_⟩
  obtain ⟨hunion, hdisjT⟩ := hlift_is I' hI'mis.1
  rw [isMaximumStrongIndepSet_iff_card_eq]
  refine ⟨hunion, ?_⟩
  rw [Finset.card_union_of_disjoint hdisjT, hI'mis.card_eq_strongIndepNum, heq]

end Independence

section HypergraphBridge

variable {V E : Type*}

/-- Forgetful map from an edge-indexed finite `MultiHypergraph V E` to Mathlib's set-based
`Hypergraph V`, collapsing parallel hyperedges to their underlying vertex subsets. -/
def toHypergraph (H : MultiHypergraph V E) : Hypergraph V where
  vertexSet := (H.verts : Set V)
  edgeSet := (fun e ↦ (H.inc e : Set V)) '' (H.edges : Set E)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact Finset.coe_subset.mpr (H.inc_subset_verts he)

/-- The vertex set of `toHypergraph H` is `(H.verts : Set V)`. -/
@[simp]
theorem toHypergraph_vertexSet (H : MultiHypergraph V E) :
    (toHypergraph H).vertexSet = (H.verts : Set V) := by rfl

/-- Membership characterization for the edge set of `toHypergraph H`. -/
theorem mem_toHypergraph_edgeSet_iff {H : MultiHypergraph V E} {s : Set V} :
    s ∈ (toHypergraph H).edgeSet ↔ ∃ e ∈ H.edges, (H.inc e : Set V) = s := by rfl

/-- Adjacency in `(toHypergraph H).primalGraph` coincides with `Adj H`. -/
theorem toHypergraph_primalGraph_adj_iff {H : MultiHypergraph V E} {u v : V} :
    (toHypergraph H).primalGraph.Adj u v ↔ Adj H u v := by
  rw [Hypergraph.primalGraph_adj, adj_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨s, ⟨e, he, rfl⟩, hu, hv⟩
    exact ⟨e, he, hu, hv⟩
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨(H.inc e : Set V), ⟨e, he, rfl⟩, hu, hv⟩

/-- `IsWeakIndepSet H I` agrees with `PaperLib.Combinatorics.Hypergraph.Transversal`'s
`Hypergraph.IsStrongIndep` (no hyperedge contained in `I`) on `toHypergraph H`. -/
theorem isWeakIndepSet_iff_toHypergraph {H : MultiHypergraph V E} {I : Finset V} :
    IsWeakIndepSet H I ↔ I ⊆ H.verts ∧ (toHypergraph H).IsStrongIndep (I : Set V) := by
  rw [IsWeakIndepSet, Hypergraph.isStrongIndep_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨e, he, rfl⟩ hsub
    exact h e he (Finset.coe_subset.mp hsub)
  · intro h e he hsub
    exact h (H.inc e : Set V) ⟨e, he, rfl⟩ (Finset.coe_subset.mpr hsub)

/-- A hyperedge subfamily `K ⊆ H.edges` covering all vertices of `H` pushes forward to a
`Hypergraph.IsEdgeCover` of `toHypergraph H`. -/
theorem isEdgeCover_toHypergraph {H : MultiHypergraph V E} {K : Finset E}
    (hK : K ⊆ H.edges) (hcov : ∀ v ∈ H.verts, ∃ e ∈ K, v ∈ H.inc e) :
    (toHypergraph H).IsEdgeCover ((fun e ↦ (H.inc e : Set V)) '' (K : Set E)) := by
  rw [Hypergraph.isEdgeCover_iff_forall_mem]
  refine ⟨Set.image_mono (Finset.coe_subset.mpr hK), fun v hv ↦ ?_⟩
  obtain ⟨e, heK, hve⟩ := hcov v hv
  exact ⟨(H.inc e : Set V), ⟨e, heK, rfl⟩, hve⟩

end HypergraphBridge

end Papers.arxiv_2602_10781
