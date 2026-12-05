module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kaibel, Petra Mutzel,
   "Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)", arXiv:2607.03281,
   https://arxiv.org/abs/2607.03281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Graph-Sum Optimality Framework for Maximum k-Cut

Formalizes Sections 2 and 3 of Michael Kaibel and Petra Mutzel,
*Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)* (`arXiv:2607.03281`).

## Main definitions

* `WeightedGraph`: finite undirected real-weighted simple graphs `G = (V, E, w)` drawn from an
  ambient vertex type, together with cut sets `δ_G(S)`, neighborhoods `N_G(S)`, boundaries
  `∂_G(V')`, vertex-induced subgraphs `G[V']`, and edge-induced subgraphs `G[S]`.
* `KPartition`, `KPartition.restrictSub`, `KPartition.colorClass`, `KPartition.permute`,
  `KPartition.partialPermute`, `KPartition.Equiv`: `k`-partitions, restrictions, color classes,
  permutations, partial permutations, and equivalence (`definition:k_partition`,
  `definition:permuting_partitions`).
* `WeightedGraph.cutEdges`, `WeightedGraph.cutWeight`, `WeightedGraph.IsOptimalKCut`: induced
  `k`-cuts, cut weights, and optimal Maximum `k`-Cut solutions (`definition:k_cut`).
* `DataTransformation`, `DataTransformation.IsReduction`, `DataSeparation`, and
  `IsOptimalityPreserving`: data transformations, reductions, separations, and optimality
  preservation (Section 3).
* `WeightedGraph.sum` (`+`): sum of weighted graphs (Section 3.2).

## Main results

* `WeightedGraph.isOptimalKCut_iff_min_uncutWeight`: equivalence of Maximum `k`-Cut and Minimum
  `k`-Partition (Section 2).
* `WeightedGraph.cutWeight_add`: additivity of cut weights under graph sums.
* `graph_sum_optimality`: optimality criterion via graph sums (`theorem:graph_sum_optimality`).
* `solution_reconstruction`: combining equivalent-on-overlap `k`-partitions into a joint partition
  (`lemma:solution_reconstruction`).
* `DataTransformation.comp_isOptimalityPreserving` and
  `DataSeparation.bind_isOptimalityPreserving`: soundness of composing optimality-preserving
  reductions and separations in a reconstruction tree (Section 3.1).
-/

public section

namespace Papers.arxiv_2607_03281

/-! ### Weighted Undirected Graphs (Section 2) -/

/-- A finite undirected real-weighted simple graph `G = (V_G, E_G, w)` with vertices in an ambient
type `V`. Every edge has both endpoints in `verts`, and `weight` vanishes outside `graph.edgeSet`.
-/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- The finite vertex set of the graph. -/
  verts : Finset V
  /-- The underlying undirected simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Every edge has both endpoints in `verts`. -/
  adj_mem_verts : ∀ ⦃u v : V⦄, graph.Adj u v → u ∈ verts ∧ v ∈ verts
  /-- Real-valued edge weight function on unordered vertex pairs. -/
  weight : Sym2 V → ℝ
  /-- Edge weights vanish on non-edges. -/
  weight_eq_zero_of_not_mem : ∀ e : Sym2 V, e ∉ graph.edgeSet → weight e = 0

namespace WeightedGraph

variable {V : Type*}

/-- The finite set of edges `E` of a weighted graph `G`. -/
noncomputable def edgeFinset (G : WeightedGraph V) : Finset (Sym2 V) := by
  classical
  exact (G.verts.offDiag.image (fun p => s(p.1, p.2))).filter (· ∈ G.graph.edgeSet)

@[simp]
theorem mem_edgeFinset {G : WeightedGraph V} {e : Sym2 V} :
    e ∈ G.edgeFinset ↔ e ∈ G.graph.edgeSet := by
  classical
  simp only [edgeFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag,
    and_iff_right_iff_imp]
  intro he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.graph.Adj u v := he
    have hmem := G.adj_mem_verts hadj
    exact ⟨(u, v), ⟨hmem.1, hmem.2, hadj.ne⟩, rfl⟩

theorem s_mem_edgeFinset {G : WeightedGraph V} {u v : V} :
    s(u, v) ∈ G.edgeFinset ↔ G.graph.Adj u v := by
  rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]

theorem mem_verts_of_mem_edge {G : WeightedGraph V} {e : Sym2 V} {v : V}
    (he : e ∈ G.graph.edgeSet) (hv : v ∈ e) : v ∈ G.verts := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.graph.Adj a b := he
    have hmem := G.adj_mem_verts hadj
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hmem.1
    · exact hmem.2

/-- The set of edges `δ_G(v)` incident to a vertex `v` in `G`. -/
noncomputable def incidentEdges (G : WeightedGraph V) (v : V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (v ∈ ·)

@[simp]
theorem mem_incidentEdges {G : WeightedGraph V} {v : V} {e : Sym2 V} :
    e ∈ G.incidentEdges v ↔ e ∈ G.graph.edgeSet ∧ v ∈ e := by
  classical
  simp [incidentEdges]

/-- The neighborhood `N_G(v)` of a vertex `v` in `G`. -/
noncomputable def neighborFinset (G : WeightedGraph V) (v : V) : Finset V := by
  classical
  exact G.verts.filter (G.graph.Adj v)

@[simp]
theorem mem_neighborFinset {G : WeightedGraph V} {v u : V} :
    u ∈ G.neighborFinset v ↔ G.graph.Adj v u := by
  classical
  simp only [neighborFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact (G.adj_mem_verts h).2

/-- The degree `d_G(v)` of a vertex `v` in `G`. -/
noncomputable def degree (G : WeightedGraph V) (v : V) : ℕ :=
  (G.neighborFinset v).card

theorem degree_eq (G : WeightedGraph V) (v : V) :
    G.degree v = (G.neighborFinset v).card := by
  rfl

theorem card_incidentEdges_eq_degree (G : WeightedGraph V) (v : V) :
    (G.incidentEdges v).card = G.degree v := by
  classical
  rw [degree]
  refine (Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_).symm
  · intro u hu
    rw [mem_neighborFinset] at hu
    rw [mem_incidentEdges, SimpleGraph.mem_edgeSet]
    exact ⟨hu, Sym2.mem_mk_left v u⟩
  · intro u₁ _ u₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  · intro e he
    rw [mem_incidentEdges] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨b, mem_neighborFinset.mpr he.1, rfl⟩
      · exact ⟨a, mem_neighborFinset.mpr he.1.symm, Sym2.eq_swap⟩

/-- The total weight `w(S) = ∑_{e ∈ S} w(e)` of a finite edge set `S`. -/
def edgeSetWeight (G : WeightedGraph V) (S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ S, G.weight e

theorem edgeSetWeight_eq (G : WeightedGraph V) (S : Finset (Sym2 V)) :
    G.edgeSetWeight S = ∑ e ∈ S, G.weight e := by
  rfl

/-- The cut set `δ_G(S) = {{s, t} ∈ E | s ∈ S, t ∉ S}` of a vertex set `S`. -/
noncomputable def cutSet (G : WeightedGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ∃ s ∈ S, ∃ t ∉ S, e = s(s, t))

theorem mem_cutSet_iff {G : WeightedGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ G.cutSet S ↔ e ∈ G.graph.edgeSet ∧ ∃ s ∈ S, ∃ t ∉ S, e = s(s, t) := by
  classical
  simp [cutSet]

theorem s_mem_cutSet_iff {G : WeightedGraph V} {S : Finset V} {u v : V} :
    s(u, v) ∈ G.cutSet S ↔ G.graph.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  rw [mem_cutSet_iff, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, s, hs, t, ht, heq⟩
    refine ⟨hadj, ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hs, ht⟩
    · exact Or.inr ⟨hs, ht⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, hu, v, hv, rfl⟩
    · exact ⟨hadj, v, hv, u, hu, Sym2.eq_swap⟩

/-- The external neighborhood `N_G(S) = (⋃_{v ∈ S} N_G(v)) \ S` of a vertex set `S`. -/
noncomputable def neighborhood (G : WeightedGraph V) (S : Finset V) : Finset V := by
  classical
  exact (S.biUnion G.neighborFinset) \ S

theorem mem_neighborhood_iff {G : WeightedGraph V} {S : Finset V} {u : V} :
    u ∈ G.neighborhood S ↔ u ∉ S ∧ ∃ v ∈ S, G.graph.Adj v u := by
  classical
  simp [neighborhood, and_comm]

theorem neighborhood_subset_verts (G : WeightedGraph V) (S : Finset V) :
    G.neighborhood S ⊆ G.verts := by
  intro u hu
  rcases (mem_neighborhood_iff.mp hu).2 with ⟨v, _, hadj⟩
  exact (G.adj_mem_verts hadj).2

theorem disjoint_neighborhood (G : WeightedGraph V) (S : Finset V) :
    Disjoint S (G.neighborhood S) := by
  rw [Finset.disjoint_left]
  intro v hv hN
  exact (mem_neighborhood_iff.mp hN).1 hv

/-- The boundary `∂_G(V') = {v ∈ V' | ∃ w ∈ V \ V', {v, w} ∈ E}` of a vertex subset `V'`. -/
noncomputable def boundary (G : WeightedGraph V) (V' : Finset V) : Finset V := by
  classical
  exact V'.filter (fun v => ∃ w ∈ G.verts, w ∉ V' ∧ G.graph.Adj v w)

theorem mem_boundary_iff {G : WeightedGraph V} {V' : Finset V} {v : V} :
    v ∈ G.boundary V' ↔ v ∈ V' ∧ ∃ w, w ∉ V' ∧ G.graph.Adj v w := by
  classical
  simp only [boundary, Finset.mem_filter]
  constructor
  · rintro ⟨hv, w, _, hw, hadj⟩
    exact ⟨hv, w, hw, hadj⟩
  · rintro ⟨hv, w, hw, hadj⟩
    exact ⟨hv, w, (G.adj_mem_verts hadj).2, hw, hadj⟩

theorem boundary_subset (G : WeightedGraph V) (V' : Finset V) :
    G.boundary V' ⊆ V' := by
  intro v hv
  exact (mem_boundary_iff.mp hv).1

/-- The vertex-induced subgraph `G[V']` on a finite vertex set `V'`. -/
noncomputable def inducedSubgraph (G : WeightedGraph V) (V' : Finset V) : WeightedGraph V where
  verts := V'
  graph :=
    { Adj := fun u v => u ∈ V' ∧ v ∈ V' ∧ G.graph.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => G.graph.loopless.irrefl _ h⟩ }
  adj_mem_verts := fun _ _ ⟨hu, hv, _⟩ => ⟨hu, hv⟩
  weight := by
    classical
    exact fun e => if (∀ v ∈ e, v ∈ V') ∧ e ∈ G.graph.edgeSet then G.weight e else 0
  weight_eq_zero_of_not_mem := by
    classical
    intro e he
    split_ifs with h
    · exfalso
      apply he
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨h.1 u (Sym2.mem_mk_left u v), h.1 v (Sym2.mem_mk_right u v), h.2⟩
    · rfl

@[simp]
theorem inducedSubgraph_verts (G : WeightedGraph V) (V' : Finset V) :
    (G.inducedSubgraph V').verts = V' := by
  rfl

@[simp]
theorem inducedSubgraph_adj {G : WeightedGraph V} {V' : Finset V} {u v : V} :
    (G.inducedSubgraph V').graph.Adj u v ↔ u ∈ V' ∧ v ∈ V' ∧ G.graph.Adj u v := by
  rfl

theorem inducedSubgraph_weight_of_adj {G : WeightedGraph V} {V' : Finset V} {u v : V}
    (hu : u ∈ V') (hv : v ∈ V') (hadj : G.graph.Adj u v) :
    (G.inducedSubgraph V').weight s(u, v) = G.weight s(u, v) := by
  classical
  change (if (∀ x ∈ s(u, v), x ∈ V') ∧ s(u, v) ∈ G.graph.edgeSet then G.weight s(u, v) else 0) = _
  have hcond : (∀ x ∈ s(u, v), x ∈ V') ∧ s(u, v) ∈ G.graph.edgeSet := by
    refine ⟨?_, hadj⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  simp [hcond]

/-- The edge-induced subgraph `G[S]` of a finite edge set `S` in `G`. -/
noncomputable def edgeInducedSubgraph (G : WeightedGraph V) (S : Finset (Sym2 V)) :
    WeightedGraph V := by
  classical
  exact
    { verts := (S ∩ G.edgeFinset).biUnion Sym2.toFinset
      graph := SimpleGraph.fromEdgeSet (↑(S ∩ G.edgeFinset) : Set (Sym2 V))
      adj_mem_verts := fun u v h => by
        rw [SimpleGraph.fromEdgeSet_adj] at h
        have hmem : s(u, v) ∈ S ∩ G.edgeFinset := Finset.mem_coe.mp h.1
        constructor <;> exact Finset.mem_biUnion.mpr ⟨s(u, v), hmem, by simp⟩
      weight := fun e => if e ∈ S ∧ e ∈ G.graph.edgeSet then G.weight e else 0
      weight_eq_zero_of_not_mem := fun e he => by
        split_ifs with h
        · exfalso
          apply he
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          refine ⟨?_, G.graph.not_isDiag_of_mem_edgeSet h.2⟩
          rw [Finset.mem_coe, Finset.mem_inter, mem_edgeFinset]
          exact h
        · rfl }

theorem mem_edgeInducedSubgraph_verts {G : WeightedGraph V} {S : Finset (Sym2 V)} {v : V} :
    v ∈ (G.edgeInducedSubgraph S).verts ↔ ∃ e ∈ S, e ∈ G.graph.edgeSet ∧ v ∈ e := by
  classical
  simp [edgeInducedSubgraph, and_assoc]

theorem edgeInducedSubgraph_adj {G : WeightedGraph V} {S : Finset (Sym2 V)} {u v : V} :
    (G.edgeInducedSubgraph S).graph.Adj u v ↔ s(u, v) ∈ S ∧ G.graph.Adj u v := by
  classical
  simp only [edgeInducedSubgraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_inter,
    s_mem_edgeFinset]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h2.ne⟩⟩

theorem edgeInducedSubgraph_weight_of_mem {G : WeightedGraph V} {S : Finset (Sym2 V)} {e : Sym2 V}
    (hS : e ∈ S) (hG : e ∈ G.graph.edgeSet) :
    (G.edgeInducedSubgraph S).weight e = G.weight e := by
  classical
  simp [edgeInducedSubgraph, hS, hG]

theorem edgeInducedSubgraph_weight_of_notMem {G : WeightedGraph V} {S : Finset (Sym2 V)}
    {e : Sym2 V} (h : ¬(e ∈ S ∧ e ∈ G.graph.edgeSet)) :
    (G.edgeInducedSubgraph S).weight e = 0 := by
  classical
  simp [edgeInducedSubgraph, h]

theorem edgeInducedSubgraph_edgeFinset {G : WeightedGraph V} {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) :
    (G.edgeInducedSubgraph S).edgeFinset = S := by
  ext e
  rw [mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, edgeInducedSubgraph_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, s_mem_edgeFinset.mp (hS h)⟩⟩

end WeightedGraph

/-! ### k-Partitions and Permutations (Section 2, Definitions 2.1 and 2.2) -/

/-- A `k`-partition of a set `M` assigns to each element of `M` one of `k` colors
(`definition:k_partition`). -/
abbrev KPartition (M : Type*) (k : ℕ) := M → Fin k

namespace KPartition

variable {V M : Type*} {k : ℕ}

/-- Restriction `p|_S` of a `k`-partition `p` on `T` to a subset `S ⊆ T`
(`definition:k_partition`). -/
@[expose] def restrictSub {S T : Finset V} (h : S ⊆ T) (p : KPartition T k) : KPartition S k :=
  fun x => p ⟨x.1, h x.2⟩

@[simp]
theorem restrictSub_apply {S T : Finset V} (h : S ⊆ T) (p : KPartition T k) (x : S) :
    p.restrictSub h x = p ⟨x.1, h x.2⟩ := rfl

theorem restrictSub_comp {R S T : Finset V} (hRS : R ⊆ S) (hST : S ⊆ T) (p : KPartition T k) :
    (p.restrictSub hST).restrictSub hRS = p.restrictSub (hRS.trans hST) := rfl

/-- The color class `S_{p = i} = {s ∈ S | p(s) = i}` of elements in `S` assigned color `i`
(`definition:k_partition`). -/
noncomputable def colorClass {T : Finset V} (p : KPartition T k) (S : Finset V) (hS : S ⊆ T)
    (i : Fin k) : Finset V := by
  classical
  exact S.filter (fun x => ∃ hx : x ∈ S, p ⟨x, hS hx⟩ = i)

theorem mem_colorClass_iff {T : Finset V} (p : KPartition T k) {S : Finset V} (hS : S ⊆ T)
    {i : Fin k} {x : V} :
    x ∈ p.colorClass S hS i ↔ ∃ hx : x ∈ S, p ⟨x, hS hx⟩ = i := by
  classical
  simp only [colorClass, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hx, _⟩
  exact hx

/-- Permutation `p^π = π ∘ p` of a `k`-partition `p` by a color bijection `π`
(`definition:permuting_partitions`). -/
@[expose] def permute (p : KPartition M k) (π : Equiv.Perm (Fin k)) : KPartition M k :=
  π ∘ p

@[simp]
theorem permute_apply (p : KPartition M k) (π : Equiv.Perm (Fin k)) (x : M) :
    p.permute π x = π (p x) := rfl

@[simp]
theorem permute_one (p : KPartition M k) : p.permute 1 = p := rfl

theorem permute_mul (p : KPartition M k) (π₁ π₂ : Equiv.Perm (Fin k)) :
    (p.permute π₁).permute π₂ = p.permute (π₂ * π₁) := rfl

theorem restrictSub_permute {S T : Finset V} (h : S ⊆ T) (p : KPartition T k)
    (π : Equiv.Perm (Fin k)) :
    (p.permute π).restrictSub h = (p.restrictSub h).permute π := rfl

/-- Partial permutation `p^{π(S)}` applying `π` on `S` and leaving elements outside `S` unchanged
(`definition:permuting_partitions`). -/
noncomputable def partialPermute (p : KPartition M k) (π : Equiv.Perm (Fin k)) (S : Set M) :
    KPartition M k := by
  classical
  exact fun x => if x ∈ S then π (p x) else p x

theorem partialPermute_of_mem (p : KPartition M k) (π : Equiv.Perm (Fin k)) {S : Set M}
    {x : M} (hx : x ∈ S) : p.partialPermute π S x = π (p x) := by
  classical
  simp [partialPermute, hx]

theorem partialPermute_of_notMem (p : KPartition M k) (π : Equiv.Perm (Fin k)) {S : Set M}
    {x : M} (hx : x ∉ S) : p.partialPermute π S x = p x := by
  classical
  simp [partialPermute, hx]

/-- Two `k`-partitions `p` and `p'` are equivalent (`p ≅ p'`) if `p' = π ∘ p` for some permutation
`π` of the `k` colors (`definition:permuting_partitions`). -/
def Equiv (p p' : KPartition M k) : Prop :=
  ∃ π : Equiv.Perm (Fin k), p.permute π = p'

theorem equiv_iff (p p' : KPartition M k) :
    p.Equiv p' ↔ ∃ π : Equiv.Perm (Fin k), p.permute π = p' := Iff.rfl

theorem Equiv.refl (p : KPartition M k) : p.Equiv p :=
  ⟨1, rfl⟩

theorem Equiv.symm {p p' : KPartition M k} (h : p.Equiv p') : p'.Equiv p := by
  rcases h with ⟨π, rfl⟩
  refine ⟨π⁻¹, ?_⟩
  funext x
  simp

theorem Equiv.trans {p₁ p₂ p₃ : KPartition M k} (h₁ : p₁.Equiv p₂) (h₂ : p₂.Equiv p₃) :
    p₁.Equiv p₃ := by
  rcases h₁ with ⟨π₁, rfl⟩
  rcases h₂ with ⟨π₂, rfl⟩
  exact ⟨π₂ * π₁, rfl⟩

theorem Equiv.restrictSub {S T : Finset V} (h : S ⊆ T) {p p' : KPartition T k}
    (heq : p.Equiv p') : (p.restrictSub h).Equiv (p'.restrictSub h) := by
  rcases heq with ⟨π, rfl⟩
  exact ⟨π, rfl⟩

end KPartition

/-! ### Maximum k-Cut and Minimum k-Partition (Section 2, Definition 2.3) -/

namespace WeightedGraph

variable {V : Type*} {k : ℕ}

/-- An edge `e` of `G` is cut by a `k`-partition `p` if its endpoints receive different colors. -/
def IsCutEdge (G : WeightedGraph V) (p : KPartition G.verts k) (e : Sym2 V) : Prop :=
  ∃ (u v : G.verts), e = s(u.1, v.1) ∧ G.graph.Adj u.1 v.1 ∧ p u ≠ p v

theorem isCutEdge_iff {G : WeightedGraph V} {p : KPartition G.verts k} {e : Sym2 V} :
    G.IsCutEdge p e ↔
      ∃ (u v : G.verts), e = s(u.1, v.1) ∧ G.graph.Adj u.1 v.1 ∧ p u ≠ p v := by
  rfl

theorem isCutEdge_mk_iff {G : WeightedGraph V} {p : KPartition G.verts k} {u v : G.verts} :
    G.IsCutEdge p s(u.1, v.1) ↔ G.graph.Adj u.1 v.1 ∧ p u ≠ p v := by
  constructor
  · rintro ⟨u', v', heq, hadj, hne⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu : u = u' := Subtype.ext h1
      have hv : v = v' := Subtype.ext h2
      subst hu; subst hv
      exact ⟨hadj, hne⟩
    · have hu : u = v' := Subtype.ext h1
      have hv : v = u' := Subtype.ext h2
      subst hu; subst hv
      exact ⟨hadj.symm, hne.symm⟩
  · rintro ⟨hadj, hne⟩
    exact ⟨u, v, rfl, hadj, hne⟩

/-- The `k`-cut `δ_G(p) = {{v, w} ∈ E | p(v) ≠ p(w)}` induced by `p` (`definition:k_cut`). -/
noncomputable def cutEdges (G : WeightedGraph V) (p : KPartition G.verts k) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (G.IsCutEdge p)

@[simp]
theorem mem_cutEdges {G : WeightedGraph V} {p : KPartition G.verts k} {e : Sym2 V} :
    e ∈ G.cutEdges p ↔ G.IsCutEdge p e := by
  classical
  simp only [cutEdges, Finset.mem_filter, mem_edgeFinset, and_iff_right_iff_imp]
  rintro ⟨u, v, rfl, hadj, _⟩
  exact hadj

theorem s_mem_cutEdges_iff {G : WeightedGraph V} {p : KPartition G.verts k} {u v : G.verts} :
    s(u.1, v.1) ∈ G.cutEdges p ↔ G.graph.Adj u.1 v.1 ∧ p u ≠ p v := by
  rw [mem_cutEdges, isCutEdge_mk_iff]

theorem cutEdges_subset_edgeFinset (G : WeightedGraph V) (p : KPartition G.verts k) :
    G.cutEdges p ⊆ G.edgeFinset := by
  intro e he
  rw [mem_cutEdges] at he
  rcases he with ⟨u, v, rfl, hadj, _⟩
  exact s_mem_edgeFinset.mpr hadj

/-- The weight `w(p) = ∑_{e ∈ δ_G(p)} w(e)` of the `k`-cut induced by `p` (`definition:k_cut`). -/
noncomputable def cutWeight (G : WeightedGraph V) (p : KPartition G.verts k) : ℝ :=
  G.edgeSetWeight (G.cutEdges p)

theorem cutWeight_eq (G : WeightedGraph V) (p : KPartition G.verts k) :
    G.cutWeight p = ∑ e ∈ G.cutEdges p, G.weight e := by
  rfl

/-- A `k`-partition `p` is an optimal Maximum `k`-Cut solution for `G` if `w(q) ≤ w(p)` for every
`k`-partition `q` of `G` (`definition:k_cut`). -/
def IsOptimalKCut (G : WeightedGraph V) (p : KPartition G.verts k) : Prop :=
  ∀ q : KPartition G.verts k, G.cutWeight q ≤ G.cutWeight p

theorem isOptimalKCut_iff (G : WeightedGraph V) (p : KPartition G.verts k) :
    G.IsOptimalKCut p ↔ ∀ q : KPartition G.verts k, G.cutWeight q ≤ G.cutWeight p := by
  rfl

theorem cutEdges_permute (G : WeightedGraph V) (p : KPartition G.verts k)
    (π : Equiv.Perm (Fin k)) :
    G.cutEdges (p.permute π) = G.cutEdges p := by
  ext e
  simp only [mem_cutEdges, IsCutEdge, KPartition.permute_apply, π.injective.ne_iff]

theorem cutWeight_permute (G : WeightedGraph V) (p : KPartition G.verts k)
    (π : Equiv.Perm (Fin k)) :
    G.cutWeight (p.permute π) = G.cutWeight p := by
  simp only [cutWeight, cutEdges_permute]

theorem cutWeight_eq_of_equiv {G : WeightedGraph V} {p p' : KPartition G.verts k}
    (h : p.Equiv p') : G.cutWeight p' = G.cutWeight p := by
  rcases h with ⟨π, rfl⟩
  exact G.cutWeight_permute p π

theorem isOptimalKCut_iff_of_equiv {G : WeightedGraph V} {p p' : KPartition G.verts k}
    (h : p.Equiv p') : G.IsOptimalKCut p ↔ G.IsOptimalKCut p' := by
  simp only [IsOptimalKCut, G.cutWeight_eq_of_equiv h]

theorem cutWeight_le_edgeSetWeight_of_nonneg (G : WeightedGraph V) (p : KPartition G.verts k)
    (hpos : ∀ e ∈ G.edgeFinset, 0 ≤ G.weight e) :
    G.cutWeight p ≤ G.edgeSetWeight G.edgeFinset := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (G.cutEdges_subset_edgeFinset p)
    (fun e he _ => hpos e he)

theorem isOptimalKCut_of_cutEdges_eq_edgeFinset (G : WeightedGraph V) (p : KPartition G.verts k)
    (hpos : ∀ e ∈ G.edgeFinset, 0 ≤ G.weight e) (hcut : G.cutEdges p = G.edgeFinset) :
    G.IsOptimalKCut p := by
  intro q
  calc
    G.cutWeight q ≤ G.edgeSetWeight G.edgeFinset :=
      G.cutWeight_le_edgeSetWeight_of_nonneg q hpos
    _ = G.cutWeight p := by rw [cutWeight, hcut]

/-- The set of uncut edges `E \ δ_G(p)` whose endpoints receive the same color under `p`. -/
noncomputable def uncutEdges (G : WeightedGraph V) (p : KPartition G.verts k) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset \ G.cutEdges p

theorem mem_uncutEdges {G : WeightedGraph V} {p : KPartition G.verts k} {e : Sym2 V} :
    e ∈ G.uncutEdges p ↔ e ∈ G.graph.edgeSet ∧ ¬ G.IsCutEdge p e := by
  classical
  simp [uncutEdges]

/-- The weight of uncut edges under `p` (objective of Minimum `k`-Partition). -/
noncomputable def uncutWeight (G : WeightedGraph V) (p : KPartition G.verts k) : ℝ :=
  G.edgeSetWeight (G.uncutEdges p)

theorem uncutWeight_eq (G : WeightedGraph V) (p : KPartition G.verts k) :
    G.uncutWeight p = ∑ e ∈ G.uncutEdges p, G.weight e := by
  rfl

theorem cutWeight_add_uncutWeight (G : WeightedGraph V) (p : KPartition G.verts k) :
    G.cutWeight p + G.uncutWeight p = G.edgeSetWeight G.edgeFinset := by
  classical
  unfold cutWeight uncutWeight uncutEdges edgeSetWeight
  rw [add_comm]
  exact Finset.sum_sdiff (G.cutEdges_subset_edgeFinset p)

/-- Maximum `k`-Cut is equivalent to Minimum `k`-Partition (Section 2, remark after
`definition:k_cut`). -/
theorem isOptimalKCut_iff_min_uncutWeight (G : WeightedGraph V) (p : KPartition G.verts k) :
    G.IsOptimalKCut p ↔ ∀ q : KPartition G.verts k, G.uncutWeight p ≤ G.uncutWeight q := by
  constructor <;> intro h q
  · have hq := G.cutWeight_add_uncutWeight q
    have hp := G.cutWeight_add_uncutWeight p
    have := h q
    linarith
  · have hq := G.cutWeight_add_uncutWeight q
    have hp := G.cutWeight_add_uncutWeight p
    have := h q
    linarith

/-- Whenever `k > 0`, every finite weighted graph admits an optimal `k`-cut partition. -/
theorem exists_isOptimalKCut (G : WeightedGraph V) (hk : 0 < k) :
    ∃ p : KPartition G.verts k, G.IsOptimalKCut p := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne : (Finset.univ : Finset (KPartition G.verts k)).Nonempty := Finset.univ_nonempty
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ G.cutWeight hne
  exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩

/-! ### Sum of Weighted Graphs (Section 3.2) -/

/-- The sum `G₁ + G₂` of two weighted graphs (Section 3.2): vertex set `V₁ ∪ V₂`, edge set
`E₁ ∪ E₂`, and edge weights summed across `E₁ ∩ E₂` (vanishing outside each graph's edge set). -/
noncomputable def sum (G₁ G₂ : WeightedGraph V) : WeightedGraph V where
  verts := by
    classical
    exact G₁.verts ∪ G₂.verts
  graph := G₁.graph ⊔ G₂.graph
  adj_mem_verts := by
    classical
    intro u v h
    rcases h with h1 | h2
    · exact ⟨Finset.mem_union_left _ (G₁.adj_mem_verts h1).1,
        Finset.mem_union_left _ (G₁.adj_mem_verts h1).2⟩
    · exact ⟨Finset.mem_union_right _ (G₂.adj_mem_verts h2).1,
        Finset.mem_union_right _ (G₂.adj_mem_verts h2).2⟩
  weight := fun e => G₁.weight e + G₂.weight e
  weight_eq_zero_of_not_mem := by
    intro e he
    have h1 : e ∉ G₁.graph.edgeSet := fun h => he (SimpleGraph.edgeSet_mono le_sup_left h)
    have h2 : e ∉ G₂.graph.edgeSet := fun h => he (SimpleGraph.edgeSet_mono le_sup_right h)
    rw [G₁.weight_eq_zero_of_not_mem e h1, G₂.weight_eq_zero_of_not_mem e h2, add_zero]

/-- Addition notation `G₁ + G₂` for the sum of weighted graphs. -/
noncomputable instance instAdd : Add (WeightedGraph V) where
  add := sum

theorem mem_verts_add {G₁ G₂ : WeightedGraph V} {v : V} :
    v ∈ (G₁ + G₂).verts ↔ v ∈ G₁.verts ∨ v ∈ G₂.verts := by
  classical
  exact Finset.mem_union

theorem verts_add [DecidableEq V] (G₁ G₂ : WeightedGraph V) :
    (G₁ + G₂).verts = G₁.verts ∪ G₂.verts := by
  ext v
  exact mem_verts_add.trans Finset.mem_union.symm

theorem verts_subset_add_left (G₁ G₂ : WeightedGraph V) :
    G₁.verts ⊆ (G₁ + G₂).verts := by
  intro v hv
  exact mem_verts_add.mpr (Or.inl hv)

theorem verts_subset_add_right (G₁ G₂ : WeightedGraph V) :
    G₂.verts ⊆ (G₁ + G₂).verts := by
  intro v hv
  exact mem_verts_add.mpr (Or.inr hv)

@[simp]
theorem adj_add {G₁ G₂ : WeightedGraph V} {u v : V} :
    (G₁ + G₂).graph.Adj u v ↔ G₁.graph.Adj u v ∨ G₂.graph.Adj u v := by
  rfl

@[simp]
theorem weight_add (G₁ G₂ : WeightedGraph V) (e : Sym2 V) :
    (G₁ + G₂).weight e = G₁.weight e + G₂.weight e := by
  rfl

theorem weight_add_of_mem_left_only {G₁ G₂ : WeightedGraph V} {e : Sym2 V}
    (h2 : e ∉ G₂.graph.edgeSet) :
    (G₁ + G₂).weight e = G₁.weight e := by
  rw [weight_add, G₂.weight_eq_zero_of_not_mem e h2, add_zero]

theorem weight_add_of_mem_right_only {G₁ G₂ : WeightedGraph V} {e : Sym2 V}
    (h1 : e ∉ G₁.graph.edgeSet) :
    (G₁ + G₂).weight e = G₂.weight e := by
  rw [weight_add, G₁.weight_eq_zero_of_not_mem e h1, zero_add]

/-- Cut weight is additive under the sum of weighted graphs (proof of
`theorem:graph_sum_optimality`). -/
theorem cutWeight_add (G₁ G₂ : WeightedGraph V) (p : KPartition (G₁ + G₂).verts k) :
    (G₁ + G₂).cutWeight p =
      G₁.cutWeight (p.restrictSub (verts_subset_add_left G₁ G₂)) +
        G₂.cutWeight (p.restrictSub (verts_subset_add_right G₁ G₂)) := by
  classical
  unfold cutWeight edgeSetWeight
  simp_rw [weight_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl) |>.symm
    · intro e he
      rw [mem_cutEdges] at he ⊢
      rcases he with ⟨u, v, rfl, hadj, hne⟩
      exact ⟨⟨u.1, verts_subset_add_left G₁ G₂ u.2⟩,
        ⟨v.1, verts_subset_add_left G₁ G₂ v.2⟩, rfl, Or.inl hadj, hne⟩
    · intro e he
      rw [Finset.mem_sdiff, mem_cutEdges, mem_cutEdges] at he
      apply G₁.weight_eq_zero_of_not_mem
      intro hmem
      apply he.2
      rcases he.1 with ⟨u, v, rfl, _, hne⟩
      have hadj : G₁.graph.Adj u.1 v.1 := hmem
      have hv := G₁.adj_mem_verts hadj
      exact ⟨⟨u.1, hv.1⟩, ⟨v.1, hv.2⟩, rfl, hadj, hne⟩
  · refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl) |>.symm
    · intro e he
      rw [mem_cutEdges] at he ⊢
      rcases he with ⟨u, v, rfl, hadj, hne⟩
      exact ⟨⟨u.1, verts_subset_add_right G₁ G₂ u.2⟩,
        ⟨v.1, verts_subset_add_right G₁ G₂ v.2⟩, rfl, Or.inr hadj, hne⟩
    · intro e he
      rw [Finset.mem_sdiff, mem_cutEdges, mem_cutEdges] at he
      apply G₂.weight_eq_zero_of_not_mem
      intro hmem
      apply he.2
      rcases he.1 with ⟨u, v, rfl, _, hne⟩
      have hadj : G₂.graph.Adj u.1 v.1 := hmem
      have hv := G₂.adj_mem_verts hadj
      exact ⟨⟨u.1, hv.1⟩, ⟨v.1, hv.2⟩, rfl, hadj, hne⟩

/-- Negating all edge weights of a weighted graph (additive inverse modulo zero-weight edges and
isolated vertices, Section 3.2). -/
def neg (G : WeightedGraph V) : WeightedGraph V where
  verts := G.verts
  graph := G.graph
  adj_mem_verts := G.adj_mem_verts
  weight := fun e => -G.weight e
  weight_eq_zero_of_not_mem := fun e he => by rw [G.weight_eq_zero_of_not_mem e he, neg_zero]

/-- Two weighted graphs have identical cut behavior (equivalently, differ only by zero-weight
edges and degree-0 vertices, Section 3.2) when they share the same weight on every unordered
pair. -/
def WeightEquiv (G₁ G₂ : WeightedGraph V) : Prop :=
  ∀ e : Sym2 V, G₁.weight e = G₂.weight e

theorem weightEquiv_iff {G₁ G₂ : WeightedGraph V} :
    WeightEquiv G₁ G₂ ↔ ∀ e : Sym2 V, G₁.weight e = G₂.weight e := by
  rfl

theorem weightEquiv_add_neg (G : WeightedGraph V) :
    WeightEquiv (G + G.neg) ⟨∅, ⊥, fun _ _ h => False.elim h, fun _ => 0, fun _ _ => rfl⟩ := by
  intro e
  simp [neg]

theorem cutWeight_eq_of_weightEquiv {G₁ G₂ : WeightedGraph V} (hv : G₁.verts = G₂.verts)
    (hw : WeightEquiv G₁ G₂) (p : KPartition G₁.verts k) :
    G₁.cutWeight p = G₂.cutWeight (p.restrictSub (le_of_eq hv.symm)) := by
  classical
  have h1 : G₁.cutWeight p =
      ∑ e ∈ G₁.edgeFinset ∪ G₂.edgeFinset,
        if ∃ (u v : G₁.verts), e = s(u.1, v.1) ∧ p u ≠ p v then G₁.weight e else 0 := by
    unfold cutWeight edgeSetWeight
    rw [← Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro e he
      rw [mem_cutEdges] at he
      rcases he with ⟨u, v, rfl, hadj, hne⟩
      rw [Finset.mem_filter, Finset.mem_union, s_mem_edgeFinset]
      exact ⟨Or.inl hadj, u, v, rfl, hne⟩
    · intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter, mem_cutEdges] at he
      apply G₁.weight_eq_zero_of_not_mem
      intro hmem
      apply he.2
      rcases he.1.2 with ⟨u, v, rfl, hne⟩
      exact ⟨u, v, rfl, hmem, hne⟩
  have h2 : G₂.cutWeight (p.restrictSub (le_of_eq hv.symm)) =
      ∑ e ∈ G₁.edgeFinset ∪ G₂.edgeFinset,
        if ∃ (u v : G₁.verts), e = s(u.1, v.1) ∧ p u ≠ p v then G₂.weight e else 0 := by
    unfold cutWeight edgeSetWeight
    rw [← Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro e he
      rw [mem_cutEdges] at he
      rcases he with ⟨u, v, rfl, hadj, hne⟩
      rw [Finset.mem_filter, Finset.mem_union, s_mem_edgeFinset]
      refine ⟨Or.inr (s_mem_edgeFinset.mpr hadj),
        ⟨u.1, le_of_eq hv.symm u.2⟩, ⟨v.1, le_of_eq hv.symm v.2⟩, rfl, hne⟩
    · intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter, mem_cutEdges] at he
      apply G₂.weight_eq_zero_of_not_mem
      intro hmem
      apply he.2
      rcases he.1.2 with ⟨u, v, rfl, hne⟩
      exact ⟨⟨u.1, le_of_eq hv u.2⟩, ⟨v.1, le_of_eq hv v.2⟩, rfl, hmem, hne⟩
  rw [h1, h2]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hw e]

end WeightedGraph

/-! ### Data Transformations, Separations, and Optimality Preservation (Section 3) -/

/-- A data transformation for Maximum `k`-Cut maps a weighted graph `G` to a target graph `target`
together with a reconstruction function mapping `k`-partitions of `target` back to `k`-partitions
of `G` (Section 3, Definition *Data Transformation*). -/
structure DataTransformation (V : Type*) (k : ℕ) (G : WeightedGraph V) where
  /-- The transformed weighted graph `G'`. -/
  target : WeightedGraph V
  /-- The reconstruction algorithm `R_A` mapping `k`-partitions of `G'` to `k`-partitions of `G`. -/
  reconstruct : KPartition target.verts k → KPartition G.verts k

namespace DataTransformation

variable {V : Type*} {k : ℕ} {G : WeightedGraph V}

/-- A data transformation is a data reduction if `|V'| < |V|`, or `|V'| = |V|` and `|E'| < |E|`
(Section 3, Definition *Data Transformation*). -/
def IsReduction (T : DataTransformation V k G) : Prop :=
  T.target.verts.card < G.verts.card ∨
    (T.target.verts.card = G.verts.card ∧ T.target.edgeFinset.card < G.edgeFinset.card)

theorem isReduction_iff (T : DataTransformation V k G) :
    T.IsReduction ↔
      T.target.verts.card < G.verts.card ∨
        (T.target.verts.card = G.verts.card ∧ T.target.edgeFinset.card < G.edgeFinset.card) := by
  rfl

/-- A data transformation is optimality-preserving if its reconstruction maps every optimal
Maximum `k`-Cut solution for `target` to an optimal solution for `G` (Section 3, Definition
*Optimality-Preserving*). -/
def IsOptimalityPreserving (T : DataTransformation V k G) : Prop :=
  ∀ p' : KPartition T.target.verts k, T.target.IsOptimalKCut p' → G.IsOptimalKCut (T.reconstruct p')

theorem isOptimalityPreserving_iff (T : DataTransformation V k G) :
    T.IsOptimalityPreserving ↔
      ∀ p' : KPartition T.target.verts k,
        T.target.IsOptimalKCut p' → G.IsOptimalKCut (T.reconstruct p') := by
  rfl

/-- Composition of two sequential data transformations (Section 3.1). -/
def comp (T₁ : DataTransformation V k G) (T₂ : DataTransformation V k T₁.target) :
    DataTransformation V k G where
  target := T₂.target
  reconstruct := fun p'' => T₁.reconstruct (T₂.reconstruct p'')

/-- Composing optimality-preserving data transformations preserves optimality (Section 3.1). -/
theorem comp_isOptimalityPreserving {T₁ : DataTransformation V k G}
    {T₂ : DataTransformation V k T₁.target}
    (h₁ : T₁.IsOptimalityPreserving) (h₂ : T₂.IsOptimalityPreserving) :
    (T₁.comp T₂).IsOptimalityPreserving :=
  fun p'' hp'' => h₁ _ (h₂ p'' hp'')

end DataTransformation

/-- A data separation for Maximum `k`-Cut decomposes a weighted graph `G` into a family of weighted
graphs `parts` together with a reconstruction function combining their `k`-partitions into a
`k`-partition of `G` (Section 3, Definition *Data Separation*). -/
structure DataSeparation (V : Type*) (k : ℕ) (G : WeightedGraph V) (ι : Type*) where
  /-- The subproblems `G'_i` produced by the separation. -/
  parts : ι → WeightedGraph V
  /-- The reconstruction algorithm combining `k`-partitions of all parts into a `k`-partition of
  `G`. -/
  reconstruct : ((i : ι) → KPartition (parts i).verts k) → KPartition G.verts k

namespace DataSeparation

variable {V ι : Type*} {k : ℕ} {G : WeightedGraph V}

/-- A data separation is optimality-preserving if its reconstruction maps any family of optimal
Maximum `k`-Cut solutions for the parts to an optimal solution for `G` (Section 3, Definition
*Optimality-Preserving*). -/
def IsOptimalityPreserving (S : DataSeparation V k G ι) : Prop :=
  ∀ ps : (i : ι) → KPartition (S.parts i).verts k,
    (∀ i, (S.parts i).IsOptimalKCut (ps i)) → G.IsOptimalKCut (S.reconstruct ps)

theorem isOptimalityPreserving_iff (S : DataSeparation V k G ι) :
    S.IsOptimalityPreserving ↔
      ∀ ps : (i : ι) → KPartition (S.parts i).verts k,
        (∀ i, (S.parts i).IsOptimalKCut (ps i)) → G.IsOptimalKCut (S.reconstruct ps) := by
  rfl

/-- Construct a binary data separation indexed by `Bool` (`false ↦ G₁`, `true ↦ G₂`). -/
def ofPair (G₁ G₂ : WeightedGraph V)
    (reconstruct : KPartition G₁.verts k → KPartition G₂.verts k → KPartition G.verts k) :
    DataSeparation V k G Bool where
  parts := fun b => if b then G₂ else G₁
  reconstruct := fun ps => reconstruct (ps false) (ps true)

theorem ofPair_parts_false {G₁ G₂ : WeightedGraph V}
    {reconstruct : KPartition G₁.verts k → KPartition G₂.verts k → KPartition G.verts k} :
    (ofPair (G := G) G₁ G₂ reconstruct).parts false = G₁ := by
  rfl

theorem ofPair_parts_true {G₁ G₂ : WeightedGraph V}
    {reconstruct : KPartition G₁.verts k → KPartition G₂.verts k → KPartition G.verts k} :
    (ofPair (G := G) G₁ G₂ reconstruct).parts true = G₂ := by
  rfl

theorem ofPair_isOptimalityPreserving_iff {G₁ G₂ : WeightedGraph V}
    {reconstruct : KPartition G₁.verts k → KPartition G₂.verts k → KPartition G.verts k} :
    (ofPair (G := G) G₁ G₂ reconstruct).IsOptimalityPreserving ↔
      ∀ (p₁ : KPartition G₁.verts k) (p₂ : KPartition G₂.verts k),
        G₁.IsOptimalKCut p₁ → G₂.IsOptimalKCut p₂ → G.IsOptimalKCut (reconstruct p₁ p₂) := by
  constructor
  · intro h p₁ p₂ h₁ h₂
    let ps : (b : Bool) → KPartition ((ofPair (G := G) G₁ G₂ reconstruct).parts b).verts k :=
      fun b => match b with | false => p₁ | true => p₂
    exact h ps (fun b => by cases b <;> assumption)
  · intro h ps hps
    exact h (ps false) (ps true) (hps false) (hps true)

/-- Composing a data separation with further reductions on each part preserves optimality, modeling
reverse-DFS reconstruction along a preprocessing tree (Section 3.1). -/
def bindTransformations (S : DataSeparation V k G ι)
    (T : (i : ι) → DataTransformation V k (S.parts i)) :
    DataSeparation V k G ι where
  parts := fun i => (T i).target
  reconstruct := fun ps => S.reconstruct (fun i => (T i).reconstruct (ps i))

theorem bindTransformations_isOptimalityPreserving {S : DataSeparation V k G ι}
    {T : (i : ι) → DataTransformation V k (S.parts i)}
    (hS : S.IsOptimalityPreserving) (hT : ∀ i, (T i).IsOptimalityPreserving) :
    (S.bindTransformations T).IsOptimalityPreserving :=
  fun ps hps => hS _ (fun i => hT i (ps i) (hps i))

end DataSeparation

/-! ### Optimality Criteria via Graph Sums (Section 3.2) -/

/-- **Theorem (`theorem:graph_sum_optimality`)**: If `G = G₁ + G₂` and a `k`-partition `p` of `G`
restricts to optimal Maximum `k`-Cut solutions on both `G₁` and `G₂`, then `p` is optimal for `G`.
-/
theorem graph_sum_optimality {V : Type*} {k : ℕ} {G₁ G₂ : WeightedGraph V}
    (p : KPartition (G₁ + G₂).verts k)
    (h₁ : G₁.IsOptimalKCut (p.restrictSub (WeightedGraph.verts_subset_add_left G₁ G₂)))
    (h₂ : G₂.IsOptimalKCut (p.restrictSub (WeightedGraph.verts_subset_add_right G₁ G₂))) :
    (G₁ + G₂).IsOptimalKCut p := by
  intro q
  rw [WeightedGraph.cutWeight_add G₁ G₂ q, WeightedGraph.cutWeight_add G₁ G₂ p]
  exact add_le_add (h₁ _) (h₂ _)

/-- **Lemma (`lemma:solution_reconstruction`)**: Given `k`-partitions `p'` of `V₁` and `p''` of `V₂`
whose restrictions to `V₁ ∩ V₂` are equivalent (`p'|_{V₁ ∩ V₂} ≅ p''|_{V₁ ∩ V₂}`), there exists a
`k`-partition `p` of `V₁ ∪ V₂` whose restrictions satisfy `p|_{V₁} ≅ p'` and `p|_{V₂} ≅ p''`. -/
theorem solution_reconstruction {V : Type*} [DecidableEq V] {k : ℕ}
    {V₁ V₂ : Finset V} (p' : KPartition V₁ k) (p'' : KPartition V₂ k)
    (hcompat : (p'.restrictSub Finset.inter_subset_left).Equiv
      (p''.restrictSub Finset.inter_subset_right)) :
    ∃ p : KPartition (V₁ ∪ V₂ : Finset V) k,
      (p.restrictSub Finset.subset_union_left).Equiv p' ∧
        (p.restrictSub Finset.subset_union_right).Equiv p'' := by
  rcases hcompat.symm with ⟨π, hπ⟩
  let p : KPartition (V₁ ∪ V₂ : Finset V) k := fun x =>
    if hx : x.1 ∈ V₁ then p' ⟨x.1, hx⟩
    else π (p'' ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
  refine ⟨p, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    funext x
    simp [p, x.2]
  · refine ⟨π⁻¹, ?_⟩
    funext x
    simp only [KPartition.permute_apply, KPartition.restrictSub_apply, p]
    split_ifs with hx
    · have hmem : x.1 ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hx, x.2⟩
      have hval := congrFun hπ ⟨x.1, hmem⟩
      simp only [KPartition.permute_apply, KPartition.restrictSub_apply] at hval
      rw [← hval]
      simp
    · simp

/-- Explicit computable gluing of `p'` and `p''` given a color permutation `π` witnessing
`π ∘ p''|_{V₁ ∩ V₂} = p'|_{V₁ ∩ V₂}` (`lemma:solution_reconstruction`). -/
def gluePartitions {V : Type*} [DecidableEq V] {k : ℕ} {V₁ V₂ : Finset V}
    (p' : KPartition V₁ k) (p'' : KPartition V₂ k) (π : Equiv.Perm (Fin k)) :
    KPartition (V₁ ∪ V₂ : Finset V) k := fun x =>
  if hx : x.1 ∈ V₁ then p' ⟨x.1, hx⟩
  else π (p'' ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)

theorem gluePartitions_restrict_left {V : Type*} [DecidableEq V] {k : ℕ} {V₁ V₂ : Finset V}
    (p' : KPartition V₁ k) (p'' : KPartition V₂ k) (π : Equiv.Perm (Fin k)) :
    (gluePartitions p' p'' π).restrictSub Finset.subset_union_left = p' := by
  funext x
  simp [gluePartitions, x.2]

theorem gluePartitions_restrict_right {V : Type*} [DecidableEq V] {k : ℕ} {V₁ V₂ : Finset V}
    (p' : KPartition V₁ k) (p'' : KPartition V₂ k) (π : Equiv.Perm (Fin k))
    (hπ : (p''.restrictSub Finset.inter_subset_right).permute π =
      p'.restrictSub Finset.inter_subset_left) :
    (gluePartitions p' p'' π).restrictSub Finset.subset_union_right = p''.permute π := by
  funext x
  simp only [KPartition.restrictSub_apply, KPartition.permute_apply, gluePartitions]
  split_ifs with hx
  · have hval := congrFun hπ ⟨x.1, Finset.mem_inter.mpr ⟨hx, x.2⟩⟩
    exact hval.symm
  · rfl

/-- Given any injection from a finite subset `A ⊆ Fin k` into `Fin k`, there exists a permutation
`π : Equiv.Perm (Fin k)` extending it. -/
theorem exists_perm_extending_injOn {k : ℕ} {A : Finset (Fin k)} {f : Fin k → Fin k}
    (hinj : Set.InjOn f A) :
    ∃ π : Equiv.Perm (Fin k), ∀ a ∈ A, π a = f a := by
  classical
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hcompl : (Finset.univ \ A).card = (Finset.univ \ A.image f).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let eCompl : ↥(Finset.univ \ A) ≃ ↥(Finset.univ \ A.image f) :=
    Finset.equivOfCardEq hcompl
  let g : Fin k → Fin k := fun x =>
    if hx : x ∈ A then f x
    else (eCompl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
  have hginj : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy with hx hy hy
    · exact hinj hx hy hxy
    · exfalso
      have hmem : (eCompl ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∈
          Finset.univ \ A.image f := (eCompl _).2
      rw [← hxy, Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_image_of_mem f hx)
    · exfalso
      have hmem : (eCompl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∈
          Finset.univ \ A.image f := (eCompl _).2
      rw [hxy, Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_image_of_mem f hy)
    · have hsub := eCompl.injective (Subtype.ext hxy)
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  intro a ha
  simp [g, ha]

/-- Given two subsets `A, B ⊆ Fin k` with `|A| ≤ |B|`, there exists a permutation of `Fin k`
mapping `A` into `B`. -/
theorem exists_perm_mapsTo_of_card_le {k : ℕ} {A B : Finset (Fin k)} (hcard : A.card ≤ B.card) :
    ∃ π : Equiv.Perm (Fin k), ∀ a ∈ A, π a ∈ B := by
  classical
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hcard
  let e : ↥A ≃ ↥B' := Finset.equivOfCardEq hB'card.symm
  let f : Fin k → Fin k := fun x => if hx : x ∈ A then (e ⟨x, hx⟩).1 else x
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    have hx' : x ∈ A := Finset.mem_coe.mp hx
    have hy' : y ∈ A := Finset.mem_coe.mp hy
    simp only [f, hx', hy', ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  obtain ⟨π, hπ⟩ := exists_perm_extending_injOn hinj
  refine ⟨π, fun a ha => ?_⟩
  rw [hπ a ha]
  simp only [f, ha, ↓reduceDIte]
  exact hB'sub (e ⟨a, ha⟩).2

end Papers.arxiv_2607_03281
