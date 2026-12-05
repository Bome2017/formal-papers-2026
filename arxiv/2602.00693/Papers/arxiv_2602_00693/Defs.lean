module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Geometry.RealAlgebraic.CoaxialQuadric
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Positivity

/-!
# Core Definitions for DAG ReLU Networks, Invariant Sets, Bottlenecks, and Singularities

Foundational definitions and APIs for arXiv:2602.00693v1 (*Topology and Geometry of the Learning
Space of ReLU Networks: Connectivity and Singularities*):

1. **Feed-forward DAG architectures (`FeedForwardDAG`)**: general acyclic digraphs with disjoint
   input and output boundary vertex sets `inputs` and `outputs`, source/sink boundary laws,
   non-trivial hidden-neuron incidence, canonical `Edge` and `Hidden` structures, and reversal
   duality `FeedForwardDAG.reverse`.
2. **Incidence matrices, quadratic balance, and invariant sets**: `fullIncidenceMatrix`,
   `reducedIncidenceMatrix`, local neuron balance `neuronInner`, `invariantSet` defined directly on
   the canonical `Matrix.coaxialQuadricSet`, Jacobian `invariantJacobian`, and edge-deletion
   incidence maps.
3. **Homogeneous activations, forward evaluation, and rescaling symmetry**: `relu`, `leakyRelu`,
   `IsPosHomogeneous`, acyclic well-founded forward pass `preact` / `evalNode` / `forwardMap`,
   `rescaleNeuron`, empirical dataset loss `empiricalLoss`, and pruning scores `pruningScore`,
   `maxPruningScore`.
4. **Bottlenecks, stability, and glued singularity graphs**: `inBottlenecks`, `outBottlenecks`,
   `pureAncestors`, `pureDescendants`, `IsForwardStable`, `IsBackwardStable`, `zeroEdges`,
   `gluedVertex`, `gluedDeletedGraph`, and `IsSingularity`.

## Main declarations

- `Papers.arxiv_2602_00693.FeedForwardDAG`, `Papers.arxiv_2602_00693.Edge`,
  `Papers.arxiv_2602_00693.Hidden`, `Papers.arxiv_2602_00693.FeedForwardDAG.reverse`.
- `Papers.arxiv_2602_00693.fullIncidenceMatrix`,
  `Papers.arxiv_2602_00693.reducedIncidenceMatrix`,
  `Papers.arxiv_2602_00693.neuronInner`, `Papers.arxiv_2602_00693.invariantSet`,
  `Papers.arxiv_2602_00693.invariantJacobian`.
- `Papers.arxiv_2602_00693.relu`, `Papers.arxiv_2602_00693.leakyRelu`,
  `Papers.arxiv_2602_00693.IsPosHomogeneous`, `Papers.arxiv_2602_00693.preact`,
  `Papers.arxiv_2602_00693.evalNode`, `Papers.arxiv_2602_00693.forwardMap`,
  `Papers.arxiv_2602_00693.rescaleNeuron`, `Papers.arxiv_2602_00693.empiricalLoss`,
  `Papers.arxiv_2602_00693.pruningScore`, `Papers.arxiv_2602_00693.maxPruningScore`.
- `Papers.arxiv_2602_00693.inBottlenecks`, `Papers.arxiv_2602_00693.outBottlenecks`,
  `Papers.arxiv_2602_00693.pureAncestors`, `Papers.arxiv_2602_00693.pureDescendants`,
  `Papers.arxiv_2602_00693.IsForwardStable`, `Papers.arxiv_2602_00693.IsBackwardStable`,
  `Papers.arxiv_2602_00693.zeroEdges`, `Papers.arxiv_2602_00693.gluedVertex`,
  `Papers.arxiv_2602_00693.gluedDeletedGraph`, `Papers.arxiv_2602_00693.IsSingularity`.

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`):
  - Section 2 (`sec:setup`, L162–288): `FeedForwardDAG`, `fullIncidenceMatrix`,
    `reducedIncidenceMatrix`, `relu`, `leakyRelu`, `IsPosHomogeneous`, `evalNode`, `forwardMap`,
    `rescaleNeuron`, `empiricalLoss`, `neuronInner`, `invariantSet` (`def:invariant_set`).
  - Section 3.2 (`def:bottleneck`, L328–335): `inBottlenecks`, `outBottlenecks`,
    `pureAncestors`, `pureDescendants`, `IsForwardStable`, `IsBackwardStable`.
  - Section 3.3 (L427–454, `th:sing_are_subnetworks`): `invariantJacobian`, `zeroEdges`,
    `gluedVertex`, `gluedDeletedGraph`, `IsSingularity`.
  - Appendix G.1 (L1317–1327): `pruningScore`, `maxPruningScore`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for Section 3.2 numerical text.
-/

public section

open Finset Matrix Relation Set

namespace Papers.arxiv_2602_00693

section Architecture

universe u
variable {V : Type u}

/-- A feed-forward DAG neural-network architecture on vertex type `V`: an acyclic digraph `graph`
together with disjoint input and output boundary vertex sets `inputs` (sources) and `outputs`
(sinks) such that every hidden vertex has at least one incoming and one outgoing arc. -/
@[ext]
structure FeedForwardDAG (V : Type u) where
  /-- Underlying directed acyclic graph of neurons and directed connections. -/
  graph : Digraph V
  /-- Set `V_I` of input neurons (must be sources of `graph`). -/
  inputs : Set V
  /-- Set `V_O` of output neurons (must be sinks of `graph`). -/
  outputs : Set V
  /-- Acyclicity of `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Input and output neuron sets are disjoint (`V_I ∩ V_O = ∅`). -/
  disjoint_inputs_outputs : Disjoint inputs outputs
  /-- No directed edge enters an input neuron. -/
  isSource_of_mem_inputs : ∀ v ∈ inputs, graph.IsSource v
  /-- No directed edge leaves an output neuron. -/
  isSink_of_mem_outputs : ∀ v ∈ outputs, graph.IsSink v
  /-- Every hidden neuron (`v ∉ inputs ∪ outputs`) has at least one incoming arc. -/
  exists_in_of_mem_hidden : ∀ v, v ∉ inputs → v ∉ outputs → ∃ u : V, graph.Adj u v
  /-- Every hidden neuron (`v ∉ inputs ∪ outputs`) has at least one outgoing arc. -/
  exists_out_of_mem_hidden : ∀ v, v ∉ inputs → v ∉ outputs → ∃ w : V, graph.Adj v w

/-- A directed edge `e = (src, dst)` of `G : FeedForwardDAG V`. -/
@[ext]
structure Edge (G : FeedForwardDAG V) : Type u where
  /-- Tail (source) neuron of the edge. -/
  src : V
  /-- Head (target) neuron of the edge. -/
  dst : V
  /-- Adjacency witness `G.graph.Adj src dst`. -/
  adj : G.graph.Adj src dst

/-- Equivalence between `Edge G` and the subtype `{p : V × V // G.graph.Adj p.1 p.2}`. -/
def edgeEquivSubtype (G : FeedForwardDAG V) : Edge G ≃ {p : V × V // G.graph.Adj p.1 p.2} where
  toFun e := ⟨(e.src, e.dst), e.adj⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeEdge [Fintype V] (G : FeedForwardDAG V) :
    Fintype (Edge G) := by
  classical
  exact Fintype.ofEquiv {p : V × V // G.graph.Adj p.1 p.2} (edgeEquivSubtype G).symm

instance instDecidableEqEdge [DecidableEq V] (G : FeedForwardDAG V) :
    DecidableEq (Edge G) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.src = e₂.src ∧ e₁.dst = e₂.dst)
    ⟨fun ⟨h₁, h₂⟩ ↦ Edge.ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- A hidden neuron `v ∈ V \ (inputs ∪ outputs)` of `G : FeedForwardDAG V`. -/
@[ext]
structure Hidden (G : FeedForwardDAG V) : Type u where
  /-- Underlying vertex of `V`. -/
  val : V
  /-- Witness that `val ∉ G.inputs`. -/
  notMem_inputs : val ∉ G.inputs
  /-- Witness that `val ∉ G.outputs`. -/
  notMem_outputs : val ∉ G.outputs

/-- Equivalence between `Hidden G` and `{v : V // v ∉ G.inputs ∧ v ∉ G.outputs}`. -/
def hiddenEquivSubtype (G : FeedForwardDAG V) :
    Hidden G ≃ {v : V // v ∉ G.inputs ∧ v ∉ G.outputs} where
  toFun v := ⟨v.val, ⟨v.notMem_inputs, v.notMem_outputs⟩⟩
  invFun v := ⟨v.1, v.2.1, v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeHidden [Fintype V] (G : FeedForwardDAG V) :
    Fintype (Hidden G) := by
  classical
  exact Fintype.ofEquiv {v : V // v ∉ G.inputs ∧ v ∉ G.outputs} (hiddenEquivSubtype G).symm

instance instDecidableEqHidden [DecidableEq V] (G : FeedForwardDAG V) :
    DecidableEq (Hidden G) :=
  fun v₁ v₂ ↦ decidable_of_iff (v₁.val = v₂.val) ⟨fun h ↦ Hidden.ext h, fun h ↦ h ▸ rfl⟩

/-- Set of boundary (input or output) neurons `∂V = inputs ∪ outputs`. -/
def boundarySet (G : FeedForwardDAG V) : Set V :=
  G.inputs ∪ G.outputs

theorem boundarySet_def (G : FeedForwardDAG V) :
    boundarySet G = G.inputs ∪ G.outputs := by
  rfl

@[simp, grind =]
theorem mem_boundarySet_iff {G : FeedForwardDAG V} {v : V} :
    v ∈ boundarySet G ↔ v ∈ G.inputs ∨ v ∈ G.outputs := by
  rfl

theorem not_mem_boundarySet_iff {G : FeedForwardDAG V} {v : V} :
    v ∉ boundarySet G ↔ v ∉ G.inputs ∧ v ∉ G.outputs := by
  simp [boundarySet_def, not_or]

theorem Hidden.notMem_boundarySet {G : FeedForwardDAG V} (v : Hidden G) :
    v.val ∉ boundarySet G :=
  not_mem_boundarySet_iff.mpr ⟨v.notMem_inputs, v.notMem_outputs⟩

/-- Reversing all directed arcs and swapping `inputs` and `outputs` yields the dual
`FeedForwardDAG`. -/
def FeedForwardDAG.reverse (G : FeedForwardDAG V) : FeedForwardDAG V where
  graph := G.graph.reverse
  inputs := G.outputs
  outputs := G.inputs
  acyclic := G.acyclic.reverse
  disjoint_inputs_outputs := G.disjoint_inputs_outputs.symm
  isSource_of_mem_inputs :=
    fun _ hv ↦ Digraph.isSource_reverse_iff.mpr (G.isSink_of_mem_outputs _ hv)
  isSink_of_mem_outputs :=
    fun _ hv ↦ Digraph.isSink_reverse_iff.mpr (G.isSource_of_mem_inputs _ hv)
  exists_in_of_mem_hidden := fun v hvo hvi ↦ G.exists_out_of_mem_hidden v hvi hvo
  exists_out_of_mem_hidden := fun v hvo hvi ↦ G.exists_in_of_mem_hidden v hvi hvo

@[simp]
theorem FeedForwardDAG.reverse_graph (G : FeedForwardDAG V) :
    G.reverse.graph = G.graph.reverse := by
  rfl

@[simp]
theorem FeedForwardDAG.reverse_inputs (G : FeedForwardDAG V) :
    G.reverse.inputs = G.outputs := by
  rfl

@[simp]
theorem FeedForwardDAG.reverse_outputs (G : FeedForwardDAG V) :
    G.reverse.outputs = G.inputs := by
  rfl

@[simp]
theorem FeedForwardDAG.reverse_reverse (G : FeedForwardDAG V) :
    G.reverse.reverse = G := by
  ext <;> rfl

/-- Canonical bijection between directed edges of `G` and directed edges of `G.reverse`. -/
def reverseEdgeEquiv (G : FeedForwardDAG V) : Edge G ≃ Edge G.reverse where
  toFun e := ⟨e.dst, e.src, e.adj⟩
  invFun e := ⟨e.dst, e.src, e.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem reverseEdgeEquiv_apply_src (G : FeedForwardDAG V) (e : Edge G) :
    (reverseEdgeEquiv G e).src = e.dst := by
  rfl

@[simp]
theorem reverseEdgeEquiv_apply_dst (G : FeedForwardDAG V) (e : Edge G) :
    (reverseEdgeEquiv G e).dst = e.src := by
  rfl

@[simp]
theorem reverseEdgeEquiv_symm_apply_src (G : FeedForwardDAG V) (e : Edge G.reverse) :
    ((reverseEdgeEquiv G).symm e).src = e.dst := by
  rfl

@[simp]
theorem reverseEdgeEquiv_symm_apply_dst (G : FeedForwardDAG V) (e : Edge G.reverse) :
    ((reverseEdgeEquiv G).symm e).dst = e.src := by
  rfl

/-- Canonical bijection between hidden neurons of `G` and hidden neurons of `G.reverse`. -/
def reverseHiddenEquiv (G : FeedForwardDAG V) : Hidden G ≃ Hidden G.reverse where
  toFun v := ⟨v.val, v.notMem_outputs, v.notMem_inputs⟩
  invFun v := ⟨v.val, v.notMem_outputs, v.notMem_inputs⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem reverseHiddenEquiv_apply_val (G : FeedForwardDAG V) (v : Hidden G) :
    (reverseHiddenEquiv G v).val = v.val := by
  rfl

@[simp]
theorem reverseHiddenEquiv_symm_apply_val (G : FeedForwardDAG V) (v : Hidden G.reverse) :
    ((reverseHiddenEquiv G).symm v).val = v.val := by
  rfl

/-- No directed arc ends at an input vertex. -/
theorem FeedForwardDAG.not_adj_inputs (G : FeedForwardDAG V) {u v : V} (hv : v ∈ G.inputs) :
    ¬ G.graph.Adj u v :=
  (G.isSource_of_mem_inputs v hv).not_adj u

/-- No directed arc starts at an output vertex. -/
theorem FeedForwardDAG.not_adj_outputs (G : FeedForwardDAG V) {u v : V} (hu : u ∈ G.outputs) :
    ¬ G.graph.Adj u v :=
  (G.isSink_of_mem_outputs u hu).not_adj v

/-- Every directed edge of `G` has distinct endpoints (`G.graph` is loopless). -/
theorem FeedForwardDAG.edge_ne (G : FeedForwardDAG V) (e : Edge G) : e.src ≠ e.dst :=
  G.acyclic.isLoopless.ne_of_adj e.adj

private lemma wf_transGen_adj [Finite V] (G : FeedForwardDAG V) :
    WellFounded (fun u v : V ↦ TransGen G.graph.Adj u v) :=
  have : IsTrans V (TransGen G.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen G.graph.Adj) := ⟨G.acyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

/-- Start vertex of a `TauCeti.ArrowWalk` lies in its vertex list. -/
theorem mem_walkVertices_start {s t : V} (D : Digraph V)
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    s ∈ TauCeti.ArrowWalk.vertices p :=
  @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ p

/-- End vertex of a `TauCeti.ArrowWalk` lies in its vertex list. -/
theorem mem_walkVertices_end {s t : V} (D : Digraph V)
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    t ∈ TauCeti.ArrowWalk.vertices p :=
  @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ p

/-- In any finite `FeedForwardDAG`, every hidden neuron admits a directed walk from some input
neuron. -/
theorem FeedForwardDAG.exists_walk_from_inputs [Finite V] (G : FeedForwardDAG V) :
    ∀ v : V, v ∉ G.inputs → v ∉ G.outputs →
      ∃ s ∈ G.inputs, Nonempty (TauCeti.ArrowWalk G.graph.AdjHom s v) := by
  intro v
  refine (wf_transGen_adj G).induction (C := fun v ↦
    v ∉ G.inputs → v ∉ G.outputs →
      ∃ s ∈ G.inputs, Nonempty (TauCeti.ArrowWalk G.graph.AdjHom s v)) v ?_
  intro x ih hxi hxo
  obtain ⟨u, hux⟩ := G.exists_in_of_mem_hidden x hxi hxo
  by_cases hui : u ∈ G.inputs
  · exact ⟨u, hui, ⟨TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil u) ⟨hux⟩⟩⟩
  · have huo : u ∉ G.outputs := fun hmem ↦ G.not_adj_outputs hmem hux
    obtain ⟨s, hsi, ⟨p⟩⟩ := ih u (.single hux) hui huo
    exact ⟨s, hsi, ⟨TauCeti.ArrowWalk.cons p ⟨hux⟩⟩⟩

private def reverseWalk {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.reverse.AdjHom s t) :
    TauCeti.ArrowWalk D.AdjHom t s := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.nil _
  | @cons x y q e ih =>
    exact (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil y) ⟨e.down⟩).comp ih

/-- In any finite `FeedForwardDAG`, every hidden neuron admits a directed walk to some output
neuron. -/
theorem FeedForwardDAG.exists_walk_to_outputs [Finite V] (G : FeedForwardDAG V) :
    ∀ v : V, v ∉ G.inputs → v ∉ G.outputs →
      ∃ t ∈ G.outputs, Nonempty (TauCeti.ArrowWalk G.graph.AdjHom v t) := by
  intro v hvi hvo
  obtain ⟨t, ht, ⟨p⟩⟩ := G.reverse.exists_walk_from_inputs v hvo hvi
  exact ⟨t, ht, ⟨reverseWalk p⟩⟩

/-- Every nonempty finite `FeedForwardDAG` has at least one boundary neuron (`inputs ∪ outputs`).
-/
theorem FeedForwardDAG.nonempty_boundarySet [Finite V] [Nonempty V] (G : FeedForwardDAG V) :
    (boundarySet G).Nonempty := by
  obtain ⟨v, hv⟩ := G.acyclic.exists_isSink
  refine ⟨v, ?_⟩
  by_contra hnot
  rw [mem_boundarySet_iff, not_or] at hnot
  obtain ⟨w, hvw⟩ := G.exists_out_of_mem_hidden v hnot.1 hnot.2
  exact hv w hvw

end Architecture

section IncidenceAndBalance

universe u
variable {V : Type u}

/-- Full graph incidence matrix `B ∈ ℝ^{V × Edge G}` with `B v (i, j) = +1` if `v = j` (incoming),
`-1` if `v = i` (outgoing), and `0` otherwise. -/
noncomputable def fullIncidenceMatrix [DecidableEq V] (G : FeedForwardDAG V) :
    Matrix V (Edge G) ℝ :=
  Matrix.of fun v e ↦ (if v = e.dst then (1 : ℝ) else 0) - (if v = e.src then 1 else 0)

theorem fullIncidenceMatrix_def [DecidableEq V] (G : FeedForwardDAG V) :
    fullIncidenceMatrix G = Matrix.of fun v e ↦
      (if v = e.dst then (1 : ℝ) else 0) - (if v = e.src then 1 else 0) := by
  rfl

@[simp, grind =]
theorem fullIncidenceMatrix_apply [DecidableEq V] (G : FeedForwardDAG V) (v : V) (e : Edge G) :
    fullIncidenceMatrix G v e =
      (if v = e.dst then (1 : ℝ) else 0) - (if v = e.src then 1 else 0) := by
  rfl

/-- Every column of `fullIncidenceMatrix G` sums to zero over all vertices. -/
theorem sum_fullIncidenceMatrix_col [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (e : Edge G) : ∑ v : V, fullIncidenceMatrix G v e = 0 := by
  simp [fullIncidenceMatrix_apply]

/-- Reduced incidence matrix `\tilde{B} ∈ ℝ^{Hidden G × Edge G}` obtained by deleting rows of
`fullIncidenceMatrix G` indexed by input and output neurons `∂V`. -/
noncomputable def reducedIncidenceMatrix [DecidableEq V] (G : FeedForwardDAG V) :
    Matrix (Hidden G) (Edge G) ℝ :=
  (fullIncidenceMatrix G).submatrix Hidden.val id

theorem reducedIncidenceMatrix_def [DecidableEq V] (G : FeedForwardDAG V) :
    reducedIncidenceMatrix G = (fullIncidenceMatrix G).submatrix Hidden.val id := by
  rfl

@[simp, grind =]
theorem reducedIncidenceMatrix_apply [DecidableEq V] (G : FeedForwardDAG V)
    (v : Hidden G) (e : Edge G) :
    reducedIncidenceMatrix G v e =
      (if v.val = e.dst then (1 : ℝ) else 0) - (if v.val = e.src then 1 else 0) := by
  rfl

/-- Reversing the DAG negates and reindexes `reducedIncidenceMatrix`. -/
theorem reducedIncidenceMatrix_reverse_apply [DecidableEq V] (G : FeedForwardDAG V)
    (v : Hidden G) (e : Edge G) :
    reducedIncidenceMatrix G.reverse (reverseHiddenEquiv G v) (reverseEdgeEquiv G e) =
      -reducedIncidenceMatrix G v e := by
  simp [reducedIncidenceMatrix_apply]

/-- Local neuron bilinear balance form `⟨θ, ω⟩_v = ∑_{i → v} θ_{(i,v)} ω_{(i,v)} -
∑_{v → j} θ_{(v,j)} ω_{(v,j)}` at vertex `v`. -/
noncomputable def neuronInner [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ ω : Edge G → ℝ) (v : V) : ℝ :=
  ∑ e : Edge G, fullIncidenceMatrix G v e * (θ e * ω e)

theorem neuronInner_def [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ ω : Edge G → ℝ) (v : V) :
    neuronInner G θ ω v = ∑ e : Edge G, fullIncidenceMatrix G v e * (θ e * ω e) := by
  rfl

/-- `reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e * ω e)` computes `neuronInner G θ ω` at every hidden
neuron `v`. -/
@[simp]
theorem reducedIncidenceMatrix_mulVec_mul [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ ω : Edge G → ℝ) (v : Hidden G) :
    (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e * ω e)) v = neuronInner G θ ω v.val := by
  rfl

/-- Expanding `neuronInner G θ ω v` as incoming minus outgoing edge sums. -/
theorem neuronInner_eq_sum_in_sub_sum_out [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ ω : Edge G → ℝ) (v : V) :
    neuronInner G θ ω v =
      (∑ e ∈ (Finset.univ.filter fun e : Edge G ↦ e.dst = v), θ e * ω e) -
        (∑ e ∈ (Finset.univ.filter fun e : Edge G ↦ e.src = v), θ e * ω e) := by
  simp only [neuronInner_def, fullIncidenceMatrix_apply, sub_mul, one_mul, zero_mul, ite_mul,
    Finset.sum_sub_distrib, Finset.sum_filter, eq_comm]

/-- The invariant set `\mathcal{H}_G(c) = \{ θ ∈ ℝ^E | \tilde{B} θ^{\odot 2} = c \}`,
expressed directly via `Matrix.coaxialQuadricSet`. -/
noncomputable def invariantSet [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) : Set (Edge G → ℝ) :=
  Matrix.coaxialQuadricSet (reducedIncidenceMatrix G) c

theorem invariantSet_def [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) :
    invariantSet G c = Matrix.coaxialQuadricSet (reducedIncidenceMatrix G) c := by
  rfl

@[simp, grind =]
theorem mem_invariantSet_iff [Fintype V] [DecidableEq V] {G : FeedForwardDAG V}
    {c : Hidden G → ℝ} {θ : Edge G → ℝ} :
    θ ∈ invariantSet G c ↔ reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e ^ 2) = c :=
  Matrix.mem_coaxialQuadricSet_iff

/-- Coordinate-balance characterization of `θ ∈ invariantSet G c`. -/
theorem mem_invariantSet_iff_neuronInner [Fintype V] [DecidableEq V] {G : FeedForwardDAG V}
    {c : Hidden G → ℝ} {θ : Edge G → ℝ} :
    θ ∈ invariantSet G c ↔ ∀ v : Hidden G, neuronInner G θ θ v.val = c v := by
  rw [mem_invariantSet_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  have hsq : (fun e : Edge G ↦ θ e ^ 2) = (fun e : Edge G ↦ θ e * θ e) := by
    ext e; ring
  rw [hsq, reducedIncidenceMatrix_mulVec_mul]

/-- The Jacobian `J_G(θ) = 2 \tilde{B} \mathrm{diag}(θ)` of the quadratic map
`θ ↦ \tilde{B} θ^{\odot 2} - c`. -/
noncomputable def invariantJacobian [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ : Edge G → ℝ) : Matrix (Hidden G) (Edge G) ℝ :=
  (2 : ℝ) • (reducedIncidenceMatrix G * Matrix.diagonal θ)

theorem invariantJacobian_def [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ : Edge G → ℝ) :
    invariantJacobian G θ = (2 : ℝ) • (reducedIncidenceMatrix G * Matrix.diagonal θ) := by
  rfl

@[simp, grind =]
theorem invariantJacobian_apply [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (θ : Edge G → ℝ) (v : Hidden G) (e : Edge G) :
    invariantJacobian G θ v e = 2 * (reducedIncidenceMatrix G v e * θ e) := by
  simp [invariantJacobian_def, Matrix.mul_diagonal]

end IncidenceAndBalance

section ActivationsAndForwardPass

universe u
variable {V : Type u}

/-- ReLU activation `σ(z) = max z 0`. -/
def relu (z : ℝ) : ℝ := max z 0

theorem relu_def (z : ℝ) : relu z = max z 0 := by rfl

@[simp]
theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0

@[simp]
theorem relu_of_nonneg {z : ℝ} (hz : 0 ≤ z) : relu z = z := max_eq_left hz

@[simp]
theorem relu_of_nonpos {z : ℝ} (hz : z ≤ 0) : relu z = 0 := max_eq_right hz

/-- Leaky ReLU activation `σ_γ(z) = max z (γ * z)`. -/
def leakyRelu (γ z : ℝ) : ℝ := max z (γ * z)

theorem leakyRelu_def (γ z : ℝ) : leakyRelu γ z = max z (γ * z) := by rfl

/-- Positive homogeneity of degree `1`: `σ (α * z) = α * σ z` for all `α ≥ 0` and `z : ℝ`. -/
def IsPosHomogeneous (σ : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → ∀ z : ℝ, σ (α * z) = α * σ z

theorem isPosHomogeneous_def (σ : ℝ → ℝ) :
    IsPosHomogeneous σ ↔ ∀ α : ℝ, 0 ≤ α → ∀ z : ℝ, σ (α * z) = α * σ z := by
  rfl

/-- `relu` is positively homogeneous of degree `1`. -/
theorem isPosHomogeneous_relu : IsPosHomogeneous relu := fun α hα z ↦ by
  simp only [relu_def, mul_max_of_nonneg _ _ hα, mul_zero]

/-- `leakyRelu γ` is positively homogeneous of degree `1` for every slope `γ : ℝ`. -/
theorem isPosHomogeneous_leakyRelu (γ : ℝ) : IsPosHomogeneous (leakyRelu γ) := fun α hα z ↦ by
  simp only [leakyRelu_def, mul_max_of_nonneg _ _ hα]
  congr 1
  ring

/-- `id` is positively homogeneous of degree `1`. -/
theorem isPosHomogeneous_id : IsPosHomogeneous id := fun _ _ _ ↦ rfl

private noncomputable def evalNodeRec [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) : V → ℝ :=
  (wf_transGen_adj G).fix fun v rec ↦
    let _ := Classical.propDecidable
    if hv : v ∈ G.inputs then x ⟨v, hv⟩
    else
      let z : ℝ := ∑ u : V, if hu : G.graph.Adj u v then
        θ ⟨u, v, hu⟩ * rec u (.single hu) else 0
      if v ∈ G.outputs then z else σ z

/-- Neuron activation value `a_v(x; θ)` in a feed-forward network `G` with hidden activation `σ`:
input neurons emit `x v`, hidden neurons emit `σ (z_v)`, and output neurons emit `z_v`. -/
noncomputable def evalNode [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) (v : V) : ℝ :=
  evalNodeRec G σ θ x v

/-- Pre-activation value `z_v(x; θ) = ∑_{(u,v) ∈ E} θ_{(u,v)} a_u(x; θ)` at neuron `v`. -/
noncomputable def preact [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u : V, if hu : G.graph.Adj u v then θ ⟨u, v, hu⟩ * evalNode G σ θ x u else 0

theorem preact_def [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) (v : V) :
    preact G σ θ x v =
      let _ := Classical.propDecidable
      ∑ u : V, if hu : G.graph.Adj u v then θ ⟨u, v, hu⟩ * evalNode G σ θ x u else 0 := by
  rfl

@[simp]
theorem evalNode_of_mem_inputs [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) {v : V} (hv : v ∈ G.inputs) :
    evalNode G σ θ x v = x ⟨v, hv⟩ := by
  classical
  unfold evalNode evalNodeRec
  rw [(wf_transGen_adj G).fix_eq]
  simp [hv]

@[simp]
theorem evalNode_of_mem_outputs [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) {v : V} (hv : v ∈ G.outputs) :
    evalNode G σ θ x v = preact G σ θ x v := by
  classical
  have hni : v ∉ G.inputs := G.disjoint_inputs_outputs.notMem_of_mem_right hv
  unfold evalNode evalNodeRec preact
  conv_lhs => rw [(wf_transGen_adj G).fix_eq]
  simp only [hni, ↓reduceDIte, hv, ↓reduceIte]
  rfl

@[simp]
theorem evalNode_of_mem_hidden [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) {v : V}
    (hvi : v ∉ G.inputs) (hvo : v ∉ G.outputs) :
    evalNode G σ θ x v = σ (preact G σ θ x v) := by
  classical
  unfold evalNode evalNodeRec preact
  conv_lhs => rw [(wf_transGen_adj G).fix_eq]
  simp only [hvi, ↓reduceDIte, hvo, ↓reduceIte]
  rfl

/-- Sum over edges entering `v` computes `preact G σ θ x v`. -/
theorem preact_eq_sum_edge [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) (v : V) :
    preact G σ θ x v =
      let _ := Classical.propDecidable
      ∑ e : Edge G, if e.dst = v then θ e * evalNode G σ θ x e.src else 0 := by
  classical
  rw [preact_def]
  have hL : (∑ u : V, if hu : G.graph.Adj u v then θ ⟨u, v, hu⟩ * evalNode G σ θ x u else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.graph.Adj u v),
        if hu : G.graph.Adj u v then θ ⟨u, v, hu⟩ * evalNode G σ θ x u else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> rfl
  have hR : (∑ e : Edge G, if e.dst = v then θ e * evalNode G σ θ x e.src else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.dst = v),
        θ e * evalNode G σ θ x e.src := by
    rw [Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun u hu ↦ ⟨u, v, (Finset.mem_filter.mp hu).2⟩)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun u₁ _ u₂ _ h ↦ congrArg Edge.src h)
    (fun e he ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨u, w, huw⟩ := e
    have hweq : w = v := (Finset.mem_filter.mp he).2
    subst hweq
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
  · simp [(Finset.mem_filter.mp hu).2]

/-- Input-output map `f_G(·; θ) : ℝ^{V_I} → ℝ^{V_O}` implemented by `G` with activation `σ` and
weights `θ`. -/
noncomputable def forwardMap [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) : {v : V // v ∈ G.outputs} → ℝ :=
  fun v ↦ evalNode G σ θ x v.1

theorem forwardMap_def [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) :
    forwardMap G σ θ x = fun v ↦ evalNode G σ θ x v.1 := by
  rfl

@[simp, grind =]
theorem forwardMap_apply [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (θ : Edge G → ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) (v : {v : V // v ∈ G.outputs}) :
    forwardMap G σ θ x v = preact G σ θ x v.1 :=
  evalNode_of_mem_outputs G σ θ x v.2

/-- Neuron-wise rescaling action `T^v_α(θ)`: multiplies incoming weights of hidden neuron `v` by
`α` and outgoing weights of `v` by `α⁻¹`, leaving all other edge weights unchanged. -/
noncomputable def rescaleNeuron [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (α : ℝ) (θ : Edge G → ℝ) : Edge G → ℝ :=
  fun e ↦ if e.dst = v.val then α * θ e else if e.src = v.val then α⁻¹ * θ e else θ e

theorem rescaleNeuron_def [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (α : ℝ) (θ : Edge G → ℝ) :
    rescaleNeuron G v α θ =
      fun e ↦ if e.dst = v.val then α * θ e else if e.src = v.val then α⁻¹ * θ e else θ e := by
  rfl

@[simp]
theorem rescaleNeuron_apply_in [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (α : ℝ) (θ : Edge G → ℝ) {e : Edge G} (he : e.dst = v.val) :
    rescaleNeuron G v α θ e = α * θ e := by
  simp [rescaleNeuron_def, he]

@[simp]
theorem rescaleNeuron_apply_out [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (α : ℝ) (θ : Edge G → ℝ) {e : Edge G} (he : e.src = v.val) :
    rescaleNeuron G v α θ e = α⁻¹ * θ e := by
  have hne : e.dst ≠ v.val := fun h ↦ G.edge_ne e (he.trans h.symm)
  simp [rescaleNeuron_def, he, hne]

@[simp]
theorem rescaleNeuron_apply_other [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (α : ℝ) (θ : Edge G → ℝ) {e : Edge G} (he1 : e.src ≠ v.val) (he2 : e.dst ≠ v.val) :
    rescaleNeuron G v α θ e = θ e := by
  simp [rescaleNeuron_def, he1, he2]

@[simp]
theorem rescaleNeuron_one [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (θ : Edge G → ℝ) : rescaleNeuron G v 1 θ = θ := by
  ext e
  simp only [rescaleNeuron_def, inv_one, one_mul, ite_self]

/-- Empirical loss `L(θ) = (1 / |ι|) ∑_i ℓ(f_G(x_i; θ), y_i)` over a nonempty finite dataset. -/
noncomputable def empiricalLoss [Fintype V] {ι : Type*} [Fintype ι] (G : FeedForwardDAG V)
    (σ : ℝ → ℝ) (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (θ : Edge G → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ℓ (forwardMap G σ θ (x i)) (y i)

theorem empiricalLoss_def [Fintype V] {ι : Type*} [Fintype ι] (G : FeedForwardDAG V)
    (σ : ℝ → ℝ) (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (θ : Edge G → ℝ) :
    empiricalLoss G σ x y ℓ θ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ℓ (forwardMap G σ θ (x i)) (y i) := by
  rfl

/-- Multiplicative pruning score `s_v(θ) = (∑_{i → v} θ_{iv}^2) (∑_{v → j} θ_{vj}^2)` (App. G.1).
-/
noncomputable def pruningScore [Fintype V] (G : FeedForwardDAG V) (θ : Edge G → ℝ)
    (v : Hidden G) : ℝ := by
  classical
  exact (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.dst = v.val, θ e ^ 2) *
    (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.src = v.val, θ e ^ 2)

theorem pruningScore_def [Fintype V] (G : FeedForwardDAG V) (θ : Edge G → ℝ)
    (v : Hidden G) :
    pruningScore G θ v =
      let _ := Classical.propDecidable
      (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.dst = v.val, θ e ^ 2) *
        (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.src = v.val, θ e ^ 2) := by
  rfl

/-- Maximum-based pruning score `s'_v(θ) = max (∑_{i → v} θ_{iv}^2) (∑_{v → j} θ_{vj}^2)`
(App. G.1). -/
noncomputable def maxPruningScore [Fintype V] (G : FeedForwardDAG V) (θ : Edge G → ℝ)
    (v : Hidden G) : ℝ := by
  classical
  exact max (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.dst = v.val, θ e ^ 2)
    (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.src = v.val, θ e ^ 2)

theorem maxPruningScore_def [Fintype V] (G : FeedForwardDAG V) (θ : Edge G → ℝ)
    (v : Hidden G) :
    maxPruningScore G θ v =
      let _ := Classical.propDecidable
      max (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.dst = v.val, θ e ^ 2)
        (∑ e ∈ Finset.univ.filter fun e : Edge G ↦ e.src = v.val, θ e ^ 2) := by
  rfl

end ActivationsAndForwardPass

section BottlenecksAndSingularities

universe u
variable {V : Type u}

/-- Set `V_B^-` of in-bottleneck hidden neurons (`inDegree v = 1`). -/
def inBottlenecks [Fintype V] (G : FeedForwardDAG V) : Set (Hidden G) :=
  {v : Hidden G | G.graph.inDegree v.val = 1}

theorem inBottlenecks_def [Fintype V] (G : FeedForwardDAG V) :
    inBottlenecks G = {v : Hidden G | G.graph.inDegree v.val = 1} := by
  rfl

@[simp, grind =]
theorem mem_inBottlenecks_iff [Fintype V] {G : FeedForwardDAG V} {v : Hidden G} :
    v ∈ inBottlenecks G ↔ G.graph.inDegree v.val = 1 := by
  rfl

/-- Set `V_B^+` of out-bottleneck hidden neurons (`outDegree v = 1`). -/
def outBottlenecks [Fintype V] (G : FeedForwardDAG V) : Set (Hidden G) :=
  {v : Hidden G | G.graph.outDegree v.val = 1}

theorem outBottlenecks_def [Fintype V] (G : FeedForwardDAG V) :
    outBottlenecks G = {v : Hidden G | G.graph.outDegree v.val = 1} := by
  rfl

@[simp, grind =]
theorem mem_outBottlenecks_iff [Fintype V] {G : FeedForwardDAG V} {v : Hidden G} :
    v ∈ outBottlenecks G ↔ G.graph.outDegree v.val = 1 := by
  rfl

theorem mem_inBottlenecks_reverse_iff [Fintype V] {G : FeedForwardDAG V} {v : Hidden G} :
    reverseHiddenEquiv G v ∈ inBottlenecks G.reverse ↔ v ∈ outBottlenecks G := by
  simp [inBottlenecks_def, outBottlenecks_def]

theorem mem_outBottlenecks_reverse_iff [Fintype V] {G : FeedForwardDAG V} {v : Hidden G} :
    reverseHiddenEquiv G v ∈ outBottlenecks G.reverse ↔ v ∈ inBottlenecks G := by
  simp [outBottlenecks_def, inBottlenecks_def]

/-- Pure ancestors `\overline{\mathrm{Anc}}(v)`: hidden ancestors `w` of `v` such that every
directed walk from `w` to any output vertex passes through `v`. -/
def pureAncestors (G : FeedForwardDAG V) (v : Hidden G) : Set (Hidden G) :=
  {w : Hidden G | ReflTransGen G.graph.Adj w.val v.val ∧
    ∀ t ∈ G.outputs, ∀ p : TauCeti.ArrowWalk G.graph.AdjHom w.val t,
      v.val ∈ TauCeti.ArrowWalk.vertices p}

theorem pureAncestors_def (G : FeedForwardDAG V) (v : Hidden G) :
    pureAncestors G v = {w : Hidden G | ReflTransGen G.graph.Adj w.val v.val ∧
      ∀ t ∈ G.outputs, ∀ p : TauCeti.ArrowWalk G.graph.AdjHom w.val t,
        v.val ∈ TauCeti.ArrowWalk.vertices p} := by
  rfl

@[simp, grind =]
theorem mem_pureAncestors_iff {G : FeedForwardDAG V} {v w : Hidden G} :
    w ∈ pureAncestors G v ↔ ReflTransGen G.graph.Adj w.val v.val ∧
      ∀ t ∈ G.outputs, ∀ p : TauCeti.ArrowWalk G.graph.AdjHom w.val t,
        v.val ∈ TauCeti.ArrowWalk.vertices p := by
  rfl

theorem self_mem_pureAncestors (G : FeedForwardDAG V) (v : Hidden G) :
    v ∈ pureAncestors G v :=
  ⟨ReflTransGen.refl, fun _ _ p ↦ mem_walkVertices_start G.graph p⟩

/-- Pure descendants `\overline{\mathrm{Desc}}(v)`: hidden descendants `w` of `v` such that every
directed walk from any input vertex to `w` passes through `v`. -/
def pureDescendants (G : FeedForwardDAG V) (v : Hidden G) : Set (Hidden G) :=
  {w : Hidden G | ReflTransGen G.graph.Adj v.val w.val ∧
    ∀ s ∈ G.inputs, ∀ p : TauCeti.ArrowWalk G.graph.AdjHom s w.val,
      v.val ∈ TauCeti.ArrowWalk.vertices p}

theorem pureDescendants_def (G : FeedForwardDAG V) (v : Hidden G) :
    pureDescendants G v = {w : Hidden G | ReflTransGen G.graph.Adj v.val w.val ∧
      ∀ s ∈ G.inputs, ∀ p : TauCeti.ArrowWalk G.graph.AdjHom s w.val,
        v.val ∈ TauCeti.ArrowWalk.vertices p} := by
  rfl

@[simp, grind =]
theorem mem_pureDescendants_iff {G : FeedForwardDAG V} {v w : Hidden G} :
    w ∈ pureDescendants G v ↔ ReflTransGen G.graph.Adj v.val w.val ∧
      ∀ s ∈ G.inputs, ∀ p : TauCeti.ArrowWalk G.graph.AdjHom s w.val,
        v.val ∈ TauCeti.ArrowWalk.vertices p := by
  rfl

theorem self_mem_pureDescendants (G : FeedForwardDAG V) (v : Hidden G) :
    v ∈ pureDescendants G v :=
  ⟨ReflTransGen.refl, fun _ _ p ↦ mem_walkVertices_end G.graph p⟩

/-- Stability by forward edges within `pureAncestors G v`: `T ⊆ pureAncestors G v` such that
for every `u ∈ T \ {v}`, all out-neighbors of `u` lie in `T`. -/
def IsForwardStable (G : FeedForwardDAG V) (v : Hidden G) (T : Set (Hidden G)) : Prop :=
  T ⊆ pureAncestors G v ∧
    ∀ u ∈ T, u ≠ v → ∀ w : V, G.graph.Adj u.val w → ∃ w' ∈ T, w'.val = w

theorem isForwardStable_def (G : FeedForwardDAG V) (v : Hidden G) (T : Set (Hidden G)) :
    IsForwardStable G v T ↔
      T ⊆ pureAncestors G v ∧
        ∀ u ∈ T, u ≠ v → ∀ w : V, G.graph.Adj u.val w → ∃ w' ∈ T, w'.val = w := by
  rfl

/-- Stability by backward edges within `pureDescendants G v`: `T ⊆ pureDescendants G v` such that
for every `u ∈ T \ {v}`, all in-neighbors of `u` lie in `T`. -/
def IsBackwardStable (G : FeedForwardDAG V) (v : Hidden G) (T : Set (Hidden G)) : Prop :=
  T ⊆ pureDescendants G v ∧
    ∀ u ∈ T, u ≠ v → ∀ w : V, G.graph.Adj w u.val → ∃ w' ∈ T, w'.val = w

theorem isBackwardStable_def (G : FeedForwardDAG V) (v : Hidden G) (T : Set (Hidden G)) :
    IsBackwardStable G v T ↔
      T ⊆ pureDescendants G v ∧
        ∀ u ∈ T, u ≠ v → ∀ w : V, G.graph.Adj w u.val → ∃ w' ∈ T, w'.val = w := by
  rfl

/-- Set `\mathcal{E}(θ)` of zero-weight edges of `G`. -/
def zeroEdges (G : FeedForwardDAG V) (θ : Edge G → ℝ) : Set (Edge G) :=
  {e : Edge G | θ e = 0}

theorem zeroEdges_def (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    zeroEdges G θ = {e : Edge G | θ e = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroEdges_iff {G : FeedForwardDAG V} {θ : Edge G → ℝ} {e : Edge G} :
    e ∈ zeroEdges G θ ↔ θ e = 0 := by
  rfl

/-- Setoid gluing all boundary vertices `inputs ∪ outputs` into a single equivalence class. -/
def boundarySetoid (G : FeedForwardDAG V) : Setoid V where
  r u v := u = v ∨ (u ∈ boundarySet G ∧ v ∈ boundarySet G)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩),
     fun h1 h2 ↦ match h1, h2 with
       | Or.inl rfl, h => h
       | h, Or.inl rfl => h
       | Or.inr ⟨hu, _⟩, Or.inr ⟨_, hw⟩ => Or.inr ⟨hu, hw⟩⟩

@[simp]
theorem boundarySetoid_rel_iff {G : FeedForwardDAG V} {u v : V} :
    (boundarySetoid G).r u v ↔ u = v ∨ (u ∈ boundarySet G ∧ v ∈ boundarySet G) :=
  Iff.rfl

@[simp]
theorem mk_boundarySetoid_eq_iff {G : FeedForwardDAG V} {u v : V} :
    Quotient.mk (boundarySetoid G) u = Quotient.mk (boundarySetoid G) v ↔
      u = v ∨ (u ∈ boundarySet G ∧ v ∈ boundarySet G) :=
  Quotient.eq''

/-- Vertex type `V / ∂V` of the boundary-glued undirected graph `G'`. -/
abbrev gluedVertex (G : FeedForwardDAG V) : Type u :=
  Quotient (boundarySetoid G)

/-- Undirected simple graph `G'_{-E₀}` obtained from `G` by gluing together `inputs ∪ outputs`,
removing edges in `E₀`, and forgetting edge orientation (with self-loops across `∂V` collapsed). -/
def gluedDeletedGraph (G : FeedForwardDAG V) (E₀ : Set (Edge G)) :
    SimpleGraph (gluedVertex G) where
  Adj x y := x ≠ y ∧ ∃ e : Edge G, e ∉ E₀ ∧
    ((Quotient.mk (boundarySetoid G) e.src = x ∧
        Quotient.mk (boundarySetoid G) e.dst = y) ∨
     (Quotient.mk (boundarySetoid G) e.dst = x ∧
        Quotient.mk (boundarySetoid G) e.src = y))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hlr⟩ := h.2; ⟨e, he,
    hlr.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem gluedDeletedGraph_adj (G : FeedForwardDAG V) (E₀ : Set (Edge G))
    (x y : gluedVertex G) :
    (gluedDeletedGraph G E₀).Adj x y ↔
      x ≠ y ∧ ∃ e : Edge G, e ∉ E₀ ∧
        ((Quotient.mk (boundarySetoid G) e.src = x ∧
            Quotient.mk (boundarySetoid G) e.dst = y) ∨
         (Quotient.mk (boundarySetoid G) e.dst = x ∧
            Quotient.mk (boundarySetoid G) e.src = y)) := by
  rfl

/-- A parameter vector `θ ∈ invariantSet G c` is a singularity of `\mathcal{H}_G(c)` if its
Jacobian `invariantJacobian G θ` fails to have full row rank `|Hidden G|`. -/
def IsSingularity [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (θ : Edge G → ℝ) : Prop :=
  θ ∈ invariantSet G c ∧ (invariantJacobian G θ).rank < Fintype.card (Hidden G)

theorem isSingularity_def [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) (θ : Edge G → ℝ) :
    IsSingularity G c θ ↔
      θ ∈ invariantSet G c ∧ (invariantJacobian G θ).rank < Fintype.card (Hidden G) := by
  rfl

end BottlenecksAndSingularities

end Papers.arxiv_2602_00693
