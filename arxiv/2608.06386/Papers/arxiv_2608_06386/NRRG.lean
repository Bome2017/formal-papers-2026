module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Carr, "Endpoint Sufficiency
   Behavioral Quotients", arXiv:2608.06386, https://arxiv.org/abs/2608.06386. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06386/README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2608_06386.PartitionRefinement

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

/-!
# Application to Provenance-Decorated NRRG and Joint Non-Vacuity Witnesses

Formalization of Section 9 (including Figure 1, Proposition 9.1, and Corollary 9.2) of
*When Is Forgetting Provenance Lawful? Endpoint Sufficiency and Behavioral Quotients of
Generative Systems* (`arXiv:2608.06386`), together with concrete non-degenerate finite witnesses
exercising the main sufficiency, maximal-forgetting, and multi-round refinement theorems.

## Main definitions

- `FinitePointedTypedDigraph`, `FinitePointedTypedDigraph.Iso`,
  `FinitePointedTypedDigraph.isoSetoid`: pointed typed directed graphs and graph isomorphism.
- `ReachIn`, `FinitePointedTypedDigraph.directedDist`: directed path length and shortest-path
  distance in `ENat`.
- `EventKind`, `ProvenanceDAG`, `NRRGOccurrence`: provenance-decorated NRRG occurrences with
  inherited recombinant join-interface vertex sets `J`.
- `NRRGOccurrence.ancestryRadius`: recombinant ancestry radius `ρ_C(v) ∈ ENat`.
- `nrrgSystem`, `gTilde`, `hTilde`: concrete NRRG transition system and the two occurrences
  `G̃` (`J = ∅`, `ρ_C(A) = ∞`, `R_B` enabled) and `H̃` (`J = {I}`, `ρ_C(A) = 1`, `R_B` forbidden)
  projecting to the common visible endpoint `I → A → B`.
- `nontrivialQuotientSufficientSystem`, `twoRoundRefinementSystem`: non-degenerate finite systems
  witnessing quotient sufficiency and multi-round finite partition refinement.

## Main results

- `LawfulGenerativeSystem.not_sufficiencies_of_enabled_mismatch` and
  `LawfulGenerativeSystem.first_refinement_separates_of_enabled_mismatch`: general failure and
  first-round refinement separation criteria for any system exhibiting an enabled mismatch.
- `nrrg_endpoint_failure_at_enabled_level`: Proposition 9.1 (NRRG endpoint failure occurs at the
  enabled level, hence fails trace and quotient sufficiency).
- `nrrg_first_round_refinement_separates`: Corollary 9.2 (`G̃` and `H̃` are separated in the
  first partition-refinement round).
- `nontrivialQuotientSufficientSystem_isQuotientSufficient` and
  `twoRoundRefinementSystem_refinement_witness`: concrete non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2608_06386

universe u v w

/-! ## General Enabled-Mismatch Failure and First-Round Separation -/

namespace LawfulGenerativeSystem

variable {State : Type u} {Label : Type v} {Endpoint : Type w}
variable (T : LawfulGenerativeSystem State Label Endpoint)

/-- General form of Proposition 9.1: whenever two endpoint-equivalent occurrences differ on an
immediately enabled label, the endpoint projection is not enabled-sufficient and consequently
neither trace-sufficient nor quotient-sufficient. -/
theorem not_sufficiencies_of_enabled_mismatch {s t : State} {a : Label}
    (hep : T.endpointEquiv s t) (hs : a ∈ T.enabledSet s) (ht : a ∉ T.enabledSet t) :
    ¬ T.IsEnabledSufficient ∧ ¬ T.IsTraceSufficient ∧ ¬ T.IsQuotientSufficient := by
  have hnotEn : ¬ T.IsEnabledSufficient := by
    intro hEn
    have heq := T.isEnabledSufficient_iff.mp hEn hep
    exact ht (heq ▸ hs)
  have hnotTr : ¬ T.IsTraceSufficient :=
    fun hTr ↦ hnotEn (T.isEnabledSufficient_of_isTraceSufficient hTr)
  have hnotQ : ¬ T.IsQuotientSufficient :=
    fun hQ ↦ hnotTr (T.isTraceSufficient_of_isQuotientSufficient hQ)
  exact ⟨hnotEn, hnotTr, hnotQ⟩

/-- General form of Corollary 9.2: whenever two endpoint-equivalent occurrences differ on an
immediately enabled label `a`, they start in the same block of `P_0` and are separated in the
first refinement round `P_1 = F(P_0)`. -/
theorem first_refinement_separates_of_enabled_mismatch {s t : State} {a : Label}
    (hep : T.endpointEquiv s t) (hs : a ∈ T.enabledSet s) (ht : a ∉ T.enabledSet t) :
    partitionEquiv (T.refineIter 0) s t ∧ ¬ partitionEquiv (T.refineIter 1) s t := by
  refine ⟨by rw [T.refineIter_zero, T.partitionEquiv_endpointPartition]; exact hep, ?_⟩
  intro hsep
  have hpost : T.postBlocks T.endpointPartition a s = T.postBlocks T.endpointPartition a t := by
    rw [T.refineIter_succ, T.refineIter_zero, T.partitionEquiv_refineStep_iff] at hsep
    exact hsep.2 a
  obtain ⟨s', hs'⟩ := T.mem_enabledSet_iff.mp hs
  have hmem : partitionBlock T.endpointPartition s' ∈ T.postBlocks T.endpointPartition a t := by
    rw [← hpost]
    exact T.mem_postBlocks_iff.mpr
      ⟨partitionBlock_mem T.endpointPartition s', s',
        mem_partitionBlock_self T.endpointPartition s', hs'⟩
  obtain ⟨_, t', _, ht'⟩ := T.mem_postBlocks_iff.mp hmem
  exact ht (T.mem_enabledSet_iff.mpr ⟨t', ht'⟩)

end LawfulGenerativeSystem

/-! ## Concrete Provenance-Decorated NRRG Model (Section 9 and Figure 1) -/

/-- Visible vertex types `{I, A, B}` in the NRRG witness graph `I → A → B`
(Section 9 and Figure 1 of `arXiv:2608.06386`). -/
inductive NRRGNodeType : Type
  /-- Visible interface vertex type `I`. -/
  | interface
  /-- Expandable vertex type `A`. -/
  | expandableA
  /-- Terminal vertex type `B`. -/
  | terminalB
  deriving DecidableEq

/-- A finite pointed typed directed graph with `numVerts` vertices, directed edges, vertex typing
in `τ`, and a distinguished interface/root vertex. -/
structure FinitePointedTypedDigraph (τ : Type u) where
  /-- Number of vertices in the graph. -/
  numVerts : ℕ
  /-- Directed adjacency relation on `Fin numVerts`. -/
  edge : Fin numVerts → Fin numVerts → Prop
  /-- Vertex type assignment. -/
  vtype : Fin numVerts → τ
  /-- Distinguished interface / basepoint vertex. -/
  root : Fin numVerts

namespace FinitePointedTypedDigraph

/-- Isomorphism of finite pointed typed directed graphs: a vertex bijection preserving directed
edges, vertex types, and the distinguished interface vertex. -/
def Iso {τ : Type u} (G₁ G₂ : FinitePointedTypedDigraph τ) : Prop :=
  ∃ e : Fin G₁.numVerts ≃ Fin G₂.numVerts,
    (∀ u v, G₁.edge u v ↔ G₂.edge (e u) (e v)) ∧
    (∀ v, G₂.vtype (e v) = G₁.vtype v) ∧
    e G₁.root = G₂.root

/-- Pointed typed graph isomorphism is an equivalence relation. -/
theorem iso_equivalence {τ : Type u} : Equivalence (Iso (τ := τ)) where
  refl G := ⟨Equiv.refl _, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl, rfl⟩
  symm := by
    rintro G₁ G₂ ⟨e, hedge, htype, hroot⟩
    refine ⟨e.symm, ?_, ?_, ?_⟩
    · intro u v
      have h := hedge (e.symm u) (e.symm v)
      simpa only [Equiv.apply_symm_apply] using h.symm
    · intro v
      have h := htype (e.symm v)
      simpa only [Equiv.apply_symm_apply] using h.symm
    · rw [← hroot, Equiv.symm_apply_apply]
  trans := by
    rintro G₁ G₂ G₃ ⟨e₁, hedge₁, htype₁, hroot₁⟩ ⟨e₂, hedge₂, htype₂, hroot₂⟩
    refine ⟨e₁.trans e₂, ?_, ?_, ?_⟩
    · intro u v
      exact (hedge₁ u v).trans (hedge₂ (e₁ u) (e₁ v))
    · intro v
      exact (htype₂ (e₁ v)).trans (htype₁ v)
    · change e₂ (e₁ G₁.root) = G₃.root
      rw [hroot₁, hroot₂]

/-- Visible endpoint isomorphism `≅_X` on finite pointed typed directed graphs as a `Setoid`. -/
def isoSetoid (τ : Type u) : Setoid (FinitePointedTypedDigraph τ) where
  r := Iso
  iseqv := iso_equivalence

/-- Directed path reachability in exactly `n` steps along relation `R`. -/
inductive ReachIn {α : Type u} (R : α → α → Prop) : ℕ → α → α → Prop
  /-- Zero-step path from a vertex to itself. -/
  | zero (x : α) : ReachIn R 0 x x
  /-- One edge followed by an `n`-step path. -/
  | succ {n : ℕ} {x y z : α} : R x y → ReachIn R n y z → ReachIn R (n + 1) x z

/-- Directed shortest-path distance in `ENat` between two vertices of a pointed typed digraph. -/
noncomputable def directedDist {τ : Type u} (G : FinitePointedTypedDigraph τ)
    (u v : Fin G.numVerts) : ENat :=
  sInf {d : ENat | ∃ n : ℕ, (n : ENat) = d ∧ ReachIn G.edge n u v}

/-- Any `n`-step directed path gives an upper bound `directedDist G u v ≤ n`. -/
theorem directedDist_le_of_reachIn {τ : Type u} {G : FinitePointedTypedDigraph τ}
    {u v : Fin G.numVerts} {n : ℕ} (h : ReachIn G.edge n u v) :
    G.directedDist u v ≤ n :=
  sInf_le ⟨n, rfl, h⟩

/-- Lower bound on `directedDist` from a lower bound on all path lengths. -/
theorem le_directedDist_of_forall_reachIn {τ : Type u} {G : FinitePointedTypedDigraph τ}
    {u v : Fin G.numVerts} {k : ENat} (h : ∀ n : ℕ, ReachIn G.edge n u v → k ≤ n) :
    k ≤ G.directedDist u v := by
  refine le_sInf ?_
  rintro d ⟨n, rfl, hreach⟩
  exact h n hreach

end FinitePointedTypedDigraph

/-- Kind of generative event recorded in a provenance DAG. -/
inductive EventKind : Type
  /-- Initial seed event. -/
  | initial
  /-- Unary recursive derivation event. -/
  | recursive
  /-- Multi-parent recombinant join event. -/
  | recombinant
  deriving DecidableEq

/-- A finite provenance DAG recording generative ancestry with strict topological ordering
ensuring acyclicity. -/
structure ProvenanceDAG where
  /-- Number of derivation events in the provenance DAG. -/
  numEvents : ℕ
  /-- Parent-to-child ancestry edge relation on events. -/
  parent : Fin numEvents → Fin numEvents → Prop
  /-- Topological order witnessing acyclicity of the provenance DAG. -/
  acyclic : ∀ u v : Fin numEvents, parent u v → u.val < v.val
  /-- Generative event classification for each node in the DAG. -/
  kind : Fin numEvents → EventKind

/-- A provenance-decorated NRRG occurrence: a visible pointed typed directed graph decorated with
its provenance DAG and inherited set `J` of recombinant join-interface vertices
(Section 9 of `arXiv:2608.06386`). -/
structure NRRGOccurrence where
  /-- The visible pointed typed endpoint graph. -/
  graph : FinitePointedTypedDigraph NRRGNodeType
  /-- The provenance DAG of generative events leading to this occurrence. -/
  provenance : ProvenanceDAG
  /-- The inherited set `J` of recombinant join-interface vertices. -/
  joinInterface : Finset (Fin graph.numVerts)

namespace NRRGOccurrence

/-- Recombinant ancestry radius `ρ_C(v) = inf_{j ∈ J} dist(j, v) ∈ ENat` of vertex `v` in an
NRRG occurrence (Figure 1 of `arXiv:2608.06386`). -/
noncomputable def ancestryRadius (occ : NRRGOccurrence) (v : Fin occ.graph.numVerts) : ENat :=
  ⨅ j ∈ occ.joinInterface, occ.graph.directedDist j v

/-- When `J(occ) = ∅`, the recombinant ancestry radius is `∞` (`⊤ : ENat`). -/
theorem ancestryRadius_eq_top_of_empty {occ : NRRGOccurrence}
    (hJ : occ.joinInterface = ∅) (v : Fin occ.graph.numVerts) :
    occ.ancestryRadius v = ⊤ := by
  change (⨅ j ∈ occ.joinInterface, occ.graph.directedDist j v) = ⊤
  rw [hJ]
  simp only [Finset.notMem_empty, iInf_false, iInf_top]

/-- When `J(occ) = {j}`, the recombinant ancestry radius is `directedDist j v`. -/
theorem ancestryRadius_singleton {occ : NRRGOccurrence}
    {j : Fin occ.graph.numVerts} (hJ : occ.joinInterface = {j})
    (v : Fin occ.graph.numVerts) :
    occ.ancestryRadius v = occ.graph.directedDist j v := by
  change (⨅ i ∈ occ.joinInterface, occ.graph.directedDist i v) = _
  rw [hJ]
  simp only [Finset.mem_singleton, iInf_iInf_eq_left]

/-- Append one recursive event node to a provenance DAG. -/
def appendRecursiveEvent (dag : ProvenanceDAG) : ProvenanceDAG where
  numEvents := dag.numEvents + 1
  parent u v :=
    if hu : u.val < dag.numEvents then
      if hv : v.val < dag.numEvents then
        dag.parent ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        u.val + 1 = dag.numEvents
    else
      False
  acyclic u v h := by
    by_cases hu : u.val < dag.numEvents
    · by_cases hv : v.val < dag.numEvents
      · simp only [hu, hv, dite_true] at h
        exact dag.acyclic ⟨u.val, hu⟩ ⟨v.val, hv⟩ h
      · omega
    · simp only [hu, dite_false] at h
  kind u :=
    if hu : u.val < dag.numEvents then dag.kind ⟨u.val, hu⟩ else .recursive

/-- Apply the unary boundary-touching rewrite `R_B` at an expandable vertex `v`, attaching a fresh
terminal `B` vertex and recording a recursive derivation step while preserving the inherited
join-interface vertices. -/
def expandBoundary (occ : NRRGOccurrence) (v : Fin occ.graph.numVerts) : NRRGOccurrence where
  graph :=
    { numVerts := occ.graph.numVerts + 1
      edge := fun x y ↦
        if hx : x.val < occ.graph.numVerts then
          if hy : y.val < occ.graph.numVerts then
            occ.graph.edge ⟨x.val, hx⟩ ⟨y.val, hy⟩
          else
            ⟨x.val, hx⟩ = v
        else
          False
      vtype := fun x ↦
        if hx : x.val < occ.graph.numVerts then occ.graph.vtype ⟨x.val, hx⟩ else .terminalB
      root := occ.graph.root.castSucc }
  provenance := appendRecursiveEvent occ.provenance
  joinInterface := occ.joinInterface.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩

end NRRGOccurrence

/-- Rule labels for the NRRG boundary-rewrite witness system (`R_B`). -/
inductive NRRGLabel : Type
  /-- The boundary-touching rewrite rule `R_B`. -/
  | boundaryRewrite
  deriving DecidableEq

/-- Lawful transition relation for the NRRG system: the boundary-touching rewrite `R_B` is lawful
at an expandable `A`-typed vertex `v` iff its recombinant ancestry radius satisfies `2 ≤ ρ_C(v)`
(forbidding `R_B` within radius `1` of a recombinant join interface vertex). -/
def NRRGTr (occ : NRRGOccurrence) (l : NRRGLabel) (occ' : NRRGOccurrence) : Prop :=
  match l with
  | .boundaryRewrite =>
      ∃ v : Fin occ.graph.numVerts,
        occ.graph.vtype v = .expandableA ∧
        (2 : ENat) ≤ occ.ancestryRadius v ∧
        occ' = occ.expandBoundary v

/-- The provenance-decorated NRRG lawful generative transition system: its endpoint projection
`U` forgets the provenance DAG and inherited join-interface set, returning the visible pointed
typed directed graph modulo pointed typed graph isomorphism (Section 9 of `arXiv:2608.06386`). -/
def nrrgSystem :
    LawfulGenerativeSystem NRRGOccurrence NRRGLabel
      (FinitePointedTypedDigraph NRRGNodeType) where
  lts := ⟨NRRGTr⟩
  endpointProj := NRRGOccurrence.graph
  endpointIso := FinitePointedTypedDigraph.isoSetoid NRRGNodeType

/-- The common visible pointed typed graph `I → A → B` of Figure 1 (`arXiv:2608.06386`). -/
def chainIAB : FinitePointedTypedDigraph NRRGNodeType where
  numVerts := 3
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  vtype
    | ⟨0, _⟩ => .interface
    | ⟨1, _⟩ => .expandableA
    | ⟨2, _⟩ => .terminalB
  root := ⟨0, by decide⟩

/-- Recursive-only provenance DAG for `G̃`: linear chain of recursive derivation events. -/
def recursiveChainDAG : ProvenanceDAG where
  numEvents := 3
  parent u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  acyclic u v h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  kind
    | ⟨0, _⟩ => .initial
    | ⟨1, _⟩ => .recursive
    | ⟨2, _⟩ => .recursive

/-- Recombinant provenance DAG for `H̃`: two parent histories joined by a recombinant event. -/
def recombinantChainDAG : ProvenanceDAG where
  numEvents := 3
  parent u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)
  acyclic u v h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  kind
    | ⟨0, _⟩ => .initial
    | ⟨1, _⟩ => .initial
    | ⟨2, _⟩ => .recombinant

/-- The recursive-only NRRG occurrence `G̃` of Figure 1: visible graph `I → A → B` with
`J(G̃) = ∅`. -/
def gTilde : NRRGOccurrence where
  graph := chainIAB
  provenance := recursiveChainDAG
  joinInterface := ∅

/-- The recombinant NRRG occurrence `H̃` of Figure 1: visible graph `I → A → B` with
`J(H̃) = {I}`. -/
def hTilde : NRRGOccurrence where
  graph := chainIAB
  provenance := recombinantChainDAG
  joinInterface := {⟨0, by decide⟩}

/-- In `chainIAB`, the directed shortest-path distance from `I` (`0`) to `A` (`1`) is `1`. -/
theorem chainIAB_directedDist_I_A :
    chainIAB.directedDist ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
  apply le_antisymm
  · have hreach : FinitePointedTypedDigraph.ReachIn chainIAB.edge 1
        ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      FinitePointedTypedDigraph.ReachIn.succ (Or.inl ⟨rfl, rfl⟩)
        (FinitePointedTypedDigraph.ReachIn.zero _)
    exact chainIAB.directedDist_le_of_reachIn hreach
  · refine chainIAB.le_directedDist_of_forall_reachIn fun n hn ↦ ?_
    cases n with
    | zero =>
      cases hn
    | succ m =>
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)

/-- In Figure 1, the recombinant ancestry radius of `A` in `G̃` is `∞` (`⊤ : ENat`). -/
theorem gTilde_ancestryRadius_A :
    gTilde.ancestryRadius ⟨1, by decide⟩ = ⊤ :=
  gTilde.ancestryRadius_eq_top_of_empty rfl ⟨1, by decide⟩

/-- In Figure 1, the recombinant ancestry radius of `A` in `H̃` is `1`. -/
theorem hTilde_ancestryRadius_A :
    hTilde.ancestryRadius ⟨1, by decide⟩ = 1 := by
  rw [hTilde.ancestryRadius_singleton rfl ⟨1, by decide⟩]
  exact chainIAB_directedDist_I_A

/-- `G̃` and `H̃` have isomorphic visible endpoints (`U(G̃) ≅_X U(H̃)`). -/
theorem nrrg_endpointEquiv_gTilde_hTilde :
    nrrgSystem.endpointEquiv gTilde hTilde :=
  nrrgSystem.endpointEquiv_iff.mpr (FinitePointedTypedDigraph.iso_equivalence.refl chainIAB)

/-- The boundary-touching rule `R_B` is enabled at `G̃` (`R_B ∈ En(G̃)`). -/
theorem nrrg_boundaryRewrite_mem_enabledSet_gTilde :
    .boundaryRewrite ∈ nrrgSystem.enabledSet gTilde := by
  refine nrrgSystem.mem_enabledSet_iff.mpr ⟨gTilde.expandBoundary ⟨1, by decide⟩, ?_⟩
  refine ⟨⟨1, by decide⟩, rfl, ?_, rfl⟩
  rw [gTilde_ancestryRadius_A]
  exact le_top

/-- The boundary-touching rule `R_B` is forbidden at `H̃` (`R_B ∉ En(H̃)`). -/
theorem nrrg_boundaryRewrite_notMem_enabledSet_hTilde :
    .boundaryRewrite ∉ nrrgSystem.enabledSet hTilde := by
  intro hen
  obtain ⟨occ', v, hvtype, hrad, _⟩ := nrrgSystem.mem_enabledSet_iff.mp hen
  fin_cases v
  · cases hvtype
  · rw [hTilde_ancestryRadius_A] at hrad
    exact absurd hrad (by decide)
  · cases hvtype

/-- Proposition 9.1 (NRRG endpoint failure occurs at the enabled level) of `arXiv:2608.06386`:
the NRRG endpoint projection is not enabled-sufficient, and consequently is neither
trace-sufficient nor quotient-sufficient. -/
theorem nrrg_endpoint_failure_at_enabled_level :
    ¬ nrrgSystem.IsEnabledSufficient ∧
      ¬ nrrgSystem.IsTraceSufficient ∧
      ¬ nrrgSystem.IsQuotientSufficient :=
  nrrgSystem.not_sufficiencies_of_enabled_mismatch
    nrrg_endpointEquiv_gTilde_hTilde
    nrrg_boundaryRewrite_mem_enabledSet_gTilde
    nrrg_boundaryRewrite_notMem_enabledSet_hTilde

/-- Corollary 9.2 (Immediate separation by refinement) of `arXiv:2608.06386`: when partition
refinement is initialized by visible NRRG endpoint classes, `G̃` and `H̃` start together in `P_0`
and are separated in the first refinement round `P_1 = F(P_0)`. -/
theorem nrrg_first_round_refinement_separates :
    partitionEquiv (nrrgSystem.refineIter 0) gTilde hTilde ∧
      ¬ partitionEquiv (nrrgSystem.refineIter 1) gTilde hTilde :=
  nrrgSystem.first_refinement_separates_of_enabled_mismatch
    nrrg_endpointEquiv_gTilde_hTilde
    nrrg_boundaryRewrite_mem_enabledSet_gTilde
    nrrg_boundaryRewrite_notMem_enabledSet_hTilde

/-! ## Concrete Non-Degenerate Finite Witnesses (Joint Non-Vacuity) -/

/-- States for a nontrivial quotient-sufficient system with two nontrivial endpoint classes
`{x₁, x₂}` and `{y₁, y₂}`. -/
inductive QuotientWitnessState : Type
  /-- First state of class `X`. -/
  | x₁
  /-- Second state of class `X`. -/
  | x₂
  /-- First state of class `Y`. -/
  | y₁
  /-- Second state of class `Y`. -/
  | y₂
  deriving DecidableEq

/-- Transition relation of the nontrivial quotient-sufficient witness system:
`x₁ ⟶[a] y₁`, `x₂ ⟶[a] y₂`, `y₁ ⟶[b] x₂`, `y₂ ⟶[b] x₁`. -/
inductive QuotientWitnessTr :
    QuotientWitnessState → EnabledNotTraceLabel → QuotientWitnessState → Prop
  /-- Transition `x₁ ⟶[a] y₁`. -/
  | x1_a_y1 : QuotientWitnessTr .x₁ .a .y₁
  /-- Transition `x₂ ⟶[a] y₂`. -/
  | x2_a_y2 : QuotientWitnessTr .x₂ .a .y₂
  /-- Transition `y₁ ⟶[b] x₂`. -/
  | y1_b_x2 : QuotientWitnessTr .y₁ .b .x₂
  /-- Transition `y₂ ⟶[b] x₁`. -/
  | y2_b_x1 : QuotientWitnessTr .y₂ .b .x₁

/-- A concrete finite non-degenerate quotient-sufficient system whose endpoint equivalence merges
distinct states (`x₁ ≠ x₂` and `y₁ ≠ y₂`) with cyclic `a`/`b` transitions. -/
def nontrivialQuotientSufficientSystem :
    LawfulGenerativeSystem QuotientWitnessState EnabledNotTraceLabel Bool where
  lts := ⟨QuotientWitnessTr⟩
  endpointProj
    | .x₁ => true
    | .x₂ => true
    | .y₁ => false
    | .y₂ => false
  endpointIso := ⊥

/-- Non-vacuity witness for Theorem 5.2, Corollary 5.4, and Corollary 5.5:
`nontrivialQuotientSufficientSystem` is quotient-sufficient (hence trace- and enabled-sufficient)
while identifying distinct states `x₁ ≠ x₂`. -/
theorem nontrivialQuotientSufficientSystem_isQuotientSufficient :
    nontrivialQuotientSufficientSystem.IsQuotientSufficient ∧
      nontrivialQuotientSufficientSystem.endpointEquiv .x₁ .x₂ := by
  refine ⟨nontrivialQuotientSufficientSystem.isQuotientSufficient_iff_isStrongBisimulation.mpr ?_,
    nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
  intro s t hst l
  have heq : nontrivialQuotientSufficientSystem.endpointProj s =
      nontrivialQuotientSufficientSystem.endpointProj t :=
    nontrivialQuotientSufficientSystem.endpointEquiv_iff.mp hst
  constructor
  · intro s' hs'
    cases hs'
    · cases t <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · exact ⟨.y₁, .x1_a_y1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.y₂, .x2_a_y2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · cases heq
      · cases heq
    · cases t <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · exact ⟨.y₁, .x1_a_y1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.y₂, .x2_a_y2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · cases heq
      · cases heq
    · cases t <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · cases heq
      · cases heq
      · exact ⟨.x₂, .y1_b_x2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.x₁, .y2_b_x1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
    · cases t <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · cases heq
      · cases heq
      · exact ⟨.x₂, .y1_b_x2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.x₁, .y2_b_x1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
  · intro t' ht'
    cases ht'
    · cases s <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · exact ⟨.y₁, .x1_a_y1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.y₂, .x2_a_y2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · cases heq
      · cases heq
    · cases s <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · exact ⟨.y₁, .x1_a_y1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.y₂, .x2_a_y2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · cases heq
      · cases heq
    · cases s <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · cases heq
      · cases heq
      · exact ⟨.x₂, .y1_b_x2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.x₁, .y2_b_x1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
    · cases s <;> simp only [nontrivialQuotientSufficientSystem] at heq
      · cases heq
      · cases heq
      · exact ⟨.x₂, .y1_b_x2, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩
      · exact ⟨.x₁, .y2_b_x1, nontrivialQuotientSufficientSystem.endpointEquiv_iff.mpr rfl⟩

/-- States for a 5-state finite system requiring two strict partition-refinement rounds while
still retaining a nontrivial bisimilar merge `{s₀, s₁}`. -/
inductive TwoRoundState : Type
  /-- First bisimilar state with endpoint `true`. -/
  | s₀
  /-- Second bisimilar state with endpoint `true`. -/
  | s₁
  /-- Non-bisimilar state with endpoint `true`, separated at round 2. -/
  | s₂
  /-- State with endpoint `false` that has an outgoing `b`-transition. -/
  | t₀
  /-- Terminal state with endpoint `false`, separated from `t₀` at round 1. -/
  | t₁
  deriving DecidableEq

/-- Transition relation for `twoRoundRefinementSystem`:
`s₀ ⟶[a] t₀`, `s₁ ⟶[a] t₀`, `s₂ ⟶[a] t₁`, `t₀ ⟶[b] t₀`. -/
inductive TwoRoundTr : TwoRoundState → EnabledNotTraceLabel → TwoRoundState → Prop
  /-- Transition `s₀ ⟶[a] t₀`. -/
  | s0_a_t0 : TwoRoundTr .s₀ .a .t₀
  /-- Transition `s₁ ⟶[a] t₀`. -/
  | s1_a_t0 : TwoRoundTr .s₁ .a .t₀
  /-- Transition `s₂ ⟶[a] t₁`. -/
  | s2_a_t1 : TwoRoundTr .s₂ .a .t₁
  /-- Self-loop `t₀ ⟶[b] t₀`. -/
  | t0_b_t0 : TwoRoundTr .t₀ .b .t₀

/-- Finite 5-state system witnessing genuine 2-round partition refinement (`P₀ > P₁ > P₂ = P₃`)
and nontrivial maximal safe forgetting (`s₀ ≈_U s₁` while `¬ (s₀ ≈_U s₂)`). -/
def twoRoundRefinementSystem :
    LawfulGenerativeSystem TwoRoundState EnabledNotTraceLabel Bool where
  lts := ⟨TwoRoundTr⟩
  endpointProj
    | .s₀ => true
    | .s₁ => true
    | .s₂ => true
    | .t₀ => false
    | .t₁ => false
  endpointIso := ⊥

/-- Helper equivalence identifying only `{s₀, s₁}` in `twoRoundRefinementSystem`. -/
private def s0s1Rel (u v : TwoRoundState) : Prop :=
  u = v ∨ (u = .s₀ ∧ v = .s₁) ∨ (u = .s₁ ∧ v = .s₀)

/-- `{s₀, s₁}` forms a nontrivial endpoint-respecting strong bisimulation. -/
private theorem s0s1Rel_isEndpointRespectingBisimulation :
    twoRoundRefinementSystem.IsEndpointRespectingBisimulation s0s1Rel := by
  refine twoRoundRefinementSystem.isEndpointRespectingBisimulation_iff.mpr ⟨?_, ?_⟩
  · intro u v huv l
    rcases huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun s' h ↦ ⟨s', h, Or.inl rfl⟩, fun t' h ↦ ⟨t', h, Or.inl rfl⟩⟩
    · constructor
      · intro s' h
        cases h
        exact ⟨.t₀, .s1_a_t0, Or.inl rfl⟩
      · intro t' h
        cases h
        exact ⟨.t₀, .s0_a_t0, Or.inl rfl⟩
    · constructor
      · intro s' h
        cases h
        exact ⟨.t₀, .s0_a_t0, Or.inl rfl⟩
      · intro t' h
        cases h
        exact ⟨.t₀, .s1_a_t0, Or.inl rfl⟩
  · intro u v huv
    rcases huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact twoRoundRefinementSystem.endpointEquiv_iff.mpr rfl

/-- Joint non-vacuity witness for Theorems 7.2 and 8.1 and Corollary 7.3: in
`twoRoundRefinementSystem`, `s₀` and `s₂` stay merged in `P_1` and separate at `P_2`, while
`s₀ ≈_U s₁` remains genuinely merged in `≈_U` (strictly between `Eq` and `≡_U`). -/
theorem twoRoundRefinementSystem_refinement_witness :
    partitionEquiv (twoRoundRefinementSystem.refineIter 1) .s₀ .s₂ ∧
      ¬ partitionEquiv (twoRoundRefinementSystem.refineIter 2) .s₀ .s₂ ∧
      twoRoundRefinementSystem.greatestEndpointBisim .s₀ .s₁ ∧
      ¬ twoRoundRefinementSystem.greatestEndpointBisim .s₀ .s₂ := by
  have ht0t1_sep : ¬ partitionEquiv (twoRoundRefinementSystem.refineIter 1) .t₀ .t₁ :=
    (twoRoundRefinementSystem.first_refinement_separates_of_enabled_mismatch
      (s := .t₀) (t := .t₁) (a := .b)
      (twoRoundRefinementSystem.endpointEquiv_iff.mpr rfl)
      (twoRoundRefinementSystem.mem_enabledSet_iff.mpr ⟨.t₀, .t0_b_t0⟩)
      (fun h ↦ by
        obtain ⟨t, htr⟩ := twoRoundRefinementSystem.mem_enabledSet_iff.mp h
        cases htr)).2
  have hs0s2_p1 : partitionEquiv (twoRoundRefinementSystem.refineIter 1) .s₀ .s₂ := by
    rw [twoRoundRefinementSystem.refineIter_succ, twoRoundRefinementSystem.refineIter_zero,
      twoRoundRefinementSystem.partitionEquiv_refineStep_iff,
      twoRoundRefinementSystem.partitionEquiv_endpointPartition]
    refine ⟨twoRoundRefinementSystem.endpointEquiv_iff.mpr rfl, fun l ↦ ?_⟩
    ext B
    rw [twoRoundRefinementSystem.mem_postBlocks_iff, twoRoundRefinementSystem.mem_postBlocks_iff]
    cases l
    · constructor
      · rintro ⟨hB, t, htB, htr⟩
        cases htr
        have ht1 : TwoRoundState.t₁ ∈ B := by
          rw [eq_partitionBlock_of_mem hB htB, mem_partitionBlock_iff,
            twoRoundRefinementSystem.partitionEquiv_endpointPartition]
          exact twoRoundRefinementSystem.endpointEquiv_iff.mpr rfl
        exact ⟨hB, .t₁, ht1, .s2_a_t1⟩
      · rintro ⟨hB, t, htB, htr⟩
        cases htr
        have ht0 : TwoRoundState.t₀ ∈ B := by
          rw [eq_partitionBlock_of_mem hB htB, mem_partitionBlock_iff,
            twoRoundRefinementSystem.partitionEquiv_endpointPartition]
          exact twoRoundRefinementSystem.endpointEquiv_iff.mpr rfl
        exact ⟨hB, .t₀, ht0, .s0_a_t0⟩
    · constructor <;> (rintro ⟨_, _, _, htr⟩; cases htr)
  have hs0s2_not_p2 : ¬ partitionEquiv (twoRoundRefinementSystem.refineIter 2) .s₀ .s₂ := by
    intro h2
    rw [twoRoundRefinementSystem.refineIter_succ,
      twoRoundRefinementSystem.partitionEquiv_refineStep_iff] at h2
    have hpost := h2.2 .a
    let P1 := twoRoundRefinementSystem.refineIter 1
    have hmem : partitionBlock P1 .t₀ ∈ twoRoundRefinementSystem.postBlocks P1 .a .s₂ := by
      rw [← hpost]
      exact twoRoundRefinementSystem.mem_postBlocks_iff.mpr
        ⟨partitionBlock_mem P1 .t₀, .t₀, mem_partitionBlock_self P1 .t₀, .s0_a_t0⟩
    obtain ⟨_, t, htB, htr⟩ := twoRoundRefinementSystem.mem_postBlocks_iff.mp hmem
    cases htr
    exact ht0t1_sep ((partitionEquiv P1).symm' (mem_partitionBlock_iff.mp htB))
  have hs0s1_bisim : twoRoundRefinementSystem.greatestEndpointBisim .s₀ .s₁ :=
    twoRoundRefinementSystem.greatestEndpointBisim_iff.mpr
      (twoRoundRefinementSystem.le_greatestEndpointBisimRel
        s0s1Rel_isEndpointRespectingBisimulation .s₀ .s₁ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hs0s2_not_bisim : ¬ twoRoundRefinementSystem.greatestEndpointBisim .s₀ .s₂ := by
    intro hbis
    exact hs0s2_not_p2
      (twoRoundRefinementSystem.le_partitionEquiv_refineIter_of_isEndpointRespectingBisimulation
        twoRoundRefinementSystem.greatestEndpointBisimRel_isEndpointRespectingBisimulation 2
        .s₀ .s₂ (twoRoundRefinementSystem.greatestEndpointBisim_iff.mp hbis))
  exact ⟨hs0s2_p1, hs0s2_not_p2, hs0s1_bisim, hs0s2_not_bisim⟩

end Papers.arxiv_2608_06386
