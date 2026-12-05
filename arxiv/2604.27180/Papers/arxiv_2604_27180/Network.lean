module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thuy Anh Nguyen, Harsha Nagarajan,
   Robert Ferrando, Russell Bent, David Fobes, "Efficient Graph Partitioning under Resource
   Constraints: A Cutting-Plane Framework for Distribution Grids", arXiv:2604.27180,
   https://arxiv.org/abs/2604.27180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Network Model and Block-Quotient Equivalence

This module formalizes the switching-network model, node-role partition, optimization decision
vector, and connected-component block-quotient equivalence for the distribution-grid partitioning
framework of Nguyen, Nagarajan, Ferrando, Bent, and Fobes (`arXiv:2604.27180`).

## Main declarations

* `Papers.«arxiv-2604.27180».NodeRole`: trichotomy of vertices into providers, consumers, and
  intermediaries.
* `Papers.«arxiv-2604.27180».SwitchNetwork`: data carrier for the network graph, controllable
  switches, base-block map, edge reference orientation, node roles, demands, generation limits,
  line flow capacities, and leader limit `kappa`.
* `Papers.«arxiv-2604.27180».IsSwitchNetwork`: structural axioms ensuring switches lie in the
  graph, non-switch edges stay within base blocks, base blocks are internally connected when all
  switches are open, edge orientations match their endpoints, provider generation bounds are
  ordered, capacities are nonnegative, and `1 ≤ kappa`.
* `Papers.«arxiv-2604.27180».GridDecision`: decision vector `(zSw, zBl, zLdr, rGen, rFlow)` for
  the optimal network partitioning problem.
* `Papers.«arxiv-2604.27180».SwitchNetwork.activeGraph` and
  `Papers.«arxiv-2604.27180».SwitchNetwork.blockSwitchGraph`: the active topology on vertices and
  the induced quotient switch graph on base blocks, together with
  `activeGraph_reachable_iff_blockSwitchGraph_reachable` and
  `connectedComponentEquivBlockSwitchGraph`.
* `Papers.«arxiv-2604.27180».SwitchNetwork.blockNetOutflow`: net resource outflow from each base
  block and its conservation identity `sum_blockNetOutflow_eq_zero`.

## Source correspondence

* Section 2 (Network Model): `NodeRole`, `SwitchNetwork`, `IsSwitchNetwork`, `fixedEdges`,
  `blockNodes`, `providers`, `consumers`, `intermediaries`, `blockProviders`, `blockConsumers`,
  `blockIntermediaries`, `incidentSwitches`, `activeEdges`, `activeGraph`, `blockSwitchGraph`,
  `activeGraph_reachable_iff_blockSwitchGraph_reachable`,
  `connectedComponentEquivBlockSwitchGraph`, and `activeLeaders`.
* Section 3 (Optimal Network Partitioning Problem) and Section 4 (Resource Balance):
  `GridDecision` and `blockNetOutflow`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27180

/-- Operational role of a vertex in the switching network. -/
inductive NodeRole : Type
  /-- Resource provider node supplying resources and eligible for leader designation. -/
  | provider
  /-- Resource consumer node with demand. -/
  | consumer
  /-- Intermediary routing node without generation or consumer demand. -/
  | intermediary
  deriving DecidableEq

/-- Data specifying a switching network with base blocks, controllable edges, node roles,
resource bounds, and per-component leader cap. -/
@[ext]
structure SwitchNetwork (V B : Type*) where
  /-- Underlying simple graph of all fixed and controllable links. -/
  graph : SimpleGraph V
  /-- Set of controllable edges (switches). -/
  switches : Finset (Sym2 V)
  /-- Assignment of each vertex to its base block. -/
  blockOf : V → B
  /-- Reference orientation `(i, j)` assigned to each edge for signed resource flows. -/
  edgeDir : Sym2 V → V × V
  /-- Partition of vertices into providers, consumers, and intermediaries. -/
  role : V → NodeRole
  /-- Consumer resource demand at each vertex. -/
  demand : V → ℝ
  /-- Minimum resource generation bound at each provider vertex. -/
  genMin : V → ℝ
  /-- Maximum resource generation bound at each provider vertex. -/
  genMax : V → ℝ
  /-- Maximum resource flow capacity on each edge. -/
  flowMax : Sym2 V → ℝ
  /-- Maximum number of active leaders permitted in an active connected component. -/
  kappa : ℕ

/-- Structural axioms making `N : SwitchNetwork V B` a well-formed switching network. -/
class IsSwitchNetwork {V B : Type*} (N : SwitchNetwork V B) : Prop where
  /-- Every controllable edge belongs to the edge set of `N.graph`. -/
  switches_subset : (N.switches : Set (Sym2 V)) ⊆ N.graph.edgeSet
  /-- Every non-switch edge connects two vertices in the same base block. -/
  fixed_within_block :
    ∀ ⦃u v : V⦄, N.graph.Adj u v → s(u, v) ∉ N.switches → N.blockOf u = N.blockOf v
  /-- Each base block is nonempty and connected in `N.graph` with all switches deleted. -/
  block_connected :
    ∀ ℓ : B, ∃ u : V, N.blockOf u = ℓ ∧ ∀ v : V, N.blockOf v = ℓ →
      (N.graph.deleteEdges (N.switches : Set (Sym2 V))).Reachable u v
  /-- The reference orientation of any graph edge recovers that unordered edge. -/
  edgeDir_mk : ∀ {e : Sym2 V}, e ∈ N.graph.edgeSet → s((N.edgeDir e).1, (N.edgeDir e).2) = e
  /-- Minimum generation does not exceed maximum generation at any provider vertex. -/
  genMin_le_genMax : ∀ g : V, N.role g = .provider → N.genMin g ≤ N.genMax g
  /-- Flow capacity is nonnegative on every unordered pair. -/
  flowMax_nonneg : ∀ e : Sym2 V, 0 ≤ N.flowMax e
  /-- The per-component leader cap is at least one. -/
  one_le_kappa : 1 ≤ N.kappa

/-- Core decision vector `(zSw, zBl, zLdr, rGen, rFlow)` for the optimal network partitioning
problem. -/
@[ext]
structure GridDecision (V B : Type*) where
  /-- Switch activation indicator (`1` if closed/active, `0` if open). -/
  zSw : Sym2 V → ℝ
  /-- Base-block activation indicator (`1` if active, `0` otherwise). -/
  zBl : B → ℝ
  /-- Leader designation indicator at provider vertices (`1` if leader, `0` otherwise). -/
  zLdr : V → ℝ
  /-- Resource generation level at each vertex. -/
  rGen : V → ℝ
  /-- Directed resource flow along the reference orientation of each edge. -/
  rFlow : Sym2 V → ℝ

namespace SwitchNetwork

variable {V B : Type*}

/-! ### Fixed edges and base-block partitions -/

/-- Non-controllable (fixed) edges of the network graph. -/
def fixedEdges (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V] :
    Finset (Sym2 V) :=
  N.graph.edgeFinset \ N.switches

/-- Definitional unfolding lemma for `SwitchNetwork.fixedEdges`. -/
theorem fixedEdges_def (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V] :
    N.fixedEdges = N.graph.edgeFinset \ N.switches :=
  rfl

/-- Membership characterization for `SwitchNetwork.fixedEdges`. -/
@[simp, grind =]
theorem mem_fixedEdges_iff (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    {e : Sym2 V} :
    e ∈ N.fixedEdges ↔ e ∈ N.graph.edgeSet ∧ e ∉ N.switches := by
  simp [fixedEdges]

/-- Finset of vertices belonging to base block `ℓ`. -/
def blockNodes (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) : Finset V :=
  Finset.univ.filter (fun v ↦ N.blockOf v = ℓ)

/-- Definitional unfolding lemma for `SwitchNetwork.blockNodes`. -/
theorem blockNodes_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) :
    N.blockNodes ℓ = Finset.univ.filter (fun v ↦ N.blockOf v = ℓ) :=
  rfl

/-- Membership characterization for `SwitchNetwork.blockNodes`. -/
@[simp, grind =]
theorem mem_blockNodes_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] {ℓ : B} {v : V} :
    v ∈ N.blockNodes ℓ ↔ N.blockOf v = ℓ := by
  simp [blockNodes]

/-- Base-block vertex sets are pairwise disjoint across distinct blocks. -/
theorem blockNodes_pairwise_disjoint (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] :
    (Set.univ : Set B).PairwiseDisjoint N.blockNodes := by
  intro ℓ₁ _ ℓ₂ _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockNodes_iff] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- The union of `N.blockNodes ℓ` over all base blocks `ℓ` covers all vertices. -/
theorem biUnion_blockNodes_eq_univ (N : SwitchNetwork V B) [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] :
    (Finset.univ : Finset B).biUnion N.blockNodes = Finset.univ := by
  ext v
  simp

/-! ### Global and per-block node-role partitions -/

/-- Finset of resource provider vertices. -/
def providers (N : SwitchNetwork V B) [Fintype V] : Finset V :=
  Finset.univ.filter (fun v ↦ N.role v = .provider)

/-- Definitional unfolding lemma for `SwitchNetwork.providers`. -/
theorem providers_def (N : SwitchNetwork V B) [Fintype V] :
    N.providers = Finset.univ.filter (fun v ↦ N.role v = .provider) :=
  rfl

/-- Membership characterization for `SwitchNetwork.providers`. -/
@[simp, grind =]
theorem mem_providers_iff (N : SwitchNetwork V B) [Fintype V] {v : V} :
    v ∈ N.providers ↔ N.role v = .provider := by
  simp [providers]

/-- Finset of resource consumer vertices. -/
def consumers (N : SwitchNetwork V B) [Fintype V] : Finset V :=
  Finset.univ.filter (fun v ↦ N.role v = .consumer)

/-- Definitional unfolding lemma for `SwitchNetwork.consumers`. -/
theorem consumers_def (N : SwitchNetwork V B) [Fintype V] :
    N.consumers = Finset.univ.filter (fun v ↦ N.role v = .consumer) :=
  rfl

/-- Membership characterization for `SwitchNetwork.consumers`. -/
@[simp, grind =]
theorem mem_consumers_iff (N : SwitchNetwork V B) [Fintype V] {v : V} :
    v ∈ N.consumers ↔ N.role v = .consumer := by
  simp [consumers]

/-- Finset of intermediary routing vertices. -/
def intermediaries (N : SwitchNetwork V B) [Fintype V] : Finset V :=
  Finset.univ.filter (fun v ↦ N.role v = .intermediary)

/-- Definitional unfolding lemma for `SwitchNetwork.intermediaries`. -/
theorem intermediaries_def (N : SwitchNetwork V B) [Fintype V] :
    N.intermediaries = Finset.univ.filter (fun v ↦ N.role v = .intermediary) :=
  rfl

/-- Membership characterization for `SwitchNetwork.intermediaries`. -/
@[simp, grind =]
theorem mem_intermediaries_iff (N : SwitchNetwork V B) [Fintype V] {v : V} :
    v ∈ N.intermediaries ↔ N.role v = .intermediary := by
  simp [intermediaries]

/-- Providers and consumers are disjoint. -/
theorem disjoint_providers_consumers (N : SwitchNetwork V B) [Fintype V] :
    Disjoint N.providers N.consumers := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_providers_iff, mem_consumers_iff] at hv₁ hv₂
  simp [hv₁] at hv₂

/-- Providers and intermediaries are disjoint. -/
theorem disjoint_providers_intermediaries (N : SwitchNetwork V B) [Fintype V] :
    Disjoint N.providers N.intermediaries := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_providers_iff, mem_intermediaries_iff] at hv₁ hv₂
  simp [hv₁] at hv₂

/-- Consumers and intermediaries are disjoint. -/
theorem disjoint_consumers_intermediaries (N : SwitchNetwork V B) [Fintype V] :
    Disjoint N.consumers N.intermediaries := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_consumers_iff, mem_intermediaries_iff] at hv₁ hv₂
  simp [hv₁] at hv₂

/-- The providers, consumers, and intermediaries cover all vertices. -/
theorem providers_union_consumers_union_intermediaries (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] :
    N.providers ∪ N.consumers ∪ N.intermediaries = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_providers_iff, mem_consumers_iff, mem_intermediaries_iff,
    Finset.mem_univ, iff_true]
  cases N.role v <;> simp

/-- Finset of resource provider vertices in base block `ℓ`. -/
def blockProviders (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) : Finset V :=
  (N.blockNodes ℓ).filter (fun v ↦ N.role v = .provider)

/-- Definitional unfolding lemma for `SwitchNetwork.blockProviders`. -/
theorem blockProviders_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) :
    N.blockProviders ℓ = (N.blockNodes ℓ).filter (fun v ↦ N.role v = .provider) :=
  rfl

/-- Membership characterization for `SwitchNetwork.blockProviders`. -/
@[simp, grind =]
theorem mem_blockProviders_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    {ℓ : B} {v : V} :
    v ∈ N.blockProviders ℓ ↔ N.blockOf v = ℓ ∧ N.role v = .provider := by
  simp [blockProviders]

/-- Finset of resource consumer vertices in base block `ℓ`. -/
def blockConsumers (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) : Finset V :=
  (N.blockNodes ℓ).filter (fun v ↦ N.role v = .consumer)

/-- Definitional unfolding lemma for `SwitchNetwork.blockConsumers`. -/
theorem blockConsumers_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) :
    N.blockConsumers ℓ = (N.blockNodes ℓ).filter (fun v ↦ N.role v = .consumer) :=
  rfl

/-- Membership characterization for `SwitchNetwork.blockConsumers`. -/
@[simp, grind =]
theorem mem_blockConsumers_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    {ℓ : B} {v : V} :
    v ∈ N.blockConsumers ℓ ↔ N.blockOf v = ℓ ∧ N.role v = .consumer := by
  simp [blockConsumers]

/-- Finset of intermediary routing vertices in base block `ℓ`. -/
def blockIntermediaries (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) :
    Finset V :=
  (N.blockNodes ℓ).filter (fun v ↦ N.role v = .intermediary)

/-- Definitional unfolding lemma for `SwitchNetwork.blockIntermediaries`. -/
theorem blockIntermediaries_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] (ℓ : B) :
    N.blockIntermediaries ℓ = (N.blockNodes ℓ).filter (fun v ↦ N.role v = .intermediary) :=
  rfl

/-- Membership characterization for `SwitchNetwork.blockIntermediaries`. -/
@[simp, grind =]
theorem mem_blockIntermediaries_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    {ℓ : B} {v : V} :
    v ∈ N.blockIntermediaries ℓ ↔ N.blockOf v = ℓ ∧ N.role v = .intermediary := by
  simp [blockIntermediaries]

/-- Providers and consumers within base block `ℓ` are disjoint. -/
theorem disjoint_blockProviders_blockConsumers (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq B] (ℓ : B) :
    Disjoint (N.blockProviders ℓ) (N.blockConsumers ℓ) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockProviders_iff, mem_blockConsumers_iff] at hv₁ hv₂
  simp [hv₁.2] at hv₂

/-- Providers and intermediaries within base block `ℓ` are disjoint. -/
theorem disjoint_blockProviders_blockIntermediaries (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq B] (ℓ : B) :
    Disjoint (N.blockProviders ℓ) (N.blockIntermediaries ℓ) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockProviders_iff, mem_blockIntermediaries_iff] at hv₁ hv₂
  simp [hv₁.2] at hv₂

/-- Consumers and intermediaries within base block `ℓ` are disjoint. -/
theorem disjoint_blockConsumers_blockIntermediaries (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq B] (ℓ : B) :
    Disjoint (N.blockConsumers ℓ) (N.blockIntermediaries ℓ) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockConsumers_iff, mem_blockIntermediaries_iff] at hv₁ hv₂
  simp [hv₁.2] at hv₂

/-- The providers, consumers, and intermediaries of base block `ℓ` cover `N.blockNodes ℓ`. -/
theorem blockProviders_union_blockConsumers_union_blockIntermediaries (N : SwitchNetwork V B)
    [Fintype V] [DecidableEq V] [DecidableEq B] (ℓ : B) :
    N.blockProviders ℓ ∪ N.blockConsumers ℓ ∪ N.blockIntermediaries ℓ = N.blockNodes ℓ := by
  ext v
  simp only [Finset.mem_union, mem_blockProviders_iff, mem_blockConsumers_iff,
    mem_blockIntermediaries_iff, mem_blockNodes_iff]
  cases N.role v <;> simp

/-- Block provider sets are pairwise disjoint across distinct blocks. -/
theorem blockProviders_pairwise_disjoint (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] :
    (Set.univ : Set B).PairwiseDisjoint N.blockProviders := by
  intro ℓ₁ _ ℓ₂ _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockProviders_iff] at hv₁ hv₂
  exact hne (hv₁.1.symm.trans hv₂.1)

/-- The union of `N.blockProviders ℓ` over all base blocks `ℓ` equals `N.providers`. -/
theorem biUnion_blockProviders_eq_providers (N : SwitchNetwork V B) [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] :
    (Finset.univ : Finset B).biUnion N.blockProviders = N.providers := by
  ext v
  simp

/-- Block consumer sets are pairwise disjoint across distinct blocks. -/
theorem blockConsumers_pairwise_disjoint (N : SwitchNetwork V B) [Fintype V] [DecidableEq B] :
    (Set.univ : Set B).PairwiseDisjoint N.blockConsumers := by
  intro ℓ₁ _ ℓ₂ _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockConsumers_iff] at hv₁ hv₂
  exact hne (hv₁.1.symm.trans hv₂.1)

/-- The union of `N.blockConsumers ℓ` over all base blocks `ℓ` equals `N.consumers`. -/
theorem biUnion_blockConsumers_eq_consumers (N : SwitchNetwork V B) [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] :
    (Finset.univ : Finset B).biUnion N.blockConsumers = N.consumers := by
  ext v
  simp

/-- Block intermediary sets are pairwise disjoint across distinct blocks. -/
theorem blockIntermediaries_pairwise_disjoint (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq B] :
    (Set.univ : Set B).PairwiseDisjoint N.blockIntermediaries := by
  intro ℓ₁ _ ℓ₂ _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_blockIntermediaries_iff] at hv₁ hv₂
  exact hne (hv₁.1.symm.trans hv₂.1)

/-- The union of `N.blockIntermediaries ℓ` over all base blocks `ℓ` equals `N.intermediaries`. -/
theorem biUnion_blockIntermediaries_eq_intermediaries (N : SwitchNetwork V B) [Fintype V]
    [Fintype B] [DecidableEq V] [DecidableEq B] :
    (Finset.univ : Finset B).biUnion N.blockIntermediaries = N.intermediaries := by
  ext v
  simp

/-! ### Incident switches, active edges, and induced active graphs -/

/-- Controllable switches incident to at least one vertex in base block `ℓ`. -/
def incidentSwitches (N : SwitchNetwork V B) [DecidableEq B] (ℓ : B) : Finset (Sym2 V) :=
  N.switches.filter (fun e ↦ ℓ ∈ e.map N.blockOf)

/-- Definitional unfolding lemma for `SwitchNetwork.incidentSwitches`. -/
theorem incidentSwitches_def (N : SwitchNetwork V B) [DecidableEq B] (ℓ : B) :
    N.incidentSwitches ℓ = N.switches.filter (fun e ↦ ℓ ∈ e.map N.blockOf) :=
  rfl

/-- Membership characterization for `SwitchNetwork.incidentSwitches`. -/
@[simp, grind =]
theorem mem_incidentSwitches_iff (N : SwitchNetwork V B) [DecidableEq B] {ℓ : B} {e : Sym2 V} :
    e ∈ N.incidentSwitches ℓ ↔ e ∈ N.switches ∧ ∃ u ∈ e, N.blockOf u = ℓ := by
  simp [incidentSwitches]

/-- Finset of active edges under switch decision `zSw`: all fixed edges together with all switches
where `zSw e = 1`. -/
noncomputable def activeEdges (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    (zSw : Sym2 V → ℝ) : Finset (Sym2 V) :=
  N.fixedEdges ∪ N.switches.filter (fun e ↦ zSw e = 1)

/-- Definitional unfolding lemma for `SwitchNetwork.activeEdges`. -/
theorem activeEdges_def (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    (zSw : Sym2 V → ℝ) :
    N.activeEdges zSw = N.fixedEdges ∪ N.switches.filter (fun e ↦ zSw e = 1) :=
  rfl

/-- Membership characterization for `SwitchNetwork.activeEdges`. -/
@[simp, grind =]
theorem mem_activeEdges_iff (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    (zSw : Sym2 V → ℝ) {e : Sym2 V} :
    e ∈ N.activeEdges zSw ↔
      (e ∈ N.graph.edgeSet ∧ e ∉ N.switches) ∨ (e ∈ N.switches ∧ zSw e = 1) := by
  simp [activeEdges]

/-- Under `IsSwitchNetwork N`, every active edge lies in `N.graph.edgeFinset`. -/
theorem activeEdges_subset_edgeFinset (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype N.graph.edgeSet] [DecidableEq V] (zSw : Sym2 V → ℝ) :
    N.activeEdges zSw ⊆ N.graph.edgeFinset := by
  intro e he
  rw [mem_activeEdges_iff] at he
  rw [SimpleGraph.mem_edgeFinset]
  rcases he with ⟨he, _⟩ | ⟨he, _⟩
  · exact he
  · exact IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr he)

/-- Simple graph on `V` obtained by retaining all fixed edges and those switches with
`zSw e = 1`. -/
def activeGraph (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    ((N.graph.edgeSet \ (N.switches : Set (Sym2 V))) ∪ {e | e ∈ N.switches ∧ zSw e = 1})

/-- Definitional unfolding lemma for `SwitchNetwork.activeGraph`. -/
theorem activeGraph_def (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) :
    N.activeGraph zSw = SimpleGraph.fromEdgeSet
      ((N.graph.edgeSet \ (N.switches : Set (Sym2 V))) ∪ {e | e ∈ N.switches ∧ zSw e = 1}) :=
  rfl

/-- Adjacency characterization for `SwitchNetwork.activeGraph`. -/
@[simp, grind =]
theorem activeGraph_adj (N : SwitchNetwork V B) [IsSwitchNetwork N] (zSw : Sym2 V → ℝ)
    {u v : V} :
    (N.activeGraph zSw).Adj u v ↔
      N.graph.Adj u v ∧ (s(u, v) ∉ N.switches ∨ zSw s(u, v) = 1) := by
  rw [activeGraph_def, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe,
    SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨⟨huv, hnot⟩ | ⟨hsw, hz⟩, _⟩
    · exact ⟨huv, Or.inl hnot⟩
    · exact ⟨IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr hsw), Or.inr hz⟩
  · rintro ⟨huv, hcond⟩
    refine ⟨?_, N.graph.ne_of_adj huv⟩
    by_cases hsw : s(u, v) ∈ N.switches
    · rcases hcond with hnot | hz
      · exact (hnot hsw).elim
      · exact Or.inr ⟨hsw, hz⟩
    · exact Or.inl ⟨huv, hsw⟩

/-- Every edge of `N.activeGraph zSw` is an edge of `N.graph`. -/
theorem activeGraph_le_graph (N : SwitchNetwork V B) [IsSwitchNetwork N] (zSw : Sym2 V → ℝ) :
    N.activeGraph zSw ≤ N.graph := by
  intro u v huv
  exact ((N.activeGraph_adj zSw).mp huv).1

/-- Deleting all switches from `N.graph` yields a subgraph of `N.activeGraph zSw`. -/
theorem deleteEdges_switches_le_activeGraph (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) :
    N.graph.deleteEdges (N.switches : Set (Sym2 V)) ≤ N.activeGraph zSw := by
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj] at huv
  rw [activeGraph_def, SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inl ⟨huv.1, huv.2⟩, N.graph.ne_of_adj huv.1⟩

/-- The finite edge set of `N.activeGraph zSw` equals `N.activeEdges zSw`. -/
@[simp]
theorem edgeFinset_activeGraph (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype N.graph.edgeSet] [DecidableEq V] (zSw : Sym2 V → ℝ)
    [Fintype (N.activeGraph zSw).edgeSet] :
    (N.activeGraph zSw).edgeFinset = N.activeEdges zSw := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, activeGraph_adj,
      mem_activeEdges_iff]
    constructor
    · rintro ⟨huv, hcond⟩
      by_cases hsw : s(u, v) ∈ N.switches
      · rcases hcond with hnot | hz
        · exact (hnot hsw).elim
        · exact Or.inr ⟨hsw, hz⟩
      · exact Or.inl ⟨huv, hsw⟩
    · rintro (⟨huv, hnot⟩ | ⟨hsw, hz⟩)
      · exact ⟨huv, Or.inl hnot⟩
      · exact ⟨IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr hsw), Or.inr hz⟩

/-! ### Block quotient switch graph and connected-component equivalence -/

/-- Simple graph on base blocks `B` where two distinct blocks are adjacent when joined by a
closed switch (`zSw s(u, v) = 1`). -/
def blockSwitchGraph (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) : SimpleGraph B where
  Adj ℓ₁ ℓ₂ :=
    ℓ₁ ≠ ℓ₂ ∧ ∃ u v : V, s(u, v) ∈ N.switches ∧ zSw s(u, v) = 1 ∧
      N.blockOf u = ℓ₁ ∧ N.blockOf v = ℓ₂
  symm := ⟨by
    rintro ℓ₁ ℓ₂ ⟨hne, u, v, hsw, hz, hu, hv⟩
    exact ⟨hne.symm, v, u, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap], hv, hu⟩⟩
  loopless := ⟨by rintro _ ⟨hne, _⟩; exact hne rfl⟩

/-- Definitional unfolding lemma for `SwitchNetwork.blockSwitchGraph`. -/
theorem blockSwitchGraph_def (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) :
    N.blockSwitchGraph zSw =
      { Adj := fun ℓ₁ ℓ₂ ↦
          ℓ₁ ≠ ℓ₂ ∧ ∃ u v : V, s(u, v) ∈ N.switches ∧ zSw s(u, v) = 1 ∧
            N.blockOf u = ℓ₁ ∧ N.blockOf v = ℓ₂
        symm := ⟨fun _ _ ⟨hne, u, v, hsw, hz, hu, hv⟩ ↦
          ⟨hne.symm, v, u, Sym2.eq_swap ▸ hsw, Sym2.eq_swap ▸ hz, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization for `SwitchNetwork.blockSwitchGraph`. -/
@[simp, grind =]
theorem blockSwitchGraph_adj (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) {ℓ₁ ℓ₂ : B} :
    (N.blockSwitchGraph zSw).Adj ℓ₁ ℓ₂ ↔
      ℓ₁ ≠ ℓ₂ ∧ ∃ u v : V, s(u, v) ∈ N.switches ∧ zSw s(u, v) = 1 ∧
        N.blockOf u = ℓ₁ ∧ N.blockOf v = ℓ₂ :=
  Iff.rfl

private theorem activeGraph_reachable_of_blockOf_eq (N : SwitchNetwork V B) [IsSwitchNetwork N]
    (zSw : Sym2 V → ℝ) {u v : V} (h : N.blockOf u = N.blockOf v) :
    (N.activeGraph zSw).Reachable u v := by
  obtain ⟨w, _, hw⟩ := IsSwitchNetwork.block_connected (N := N) (N.blockOf u)
  have hwu : (N.graph.deleteEdges (N.switches : Set (Sym2 V))).Reachable w u := hw u rfl
  have hwv : (N.graph.deleteEdges (N.switches : Set (Sym2 V))).Reachable w v := hw v h.symm
  exact (hwu.symm.trans hwv).mono (N.deleteEdges_switches_le_activeGraph zSw)

private theorem activeGraph_reachable_of_blockSwitchGraph_walk (N : SwitchNetwork V B)
    [IsSwitchNetwork N] (zSw : Sym2 V → ℝ) :
    ∀ {ℓ₁ ℓ₂ : B}, (N.blockSwitchGraph zSw).Walk ℓ₁ ℓ₂ →
      ∀ {u v : V}, N.blockOf u = ℓ₁ → N.blockOf v = ℓ₂ → (N.activeGraph zSw).Reachable u v
  | _, _, .nil, u, v, hu, hv =>
      N.activeGraph_reachable_of_blockOf_eq zSw (hu.trans hv.symm)
  | _, _, .cons hadj p, u, v, hu, hv => by
      obtain ⟨_, a, b, hsw, hz, ha, hb⟩ := (N.blockSwitchGraph_adj zSw).mp hadj
      have hua : (N.activeGraph zSw).Reachable u a :=
        N.activeGraph_reachable_of_blockOf_eq zSw (hu.trans ha.symm)
      have hab : (N.activeGraph zSw).Adj a b :=
        (N.activeGraph_adj zSw).mpr
          ⟨IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr hsw), Or.inr hz⟩
      have hbv : (N.activeGraph zSw).Reachable b v :=
        N.activeGraph_reachable_of_blockSwitchGraph_walk zSw p hb hv
      exact hua.trans (hab.reachable.trans hbv)

/-- Two vertices are reachable in `N.activeGraph zSw` if and only if their base blocks are
reachable in `N.blockSwitchGraph zSw`. -/
theorem activeGraph_reachable_iff_blockSwitchGraph_reachable (N : SwitchNetwork V B)
    [IsSwitchNetwork N] (zSw : Sym2 V → ℝ) {u v : V} :
    (N.activeGraph zSw).Reachable u v ↔
      (N.blockSwitchGraph zSw).Reachable (N.blockOf u) (N.blockOf v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hbl : N.blockOf x = N.blockOf y
      · rw [hbl]
      · obtain ⟨hG, hcond⟩ := (N.activeGraph_adj zSw).mp hadj
        have hsw : s(x, y) ∈ N.switches := by
          by_contra hnot
          exact hbl (IsSwitchNetwork.fixed_within_block (N := N) hG hnot)
        rcases hcond with hnot | hz
        · exact (hnot hsw).elim
        · exact ((N.blockSwitchGraph_adj zSw).mpr ⟨hbl, x, y, hsw, hz, rfl, rfl⟩).reachable
  · rintro ⟨p⟩
    exact N.activeGraph_reachable_of_blockSwitchGraph_walk zSw p rfl rfl

/-- Bijection between connected components of `N.activeGraph zSw` and connected components of the
block switch graph `N.blockSwitchGraph zSw`. -/
noncomputable def connectedComponentEquivBlockSwitchGraph (N : SwitchNetwork V B)
    [IsSwitchNetwork N] (zSw : Sym2 V → ℝ) :
    (N.activeGraph zSw).ConnectedComponent ≃ (N.blockSwitchGraph zSw).ConnectedComponent where
  toFun :=
    Quot.lift (fun v ↦ (N.blockSwitchGraph zSw).connectedComponentMk (N.blockOf v))
      (fun _ _ huv ↦ by
        exact SimpleGraph.ConnectedComponent.sound
          ((N.activeGraph_reachable_iff_blockSwitchGraph_reachable zSw).mp huv))
  invFun :=
    Quot.lift
      (fun ℓ ↦ (N.activeGraph zSw).connectedComponentMk
        (IsSwitchNetwork.block_connected (N := N) ℓ).choose)
      (fun ℓ₁ ℓ₂ h ↦ by
        apply SimpleGraph.ConnectedComponent.sound
        rw [N.activeGraph_reachable_iff_blockSwitchGraph_reachable zSw,
          (IsSwitchNetwork.block_connected (N := N) ℓ₁).choose_spec.1,
          (IsSwitchNetwork.block_connected (N := N) ℓ₂).choose_spec.1]
        exact h)
  left_inv c := by
    refine c.ind fun v ↦ ?_
    apply SimpleGraph.ConnectedComponent.sound
    rw [N.activeGraph_reachable_iff_blockSwitchGraph_reachable zSw,
      (IsSwitchNetwork.block_connected (N := N) (N.blockOf v)).choose_spec.1]
  right_inv c := by
    refine c.ind fun ℓ ↦ ?_
    apply SimpleGraph.ConnectedComponent.sound
    rw [(IsSwitchNetwork.block_connected (N := N) ℓ).choose_spec.1]

/-- Action of `connectedComponentEquivBlockSwitchGraph` on a vertex component. -/
@[simp, grind =]
theorem connectedComponentEquivBlockSwitchGraph_mk (N : SwitchNetwork V B) [IsSwitchNetwork N]
    (zSw : Sym2 V → ℝ) (v : V) :
    N.connectedComponentEquivBlockSwitchGraph zSw ((N.activeGraph zSw).connectedComponentMk v) =
      (N.blockSwitchGraph zSw).connectedComponentMk (N.blockOf v) :=
  rfl

/-- Action of the inverse of `connectedComponentEquivBlockSwitchGraph` on the component of a
vertex's base block. -/
@[simp, grind =]
theorem connectedComponentEquivBlockSwitchGraph_symm_mk (N : SwitchNetwork V B)
    [IsSwitchNetwork N] (zSw : Sym2 V → ℝ) (v : V) :
    (N.connectedComponentEquivBlockSwitchGraph zSw).symm
        ((N.blockSwitchGraph zSw).connectedComponentMk (N.blockOf v)) =
      (N.activeGraph zSw).connectedComponentMk v := by
  rw [Equiv.symm_apply_eq, connectedComponentEquivBlockSwitchGraph_mk]

/-! ### Active leaders and block net outflow -/

/-- Finset of provider vertices designated as active leaders (`zLdr g = 1`). -/
noncomputable def activeLeaders (N : SwitchNetwork V B) [Fintype V] (zLdr : V → ℝ) : Finset V :=
  N.providers.filter (fun g ↦ zLdr g = 1)

/-- Definitional unfolding lemma for `SwitchNetwork.activeLeaders`. -/
theorem activeLeaders_def (N : SwitchNetwork V B) [Fintype V] (zLdr : V → ℝ) :
    N.activeLeaders zLdr = N.providers.filter (fun g ↦ zLdr g = 1) :=
  rfl

/-- Membership characterization for `SwitchNetwork.activeLeaders`. -/
@[simp, grind =]
theorem mem_activeLeaders_iff (N : SwitchNetwork V B) [Fintype V] (zLdr : V → ℝ) {g : V} :
    g ∈ N.activeLeaders zLdr ↔ N.role g = .provider ∧ zLdr g = 1 := by
  simp [activeLeaders]

/-- Net resource outflow from base block `ℓ` under edge flows `rFlow`, measured relative to the
reference orientation `N.edgeDir`. -/
def blockNetOutflow (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq B]
    (rFlow : Sym2 V → ℝ) (ℓ : B) : ℝ :=
  ∑ e ∈ N.graph.edgeFinset,
    ((if N.blockOf (N.edgeDir e).1 = ℓ then rFlow e else 0) -
      (if N.blockOf (N.edgeDir e).2 = ℓ then rFlow e else 0))

/-- Definitional unfolding lemma for `SwitchNetwork.blockNetOutflow`. -/
theorem blockNetOutflow_def (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq B]
    (rFlow : Sym2 V → ℝ) (ℓ : B) :
    N.blockNetOutflow rFlow ℓ =
      ∑ e ∈ N.graph.edgeFinset,
        ((if N.blockOf (N.edgeDir e).1 = ℓ then rFlow e else 0) -
          (if N.blockOf (N.edgeDir e).2 = ℓ then rFlow e else 0)) :=
  rfl

/-- Total net resource outflow summed across all base blocks vanishes identically. -/
theorem sum_blockNetOutflow_eq_zero (N : SwitchNetwork V B) [Fintype N.graph.edgeSet]
    [Fintype B] [DecidableEq B] (rFlow : Sym2 V → ℝ) :
    ∑ ℓ : B, N.blockNetOutflow rFlow ℓ = 0 := by
  simp_rw [blockNetOutflow_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

end SwitchNetwork

end Papers.arxiv_2604_27180
