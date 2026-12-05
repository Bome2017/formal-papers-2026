module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Graph.Tree

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Bonsai Independent Graph Partition Sampling

This module defines the foundational objects for the formalization of Clelland and Tapp
(`arXiv:2603.18347`), Sections 2–4 and Appendix A:

- vertex populations (`regionPop`, `idealPop`, `popDev`),
- connected graph partitions and district plans (`IsConnectedPartition`, `IsBalancedPlan`,
  `IsStrictBalancedPlan`, `IsExactPlan`),
- finite sets and counts of spanning trees of simple graphs and induced subgraphs
  (`spanningTrees`, `spanningTreeCount`, `inducedSpanningTreeCount`, `spanningTreeWeight`),
- quotient multigraphs `G / P` built on Mathlib's `Graph` (`quotientMultigraph`,
  `interEdges`, `interEdgeCount`, `quotientSpanningTrees`, `quotientSpanningTreeCount`).

## Main definitions

* `Papers.arxiv_2603_18347.regionPop`, `Papers.arxiv_2603_18347.idealPop`,
  `Papers.arxiv_2603_18347.popDev`
* `Papers.arxiv_2603_18347.IsConnectedPartition`, `Papers.arxiv_2603_18347.IsBalancedPlan`,
  `Papers.arxiv_2603_18347.IsStrictBalancedPlan`, `Papers.arxiv_2603_18347.IsExactPlan`
* `Papers.arxiv_2603_18347.spanningTrees`, `Papers.arxiv_2603_18347.spanningTreeCount`,
  `Papers.arxiv_2603_18347.inducedSpanningTreeCount`,
  `Papers.arxiv_2603_18347.spanningTreeWeight`
* `Papers.arxiv_2603_18347.quotientMultigraph`, `Papers.arxiv_2603_18347.interEdges`,
  `Papers.arxiv_2603_18347.interEdgeCount`, `Papers.arxiv_2603_18347.quotientSpanningTrees`,
  `Papers.arxiv_2603_18347.quotientSpanningTreeCount`
-/

public section

namespace Papers.arxiv_2603_18347

open scoped Graph

/-! ### Populations and Balance Conditions -/

section Populations

variable {V : Type*}

/-- Total population `pop(S) = ∑ v ∈ S, pop v` of a finite vertex subset `S`. -/
noncomputable def regionPop (pop : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, pop v

/-- Ideal district population `I = pop(G) / k` for partitioning a finite graph into `k`
districts (Section 2). -/
noncomputable def idealPop [Fintype V] (pop : V → ℝ) (k : ℕ) : ℝ :=
  (∑ v : V, pop v) / k

/-- Relative population deviation `δ = |pop(H) - m * I| / I` of a subgraph `H` intended for
`m` districts (Equation `define-delta`, Section 4.2). -/
noncomputable def popDev (pop : V → ℝ) (I : ℝ) (H : Finset V) (m : ℕ) : ℝ :=
  |regionPop pop H - (m : ℝ) * I| / I

@[simp]
theorem regionPop_empty (pop : V → ℝ) : regionPop pop ∅ = 0 := by
  simp [regionPop]

@[simp]
theorem regionPop_singleton (pop : V → ℝ) (v : V) : regionPop pop {v} = pop v := by
  simp [regionPop]

/-- Population is additive on disjoint finite vertex sets. -/
theorem regionPop_union_of_disjoint [DecidableEq V] (pop : V → ℝ) {S T : Finset V}
    (h : Disjoint S T) : regionPop pop (S ∪ T) = regionPop pop S + regionPop pop T :=
  Finset.sum_union h

/-- Population is additive over a pairwise-disjoint family of vertex subsets. -/
theorem regionPop_biUnion [DecidableEq V] {ι : Type*} (pop : V → ℝ) (s : Finset ι)
    (f : ι → Finset V) (h : (s : Set ι).PairwiseDisjoint f) :
    regionPop pop (s.biUnion f) = ∑ i ∈ s, regionPop pop (f i) :=
  Finset.sum_biUnion h

/-- Every nonempty vertex subset has strictly positive population when node populations are
positive. -/
theorem regionPop_pos {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) {S : Finset V} (hS : S.Nonempty) :
    0 < regionPop pop S :=
  Finset.sum_pos (fun v _ ↦ hpop v) hS

/-- Every vertex subset has nonnegative population when node populations are positive. -/
theorem regionPop_nonneg {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) (S : Finset V) :
    0 ≤ regionPop pop S :=
  Finset.sum_nonneg fun v _ ↦ (hpop v).le

/-- Strict monotonicity of population under strict subset inclusion when node populations are
positive. -/
theorem regionPop_lt_of_ssubset {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {S T : Finset V} (hST : S ⊂ T) : regionPop pop S < regionPop pop T := by
  classical
  have hsub : S ⊆ T := hST.subset
  obtain ⟨v, hvT, hvS⟩ := Finset.exists_of_ssubset hST
  have hsplit : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hne : (T \ S).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvS⟩⟩
  rw [hsplit, regionPop_union_of_disjoint pop hdisj]
  linarith [regionPop_pos hpop hne]

/-- Total population of the whole graph equals `k * idealPop pop k` when `k ≠ 0`. -/
theorem mul_idealPop_eq_total [Fintype V] (pop : V → ℝ) {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) * idealPop pop k = regionPop pop Finset.univ := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp [idealPop, regionPop, mul_div_cancel₀ _ hk']

/-- The ideal population is strictly positive when `V` is nonempty, `k ≥ 1`, and node
populations are positive. -/
theorem idealPop_pos [Fintype V] [Nonempty V] {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) {k : ℕ}
    (hk : 0 < k) : 0 < idealPop pop k := by
  unfold idealPop
  exact div_pos (regionPop_pos hpop Finset.univ_nonempty) (Nat.cast_pos.mpr hk)

/-- The relative population deviation is nonnegative whenever `0 < I`. -/
theorem popDev_nonneg {pop : V → ℝ} {I : ℝ} (hI : 0 < I) (H : Finset V) (m : ℕ) :
    0 ≤ popDev pop I H m :=
  div_nonneg (abs_nonneg _) hI.le

/-- `popDev pop I H m ≤ t` is equivalent to `|pop(H) - m * I| ≤ t * I` when `0 < I`. -/
theorem popDev_le_iff {pop : V → ℝ} {I : ℝ} (hI : 0 < I) (H : Finset V) (m : ℕ) (t : ℝ) :
    popDev pop I H m ≤ t ↔ |regionPop pop H - (m : ℝ) * I| ≤ t * I :=
  div_le_iff₀ hI

end Populations

/-! ### Connected Partitions and District Plans -/

section DistrictPlans

variable {V : Type*}

/-- `P` is a connected partition of the vertex subset `U` in `G` if its parts are nonempty,
pairwise disjoint, cover `U`, and each induces a connected subgraph of `G`. -/
structure IsConnectedPartition [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (P : Finset (Finset V)) : Prop where
  /-- Every part is nonempty. -/
  nonempty : ∀ D ∈ P, D.Nonempty
  /-- Distinct parts are pairwise disjoint. -/
  pairwiseDisjoint : (P : Set (Finset V)).PairwiseDisjoint id
  /-- The union of all parts equals `U`. -/
  biUnion_eq : P.biUnion id = U
  /-- Each part induces a connected subgraph of `G`. -/
  connected : ∀ D ∈ P, (G.induce (D : Set V)).Connected

/-- A `k`-district plan on `G` with non-strict population tolerance `ε` (`|pop(D) - I| ≤ ε * I`),
unifying exact balance (`ε = 0`) and imperfect balance (`ε > 0`). -/
structure IsBalancedPlan [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (k : ℕ)
    (ε : ℝ) (P : Finset (Finset V)) : Prop extends IsConnectedPartition G Finset.univ P where
  /-- The plan contains exactly `k` districts. -/
  card_eq : P.card = k
  /-- Every district population lies within `ε * I` of the ideal population `I`. -/
  balanced : ∀ D ∈ P, |regionPop pop D - idealPop pop k| ≤ ε * idealPop pop k

/-- A `k`-district plan on `G` satisfying the strict tolerance inequality
`(1 - ε) * I < pop(D) < (1 + ε) * I` of Equation (1) (`E:popdev`). -/
structure IsStrictBalancedPlan [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (k : ℕ) (ε : ℝ) (P : Finset (Finset V)) : Prop extends
    IsConnectedPartition G Finset.univ P where
  /-- The plan contains exactly `k` districts. -/
  card_eq : P.card = k
  /-- Every district satisfies `(1 - ε) * I < pop(D) < (1 + ε) * I`. -/
  strict_balanced : ∀ D ∈ P,
    (1 - ε) * idealPop pop k < regionPop pop D ∧ regionPop pop D < (1 + ε) * idealPop pop k

/-- An exact-balance (`ε = 0`) `k`-district plan on `G`, in which every district has population
equal to the ideal population `I = pop(G) / k`. -/
structure IsExactPlan [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (k : ℕ)
    (P : Finset (Finset V)) : Prop extends IsConnectedPartition G Finset.univ P where
  /-- The plan contains exactly `k` districts. -/
  card_eq : P.card = k
  /-- Every district has population equal to `idealPop pop k`. -/
  exact_pop : ∀ D ∈ P, regionPop pop D = idealPop pop k

/-- Every strictly balanced district plan (Equation `E:popdev`) is balanced with the same
tolerance `ε`. -/
theorem IsStrictBalancedPlan.toIsBalancedPlan [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {k : ℕ} {ε : ℝ} {P : Finset (Finset V)}
    (hP : IsStrictBalancedPlan G pop k ε P) : IsBalancedPlan G pop k ε P where
  toIsConnectedPartition := hP.toIsConnectedPartition
  card_eq := hP.card_eq
  balanced D hD := by
    obtain ⟨hlo, hhi⟩ := hP.strict_balanced D hD
    rw [abs_le]
    constructor <;> linarith

/-- Exact-balance plans coincide with `ε = 0` balanced plans. -/
theorem isExactPlan_iff_isBalancedPlan_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {k : ℕ} {P : Finset (Finset V)} :
    IsExactPlan G pop k P ↔ IsBalancedPlan G pop k 0 P := by
  constructor
  · intro h
    refine ⟨h.toIsConnectedPartition, h.card_eq, fun D hD ↦ ?_⟩
    rw [h.exact_pop D hD, sub_self, abs_zero, zero_mul]
  · intro h
    refine ⟨h.toIsConnectedPartition, h.card_eq, fun D hD ↦ ?_⟩
    have hb := h.balanced D hD
    rw [zero_mul] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

/-- Every vertex in `U` belongs to a unique part of a connected partition `P` of `U`. -/
theorem IsConnectedPartition.existsUnique_mem [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P) {v : V} (hv : v ∈ U) :
    ∃! D ∈ P, v ∈ D := by
  rw [← hP.biUnion_eq, Finset.mem_biUnion] at hv
  obtain ⟨D, hDP, hvD⟩ := hv
  refine ⟨D, ⟨hDP, hvD⟩, ?_⟩
  rintro D' ⟨hD'P, hvD'⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD'P hDP hne) hvD' hvD

/-- Every part of a connected partition of `U` is a subset of `U`. -/
theorem IsConnectedPartition.subset_of_mem [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P) {D : Finset V} (hD : D ∈ P) :
    D ⊆ U := by
  rw [← hP.biUnion_eq]
  exact Finset.subset_biUnion_of_mem id hD

/-- The population of `U` equals the sum of the populations of the parts in a connected partition
`P` of `U`. -/
theorem IsConnectedPartition.regionPop_eq_sum [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P) (pop : V → ℝ) :
    regionPop pop U = ∑ D ∈ P, regionPop pop D := by
  rw [← hP.biUnion_eq, regionPop_biUnion pop P id hP.pairwiseDisjoint]
  rfl

/-- The cardinality of `U` equals the sum of the cardinalities of the parts in a connected
partition `P` of `U`. -/
theorem IsConnectedPartition.card_eq_sum [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P) :
    U.card = ∑ D ∈ P, D.card := by
  rw [← hP.biUnion_eq, Finset.card_biUnion (fun _ hA _ hB hne ↦ hP.pairwiseDisjoint hA hB hne)]
  rfl

/-- The singleton partition `{U}` is a connected partition of `U` whenever `U` induces a
connected subgraph of `G`. -/
theorem isConnectedPartition_singleton [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    (hU : (G.induce (U : Set V)).Connected) : IsConnectedPartition G U {U} where
  nonempty D hD := by
    rw [Finset.mem_singleton.mp hD]
    obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
    exact ⟨v, hv⟩
  pairwiseDisjoint := by
    rw [Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton U id
  biUnion_eq := by simp
  connected D hD := by rwa [Finset.mem_singleton.mp hD]

end DistrictPlans

/-! ### Spanning Trees of Simple Graphs and Induced Subgraphs -/

section SpanningTrees

variable {V : Type*}

/-- The finite set of all spanning trees of a finite simple graph `G`, reusing
`SimpleGraph.IsSpanningTree` from `CslibFrontier`. -/
noncomputable def spanningTrees [Fintype V] (G : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical
  exact (G.edgeFinset.powerset.image
    fun (s : Finset (Sym2 V)) ↦ SimpleGraph.fromEdgeSet (s : Set (Sym2 V))).filter
    fun T ↦ SimpleGraph.IsSpanningTree G T

/-- Membership in `spanningTrees G` is equivalent to `SimpleGraph.IsSpanningTree G T`. -/
@[simp]
theorem mem_spanningTrees [Fintype V] {G T : SimpleGraph V} :
    T ∈ spanningTrees G ↔ SimpleGraph.IsSpanningTree G T := by
  classical
  simp only [spanningTrees, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset,
    and_iff_right_iff_imp]
  intro hT
  refine ⟨T.edgeFinset, ?_, ?_⟩
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hT.1 he
  · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- The number `ST(G)` of spanning trees of a finite simple graph `G`. -/
noncomputable def spanningTreeCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (spanningTrees G).card

/-- `spanningTreeCount G` equals `(spanningTrees G).card`. -/
theorem spanningTreeCount_eq_card [Fintype V] (G : SimpleGraph V) :
    spanningTreeCount G = (spanningTrees G).card := by
  rfl

/-- A finite simple graph has a nonempty set of spanning trees if and only if it is connected. -/
theorem spanningTrees_nonempty_iff [Fintype V] {G : SimpleGraph V} :
    (spanningTrees G).Nonempty ↔ G.Connected := by
  constructor
  · rintro ⟨T, hT⟩
    rw [mem_spanningTrees] at hT
    exact hT.2.connected.mono hT.1
  · intro hG
    obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
    exact ⟨T, mem_spanningTrees.mpr ⟨hle, hT⟩⟩

/-- A connected finite simple graph has strictly positive spanning tree count. -/
theorem spanningTreeCount_pos [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < spanningTreeCount G :=
  Finset.card_pos.mpr (spanningTrees_nonempty_iff.mpr hG)

/-- The finite set of spanning trees of the induced subgraph `G[U]`. -/
noncomputable def inducedSpanningTrees (G : SimpleGraph V) (U : Finset V) :
    Finset (SimpleGraph (U : Set V)) :=
  spanningTrees (G.induce (U : Set V))

/-- Membership in `inducedSpanningTrees G U`. -/
@[simp]
theorem mem_inducedSpanningTrees {G : SimpleGraph V} {U : Finset V} {T : SimpleGraph (U : Set V)} :
    T ∈ inducedSpanningTrees G U ↔ SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T := by
  exact mem_spanningTrees

/-- The number `ST(U)` of spanning trees of the induced subgraph `G[U]`. -/
noncomputable def inducedSpanningTreeCount (G : SimpleGraph V) (U : Finset V) : ℕ :=
  spanningTreeCount (G.induce (U : Set V))

/-- `inducedSpanningTreeCount G U` equals `(inducedSpanningTrees G U).card`. -/
theorem inducedSpanningTreeCount_eq_card (G : SimpleGraph V) (U : Finset V) :
    inducedSpanningTreeCount G U = (inducedSpanningTrees G U).card := by
  rfl

/-- An induced subgraph `G[U]` has strictly positive spanning tree count when connected. -/
theorem inducedSpanningTreeCount_pos {G : SimpleGraph V} {U : Finset V}
    (hU : (G.induce (U : Set V)).Connected) : 0 < inducedSpanningTreeCount G U :=
  spanningTreeCount_pos hU

/-- The spanning-tree weight `∏ D ∈ P, ST(D)` defining the spanning-tree distribution on plans
(Section 2). -/
noncomputable def spanningTreeWeight (G : SimpleGraph V) (P : Finset (Finset V)) : ℕ :=
  ∏ D ∈ P, inducedSpanningTreeCount G D

/-- `spanningTreeWeight G P` equals `∏ D ∈ P, inducedSpanningTreeCount G D`. -/
theorem spanningTreeWeight_eq_prod (G : SimpleGraph V) (P : Finset (Finset V)) :
    spanningTreeWeight G P = ∏ D ∈ P, inducedSpanningTreeCount G D := by
  rfl

/-- Every connected partition has strictly positive spanning-tree weight. -/
theorem spanningTreeWeight_pos [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P) : 0 < spanningTreeWeight G P :=
  Nat.pos_iff_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun D hD ↦ (inducedSpanningTreeCount_pos (hP.connected D hD)).ne'

end SpanningTrees

/-! ### Quotient Multigraphs and Inter-District Edge Counts -/

section QuotientMultigraph

variable {V : Type*}

/-- The set of edges of `G` with one endpoint in `D₁` and the other in `D₂`. -/
noncomputable def interEdges [Fintype V] (G : SimpleGraph V) (D₁ D₂ : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ∃ u ∈ D₁, ∃ v ∈ D₂, e = s(u, v)

/-- Membership in `interEdges G D₁ D₂`. -/
theorem mem_interEdges [Fintype V] {G : SimpleGraph V} {D₁ D₂ : Finset V} {e : Sym2 V} :
    e ∈ interEdges G D₁ D₂ ↔ e ∈ G.edgeSet ∧ ∃ u ∈ D₁, ∃ v ∈ D₂, e = s(u, v) := by
  classical
  simp [interEdges]

/-- Symmetry of `interEdges G D₁ D₂` in its two vertex subsets. -/
theorem interEdges_comm [Fintype V] (G : SimpleGraph V) (D₁ D₂ : Finset V) :
    interEdges G D₁ D₂ = interEdges G D₂ D₁ := by
  ext e
  simp only [mem_interEdges]
  constructor <;> rintro ⟨he, u, hu, v, hv, rfl⟩
  · exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
  · exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩

/-- The number `e_{D₁, D₂}` of edges of `G` connecting `D₁` to `D₂` (Appendix A). -/
noncomputable def interEdgeCount [Fintype V] (G : SimpleGraph V) (D₁ D₂ : Finset V) : ℕ :=
  (interEdges G D₁ D₂).card

/-- `interEdgeCount G D₁ D₂` equals `(interEdges G D₁ D₂).card`. -/
theorem interEdgeCount_eq_card [Fintype V] (G : SimpleGraph V) (D₁ D₂ : Finset V) :
    interEdgeCount G D₁ D₂ = (interEdges G D₁ D₂).card := by
  rfl

/-- Symmetry of `interEdgeCount`. -/
theorem interEdgeCount_comm [Fintype V] (G : SimpleGraph V) (D₁ D₂ : Finset V) :
    interEdgeCount G D₁ D₂ = interEdgeCount G D₂ D₁ := by
  simp [interEdgeCount, interEdges_comm]

/-- The quotient multigraph `G / P` obtained from `G` by identifying all vertices within each
part `D ∈ P` and retaining all edges of `G` connecting distinct parts of `P`, represented as a
Mathlib `Graph (Finset V) (Sym2 V)`. -/
def quotientMultigraph (G : SimpleGraph V) (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) : Graph (Finset V) (Sym2 V) where
  vertexSet := (P : Set (Finset V))
  IsLink e D₁ D₂ :=
    D₁ ∈ P ∧ D₂ ∈ P ∧ D₁ ≠ D₂ ∧ e ∈ G.edgeSet ∧ ∃ u ∈ D₁, ∃ v ∈ D₂, e = s(u, v)
  isLink_symm e _ :=
    ⟨fun _ _ ⟨h1, h2, hne, he, u, hu, v, hv, heq⟩ ↦
      ⟨h2, h1, hne.symm, he, v, hv, u, hu, heq.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink e D₁ D₂ D₃ D₄ h₁ h₂ := by
    obtain ⟨h1P, _, _, _, u, hu, v, hv, heq₁⟩ := h₁
    obtain ⟨h3P, h4P, _, _, u', hu', v', hv', heq₂⟩ := h₂
    have hsym : s(u, v) = s(u', v') := heq₁.symm.trans heq₂
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj h1P h3P hne) hu hu'
    · right
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj h1P h4P hne) hu hv'
  left_mem_of_isLink _ _ _ h := h.1

@[simp]
theorem quotientMultigraph_vertexSet (G : SimpleGraph V) (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    V(quotientMultigraph G P hdisj) = (P : Set (Finset V)) := by
  rfl

/-- Characterization of incidence links in `quotientMultigraph G P hdisj`. -/
theorem quotientMultigraph_isLink_iff {G : SimpleGraph V} {P : Finset (Finset V)}
    {hdisj : (P : Set (Finset V)).PairwiseDisjoint id} {e : Sym2 V} {D₁ D₂ : Finset V} :
    (quotientMultigraph G P hdisj).IsLink e D₁ D₂ ↔
      D₁ ∈ P ∧ D₂ ∈ P ∧ D₁ ≠ D₂ ∧ e ∈ G.edgeSet ∧ ∃ u ∈ D₁, ∃ v ∈ D₂, e = s(u, v) := by
  rfl

/-- Every edge of `quotientMultigraph G P hdisj` is an edge of `G`. -/
theorem quotientMultigraph_edgeSet_subset {G : SimpleGraph V} {P : Finset (Finset V)}
    {hdisj : (P : Set (Finset V)).PairwiseDisjoint id} :
    E(quotientMultigraph G P hdisj) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨_, _, _, _, _, heG, _⟩ := (quotientMultigraph G P hdisj).exists_isLink_of_mem_edgeSet he
  exact heG

/-- The quotient multigraph has no loops. -/
theorem quotientMultigraph_loopless (G : SimpleGraph V) (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    (quotientMultigraph G P hdisj).Loopless :=
  ⟨fun _ _ h ↦ h.2.2.1 rfl⟩

/-- The finite set of all spanning trees of `quotientMultigraph G P hdisj`, reusing
`Graph.IsSpanningTree` from `PaperLib.Combinatorics.Graph.Tree`. -/
noncomputable def quotientSpanningTrees [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    Finset (Graph (Finset V) (Sym2 V)) := by
  classical
  let M := quotientMultigraph G P hdisj
  exact (G.edgeFinset.powerset.image
    fun (s : Finset (Sym2 V)) ↦ M.restrict (s : Set (Sym2 V))).filter
    fun Q ↦ Q.IsSpanningTree M

/-- Membership in `quotientSpanningTrees` is equivalent to `Graph.IsSpanningTree`. -/
@[simp]
theorem mem_quotientSpanningTrees [Fintype V] {G : SimpleGraph V} {P : Finset (Finset V)}
    {hdisj : (P : Set (Finset V)).PairwiseDisjoint id} {Q : Graph (Finset V) (Sym2 V)} :
    Q ∈ quotientSpanningTrees G P hdisj ↔ Q.IsSpanningTree (quotientMultigraph G P hdisj) := by
  classical
  simp only [quotientSpanningTrees, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset,
    and_iff_right_iff_imp]
  intro hQ
  have hEsub : E(Q) ⊆ G.edgeSet := hQ.le.edgeSet_mono.trans quotientMultigraph_edgeSet_subset
  refine ⟨E(Q).toFinset, ?_, ?_⟩
  · intro e he
    rw [Set.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact hEsub he
  · rw [Set.coe_toFinset]
    refine Graph.ext (by simp [hQ.vertexSet_eq]) fun e D₁ D₂ ↦ ?_
    simp only [Graph.restrict_isLink]
    constructor
    · rintro ⟨heQ, hlink⟩
      exact (hQ.le.isLink_iff heQ).mpr hlink
    · intro hlink
      exact ⟨hlink.edge_mem, hlink.mono hQ.le⟩

/-- The number `ST(G / P)` (also denoted `C(A)` in Appendix A) of spanning trees of the quotient
multigraph `G / P`. -/
noncomputable def quotientSpanningTreeCount [Fintype V] (G : SimpleGraph V)
    (P : Finset (Finset V)) (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) : ℕ :=
  (quotientSpanningTrees G P hdisj).card

/-- `quotientSpanningTreeCount` equals `(quotientSpanningTrees G P hdisj).card`. -/
theorem quotientSpanningTreeCount_eq_card [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    quotientSpanningTreeCount G P hdisj = (quotientSpanningTrees G P hdisj).card := by
  rfl

/-- `quotientSpanningTreeCount` does not depend on the proof `hdisj` (proof irrelevance). -/
theorem quotientSpanningTreeCount_congr [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V))
    (h₁ h₂ : (P : Set (Finset V)).PairwiseDisjoint id) :
    quotientSpanningTreeCount G P h₁ = quotientSpanningTreeCount G P h₂ :=
  rfl

/-- Every spanning tree `Q` of `quotientMultigraph G P hdisj` is uniquely determined by its edge
set `E(Q)`. -/
theorem eq_of_isSpanningTree_quotient_edgeSet_eq {G : SimpleGraph V} {P : Finset (Finset V)}
    {hdisj : (P : Set (Finset V)).PairwiseDisjoint id} {Q₁ Q₂ : Graph (Finset V) (Sym2 V)}
    (h₁ : Q₁.IsSpanningTree (quotientMultigraph G P hdisj))
    (h₂ : Q₂.IsSpanningTree (quotientMultigraph G P hdisj))
    (hE : E(Q₁) = E(Q₂)) : Q₁ = Q₂ :=
  (Graph.Compatible.of_le_le h₁.le h₂.le).ext (h₁.vertexSet_eq.trans h₂.vertexSet_eq.symm) hE

/-- When `U` induces a connected subgraph of `G` and `P` is a connected partition of `U`, the
quotient multigraph `G / P` is connected. -/
theorem quotientMultigraph_connected [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hU : (G.induce (U : Set V)).Connected)
    (hP : IsConnectedPartition G U P) :
    (quotientMultigraph G P hP.pairwiseDisjoint).Connected := by
  set M := quotientMultigraph G P hP.pairwiseDisjoint
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨⟨v₀, hv₀⟩⟩ := hU.nonempty
  obtain ⟨D₀, ⟨hD₀P, _⟩, _⟩ := hP.existsUnique_mem hv₀
  refine ⟨⟨D₀, hD₀P⟩, fun A B hA hB ↦ ?_⟩
  obtain ⟨a, haA⟩ := hP.nonempty A hA
  obtain ⟨b, hbB⟩ := hP.nonempty B hB
  have haU : a ∈ U := hP.subset_of_mem hA haA
  have hbU : b ∈ U := hP.subset_of_mem hB hbB
  obtain ⟨w⟩ := hU ⟨a, haU⟩ ⟨b, hbU⟩
  suffices ∀ {x y : (U : Set V)} (p : (G.induce (U : Set V)).Walk x y)
      {Dx Dy : Finset V}, Dx ∈ P → Dy ∈ P → x.1 ∈ Dx → y.1 ∈ Dy → M.Reachable Dx Dy from
    this w hA hB haA hbB
  intro x y p
  induction p with
  | @nil u =>
    intro Dx Dy hDx hDy hx hy
    have hEq : Dx = Dy := by
      obtain ⟨D, _, huniq⟩ := hP.existsUnique_mem u.2
      exact (huniq Dx ⟨hDx, hx⟩).trans (huniq Dy ⟨hDy, hy⟩).symm
    subst hEq
    exact Graph.Reachable.refl hDx
  | @cons x z y hxz tail ih =>
    intro Dx Dy hDx hDy hx hy
    obtain ⟨Dz, ⟨hDz, hz⟩, _⟩ := hP.existsUnique_mem z.2
    have hstep : M.Reachable Dx Dz := by
      by_cases hEq : Dx = Dz
      · subst hEq; exact Graph.Reachable.refl hDx
      · exact Graph.IsLink.reachable (e := s(x.1, z.1))
          ⟨hDx, hDz, hEq, hxz, x.1, hx, z.1, hz, rfl⟩
    exact hstep.trans (ih hDz hDy hz hy)

/-- When `G[U]` is connected and `P` is a connected partition of `U`, the quotient multigraph
`G / P` has at least one spanning tree. -/
theorem quotientSpanningTreeCount_pos [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {P : Finset (Finset V)} (hU : (G.induce (U : Set V)).Connected)
    (hP : IsConnectedPartition G U P) :
    0 < quotientSpanningTreeCount G P hP.pairwiseDisjoint := by
  obtain ⟨Q, hQ⟩ := (quotientMultigraph_connected hU hP).exists_isSpanningTree
  exact Finset.card_pos.mpr ⟨Q, mem_quotientSpanningTrees.mpr hQ⟩

end QuotientMultigraph

end Papers.arxiv_2603_18347
