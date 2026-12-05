module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2603_00898.Concentration
public import Papers.arxiv_2603_00898.Semisort
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Culled Balanced Partition and Two-Stage Construction (Section 4.1 & 4.3)

This module formalizes Definition 4.1, Stage I iterative culling, Stage II random partitioning,
Lemmas 4.1–4.3, Theorem 4.1, and Section 4.3.3 graph reorganization of Hutton and Melrod,
*High Probability Work Efficient Parallel Algorithms* (`arXiv:2603.00898`,
`main.tex:848-866, 958-1064`):

* **Definition 4.1 (`def:culled-balanced-partition`)**: `@[ext] structure CulledBalancedPartition`
  on canonical Mathlib `SimpleGraph V`, pairing a culled set `C ⊆ V` with a `k`-partition
  `V_1, ..., V_k` of `V \ C` whose induced subgraphs `G[V_i]` each have `O(m / k^2)` edges.
* **Stage I (`cullPhaseStep`, `cullIter`)**: iterative removal of vertices of degree `> τ(H) / 2`
  whenever `Δ(H) > τ(H) := e(H) / (k^4 log n)`.
  - **Lemma 4.1 (`lem:whp-phase-progress`)**: each phase either establishes
    `Δ(H') ≤ e(H') / (k^4 log n)` or halves the edges (`2 e(H') ≤ e(H)`), terminating in at most
    `⌈log₂(m + 1)⌉ + 1 = O(log n)` rounds with `O(m)` total geometric work.
  - **Lemma 4.2 (`lem:whp-culled-per-phase`)**: each phase removes at most `4 k^4 log n` vertices
    (and at most `2 (e(H) - e(H'))` vertices), yielding `|C| = O(k^4 log^2 n)` and `|C| ≤ 2 m`.
* **Stage II (`randomPartitionPMF`)**: independent uniform assignment of `V' = V \ C` into `Fin k`.
  - Exact expectation `E[X_i] = m' / k^2`.
  - **Lemma 4.3 (`lem:whp-fixed-bucket-conc`)**: `Pr[|X_i - E[X_i]| > t] ≤ 2 exp(-t^2 / (Δ' m'))`
    via McDiarmid's inequality (`mcdiarmid_bounded_differences`) and the Handshaking Lemma.
  - **Theorem 4.1 (`thm:Balanced culled partition`)**: Stages I and II produce a
    `CulledBalancedPartition` with `|C| = O(k^4 log^2 n)` and `e(G[V_i]) ≤ 2 m / k^2` in `O(m)`
    work and `O(log^2 n)` depth with probability at least `1 - n^(-γ)`.
* **Graph reorganization (`main.tex:1050-1064`)**: grouping vertices and adjacency lists by
  partition index into internal and cut blocks using Corollary 3.1 (`parallel_counting_sort_whp`).

## Main definitions

* `Papers.arxiv_2603_00898.inducedEdgeFinset`, `inducedEdgeCount`, `inducedDegree`,
  `inducedMaxDegree`, `cutEdgeFinset`.
* `Papers.arxiv_2603_00898.CulledBalancedPartition` (`def:culled-balanced-partition`).
* `Papers.arxiv_2603_00898.cullPhaseStep`, `cullIter`, `cullIterWork`.
* `Papers.arxiv_2603_00898.randomPartitionPMF`, `bucketEdgeCount`.

## Main results

* `Papers.arxiv_2603_00898.cull_phase_progress` (`lem:whp-phase-progress`).
* `Papers.arxiv_2603_00898.cull_phase_removed_le` (`lem:whp-culled-per-phase`).
* `Papers.arxiv_2603_00898.cullIter_maxDegree_le`, `cullIter_culled_card_le`,
  `cullIter_work_le`.
* `Papers.arxiv_2603_00898.randomPartition_expect_bucketEdges`.
* `Papers.arxiv_2603_00898.fixed_bucket_edge_conc` (`lem:whp-fixed-bucket-conc`).
* `Papers.arxiv_2603_00898.balanced_culled_partition_whp` (`thm:Balanced culled partition`).
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Induced Subgraph Edges, Degrees, and Handshaking Lemma on `SimpleGraph V` -/

/-- Decidable indicator that both endpoints of an undirected edge `e : Sym2 V` belong to `S`. -/
@[expose]
def edgeInSet {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S ∧ v ∈ S), fun u v => by simp [and_comm]⟩

/-- Decidable indicator that `e : Sym2 V` is a cut edge between `S₀` and `S₁`. -/
@[expose]
def isCutEdge {V : Type*} [DecidableEq V] (S₀ S₁ : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide ((u ∈ S₀ ∧ v ∈ S₁) ∨ (u ∈ S₁ ∧ v ∈ S₀)),
    fun u v => by simp [or_comm, and_comm]⟩

/-- Finset of edges of `G` with both endpoints in `S`. -/
@[expose]
def inducedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => edgeInSet S e = true

/-- Number of edges `e(G[S])` in the subgraph of `G` induced by `S`. -/
@[expose]
def inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (inducedEdgeFinset G S).card

/-- Finset of cut edges between `S₀` and `S₁` in `G`. -/
@[expose]
def cutEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₀ S₁ : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => isCutEdge S₀ S₁ e = true

/-- `cutEdgeFinset G S₀ S₁` is a subset of `G.edgeFinset`. -/
theorem cutEdgeFinset_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ S₁ : Finset V) :
    cutEdgeFinset G S₀ S₁ ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- Membership criterion for `cutEdgeFinset G S₀ S₁` on pairs `s(u, v)`. -/
theorem mem_cutEdgeFinset_mk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₀ S₁ : Finset V) (u v : V) :
    s(u, v) ∈ cutEdgeFinset G S₀ S₁ ↔
      s(u, v) ∈ G.edgeFinset ∧ ((u ∈ S₀ ∧ v ∈ S₁) ∨ (u ∈ S₁ ∧ v ∈ S₀)) := by
  simp [cutEdgeFinset, isCutEdge]

/-- Number of cut edges `|E(S₀, S₁)|` in `G`. -/
@[expose]
def cutEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₀ S₁ : Finset V) : ℕ :=
  (cutEdgeFinset G S₀ S₁).card

/-- `cutEdgeCount` equals the cardinality of `cutEdgeFinset`. -/
theorem cutEdgeCount_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₀ S₁ : Finset V) :
    cutEdgeCount G S₀ S₁ = (cutEdgeFinset G S₀ S₁).card := rfl

/-- Neighbors of `v` inside `S` (empty if `v ∉ S`). -/
@[expose]
def inducedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) : Finset V :=
  if v ∈ S then G.neighborFinset v ∩ S else ∅

/-- For `v ∈ S`, `inducedNeighborFinset G S v = G.neighborFinset v ∩ S`. -/
theorem inducedNeighborFinset_of_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedNeighborFinset G S v = G.neighborFinset v ∩ S := by
  simp [inducedNeighborFinset, hv]

/-- Degree `deg_{G[S]}(v)` of vertex `v` in `G[S]`. -/
@[expose]
def inducedDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (inducedNeighborFinset G S v).card

/-- `inducedDegree` equals the cardinality of `inducedNeighborFinset`. -/
theorem inducedDegree_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDegree G S v = (inducedNeighborFinset G S v).card := rfl

/-- For `v ∈ S`, `inducedDegree G S v = (G.neighborFinset v ∩ S).card`. -/
theorem inducedDegree_of_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedDegree G S v = (G.neighborFinset v ∩ S).card := by
  rw [inducedDegree_eq_card, inducedNeighborFinset_of_mem G hv]

/-- Maximum degree `Δ(G[S])` of the induced subgraph `G[S]`. -/
@[expose]
def inducedMaxDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  S.sup (inducedDegree G S)

/-- Membership criterion for `inducedEdgeFinset G S` on pairs `s(u, v)`. -/
theorem mem_inducedEdgeFinset_mk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    s(u, v) ∈ inducedEdgeFinset G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp [inducedEdgeFinset, edgeInSet, SimpleGraph.mem_edgeFinset]

/-- `inducedEdgeFinset G Finset.univ = G.edgeFinset`. -/
theorem inducedEdgeFinset_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inducedEdgeFinset G Finset.univ = G.edgeFinset := by
  ext e
  refine Sym2.ind (fun u v => ?_) e
  simp [mem_inducedEdgeFinset_mk, SimpleGraph.mem_edgeFinset]

/-- `inducedEdgeCount G Finset.univ = G.edgeFinset.card`. -/
theorem inducedEdgeCount_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  unfold inducedEdgeCount
  rw [inducedEdgeFinset_univ]

/-- Monotonicity of `inducedEdgeFinset` in `S`. -/
theorem inducedEdgeFinset_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    inducedEdgeFinset G S₁ ⊆ inducedEdgeFinset G S₂ := by
  intro e he
  refine Sym2.ind (fun u v => ?_) e he
  intro huv
  rw [mem_inducedEdgeFinset_mk] at huv ⊢
  exact ⟨huv.1, h huv.2.1, h huv.2.2⟩

/-- Monotonicity of `inducedEdgeCount` in `S`. -/
theorem inducedEdgeCount_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    inducedEdgeCount G S₁ ≤ inducedEdgeCount G S₂ :=
  Finset.card_le_card (inducedEdgeFinset_mono G h)

/-- Monotonicity of `inducedDegree` in `S` for `v ∈ S₁ ⊆ S₂`. -/
theorem inducedDegree_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) {v : V} (hv : v ∈ S₁) :
    inducedDegree G S₁ v ≤ inducedDegree G S₂ v := by
  unfold inducedDegree inducedNeighborFinset
  rw [ite_eq_left hv, ite_eq_left (h hv)]
  exact Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h)

/-- Every vertex in `S` has induced degree at most `inducedMaxDegree G S`. -/
theorem inducedDegree_le_maxDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    inducedDegree G S v ≤ inducedMaxDegree G S :=
  Finset.le_sup (f := inducedDegree G S) hv

/-- Handshaking Lemma on the induced subgraph `G[S]`:
`∑ v ∈ S, deg_{G[S]}(v) = 2 * e(G[S])`. -/
theorem sum_inducedDegree_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, inducedDegree G S v = 2 * inducedEdgeCount G S := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : S, H.degree v = inducedDegree G S v.1 := by
    intro v
    rw [SimpleGraph.degree, inducedDegree, inducedNeighborFinset, ite_eq_left v.2]
    refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro w hw
      rw [H.mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr hw, w.2⟩
    · intro u hu
      rcases Finset.mem_inter.mp hu with ⟨hadj, huS⟩
      exact ⟨⟨u, huS⟩, (H.mem_neighborFinset v ⟨u, huS⟩).mpr ((G.mem_neighborFinset v.1 u).mp hadj),
        rfl⟩
  have hsum : ∑ v : S, H.degree v = ∑ v ∈ S, inducedDegree G S v := by
    simp_rw [hdeg]
    exact Finset.sum_coe_sort S (inducedDegree G S)
  have hedges : H.edgeFinset.card = inducedEdgeCount G S := by
    unfold inducedEdgeCount
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      rw [SimpleGraph.mem_edgeFinset] at huv
      change s(u.1, v.1) ∈ inducedEdgeFinset G S
      rw [mem_inducedEdgeFinset_mk]
      exact ⟨huv, u.2, v.2⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      rw [mem_inducedEdgeFinset_mk] at huv
      refine ⟨s(⟨u, huv.2.1⟩, ⟨v, huv.2.2⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact huv.1
  omega

/-- Removing a subset `R ⊆ S` deletes at least `(∑ v ∈ R, deg_{G[S]}(v)) / 2` edges:
`∑ v ∈ R, deg_{G[S]}(v) ≤ 2 * (e(G[S]) - e(G[S \ R]))` (`main.tex:996`). -/
theorem sum_inducedDegree_removed_le_twice_deleted_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S R : Finset V} (hRS : R ⊆ S) :
    ∑ v ∈ R, inducedDegree G S v ≤ 2 * (inducedEdgeCount G S - inducedEdgeCount G (S \ R)) := by
  have hhsS := sum_inducedDegree_eq_twice_edges G S
  have hhsRem := sum_inducedDegree_eq_twice_edges G (S \ R)
  have hsplit : ∑ v ∈ S, inducedDegree G S v =
      (∑ v ∈ R, inducedDegree G S v) + ∑ v ∈ S \ R, inducedDegree G S v := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hRS]
  have hmono : ∑ v ∈ S \ R, inducedDegree G (S \ R) v ≤ ∑ v ∈ S \ R, inducedDegree G S v :=
    Finset.sum_le_sum fun v hv => inducedDegree_mono G Finset.sdiff_subset hv
  have hle : inducedEdgeCount G (S \ R) ≤ inducedEdgeCount G S :=
    inducedEdgeCount_mono G Finset.sdiff_subset
  omega

/-! ### Definition 4.1: Culled Balanced Partition (`def:culled-balanced-partition`) -/

/-- **Definition 4.1 (`def:culled-balanced-partition`, `main.tex:852-855`)**:
a culled balanced partition of size `k` of a graph `G = (V, E)` consists of a culled vertex set
`C ⊆ V` of size at most `culledBound` (`O(polylog n)`) and a partition `V_1, ..., V_k` of `V \ C`
(encoded by `bucket : V → Fin k`) such that `e(G[V_i]) ≤ edgeBound` (`O(m / k^2)`) for every
`i : Fin k`. -/
@[ext]
structure CulledBalancedPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (culledBound edgeBound : ℝ) where
  /-- Culled high-degree vertex set `C ⊆ V`. -/
  culled : Finset V
  /-- Partition assignment on `V \ C` into `Fin k`. -/
  bucket : V → Fin k
  /-- Culled size bound `|C| ≤ culledBound`. -/
  culled_card_le : (culled.card : ℝ) ≤ culledBound
  /-- Balanced internal edge bound `e(G[V_i]) ≤ edgeBound` for every `i : Fin k`. -/
  part_edge_le : ∀ i : Fin k,
    (inducedEdgeCount G ((Finset.univ \ culled).filter fun v => bucket v = i) : ℝ) ≤ edgeBound

/-- The `i`-th partition piece `V_i = {v ∈ V \ C | bucket v = i}`. -/
@[expose]
def CulledBalancedPartition.part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) (i : Fin k) : Finset V :=
  (Finset.univ \ P.culled).filter fun v => P.bucket v = i

/-- Membership characterization for `CulledBalancedPartition.part`. -/
theorem CulledBalancedPartition.mem_part_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) (i : Fin k) (v : V) :
    v ∈ P.part i ↔ v ∉ P.culled ∧ P.bucket v = i := by
  simp [CulledBalancedPartition.part]

/-- Partition pieces `V_i` are pairwise disjoint. -/
theorem CulledBalancedPartition.part_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (P.part i) (P.part j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)

/-- Each partition piece `V_i` is disjoint from the culled set `C`. -/
theorem CulledBalancedPartition.culled_disjoint_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) (i : Fin k) :
    Disjoint P.culled (P.part i) := by
  rw [Finset.disjoint_left]
  intro v hvC hvi
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvi).1).2 hvC

/-- `C` and `V_1, ..., V_k` partition `Finset.univ`. -/
theorem CulledBalancedPartition.culled_union_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) :
    P.culled ∪ Finset.univ.biUnion P.part = Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    CulledBalancedPartition.part, Finset.mem_filter, Finset.mem_sdiff, iff_true]
  by_cases hv : v ∈ P.culled
  · exact Or.inl hv
  · exact Or.inr ⟨P.bucket v, hv, rfl⟩

/-! ### Stage I: Iterative Culling & Lemmas 4.1–4.2 (`main.tex:963-1003`) -/

/-- Degree culling threshold `τ(H) = e(H) / (k^4 log n)` (`main.tex:968`). -/
@[expose]
noncomputable def cullThreshold (edgeCount k : ℕ) (logn : ℝ) : ℝ :=
  (edgeCount : ℝ) / ((k : ℝ) ^ 4 * logn)

/-- One phase of Stage I culling (`main.tex:966-970`): if `Δ(G[S]) > τ(G[S])`, remove all
vertices in `S` of degree `> τ(G[S]) / 2`; otherwise keep `S` unchanged. -/
noncomputable def cullPhaseStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (logn : ℝ) (S : Finset V) : Finset V :=
  let τ := cullThreshold (inducedEdgeCount G S) k logn
  if τ < (inducedMaxDegree G S : ℝ) then
    S.filter fun v => (inducedDegree G S v : ℝ) ≤ τ / 2
  else S

/-- `cullPhaseStep` always returns a subset of `S`. -/
theorem cullPhaseStep_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (logn : ℝ) (S : Finset V) :
    cullPhaseStep G k logn S ⊆ S := by
  unfold cullPhaseStep
  dsimp only
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.refl S

/-- **Lemma 4.1 (`lem:whp-phase-progress`, `main.tex:972-986`)**:
at the end of a culling phase starting from `H = G[S]` with `M = e(H)` edges, either
`Δ(H') ≤ e(H') / (k^4 log n)` holds or the number of edges has halved (`2 * e(H') ≤ M`). -/
theorem cull_phase_progress {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {logn : ℝ} (hlog : 0 < logn) (S : Finset V) :
    let S' := cullPhaseStep G k logn S
    (inducedMaxDegree G S' : ℝ) ≤ cullThreshold (inducedEdgeCount G S') k logn ∨
    2 * inducedEdgeCount G S' ≤ inducedEdgeCount G S := by
  intro S'
  set M := inducedEdgeCount G S
  set M' := inducedEdgeCount G S'
  set τ := cullThreshold M k logn
  have hden_pos : 0 < (k : ℝ) ^ 4 * logn := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  by_cases hcond : τ < (inducedMaxDegree G S : ℝ)
  · by_cases hhalf : 2 * M' ≤ M
    · exact Or.inr hhalf
    · left
      have hM_lt : (M : ℝ) < 2 * (M' : ℝ) := by exact_mod_cast (not_le.mp hhalf)
      have hS'_eq : S' = S.filter fun v => (inducedDegree G S v : ℝ) ≤ τ / 2 := by
        dsimp only [S', cullPhaseStep]; rw [ite_eq_left hcond]
      have hmax_le : (inducedMaxDegree G S' : ℝ) ≤ τ / 2 := by
        have hle_nat : inducedMaxDegree G S' ≤ Nat.floor (τ / 2) := by
          refine Finset.sup_le fun v hv => ?_
          have hvS : v ∈ S := cullPhaseStep_subset G k logn S hv
          have hdeg_le : inducedDegree G S' v ≤ inducedDegree G S v :=
            inducedDegree_mono G (cullPhaseStep_subset G k logn S) hv
          have hv_filt : (inducedDegree G S v : ℝ) ≤ τ / 2 := by
            rw [hS'_eq] at hv; exact (Finset.mem_filter.mp hv).2
          exact Nat.le_floor ((by exact_mod_cast hdeg_le : (_ : ℝ) ≤ _).trans hv_filt)
        have hτ_nn : 0 ≤ τ / 2 := by dsimp only [τ, cullThreshold]; positivity
        exact (by exact_mod_cast hle_nat : (_ : ℝ) ≤ _).trans (Nat.floor_le hτ_nn)
      have hstep : τ / 2 ≤ cullThreshold M' k logn := by
        dsimp only [τ, cullThreshold]
        rw [div_div, div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      exact hmax_le.trans hstep
  · left
    have hS'_eq : S' = S := by dsimp only [S', cullPhaseStep]; rw [ite_eq_right hcond]
    have hM'_eq : M' = M := by dsimp only [M', M]; rw [hS'_eq]
    rw [hS'_eq, hM'_eq]
    exact not_lt.mp hcond

/-- **Lemma 4.2 (`lem:whp-culled-per-phase`, `main.tex:990-997`)**:
in any phase `S ↦ S'`, the number `r = |S \ S'|` of removed vertices satisfies both
`r ≤ 4 * k^4 * logn` and `r ≤ 2 * (e(G[S]) - e(G[S']))`. -/
theorem cull_phase_removed_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {logn : ℝ} (hlog : 0 < logn) (S : Finset V) :
    let S' := cullPhaseStep G k logn S
    ((S \ S').card : ℝ) ≤ 4 * (k : ℝ) ^ 4 * logn ∧
    (S \ S').card ≤ 2 * (inducedEdgeCount G S - inducedEdgeCount G S') := by
  intro S'
  set M := inducedEdgeCount G S
  set τ := cullThreshold M k logn
  have hden_pos : 0 < (k : ℝ) ^ 4 * logn := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  by_cases hcond : τ < (inducedMaxDegree G S : ℝ)
  · have hS'_eq : S' = S.filter fun v => (inducedDegree G S v : ℝ) ≤ τ / 2 := by
      dsimp only [S', cullPhaseStep]; rw [ite_eq_left hcond]
    set R := S \ S'
    have hRS : R ⊆ S := Finset.sdiff_subset
    have hSdiff : S \ R = S' := Finset.sdiff_sdiff_eq_self (cullPhaseStep_subset G k logn S)
    have hR_deg : ∀ v ∈ R, τ / 2 < (inducedDegree G S v : ℝ) := by
      intro v hv
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
      have hvNot : v ∉ S' := (Finset.mem_sdiff.mp hv).2
      rw [hS'_eq, Finset.mem_filter] at hvNot
      exact not_le.mp fun hle => hvNot ⟨hvS, hle⟩
    have hdel := sum_inducedDegree_removed_le_twice_deleted_edges G hRS
    rw [hSdiff] at hdel
    have hM_pos_nat : 0 < M := by
      by_contra hM0
      have hMz : M = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hM0)
      have hτ0 : τ = 0 := by simp [τ, cullThreshold, hMz]
      rw [hτ0] at hcond
      have hmax_pos : 0 < inducedMaxDegree G S := by exact_mod_cast hcond
      have hsum0 : ∑ v ∈ S, inducedDegree G S v = 0 := by
        rw [sum_inducedDegree_eq_twice_edges]
        change 2 * M = 0
        rw [hMz, mul_zero]
      have hall0 : ∀ v ∈ S, inducedDegree G S v = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0)
      have hsup0 : inducedMaxDegree G S = 0 := Nat.eq_zero_of_le_zero
        (Finset.sup_le fun v hv => (hall0 v hv).le)
      omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hτ_pos : 0 < τ := div_pos hM_pos hden_pos
    constructor
    · have hsum_ge : (R.card : ℝ) * (τ / 2) ≤ (∑ v ∈ R, inducedDegree G S v : ℕ) := by
        push_cast
        calc (R.card : ℝ) * (τ / 2) = ∑ _v ∈ R, (τ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ R, (inducedDegree G S v : ℝ) :=
              Finset.sum_le_sum fun v hv => (hR_deg v hv).le
      have hsum_le : ((∑ v ∈ R, inducedDegree G S v : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
        have hle_M : ∑ v ∈ R, inducedDegree G S v ≤ 2 * M := hdel.trans (by omega)
        exact_mod_cast hle_M
      have hprod_le : (R.card : ℝ) * ((M : ℝ) / (2 * ((k : ℝ) ^ 4 * logn))) ≤ 2 * (M : ℝ) := by
        have hτ2 : τ / 2 = (M : ℝ) / (2 * ((k : ℝ) ^ 4 * logn)) := by
          dsimp only [τ, cullThreshold]; ring
        rw [hτ2] at hsum_ge
        linarith
      have hmul := (mul_le_mul_iff_of_pos_right hM_pos).mp
        (show (R.card : ℝ) * (M : ℝ) ≤ (4 * (k : ℝ) ^ 4 * logn) * (M : ℝ) by
          have := (div_le_iff₀ (by positivity : 0 < 2 * ((k : ℝ) ^ 4 * logn))).mp
            (show (R.card : ℝ) * (M : ℝ) / (2 * ((k : ℝ) ^ 4 * logn)) ≤ 2 * (M : ℝ) by
              have halg : (R.card : ℝ) * ((M : ℝ) / (2 * ((k : ℝ) ^ 4 * logn))) =
                  (R.card : ℝ) * (M : ℝ) / (2 * ((k : ℝ) ^ 4 * logn)) := by ring
              linarith)
          linarith)
      exact hmul
    · have hge1 : ∀ v ∈ R, 1 ≤ inducedDegree G S v := by
        intro v hv
        have hpos : (0 : ℝ) < (inducedDegree G S v : ℝ) := lt_trans (half_pos hτ_pos) (hR_deg v hv)
        exact_mod_cast hpos
      calc R.card = ∑ _v ∈ R, 1 := by simp
        _ ≤ ∑ v ∈ R, inducedDegree G S v := Finset.sum_le_sum hge1
        _ ≤ 2 * (M - inducedEdgeCount G S') := hdel
  · have hS'_eq : S' = S := by dsimp only [S', cullPhaseStep]; rw [ite_eq_right hcond]
    rw [hS'_eq, Finset.sdiff_self, Finset.card_empty]
    exact ⟨by push_cast; positivity, Nat.zero_le _⟩

/-- Iterative Stage I culling for `rounds` phases starting from `S` (`main.tex:966-970`). -/
noncomputable def cullIter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (logn : ℝ) : ℕ → Finset V → Finset V
  | 0, S => S
  | r + 1, S => cullIter G k logn r (cullPhaseStep G k logn S)

/-- Total work of Stage I culling across `rounds` phases: each active phase scans the current
edges `e(G[S])` (`main.tex:975`). -/
noncomputable def cullIterWork {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (logn : ℝ) : ℕ → Finset V → ℕ
  | 0, _ => 0
  | r + 1, S =>
    if cullThreshold (inducedEdgeCount G S) k logn < (inducedMaxDegree G S : ℝ) then
      inducedEdgeCount G S + cullIterWork G k logn r (cullPhaseStep G k logn S)
    else 0

/-- `cullIter` always returns a subset of its starting vertex set `S`. -/
theorem cullIter_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (logn : ℝ) :
    ∀ (r : ℕ) (S : Finset V), cullIter G k logn r S ⊆ S
  | 0, _ => Finset.Subset.refl _
  | r + 1, S => (cullIter_subset G k logn r _).trans (cullPhaseStep_subset G k logn S)

/-- Once the degree condition holds on `S`, `cullIter` leaves `S` fixed. -/
theorem cullIter_fixed_of_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (logn : ℝ) :
    ∀ (r : ℕ) {S : Finset V},
      (inducedMaxDegree G S : ℝ) ≤ cullThreshold (inducedEdgeCount G S) k logn →
      cullIter G k logn r S = S
  | 0, _, _ => rfl
  | r + 1, S, hle => by
    have hstep : cullPhaseStep G k logn S = S := by
      unfold cullPhaseStep; rw [ite_eq_right (not_lt.mpr hle)]
    rw [cullIter, hstep]
    exact cullIter_fixed_of_le G k logn r hle

private theorem cullIter_progress_pow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {logn : ℝ} (hlog : 0 < logn) :
    ∀ (r : ℕ) (S : Finset V),
      (inducedMaxDegree G (cullIter G k logn r S) : ℝ) ≤
        cullThreshold (inducedEdgeCount G (cullIter G k logn r S)) k logn ∨
      2 ^ r * inducedEdgeCount G (cullIter G k logn r S) ≤ inducedEdgeCount G S
  | 0, S => Or.inr (by simp [cullIter])
  | r + 1, S => by
    rw [cullIter]
    rcases cull_phase_progress G hk hlog S with hdone | hhalf
    · left
      rw [cullIter_fixed_of_le G k logn r hdone]
      exact hdone
    · rcases cullIter_progress_pow G hk hlog r (cullPhaseStep G k logn S) with hdone | hpow
      · exact Or.inl hdone
      · right
        rw [pow_succ']
        calc 2 * 2 ^ r * inducedEdgeCount G (cullIter G k logn r (cullPhaseStep G k logn S))
            = 2 * (2 ^ r * inducedEdgeCount G (cullIter G k logn r (cullPhaseStep G k logn S)))
              := by
              ring
          _ ≤ 2 * inducedEdgeCount G (cullPhaseStep G k logn S) := Nat.mul_le_mul_left 2 hpow
          _ ≤ inducedEdgeCount G S := hhalf

/-- **Stage I termination (`main.tex:974-975, 999-1002`)**:
after `R = Nat.clog 2 (e(G) + 1)` rounds, the remaining induced subgraph `G' = G[S']` satisfies
`Δ(G') ≤ e(G') / (k^4 log n)`. -/
theorem cullIter_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {logn : ℝ} (hlog : 0 < logn) :
    let R := Nat.clog 2 (G.edgeFinset.card + 1)
    let S' := cullIter G k logn R Finset.univ
    (inducedMaxDegree G S' : ℝ) ≤ cullThreshold (inducedEdgeCount G S') k logn := by
  intro R S'
  rcases cullIter_progress_pow G hk hlog R Finset.univ with hdone | hpow
  · exact hdone
  · rw [inducedEdgeCount_univ] at hpow
    have hlt : G.edgeFinset.card < 2 ^ R := by
      have hle : G.edgeFinset.card + 1 ≤ 2 ^ R :=
        Nat.le_pow_clog (b := 2) (by norm_num) (G.edgeFinset.card + 1)
      omega
    have hzero : inducedEdgeCount G S' = 0 := by
      by_contra hne
      have hge1 : 1 ≤ inducedEdgeCount G S' := Nat.pos_of_ne_zero hne
      have : 2 ^ R ≤ G.edgeFinset.card := le_trans (by simpa using Nat.mul_le_mul_left (2 ^ R) hge1)
        hpow
      omega
    have hsum0 : ∑ v ∈ S', inducedDegree G S' v = 0 := by
      rw [sum_inducedDegree_eq_twice_edges, hzero, mul_zero]
    have hmax0 : inducedMaxDegree G S' = 0 := Nat.eq_zero_of_le_zero
      (Finset.sup_le fun v hv => (Finset.sum_eq_zero_iff.mp hsum0 v hv).le)
    simp [hmax0, hzero, cullThreshold]

/-- **Stage I culled-set bounds (`main.tex:990-997`)**:
after `r` phases starting from `S`, the culled set `S \ cullIter G k logn r S` has size at most
`r * 4 * k^4 * logn` AND at most `2 * e(G[S])`. -/
theorem cullIter_culled_card_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {logn : ℝ} (hlog : 0 < logn) :
    ∀ (r : ℕ) (S : Finset V),
      (((S \ cullIter G k logn r S).card : ℕ) : ℝ) ≤ (r : ℝ) * (4 * (k : ℝ) ^ 4 * logn) ∧
      (S \ cullIter G k logn r S).card ≤
        2 * (inducedEdgeCount G S - inducedEdgeCount G (cullIter G k logn r S))
  | 0, S => by
    simp [cullIter]
  | r + 1, S => by
    set S₁ := cullPhaseStep G k logn S
    set S₂ := cullIter G k logn r S₁
    have hsub1 : S₁ ⊆ S := cullPhaseStep_subset G k logn S
    have hsub2 : S₂ ⊆ S₁ := cullIter_subset G k logn r S₁
    have hpart : (S \ S₂).card = (S \ S₁).card + (S₁ \ S₂).card := by
      have hunion : S \ S₂ = (S \ S₁) ∪ (S₁ \ S₂) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨hvS, hv2⟩
          by_cases hv1 : v ∈ S₁
          · exact Or.inr ⟨hv1, hv2⟩
          · exact Or.inl ⟨hvS, hv1⟩
        · rintro (⟨hvS, hv1⟩ | ⟨hv1, hv2⟩)
          · exact ⟨hvS, fun h => hv1 (hsub2 h)⟩
          · exact ⟨hsub1 hv1, hv2⟩
      have hdisj : Disjoint (S \ S₁) (S₁ \ S₂) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have h1 := cull_phase_removed_le G hk hlog S
    have h2 := cullIter_culled_card_le G hk hlog r S₁
    have hm1 : inducedEdgeCount G S₂ ≤ inducedEdgeCount G S₁ := inducedEdgeCount_mono G hsub2
    have hm2 : inducedEdgeCount G S₁ ≤ inducedEdgeCount G S := inducedEdgeCount_mono G hsub1
    constructor
    · change ((S \ S₂).card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 4 * logn)
      rw [hpart, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith [h1.1, h2.1]
    · change (S \ S₂).card ≤ 2 * (inducedEdgeCount G S - inducedEdgeCount G S₂)
      have h12 : (S \ S₁).card ≤ 2 * (inducedEdgeCount G S - inducedEdgeCount G S₁) := h1.2
      have h22 : (S₁ \ S₂).card ≤ 2 * (inducedEdgeCount G S₁ - inducedEdgeCount G S₂) := h2.2
      rw [hpart]
      omega

/-- **Stage I geometric linear work bound (`main.tex:975`)**:
total edges scanned across all active culling phases is at most `2 * e(G[S])` (`O(m)`). -/
theorem cullIter_work_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {logn : ℝ} (hlog : 0 < logn) :
    ∀ (r : ℕ) (S : Finset V), cullIterWork G k logn r S ≤ 2 * inducedEdgeCount G S
  | 0, _ => Nat.zero_le _
  | r + 1, S => by
    unfold cullIterWork
    split_ifs with hcond
    · rcases cull_phase_progress G hk hlog S with hdone | hhalf
      · have h0 : cullIterWork G k logn r (cullPhaseStep G k logn S) = 0 := by
          cases r with
          | zero => rfl
          | succ r' =>
            unfold cullIterWork
            rw [ite_eq_right (not_lt.mpr hdone)]
        omega
      · have ih := cullIter_work_le G hk hlog r (cullPhaseStep G k logn S)
        omega
    · exact Nat.zero_le _

/-! ### Stage II: Random Partitioning, Expectation & McDiarmid (`lem:whp-fixed-bucket-conc`) -/

/-- Independent uniform assignment of vertices in `S'` to `Fin k` (`main.tex:1007-1008`). -/
noncomputable def randomPartitionPMF {V : Type*} (S' : Finset V) (k : ℕ) [NeZero k] :
    PMF (S' → Fin k) :=
  Cslib.Probability.PMF.pi (fun _ : S' => PMF.uniformOfFintype (Fin k))

/-- Indicator that an edge `e : Sym2 V` lies in `G[S']` with both endpoints assigned to bucket `i`
under `Z : S' → Fin k`. -/
@[expose]
def edgeInBucket {V : Type*} [DecidableEq V] (S' : Finset V) {k : ℕ}
    (Z : S' → Fin k) (i : Fin k) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v =>
      if hu : u ∈ S' then
        if hv : v ∈ S' then decide (Z ⟨u, hu⟩ = i ∧ Z ⟨v, hv⟩ = i) else false
      else false,
    fun u v => by
      by_cases hu : u ∈ S' <;> by_cases hv : v ∈ S' <;> simp [hu, hv, and_comm]⟩

/-- Number `X_i = e(G'[V_i])` of internal edges of `G[S']` assigned to bucket `i`
(`main.tex:1010`). -/
@[expose]
def bucketEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S' : Finset V) {k : ℕ} (i : Fin k) (Z : S' → Fin k) : ℕ :=
  ((inducedEdgeFinset G S').filter fun e => edgeInBucket S' Z i e = true).card

/-- `bucketEdgeCount` equals `inducedEdgeCount` on the vertex subset `{v ∈ S' | Z v = i}`. -/
theorem bucketEdgeCount_eq_inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S' : Finset V) {k : ℕ} (i : Fin k)
    (Z : S' → Fin k) (extZ : V → Fin k) (hext : ∀ v : S', extZ v.1 = Z v) :
    bucketEdgeCount G S' i Z = inducedEdgeCount G (S'.filter fun v => extZ v = i) := by
  unfold bucketEdgeCount inducedEdgeCount
  congr 1
  ext e
  refine Sym2.ind (fun u v => ?_) e
  rw [Finset.mem_filter, mem_inducedEdgeFinset_mk, mem_inducedEdgeFinset_mk,
    Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hadj, hu, hv⟩, hbi⟩
    simp only [edgeInBucket, Sym2.lift_mk, hu, hv, ↓reduceDIte, decide_eq_true_eq] at hbi
    exact ⟨hadj, ⟨hu, (hext ⟨u, hu⟩).trans hbi.1⟩, ⟨hv, (hext ⟨v, hv⟩).trans hbi.2⟩⟩
  · rintro ⟨hadj, ⟨hu, hbu⟩, ⟨hv, hbv⟩⟩
    refine ⟨⟨hadj, hu, hv⟩, ?_⟩
    simp only [edgeInBucket, Sym2.lift_mk, hu, hv, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨(hext ⟨u, hu⟩).symm.trans hbu, (hext ⟨v, hv⟩).symm.trans hbv⟩

/-- **Exact expectation of internal bucket edges (`main.tex:1012-1015`)**:
`E[X_i] = m' / k^2`. -/
theorem randomPartition_expect_bucketEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S' : Finset V) {k : ℕ} [NeZero k] (i : Fin k) :
    ∑ Z : S' → Fin k,
      (randomPartitionPMF S' k Z).toReal * (bucketEdgeCount G S' i Z : ℝ) =
      (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hpi_unif : randomPartitionPMF S' k = PMF.uniformOfFintype (S' → Fin k) := by
    unfold randomPartitionPMF
    exact Cslib.Probability.PMF.pi_uniformOfFintype
  rw [hpi_unif]
  have hcard_fn : (Fintype.card (S' → Fin k) : ℝ) = (k : ℝ) ^ S'.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  have hunif_val : ∀ Z : S' → Fin k,
      (PMF.uniformOfFintype (S' → Fin k) Z).toReal = ((Fintype.card (S' → Fin k) : ℝ))⁻¹ := by
    intro Z
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hunif_val, ← Finset.mul_sum]
  have hswap : ∑ Z : S' → Fin k, (bucketEdgeCount G S' i Z : ℝ) =
      ∑ e ∈ inducedEdgeFinset G S',
        ((Finset.univ.filter fun Z : S' → Fin k => edgeInBucket S' Z i e = true).card : ℝ) := by
    have hnat : ∑ Z : S' → Fin k, bucketEdgeCount G S' i Z =
        ∑ e ∈ inducedEdgeFinset G S',
          (Finset.univ.filter fun Z : S' → Fin k => edgeInBucket S' Z i e = true).card := by
      simp_rw [bucketEdgeCount, Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  rw [hswap]
  have heach_e : ∀ e ∈ inducedEdgeFinset G S',
      ((Finset.univ.filter fun Z : S' → Fin k => edgeInBucket S' Z i e = true).card : ℝ) =
        (Fintype.card (S' → Fin k) : ℝ) / (k : ℝ) ^ 2 := by
    intro e he
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    rw [mem_inducedEdgeFinset_mk] at huv
    rcases huv with ⟨hadj, hu, hv⟩
    have hne : (⟨u, hu⟩ : S') ≠ ⟨v, hv⟩ := fun h => G.ne_of_adj hadj (congrArg Subtype.val h)
    let rem : Finset S' := Finset.univ.erase ⟨u, hu⟩ |>.erase ⟨v, hv⟩
    have hrem_card : rem.card + 2 = S'.card := by
      have hv_mem : (⟨v, hv⟩ : S') ∈ (Finset.univ : Finset S').erase ⟨u, hu⟩ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have h1 := Finset.card_erase_add_one hv_mem
      have h2 := Finset.card_erase_add_one (Finset.mem_univ (⟨u, hu⟩ : S'))
      rw [Finset.card_univ, Fintype.card_coe] at h2
      dsimp only [rem]
      omega
    have hbij : (Finset.univ.filter fun Z : S' → Fin k =>
          edgeInBucket S' Z i s(u, v) = true).card = Fintype.card (rem → Fin k) := by
      refine Finset.card_bij (fun Z _ (w : rem) => Z w.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro Z₁ hZ₁ Z₂ hZ₂ heq
        have h1 := (Finset.mem_filter.mp hZ₁).2
        have h2 := (Finset.mem_filter.mp hZ₂).2
        simp only [edgeInBucket, Sym2.lift_mk, hu, hv, ↓reduceDIte, decide_eq_true_eq] at h1 h2
        funext w
        by_cases hwu : w = ⟨u, hu⟩
        · subst hwu; exact h1.1.trans h2.1.symm
        · by_cases hwv : w = ⟨v, hv⟩
          · subst hwv; exact h1.2.trans h2.2.symm
          · have hwm : w ∈ rem :=
            Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩
            exact congrFun heq ⟨w, hwm⟩
      · intro f _
        let Z : S' → Fin k := fun w =>
          if hwu : w = ⟨u, hu⟩ then i
          else if hwv : w = ⟨v, hv⟩ then i
          else f ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩⟩
        refine ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [edgeInBucket, hu, hv, Z]
        · funext ⟨w, hw⟩
          have hwv : w ≠ ⟨v, hv⟩ := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ ⟨u, hu⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [Z, hwu, hwv]
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard_fn, Nat.cast_pow,
      ← hrem_card, pow_add]
    field_simp
  rw [Finset.sum_congr rfl heach_e, Finset.sum_const, nsmul_eq_mul]
  unfold inducedEdgeCount
  have hcard_pos : (Fintype.card (S' → Fin k) : ℝ) ≠ 0 := by
    rw [hcard_fn]; positivity
  field_simp

/-- Coordinatewise Lipschitz bound for `bucketEdgeCount`: changing vertex `v`'s bucket changes
`X_i` by at most `deg_{G[S']}(v)` (`main.tex:1027-1028`). -/
theorem bucketEdgeCount_hasLipschitz {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S' : Finset V) {k : ℕ} (i : Fin k) :
    HasLipschitzProperty (fun Z : S' → Fin k => (bucketEdgeCount G S' i Z : ℝ))
      (fun v : S' => (inducedDegree G S' v.1 : ℝ)) := by
  intro Z v c
  let Z' := Function.update Z v c
  have hdiff_le : ∀ A B : S' → Fin k, (∀ w : S', w ≠ v → A w = B w) →
      bucketEdgeCount G S' i A ≤ bucketEdgeCount G S' i B + inducedDegree G S' v.1 := by
    intro A B hAB
    let inc : Finset (Sym2 V) :=
      (inducedNeighborFinset G S' v.1).image fun u => s(v.1, u)
    have hsub : (inducedEdgeFinset G S').filter (fun e => edgeInBucket S' A i e = true) ⊆
        (inducedEdgeFinset G S').filter (fun e => edgeInBucket S' B i e = true) ∪ inc := by
      intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      rcases Finset.mem_filter.mp hxy with ⟨heG, hA⟩
      rw [mem_inducedEdgeFinset_mk] at heG
      rcases heG with ⟨hadj, hx, hy⟩
      by_cases hxv : x = v.1
      · subst hxv
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, ?_, rfl⟩)
        rw [inducedNeighborFinset, ite_eq_left v.2]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 y).mpr hadj, hy⟩
      · by_cases hyv : y = v.1
        · subst hyv
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, ?_, Sym2.eq_swap⟩)
          rw [inducedNeighborFinset, ite_eq_left v.2]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 x).mpr hadj.symm, hx⟩
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨(mem_inducedEdgeFinset_mk G S' x y).mpr ⟨hadj, hx, hy⟩, ?_⟩)
          have hne_x : (⟨x, hx⟩ : S') ≠ v := fun h => hxv (congrArg Subtype.val h)
          have hne_y : (⟨y, hy⟩ : S') ≠ v := fun h => hyv (congrArg Subtype.val h)
          simp only [edgeInBucket, Sym2.lift_mk, hx, hy, ↓reduceDIte] at hA ⊢
          rwa [← hAB ⟨x, hx⟩ hne_x, ← hAB ⟨y, hy⟩ hne_y]
    calc bucketEdgeCount G S' i A
        ≤ ((inducedEdgeFinset G S').filter (fun e => edgeInBucket S' B i e = true) ∪ inc).card :=
          Finset.card_le_card hsub
      _ ≤ bucketEdgeCount G S' i B + inc.card := Finset.card_union_le _ _
      _ ≤ bucketEdgeCount G S' i B + inducedDegree G S' v.1 :=
          Nat.add_le_add_left Finset.card_image_le _
  have h1 : (bucketEdgeCount G S' i Z' : ℝ) ≤
      (bucketEdgeCount G S' i Z : ℝ) + (inducedDegree G S' v.1 : ℝ) := by
    exact_mod_cast hdiff_le Z' Z fun w hw => Function.update_of_ne hw c Z
  have h2 : (bucketEdgeCount G S' i Z : ℝ) ≤
      (bucketEdgeCount G S' i Z' : ℝ) + (inducedDegree G S' v.1 : ℝ) := by
    exact_mod_cast hdiff_le Z Z' fun w hw => (Function.update_of_ne hw c Z).symm
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 4.3 (`lem:whp-fixed-bucket-conc`, `main.tex:1017-1037`)**:
for any fixed bucket `i : Fin k` and `t ≥ 0` (when `Δ' > 0` and `m' > 0`),
`Pr[|X_i - m' / k^2| > t] ≤ 2 * exp(-t^2 / (Δ' * m'))`. -/
theorem fixed_bucket_edge_conc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S' : Finset V) {k : ℕ} [NeZero k] (i : Fin k)
    (hΔ_pos : 0 < inducedMaxDegree G S') (hm_pos : 0 < inducedEdgeCount G S')
    {t : ℝ} (ht : 0 ≤ t) :
    ((randomPartitionPMF S' k).toOuterMeasure
      {Z | t < |(bucketEdgeCount G S' i Z : ℝ) -
        (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2|}).toReal ≤
      2 * Real.exp (-t ^ 2 / ((inducedMaxDegree G S' : ℝ) * (inducedEdgeCount G S' : ℝ))) := by
  have hmcd := mcdiarmid_bounded_differences (bucketEdgeCount_hasLipschitz G S' i)
    (fun _ : S' => PMF.uniformOfFintype (Fin k)) ht
  rw [show Cslib.Probability.PMF.pi (fun _ : S' => PMF.uniformOfFintype (Fin k)) =
    randomPartitionPMF S' k from rfl, randomPartition_expect_bucketEdges G S' i] at hmcd
  refine hmcd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  -- `∑ v : S', deg(v)^2 = ∑ v ∈ S', deg(v)^2 ≤ Δ' * ∑ deg(v) = 2 Δ' m'`
  have hsum_sq_eq : ∑ v : S', (inducedDegree G S' v.1 : ℝ) ^ 2 =
      ∑ v ∈ S', (inducedDegree G S' v : ℝ) ^ 2 :=
    Finset.sum_coe_sort S' (fun v => (inducedDegree G S' v : ℝ) ^ 2)
  rw [hsum_sq_eq]
  have hsum_sq_le : ∑ v ∈ S', (inducedDegree G S' v : ℝ) ^ 2 ≤
      2 * ((inducedMaxDegree G S' : ℝ) * (inducedEdgeCount G S' : ℝ)) := by
    calc ∑ v ∈ S', (inducedDegree G S' v : ℝ) ^ 2
        = ∑ v ∈ S', (inducedDegree G S' v : ℝ) * (inducedDegree G S' v : ℝ) := by simp [sq]
      _ ≤ ∑ v ∈ S', (inducedMaxDegree G S' : ℝ) * (inducedDegree G S' v : ℝ) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
            (by exact_mod_cast inducedDegree_le_maxDegree G S' hv) (Nat.cast_nonneg _)
      _ = (inducedMaxDegree G S' : ℝ) * (∑ v ∈ S', (inducedDegree G S' v : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * ((inducedMaxDegree G S' : ℝ) * (inducedEdgeCount G S' : ℝ)) := by
          have hhs : ∑ v ∈ S', (inducedDegree G S' v : ℝ) = 2 * (inducedEdgeCount G S' : ℝ) := by
            exact_mod_cast sum_inducedDegree_eq_twice_edges G S'
          rw [hhs]; ring
  have hsum_sq_pos : 0 < ∑ v ∈ S', (inducedDegree G S' v : ℝ) ^ 2 := by
    have hne : ∃ v ∈ S', 0 < inducedDegree G S' v := by
      by_contra hnone
      push Not at hnone
      have hsup0 : inducedMaxDegree G S' = 0 := Nat.eq_zero_of_le_zero
        (Finset.sup_le fun v hv => hnone v hv)
      omega
    obtain ⟨v₀, hv₀, hdeg0⟩ := hne
    have hterm : 0 < (inducedDegree G S' v₀ : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hdeg0)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun v => (inducedDegree G S' v : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) hv₀)
  have hden_pos : 0 < (inducedMaxDegree G S' : ℝ) * (inducedEdgeCount G S' : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hΔ_pos) (Nat.cast_pos.mpr hm_pos)
  rw [show -2 * t ^ 2 / ∑ v ∈ S', (inducedDegree G S' v : ℝ) ^ 2 =
      -(2 * t ^ 2 / ∑ v ∈ S', (inducedDegree G S' v : ℝ) ^ 2) by ring,
    neg_div, neg_le_neg_iff, div_le_div_iff₀ hden_pos hsum_sq_pos]
  nlinarith only [hsum_sq_le, sq_nonneg t]

/-! ### Theorem 4.1: Balanced Culled Partition (`thm:Balanced culled partition`,
  `main.tex:1039-1048`) -/

/-- Randomized two-stage algorithm (Stages I + II) producing a partition `(C, bucket)` with work
`O(m + n)` and depth `O(log^2 n)` (`main.tex:963-1048`). -/
noncomputable def culledPartitionAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) [NeZero k] (logn : ℝ) :
    RandParAlg (Finset V × (V → Fin k)) :=
  let R := Nat.clog 2 (G.edgeFinset.card + 1)
  let S' := cullIter G k logn R Finset.univ
  let C := Finset.univ \ S'
  let stage1Cost : WorkDepth :=
    ⟨cullIterWork G k logn R Finset.univ + Fintype.card V + 1,
      (R + 1) * logDepth (Fintype.card V + G.edgeFinset.card)⟩
  let stage2Cost : WorkDepth := ⟨Fintype.card V + 1, logDepth (Fintype.card V)⟩
  (randomPartitionPMF S' k).map fun Z =>
    let bucket : V → Fin k := fun v => if hv : v ∈ S' then Z ⟨v, hv⟩ else ⟨0, NeZero.pos k⟩
    ⟨(C, bucket), WorkDepth.seq stage1Cost stage2Cost⟩

/-- **Theorem 4.1 (`thm:Balanced culled partition`, `main.tex:1045-1048`)**:
For any `n = |V| ≥ 3`, `k ≥ 1`, and target exponent `c_log > 0`, running Stages I and II with
parameter `logn = c_log * Real.log n`:
1. Always takes at most `2 * m + 2 * n + 2 = O(m + n)` work and
   `((Nat.clog 2 (m + 1) + 2) * logDepth (n + m)) = O(log^2 n)` depth deterministically;
2. Produces a genuine `CulledBalancedPartition G k (4 * (Nat.clog 2 (m + 1)) * k^4 * c_log * log n)
   (2 * m / k^2)` (with `|C| ≤ 2 * m` unconditionally) except with probability at most
   `2 * k * n ^ (-c_log)`. -/
theorem balanced_culled_partition_whp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) {k : ℕ} [NeZero k] {c_log : ℝ}
    (hc : 0 < c_log) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let R := Nat.clog 2 (m + 1)
    let logn := c_log * Real.log (n : ℝ)
    let alg := culledPartitionAlg G k logn
    let cb : ℝ := (R : ℝ) * (4 * (k : ℝ) ^ 4 * logn)
    let eb : ℝ := 2 * (m : ℝ) / (k : ℝ) ^ 2
    (∀ r ∈ alg.support,
      r.cost.work ≤ 2 * m + 2 * n + 2 ∧
      r.cost.depth ≤ (R + 2) * logDepth (n + m) ∧
      (r.val.1.card : ℝ) ≤ cb ∧
      r.val.1.card ≤ 2 * m) ∧
    (alg.toOuterMeasure
      {r | ¬(∃ P : CulledBalancedPartition G k cb eb,
        P.culled = r.val.1 ∧ P.bucket = r.val.2)}).toReal ≤
      2 * (k : ℝ) * (n : ℝ) ^ (-c_log) := by
  intro n m R logn alg cb eb
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogn_pos : 0 < logn := mul_pos hc hlog_pos
  have hk_pos : 1 ≤ k := NeZero.pos k
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  set S' := cullIter G k logn R Finset.univ
  have hΔ_le : (inducedMaxDegree G S' : ℝ) ≤ cullThreshold (inducedEdgeCount G S') k logn :=
    cullIter_maxDegree_le G hk_pos hlogn_pos
  have hC_bounds := cullIter_culled_card_le G hk_pos hlogn_pos R Finset.univ
  have hwork_s1 : cullIterWork G k logn R Finset.univ ≤ 2 * m := by
    simpa [m, inducedEdgeCount_univ] using cullIter_work_le G hk_pos hlogn_pos R Finset.univ
  constructor
  · intro r hr
    simp only [alg, culledPartitionAlg, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨Z, _, rfl⟩
    refine ⟨?_, ?_, hC_bounds.1, ?_⟩
    · simp only [WorkDepth.seq_work]
      change cullIterWork G k logn R Finset.univ + n + 1 + (n + 1) ≤ 2 * m + 2 * n + 2
      omega
    · simp only [WorkDepth.seq_depth]
      have hld : logDepth n ≤ logDepth (n + m) := by
        rw [logDepth_eq, logDepth_eq]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      change (R + 1) * logDepth (n + m) + logDepth n ≤ (R + 2) * logDepth (n + m)
      nlinarith only [hld]
    · have h2 : (Finset.univ \ S').card ≤ 2 * (m - inducedEdgeCount G S') := by
        simpa [m, inducedEdgeCount_univ] using hC_bounds.2
      change (Finset.univ \ S').card ≤ 2 * m
      omega
  · -- Failure probability bound via Lemma 4.3 + union bound over `Fin k`
    let stage1Cost : WorkDepth :=
      ⟨cullIterWork G k logn R Finset.univ + n + 1, (R + 1) * logDepth (n + m)⟩
    let stage2Cost : WorkDepth := ⟨n + 1, logDepth n⟩
    let f : (S' → Fin k) → ParResult (Finset V × (V → Fin k)) := fun Z =>
      ⟨(Finset.univ \ S', fun v => if hv : v ∈ S' then Z ⟨v, hv⟩ else ⟨0, NeZero.pos k⟩),
        WorkDepth.seq stage1Cost stage2Cost⟩
    rw [show alg = (randomPartitionPMF S' k).map f from rfl, PMF.toOuterMeasure_map_apply]
    have hm'_le_m : inducedEdgeCount G S' ≤ m := by
      simpa [m, inducedEdgeCount_univ] using inducedEdgeCount_mono G (Finset.subset_univ S')
    have hpre_sub : f ⁻¹'
          {r | ¬(∃ P : CulledBalancedPartition G k cb eb, P.culled = r.val.1 ∧
            P.bucket = r.val.2)} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin k)),
          {Z : S' → Fin k | (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2 <
            |(bucketEdgeCount G S' i Z : ℝ) - (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2|} := by
      intro Z hZ
      by_contra hnot
      simp only [Set.mem_iUnion₂, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      apply hZ
      refine ⟨⟨Finset.univ \ S',
        fun v => if hv : v ∈ S' then Z ⟨v, hv⟩ else ⟨0, NeZero.pos k⟩,
        hC_bounds.1, ?_⟩, rfl, rfl⟩
      intro i
      have hsdiff : Finset.univ \ (Finset.univ \ S') = S' :=
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ S')
      rw [hsdiff]
      have hbeq := bucketEdgeCount_eq_inducedEdgeCount G S' i Z
        (fun v => if hv : v ∈ S' then Z ⟨v, hv⟩ else ⟨0, NeZero.pos k⟩)
        (fun v => by simp [v.2])
      rw [← hbeq]
      have habs := (abs_sub_le_iff.mp (hnot i trivial)).1
      have hm'_r : (inducedEdgeCount G S' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le_m
      have hdiv : (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2 ≤ (m : ℝ) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hm'_r (sq_nonneg _)
      dsimp only [eb]
      rw [mul_div_assoc]
      linarith only [habs, hdiv]
    refine (pmf_toReal_mono (randomPartitionPMF S' k) hpre_sub).trans
      ((pmf_toReal_biUnion_le (randomPartitionPMF S' k) Finset.univ _).trans ?_)
    have heach : ∀ i : Fin k,
        ((randomPartitionPMF S' k).toOuterMeasure
          {Z | (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2 <
            |(bucketEdgeCount G S' i Z : ℝ) - (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2|}).toReal ≤
          2 * (n : ℝ) ^ (-c_log) := by
      intro i
      rcases Nat.eq_zero_or_pos (inducedEdgeCount G S') with hm0 | hm'_pos
      · have hempty : {Z : S' → Fin k | (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2 <
            |(bucketEdgeCount G S' i Z : ℝ) - (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2|} = ∅ := by
          ext Z
          have hb0 : bucketEdgeCount G S' i Z = 0 := Nat.eq_zero_of_le_zero
            ((Finset.card_filter_le _ _).trans (by simpa [inducedEdgeCount] using hm0.le))
          simp [hm0, hb0]
        rw [hempty, measure_empty, ENNReal.toReal_zero]
        positivity
      · have hΔ'_pos : 0 < inducedMaxDegree G S' := by
          by_contra h0
          have hΔ0 : inducedMaxDegree G S' = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
          have hsum0 : ∑ v ∈ S', inducedDegree G S' v = 0 :=
            Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero
              ((inducedDegree_le_maxDegree G S' hv).trans hΔ0.le)
          rw [sum_inducedDegree_eq_twice_edges] at hsum0
          omega
        have hconc := fixed_bucket_edge_conc G S' i hΔ'_pos hm'_pos
          (t := (inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2) (by positivity)
        refine hconc.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        rw [Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        have hΔm_pos : 0 < (inducedMaxDegree G S' : ℝ) * (inducedEdgeCount G S' : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hΔ'_pos) (Nat.cast_pos.mpr hm'_pos)
        rw [neg_div, show Real.log (n : ℝ) * -c_log = -logn by dsimp only [logn]; ring,
          neg_le_neg_iff, le_div_iff₀ hΔm_pos]
        have hΔ_mul : (inducedMaxDegree G S' : ℝ) * ((k : ℝ) ^ 4 * logn) ≤
            (inducedEdgeCount G S' : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hΔ_le
        have hsq : ((inducedEdgeCount G S' : ℝ) / (k : ℝ) ^ 2) ^ 2 =
            (inducedEdgeCount G S' : ℝ) ^ 2 / (k : ℝ) ^ 4 := by ring
        rw [hsq, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hΔ_mul (Nat.cast_nonneg (α := ℝ)
          (inducedEdgeCount G S'))
        linarith [show logn * ((inducedMaxDegree G S' : ℝ) * (inducedEdgeCount G S' : ℝ)) *
            (k : ℝ) ^ 4 =
            (inducedMaxDegree G S' : ℝ) * ((k : ℝ) ^ 4 * logn) * (inducedEdgeCount G S' : ℝ) by
            ring,
          show (inducedEdgeCount G S' : ℝ) * (inducedEdgeCount G S' : ℝ) =
            (inducedEdgeCount G S' : ℝ) ^ 2 by ring]
    calc ∑ i : Fin k, ((randomPartitionPMF S' k).toOuterMeasure _).toReal
        ≤ ∑ _i : Fin k, (2 * (n : ℝ) ^ (-c_log)) := Finset.sum_le_sum fun i _ => heach i
      _ = 2 * (k : ℝ) * (n : ℝ) ^ (-c_log) := by simp; ring

/-! ### Section 4.3.3: Graph Reorganization by Partition Index (`main.tex:1050-1064`) -/

/-- Partition index of each vertex `v : V` into `Fin (k + 1)`: buckets `0, ..., k - 1` for
`v ∉ C`, and index `k` for culled vertices `v ∈ C` (`main.tex:1054-1060`). -/
@[expose]
def partitionIndex {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) (v : V) : Fin (k + 1) :=
  if v ∈ P.culled then Fin.last k else (P.bucket v).castSucc

/-- For `v ∈ P.culled`, `partitionIndex P v = Fin.last k`. -/
theorem partitionIndex_of_mem_culled {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) {v : V} (hv : v ∈ P.culled) :
    partitionIndex P v = Fin.last k := by
  simp [partitionIndex, hv]

/-- For `v ∉ P.culled`, `partitionIndex P v = (P.bucket v).castSucc`. -/
theorem partitionIndex_of_notMem_culled {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) {v : V} (hv : v ∉ P.culled) :
    partitionIndex P v = (P.bucket v).castSucc := by
  simp [partitionIndex, hv]

/-- Reorganizing a vertex list `verts` and each vertex's adjacency list `adj v` by `partitionIndex`
via integer counting sort (Corollary 3.1) groups vertices by piece and splits every adjacency list
into internal neighbors (`partitionIndex u = partitionIndex v`) and cut neighbors
(`main.tex:1054-1063`). -/
theorem graph_reorganization_correct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {cb eb : ℝ}
    (P : CulledBalancedPartition G k cb eb) (verts : List V) (adj : V → List V) :
    let sortedVerts := (parCountingSort (partitionIndex P) verts).val
    let sortedAdj : V → List V := fun v => (parCountingSort (partitionIndex P) (adj v)).val
    sortedVerts.Perm verts ∧
    sortedVerts.Pairwise (fun u v => partitionIndex P u ≤ partitionIndex P v) ∧
    (∀ v : V, (sortedAdj v).Perm (adj v) ∧
      (sortedAdj v).Pairwise (fun u w => partitionIndex P u ≤ partitionIndex P w) ∧
      IsSemisorted (partitionIndex P) (sortedAdj v)) := by
  refine ⟨parCountingSort_perm _ verts, parCountingSort_sorted _ verts, fun v => ?_⟩
  exact ⟨parCountingSort_perm _ (adj v), parCountingSort_sorted _ (adj v),
    isSemisorted_of_pairwise_le _ (parCountingSort_sorted _ (adj v))⟩

end Papers.arxiv_2603_00898
