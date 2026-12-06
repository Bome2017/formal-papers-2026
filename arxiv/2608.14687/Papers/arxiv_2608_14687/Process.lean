module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Pawel Pralat,
   "Triangle-Saturated Graphs in the Semi-Random Graph Process", arXiv:2608.14687,
   https://arxiv.org/abs/2608.14687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2608_14687.CouponCollector
public import Papers.arxiv_2608_14687.Saturation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Semi-Random Graph Process, Online and Offline Strategies, and Threshold Round Counts

This module formalizes the semi-random graph process on `Fin n` over `m` rounds, its multigraph
history and underlying simple graph, offline and online strategies, randomized-to-deterministic
reductions, the saturation round-count thresholds $w_{\mathrm{off}}(n, H)$ and
$w_{\mathrm{on}}(n, H)$, and shared deterministic cross-pair bounds under standard Lean axioms:

1. **Multigraph history and underlying simple graph**: given a vertex presentation trajectory
   `u : Fin m → Fin n` and strategy choices `v : Fin m → Fin n`, `multigraphEdges v u s` records
   the exact multiset of undirected edges (retaining loops and parallel edges) added in rounds
   `t < s`. For an `OfflineStrategy n m`, `processGraphPrefix σ u s` and `processGraph σ u` form
   the underlying simple graphs via joins of `SimpleGraph.edge`, which we prove coincide with
   `SimpleGraph.fromEdgeSet` applied to `multigraphEdges` (deleting loops and collapsing parallel
   edges), together with computable adjacency decidability, edge-count bounds, and handshake
   degree-sum bounds.
2. **Online strategies, prefix invariance, and randomized strategies**: `IsOnlineStrategy σ`
   expresses causal non-anticipativity (`σ u t` depends only on `u s` for `s ≤ t`), while
   `onlineStrategyOfStep` constructs an online strategy recursively from a step rule inspecting the
   multigraph history `H_{t-1}` and current vertex `u_t`. We establish prefix restriction via
   `restrictOnlineStrategy`, step-`t` expected degree bounds, and finite-partition averaging
   (`exists_deterministic_offlineStrategy_ge`, `exists_deterministic_onlineStrategy_ge`) showing
   that deterministic strategies achieve at least the success probability of any measurable
   randomized strategy.
3. **Threshold round counts $w_{\mathrm{off}}(n, H)$ and $w_{\mathrm{on}}(n, H)$**: we define
   `AchievableOffline`, `AchievableOnline`, `wOff`, and `wOn`, prove round-count monotonicity via
   self-loop padding (`padStrategy`), verify nonemptiness for triangle-saturation via the constant
   star strategy (`constStarStrategy`), establish asymptotic upper and lower bridge lemmas from
   with-high-probability bounds, and prove the universal `n - 1` lower bound.
4. **Unpresented independent sets and closed cross-pair bounds**: we prove that any subset `S` of
   unpresented vertices forms an independent set whose neighborhood multiplicity from any vertex
   `w` is at most its presentation count, bound `#(edgeCrossPairs G S)` and
   `#(closedCrossPairs G S)` (including single-edge step closure), and deduce the pigeonhole
   non-saturation criterion `not_isTriangleSaturated_of_edge_add_closed_lt`.

## Main declarations

* `Papers.arxiv_2608_14687.OfflineStrategy`, `Papers.arxiv_2608_14687.multigraphEdges`,
  `Papers.arxiv_2608_14687.processGraphPrefix`, `Papers.arxiv_2608_14687.processGraph`,
  `Papers.arxiv_2608_14687.processGraphPrefix_eq_fromEdgeSet_multigraphEdges`,
  `Papers.arxiv_2608_14687.processGraph_eq_fromEdgeSet_multigraphEdges`:
  offline strategies, multigraph edge histories, and underlying simple graphs.
* `Papers.arxiv_2608_14687.IsOnlineStrategy`, `Papers.arxiv_2608_14687.onlineStrategyOfStep`,
  `Papers.arxiv_2608_14687.isOnlineStrategy_onlineStrategyOfStep`,
  `Papers.arxiv_2608_14687.restrictOnlineStrategy`,
  `Papers.arxiv_2608_14687.exists_deterministic_offlineStrategy_ge`,
  `Papers.arxiv_2608_14687.exists_deterministic_onlineStrategy_ge`:
  online strategies, step-by-step multigraph-history constructor, prefix restriction, and
  randomized-to-deterministic reductions.
* `Papers.arxiv_2608_14687.AchievableOffline`, `Papers.arxiv_2608_14687.AchievableOnline`,
  `Papers.arxiv_2608_14687.wOff`, `Papers.arxiv_2608_14687.wOn`,
  `Papers.arxiv_2608_14687.eventually_wOff_triangle_le_of_whp`,
  `Papers.arxiv_2608_14687.eventually_wOn_triangle_le_of_whp`,
  `Papers.arxiv_2608_14687.eventually_lt_wOff_triangle_of_whp`,
  `Papers.arxiv_2608_14687.eventually_lt_wOn_triangle_of_whp`,
  `Papers.arxiv_2608_14687.sub_one_le_wOff_triangle`,
  `Papers.arxiv_2608_14687.sub_one_le_wOn_triangle`:
  threshold round counts, asymptotic high-probability bridges, and the universal `n - 1` lower
  bound.
* `Papers.arxiv_2608_14687.isIndepSet_of_subset_unpresentedSetPrefix`,
  `Papers.arxiv_2608_14687.card_neighborFinset_inter_le_presentationCountPrefix`,
  `Papers.arxiv_2608_14687.closedCrossPairs`, `Papers.arxiv_2608_14687.edgeCrossPairs`,
  `Papers.arxiv_2608_14687.card_edgeCrossPairs_le_card_edgeFinset`,
  `Papers.arxiv_2608_14687.card_closedCrossPairs_le_sum_mul`,
  `Papers.arxiv_2608_14687.card_closedCrossPairs_processGraphPrefix_le`,
  `Papers.arxiv_2608_14687.not_isTriangleSaturated_of_edge_add_closed_lt`:
  shared structural bounds on unpresented sets, closed cross-pairs, and non-saturation.

## Source correspondence

Corresponds to `arXiv:2608.14687` (`main.tex`):

* Section 1 and Subsection 1.1 (lines 150–181): multigraph history $H_t$, underlying simple graph
  $G_t$, online and offline strategies, randomized triangle-free coupling remarks, threshold round
  counts $w_{\mathrm{on}}(n, H)$ and $w_{\mathrm{off}}(n, H)$, high-probability proof reductions,
  and the universal $n - 1$ lower bound.
* Section 3 (lines 338–366) and Section 4 (lines 376–382, 420–428, 525–596): constant star
  strategy, independence of unpresented vertex sets, presentation-multiplicity bound on edges into
  unpresented sets, closed cross-pair sum bound, single-step newly closed cross-pair bound, and
  conditional expected degree bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_14687

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Multigraph Trajectory History, Underlying Simple Graph, and Offline Strategies -/

section ProcessGraph

/-- An offline strategy for the `m`-round semi-random graph process on `Fin n`: given the full
sequence of presented vertices `u : Fin m → Fin n` and a round `t : Fin m`, `σ u t` selects the
partner vertex `v_t ∈ Fin n`. -/
abbrev OfflineStrategy (n m : ℕ) : Type :=
  (Fin m → Fin n) → Fin m → Fin n

/-- Multiset of undirected multigraph edges (including self-loops and parallel edges) added during
rounds `t < s` from presented vertices `u` and chosen vertices `v`. -/
def multigraphEdges {n m : ℕ} (v : Fin m → Fin n) (u : Fin m → Fin n) (s : ℕ) :
    Multiset (Sym2 (Fin n)) :=
  ((Finset.univ.filter (fun t : Fin m ↦ t.val < s)).val).map (fun t ↦ s(u t, v t))

theorem multigraphEdges_def {n m : ℕ} (v : Fin m → Fin n) (u : Fin m → Fin n) (s : ℕ) :
    multigraphEdges v u s =
      ((Finset.univ.filter (fun t : Fin m ↦ t.val < s)).val).map (fun t ↦ s(u t, v t)) := by
  rfl

@[simp, grind =]
theorem mem_multigraphEdges_iff {n m : ℕ} {v u : Fin m → Fin n} {s : ℕ} {e : Sym2 (Fin n)} :
    e ∈ multigraphEdges v u s ↔ ∃ t : Fin m, t.val < s ∧ s(u t, v t) = e := by
  simp [multigraphEdges_def]

@[simp]
theorem multigraphEdges_zero {n m : ℕ} (v u : Fin m → Fin n) :
    multigraphEdges v u 0 = 0 := by simp [multigraphEdges_def]

/-- For `m ≤ s`, the multigraph edge history up to `s` contains all `m` rounds. -/
theorem multigraphEdges_of_ge {n m : ℕ} (v u : Fin m → Fin n) {s : ℕ} (hs : m ≤ s) :
    multigraphEdges v u s = (Finset.univ.val).map (fun t : Fin m ↦ s(u t, v t)) := by
  rw [multigraphEdges_def]; congr 2; ext t; simp [t.isLt.trans_le hs]

/-- Step-`s` recursion for the multigraph edge history when `s < m`. -/
theorem multigraphEdges_succ {n m : ℕ} (v u : Fin m → Fin n) {s : ℕ} (hs : s < m) :
    multigraphEdges v u (s + 1) = s(u ⟨s, hs⟩, v ⟨s, hs⟩) ::ₘ multigraphEdges v u s := by
  rw [multigraphEdges_def, multigraphEdges_def]
  have hfilt : Finset.univ.filter (fun t : Fin m ↦ t.val < s + 1) =
      insert ⟨s, hs⟩ (Finset.univ.filter (fun t : Fin m ↦ t.val < s)) := by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hfilt, insert_val_of_notMem (by simp), Multiset.map_cons]

private theorem card_filter_lt_eq_min (m s : ℕ) :
    #(Finset.univ.filter (fun t : Fin m ↦ t.val < s)) = min s m := by
  rw [← Fintype.card_fin (min s m), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (t : Fin m) ht ↦ (⟨t.val, lt_min (mem_filter.mp ht).2 t.isLt⟩ : Fin (min s m)))
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := min s m)) h)) ?_
  intro i _
  exact ⟨⟨i.val, i.isLt.trans_le (min_le_right s m)⟩,
    mem_filter.mpr ⟨mem_univ _, i.isLt.trans_le (min_le_left s m)⟩, Fin.ext rfl⟩

/-- The multigraph edge history up to step `s` has cardinality `min s m`. -/
theorem card_multigraphEdges {n m : ℕ} (v u : Fin m → Fin n) (s : ℕ) :
    (multigraphEdges v u s).card = min s m := by
  rw [multigraphEdges_def, Multiset.card_map, ← Finset.card_def, card_filter_lt_eq_min]

/-- Underlying simple graph on `Fin n` formed during the first `s` rounds (`t.val < s`) of
trajectory `u` under strategy `σ`. -/
def processGraphPrefix {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) (s : ℕ) :
    SimpleGraph (Fin n) :=
  ⨆ (t : Fin m) (_ : t.val < s), SimpleGraph.edge (u t) (σ u t)

theorem processGraphPrefix_def {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) (s : ℕ) :
    processGraphPrefix σ u s = ⨆ (t : Fin m) (_ : t.val < s), SimpleGraph.edge (u t) (σ u t) := by
  rfl

/-- Underlying simple graph on `Fin n` formed after all `m` rounds of trajectory `u` under
strategy `σ`. -/
def processGraph {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) :
    SimpleGraph (Fin n) :=
  ⨆ t : Fin m, SimpleGraph.edge (u t) (σ u t)

theorem processGraph_def {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) :
    processGraph σ u = ⨆ t : Fin m, SimpleGraph.edge (u t) (σ u t) := by
  rfl

/-- Characterization of adjacency in `processGraphPrefix σ u s`. -/
theorem processGraphPrefix_adj_iff {n m : ℕ} {σ : OfflineStrategy n m} {u : Fin m → Fin n}
    {s : ℕ} {x y : Fin n} :
    (processGraphPrefix σ u s).Adj x y ↔
      x ≠ y ∧ ∃ t : Fin m, t.val < s ∧ (x = u t ∧ y = σ u t ∨ x = σ u t ∧ y = u t) := by
  rw [processGraphPrefix_def]
  simp only [SimpleGraph.iSup_adj, SimpleGraph.edge_adj]
  exact ⟨fun ⟨t, ht, hor, hne⟩ ↦ ⟨hne, t, ht, hor⟩, fun ⟨hne, t, ht, hor⟩ ↦ ⟨t, ht, hor, hne⟩⟩

/-- Characterization of adjacency in `processGraph σ u`. -/
theorem processGraph_adj_iff {n m : ℕ} {σ : OfflineStrategy n m} {u : Fin m → Fin n}
    {x y : Fin n} :
    (processGraph σ u).Adj x y ↔
      x ≠ y ∧ ∃ t : Fin m, (x = u t ∧ y = σ u t ∨ x = σ u t ∧ y = u t) := by
  rw [processGraph_def]
  simp only [SimpleGraph.iSup_adj, SimpleGraph.edge_adj]
  exact ⟨fun ⟨t, hor, hne⟩ ↦ ⟨hne, t, hor⟩, fun ⟨hne, t, hor⟩ ↦ ⟨t, hor, hne⟩⟩

/-- The underlying simple graph `processGraphPrefix σ u s` coincides with deleting loops and
collapsing parallel edges from the multigraph edge history `multigraphEdges (σ u) u s`. -/
theorem processGraphPrefix_eq_fromEdgeSet_multigraphEdges {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) :
    processGraphPrefix σ u s =
      SimpleGraph.fromEdgeSet {e | e ∈ multigraphEdges (σ u) u s} := by
  ext x y
  rw [processGraphPrefix_adj_iff, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    mem_multigraphEdges_iff]
  refine ⟨fun ⟨hne, t, ht, hor⟩ ↦ ⟨⟨t, ht, ?_⟩, hne⟩, fun ⟨⟨t, ht, heq⟩, hne⟩ ↦ ⟨hne, t, ht, ?_⟩⟩
  · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

@[simp]
theorem processGraphPrefix_zero {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) :
    processGraphPrefix σ u 0 = ⊥ := by ext x y; simp [processGraphPrefix_adj_iff]

@[simp]
theorem processGraph_zero {n : ℕ} (σ : OfflineStrategy n 0) (u : Fin 0 → Fin n) :
    processGraph σ u = ⊥ := by ext x y; simp [processGraph_adj_iff]

/-- When `m ≤ s`, `processGraphPrefix σ u s` equals the full-horizon graph `processGraph σ u`. -/
theorem processGraphPrefix_of_ge {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n)
    {s : ℕ} (hs : m ≤ s) :
    processGraphPrefix σ u s = processGraph σ u := by
  ext x y
  simp only [processGraphPrefix_adj_iff, processGraph_adj_iff]
  exact and_congr_right fun _ ↦ exists_congr fun t ↦ and_iff_right (t.isLt.trans_le hs)

@[simp]
theorem processGraphPrefix_self {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) :
    processGraphPrefix σ u m = processGraph σ u :=
  processGraphPrefix_of_ge σ u le_rfl

/-- The full-horizon simple graph `processGraph σ u` coincides with deleting loops and collapsing
parallel edges from the full multigraph edge history `multigraphEdges (σ u) u m`. -/
theorem processGraph_eq_fromEdgeSet_multigraphEdges {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) :
    processGraph σ u =
      SimpleGraph.fromEdgeSet {e | e ∈ multigraphEdges (σ u) u m} := by
  rw [← processGraphPrefix_self σ u, processGraphPrefix_eq_fromEdgeSet_multigraphEdges]

/-- Every edge chosen in round `t` with `t.val < s` is contained in `processGraphPrefix σ u s`. -/
theorem edge_le_processGraphPrefix {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n)
    {s : ℕ} (t : Fin m) (ht : t.val < s) :
    SimpleGraph.edge (u t) (σ u t) ≤ processGraphPrefix σ u s := by
  rw [processGraphPrefix_def]
  exact le_iSup₂ (f := fun (r : Fin m) (_ : r.val < s) ↦ SimpleGraph.edge (u r) (σ u r)) t ht

/-- Every edge chosen in round `t` is contained in `processGraph σ u`. -/
theorem edge_le_processGraph {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n)
    (t : Fin m) :
    SimpleGraph.edge (u t) (σ u t) ≤ processGraph σ u := by
  rw [processGraph_def]
  exact le_iSup (fun r : Fin m ↦ SimpleGraph.edge (u r) (σ u r)) t

/-- Step-`s` recursion for `processGraphPrefix` when `s < m`. -/
theorem processGraphPrefix_succ {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n)
    {s : ℕ} (hs : s < m) :
    processGraphPrefix σ u (s + 1) =
      processGraphPrefix σ u s ⊔ SimpleGraph.edge (u ⟨s, hs⟩) (σ u ⟨s, hs⟩) := by
  ext x y
  simp only [processGraphPrefix_adj_iff, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ⟨hne, t, ht, hor⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
    · exact .inl ⟨hne, t, hlt, hor⟩
    · have ht_eq : t = ⟨s, hs⟩ := Fin.ext heq
      subst ht_eq; exact .inr ⟨hor, hne⟩
  · rintro (⟨hne, t, hlt, hor⟩ | ⟨hor, hne⟩)
    · exact ⟨hne, t, Nat.lt_succ_of_lt hlt, hor⟩
    · exact ⟨hne, ⟨s, hs⟩, Nat.lt_succ_self s, hor⟩

/-- Monotonicity of `processGraphPrefix` in the number of rounds `s`. -/
theorem processGraphPrefix_mono {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    processGraphPrefix σ u s₁ ≤ processGraphPrefix σ u s₂ := by
  intro x y hadj
  obtain ⟨hne, t, ht, hor⟩ := processGraphPrefix_adj_iff.mp hadj
  exact processGraphPrefix_adj_iff.mpr ⟨hne, t, ht.trans_le hs, hor⟩

/-- Every prefix graph `processGraphPrefix σ u s` is a subgraph of `processGraph σ u`. -/
theorem processGraphPrefix_le_processGraph {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) :
    processGraphPrefix σ u s ≤ processGraph σ u := by
  intro x y hadj
  obtain ⟨hne, t, _, hor⟩ := processGraphPrefix_adj_iff.mp hadj
  exact processGraph_adj_iff.mpr ⟨hne, t, hor⟩

/-- Computable adjacency decidability for `processGraphPrefix σ u s`. -/
instance instDecidableRelProcessGraphPrefixAdj {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) :
    DecidableRel (processGraphPrefix σ u s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ processGraphPrefix_adj_iff

/-- Computable adjacency decidability for `processGraph σ u`. -/
instance instDecidableRelProcessGraphAdj {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) :
    DecidableRel (processGraph σ u).Adj :=
  fun _ _ ↦ decidable_of_iff' _ processGraph_adj_iff

private lemma edgeFinset_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [i₁ : DecidableRel G₁.Adj] [i₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset = G₂.edgeFinset := by
  subst h; obtain rfl := Subsingleton.elim i₁ i₂; rfl

private lemma neighborFinset_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [i₁ : DecidableRel G₁.Adj] [i₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (w : V) :
    G₁.neighborFinset w = G₂.neighborFinset w := by
  subst h; obtain rfl := Subsingleton.elim i₁ i₂; rfl

private lemma degree_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [i₁ : DecidableRel G₁.Adj] [i₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (w : V) :
    G₁.degree w = G₂.degree w := by
  subst h; obtain rfl := Subsingleton.elim i₁ i₂; rfl

/-- After `s` steps of an `m`-round trajectory, `processGraphPrefix σ u s` has at most `min s m`
edges. -/
theorem card_edgeFinset_processGraphPrefix_le {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) :
    #(processGraphPrefix σ u s).edgeFinset ≤ min s m := by
  have hsub : (processGraphPrefix σ u s).edgeFinset ⊆
      (Finset.univ.filter (fun t : Fin m ↦ t.val < s)).image (fun t ↦ s(u t, σ u t)) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    have hadj : (processGraphPrefix σ u s).Adj x y := SimpleGraph.mem_edgeFinset.mp he
    obtain ⟨_, t, ht, hor⟩ := processGraphPrefix_adj_iff.mp hadj
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_filter_lt_eq_min m s))

/-- After `m` rounds, `processGraph σ u` has at most `m` edges. -/
theorem card_edgeFinset_processGraph_le {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) :
    #(processGraph σ u).edgeFinset ≤ m := by
  rw [← edgeFinset_congr (processGraphPrefix_self σ u)]
  exact (card_edgeFinset_processGraphPrefix_le σ u m).trans (min_le_right m m)

/-- Handshake degree-sum bound on any vertex subset `S` for `processGraphPrefix σ u s`:
`∑ w ∈ S, deg(w) ≤ 2 * s`. -/
theorem sum_degree_processGraphPrefix_le {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) (S : Finset (Fin n)) :
    ∑ w ∈ S, (processGraphPrefix σ u s).degree w ≤ 2 * s := by
  calc
    ∑ w ∈ S, (processGraphPrefix σ u s).degree w
        ≤ ∑ w : Fin n, (processGraphPrefix σ u s).degree w :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * #(processGraphPrefix σ u s).edgeFinset :=
      SimpleGraph.sum_degrees_eq_twice_card_edges (processGraphPrefix σ u s)
    _ ≤ 2 * min s m := Nat.mul_le_mul_left 2 (card_edgeFinset_processGraphPrefix_le σ u s)
    _ ≤ 2 * s := Nat.mul_le_mul_left 2 (min_le_left s m)

/-- Handshake degree-sum bound on any vertex subset `S` for `processGraph σ u`:
`∑ w ∈ S, deg(w) ≤ 2 * m`. -/
theorem sum_degree_processGraph_le {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (S : Finset (Fin n)) :
    ∑ w ∈ S, (processGraph σ u).degree w ≤ 2 * m := by
  have hcongr : ∑ w ∈ S, (processGraph σ u).degree w =
      ∑ w ∈ S, (processGraphPrefix σ u m).degree w :=
    Finset.sum_congr rfl fun w _ ↦ (degree_congr (processGraphPrefix_self σ u) w).symm
  exact hcongr.trans_le (sum_degree_processGraphPrefix_le σ u m S)

end ProcessGraph

/-! ### Online Strategies, Prefix Invariance, and Randomized Strategies -/

section OnlineStrategy

/-- A strategy `σ : OfflineStrategy n m` is *online* (causal / non-anticipative) if at every
round `t : Fin m`, the choice `σ u t` depends only on the vertices `u s` presented in rounds
`s ≤ t`. -/
def IsOnlineStrategy {n m : ℕ} (σ : OfflineStrategy n m) : Prop :=
  ∀ (u u' : Fin m → Fin n) (t : Fin m),
    (∀ s : Fin m, s.val ≤ t.val → u s = u' s) → σ u t = σ u' t

theorem isOnlineStrategy_def {n m : ℕ} (σ : OfflineStrategy n m) :
    IsOnlineStrategy σ =
      (∀ (u u' : Fin m → Fin n) (t : Fin m),
        (∀ s : Fin m, s.val ≤ t.val → u s = u' s) → σ u t = σ u' t) := by
  rfl

@[simp, grind =]
theorem isOnlineStrategy_iff {n m : ℕ} {σ : OfflineStrategy n m} :
    IsOnlineStrategy σ ↔
      ∀ (u u' : Fin m → Fin n) (t : Fin m),
        (∀ s : Fin m, s.val ≤ t.val → u s = u' s) → σ u t = σ u' t := by
  rfl

/-- Explicit step-by-step online strategy constructor: given a decision rule `step` that at each
round `t : Fin m` inspects the multigraph edge history `H_{t-1}` from rounds `s < t` and the
currently presented vertex `u_t`, recursively builds the corresponding `OfflineStrategy n m`. -/
def onlineStrategyOfStep {n m : ℕ}
    (step : (t : Fin m) → Multiset (Sym2 (Fin n)) → Fin n → Fin n) :
    OfflineStrategy n m :=
  fun u t ↦
    step t
      (((Finset.univ.filter (fun s : Fin m ↦ s.val < t.val)).attach.val).map
        fun ⟨s, hs⟩ ↦
          have : s.val < t.val := (mem_filter.mp hs).2
          s(u s, onlineStrategyOfStep step u s))
      (u t)
termination_by _ t => t.val

/-- Unfolding equation for `onlineStrategyOfStep`: at round `t`, the chosen vertex equals `step`
evaluated on `t`, the multigraph edge history `multigraphEdges (onlineStrategyOfStep step u) u t`
of rounds `< t`, and the presented vertex `u t`. -/
theorem onlineStrategyOfStep_eq {n m : ℕ}
    (step : (t : Fin m) → Multiset (Sym2 (Fin n)) → Fin n → Fin n)
    (u : Fin m → Fin n) (t : Fin m) :
    onlineStrategyOfStep step u t =
      step t (multigraphEdges (onlineStrategyOfStep step u) u t.val) (u t) := by
  conv_lhs => rw [onlineStrategyOfStep]
  congr 1
  have hfn : (fun x : {s : Fin m // s ∈ Finset.univ.filter (fun s : Fin m ↦ s.val < t.val)} ↦
      s(u x.1, onlineStrategyOfStep step u x.1)) =
      (fun s : Fin m ↦ s(u s, onlineStrategyOfStep step u s)) ∘ Subtype.val := rfl
  rw [multigraphEdges_def, Finset.attach_val, hfn, ← Multiset.map_map, Multiset.attach_map_val]

/-- Every strategy constructed from a multigraph-history step rule via `onlineStrategyOfStep` is an
online strategy. -/
theorem isOnlineStrategy_onlineStrategyOfStep {n m : ℕ}
    (step : (t : Fin m) → Multiset (Sym2 (Fin n)) → Fin n → Fin n) :
    IsOnlineStrategy (onlineStrategyOfStep step) := by
  intro u u' t hu
  suffices ∀ k : ℕ, ∀ r : Fin m, r.val = k →
      (∀ s : Fin m, s.val ≤ r.val → u s = u' s) →
        onlineStrategyOfStep step u r = onlineStrategyOfStep step u' r from
    this t.val t rfl hu
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr hpre
    rw [onlineStrategyOfStep_eq, onlineStrategyOfStep_eq]
    have hhist : multigraphEdges (onlineStrategyOfStep step u) u r.val =
        multigraphEdges (onlineStrategyOfStep step u') u' r.val := by
      rw [multigraphEdges_def, multigraphEdges_def]
      refine Multiset.map_congr rfl fun s hs ↦ ?_
      have hslt : s.val < r.val := (mem_filter.mp (Finset.mem_def.mpr hs)).2
      rw [hpre s hslt.le,
        ih s.val (hr ▸ hslt) s rfl fun q hq ↦ hpre q (hq.trans hslt.le)]
    rw [hhist, hpre r le_rfl]

/-- Prefix invariance of `IsOnlineStrategy`: if `u` and `u'` agree on their `m₁`-prefix, then
`σ u t = σ u' t` for every round `t` with `t.val < m₁`. -/
theorem IsOnlineStrategy.apply_eq_of_restrictPrefix {n m₁ m : ℕ} (hm : m₁ ≤ m)
    {σ : OfflineStrategy n m} (hσ : IsOnlineStrategy σ) {u u' : Fin m → Fin n}
    (hu : restrictPrefix hm u = restrictPrefix hm u') {t : Fin m} (ht : t.val < m₁) :
    σ u t = σ u' t := by
  refine hσ u u' t fun s hs ↦ ?_
  simpa only [restrictPrefix_apply] using congrFun hu ⟨s.val, hs.trans_lt ht⟩

/-- Prefix invariance of `processGraphPrefix` up to any step `s ≤ m₁` for an online strategy. -/
theorem IsOnlineStrategy.processGraphPrefix_eq_of_restrictPrefix_of_le {n m₁ m : ℕ} (hm : m₁ ≤ m)
    {σ : OfflineStrategy n m} (hσ : IsOnlineStrategy σ) {u u' : Fin m → Fin n}
    (hu : restrictPrefix hm u = restrictPrefix hm u') {s : ℕ} (hs : s ≤ m₁) :
    processGraphPrefix σ u s = processGraphPrefix σ u' s := by
  ext x y
  simp only [processGraphPrefix_adj_iff]
  refine and_congr_right fun _ ↦ exists_congr fun t ↦ and_congr_right fun hts ↦ ?_
  have ht₁ : t.val < m₁ := hts.trans_le hs
  have hut : u t = u' t := by simpa only [restrictPrefix_apply] using congrFun hu ⟨t.val, ht₁⟩
  rw [hut, IsOnlineStrategy.apply_eq_of_restrictPrefix hm hσ hu ht₁]

/-- Prefix invariance of `processGraphPrefix σ u m₁` under `restrictPrefix hm u`. -/
theorem IsOnlineStrategy.processGraphPrefix_eq_of_restrictPrefix {n m₁ m : ℕ} (hm : m₁ ≤ m)
    {σ : OfflineStrategy n m} (hσ : IsOnlineStrategy σ) {u u' : Fin m → Fin n}
    (hu : restrictPrefix hm u = restrictPrefix hm u') :
    processGraphPrefix σ u m₁ = processGraphPrefix σ u' m₁ :=
  IsOnlineStrategy.processGraphPrefix_eq_of_restrictPrefix_of_le hm hσ hu le_rfl

/-- Canonical restriction of an `m`-round strategy `σ` to its first `m₁ ≤ m` rounds. -/
def restrictOnlineStrategy {n m₁ m : ℕ} (hm : m₁ ≤ m) (σ : OfflineStrategy n m) :
    OfflineStrategy n m₁ :=
  fun u₁ t ↦
    σ (fun s ↦ if hs : s.val < m₁ then u₁ ⟨s.val, hs⟩ else u₁ t) ⟨t.val, t.isLt.trans_le hm⟩

theorem restrictOnlineStrategy_def {n m₁ m : ℕ} (hm : m₁ ≤ m) (σ : OfflineStrategy n m) :
    restrictOnlineStrategy hm σ =
      fun u₁ t ↦
        σ (fun s ↦ if hs : s.val < m₁ then u₁ ⟨s.val, hs⟩ else u₁ t)
          ⟨t.val, t.isLt.trans_le hm⟩ := by
  rfl

/-- Restricting an online strategy to `m₁ ≤ m` rounds preserves `IsOnlineStrategy`. -/
theorem isOnlineStrategy_restrictOnlineStrategy {n m₁ m : ℕ} (hm : m₁ ≤ m)
    {σ : OfflineStrategy n m} (hσ : IsOnlineStrategy σ) :
    IsOnlineStrategy (restrictOnlineStrategy hm σ) := by
  intro u₁ u₁' t hu
  rw [restrictOnlineStrategy_def]
  refine hσ _ _ ⟨t.val, t.isLt.trans_le hm⟩ fun s hs ↦ ?_
  have hs₁ : s.val < m₁ := hs.trans_lt t.isLt
  simp only [hs₁, ↓reduceDIte]
  exact hu ⟨s.val, hs₁⟩ hs

/-- For an online strategy `σ`, evaluating `restrictOnlineStrategy hm σ` on `restrictPrefix hm u`
at round `t : Fin m₁` agrees with `σ u` at round `⟨t.val, t.isLt.trans_le hm⟩`. -/
theorem restrictOnlineStrategy_apply_restrictPrefix {n m₁ m : ℕ} (hm : m₁ ≤ m)
    {σ : OfflineStrategy n m} (hσ : IsOnlineStrategy σ) (u : Fin m → Fin n) (t : Fin m₁) :
    restrictOnlineStrategy hm σ (restrictPrefix hm u) t = σ u ⟨t.val, t.isLt.trans_le hm⟩ := by
  rw [restrictOnlineStrategy_def]
  refine hσ _ u ⟨t.val, t.isLt.trans_le hm⟩ fun s hs ↦ ?_
  have hs₁ : s.val < m₁ := hs.trans_lt t.isLt
  simp [hs₁, restrictPrefix_apply]

/-- For an online strategy `σ` and `m₁ ≤ m`, the `m₁`-step prefix graph `processGraphPrefix σ u m₁`
equals the full graph of `restrictOnlineStrategy hm σ` on `restrictPrefix hm u`. -/
theorem processGraphPrefix_eq_processGraph_restrictOnlineStrategy {n m₁ m : ℕ} (hm : m₁ ≤ m)
    {σ : OfflineStrategy n m} (hσ : IsOnlineStrategy σ) (u : Fin m → Fin n) :
    processGraphPrefix σ u m₁ =
      processGraph (restrictOnlineStrategy hm σ) (restrictPrefix hm u) := by
  ext x y
  simp only [processGraphPrefix_adj_iff, processGraph_adj_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht, hor⟩
    refine ⟨⟨t.val, ht⟩, ?_⟩
    rw [restrictOnlineStrategy_apply_restrictPrefix hm hσ u ⟨t.val, ht⟩, restrictPrefix_apply]
    exact hor
  · rintro ⟨t, hor⟩
    rw [restrictOnlineStrategy_apply_restrictPrefix hm hσ u t, restrictPrefix_apply] at hor
    exact ⟨⟨t.val, t.isLt.trans_le hm⟩, t.isLt, hor⟩

/-- Conditional expected degree bound at round `t : Fin m` for any online strategy `σ`: because
`processGraphPrefix σ u t.val` is determined by rounds `< t` while `u t` is independent and uniform
on `Fin n`, `𝔼[deg_{G_t}(u_t)] ≤ 2 * t / n`. -/
theorem expect_degree_processGraphPrefix_le {n m : ℕ} [NeZero n] {σ : OfflineStrategy n m}
    (hσ : IsOnlineStrategy σ) (t : Fin m) :
    ∫ u, ((processGraphPrefix σ u t.val).degree (u t) : ℝ) ∂(semiRandomMeasure n m) ≤
      2 * (t.val : ℝ) / (n : ℝ) := by
  have hrew : (fun u : Fin m → Fin n ↦ ((processGraphPrefix σ u t.val).degree (u t) : ℝ)) =
      fun u ↦
        ((processGraph (restrictOnlineStrategy t.isLt.le σ)
          (restrictPrefix t.isLt.le u)).degree (u t) : ℝ) := by
    ext u
    rw [degree_congr (processGraphPrefix_eq_processGraph_restrictOnlineStrategy t.isLt.le hσ u)]
  rw [hrew, integral_semiRandomMeasure_step t
    (fun u₀ x ↦ ((processGraph (restrictOnlineStrategy t.isLt.le σ) u₀).degree x : ℝ))]
  have hpoint : ∀ u₀ : Fin t.val → Fin n,
      (∑ x : Fin n, ((processGraph (restrictOnlineStrategy t.isLt.le σ) u₀).degree x : ℝ)) /
          (n : ℝ) ≤
        2 * (t.val : ℝ) / (n : ℝ) := fun u₀ ↦ by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact_mod_cast sum_degree_processGraph_le (restrictOnlineStrategy t.isLt.le σ) u₀ Finset.univ
  calc
    ∫ u₀, ((∑ x : Fin n, ((processGraph (restrictOnlineStrategy t.isLt.le σ) u₀).degree x : ℝ)) /
        (n : ℝ)) ∂(semiRandomMeasure n t.val)
        ≤ ∫ _u₀, (2 * (t.val : ℝ) / (n : ℝ)) ∂(semiRandomMeasure n t.val) :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = 2 * (t.val : ℝ) / (n : ℝ) := by rw [integral_const, probReal_univ, one_smul]

private theorem isFiniteMeasure_semiRandomMeasure (n m : ℕ) :
    IsFiniteMeasure (semiRandomMeasure n m) := by
  rw [semiRandomMeasure_def, ProbabilityTheory.couponSampleMeasure_def,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  infer_instance

private theorem exists_outcome_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ}
    (P_graph : SimpleGraph (Fin n) → Prop)
    (σ : Ω → OfflineStrategy n m) (hσ : Measurable σ) :
    ∃ ω₁ : Ω,
      (μ.prod (semiRandomMeasure n m)).real
          {p : Ω × (Fin m → Fin n) | P_graph (processGraph (σ p.1) p.2)} ≤
        (semiRandomMeasure n m).real {u | P_graph (processGraph (σ ω₁) u)} := by
  classical
  let _ : IsFiniteMeasure (semiRandomMeasure n m) := isFiniteMeasure_semiRandomMeasure n m
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra! h
    have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty Set.univ
    have hprob := probReal_univ (μ := μ)
    rw [hemp, measureReal_empty] at hprob
    norm_num at hprob
  let rect : OfflineStrategy n m → Set (Ω × (Fin m → Fin n)) :=
    fun τ ↦ (σ ⁻¹' {τ}) ×ˢ {u | P_graph (processGraph τ u)}
  have hpart : {p : Ω × (Fin m → Fin n) | P_graph (processGraph (σ p.1) p.2)} =
      ⋃ τ ∈ (Finset.univ : Finset (OfflineStrategy n m)), rect τ := by ext ⟨ω, u⟩; simp [rect]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (OfflineStrategy n m))) rect :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hmeas : ∀ τ ∈ (Finset.univ : Finset (OfflineStrategy n m)), MeasurableSet (rect τ) :=
    fun τ _ ↦ (hσ (measurableSet_singleton τ)).prod (Set.toFinite _).measurableSet
  have hsum_prob : ∑ τ : OfflineStrategy n m, μ.real (σ ⁻¹' {τ}) = 1 := by
    have huniv : (Set.univ : Set Ω) =
        ⋃ τ ∈ (Finset.univ : Finset (OfflineStrategy n m)), σ ⁻¹' {τ} := by ext; simp
    have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (OfflineStrategy n m)))
        (fun τ ↦ σ ⁻¹' {τ}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hm : ∀ τ ∈ (Finset.univ : Finset (OfflineStrategy n m)), MeasurableSet (σ ⁻¹' {τ}) :=
      fun τ _ ↦ hσ (measurableSet_singleton τ)
    have h := measureReal_biUnion_finset (μ := μ) hd hm
    rw [← huniv, probReal_univ] at h
    exact h.symm
  let supp : Finset (OfflineStrategy n m) := Finset.univ.filter fun τ ↦ (σ ⁻¹' {τ}).Nonempty
  let g : OfflineStrategy n m → ℝ :=
    fun τ ↦ (semiRandomMeasure n m).real {u | P_graph (processGraph τ u)}
  obtain ⟨τ₀, hτ₀_mem, hmax⟩ := Finset.exists_max_image supp g
    ⟨σ ω₀, mem_filter.mpr ⟨mem_univ _, ⟨ω₀, rfl⟩⟩⟩
  obtain ⟨ω₁, rfl⟩ := (mem_filter.mp hτ₀_mem).2
  refine ⟨ω₁, ?_⟩
  rw [hpart, measureReal_biUnion_finset hdisj hmeas]
  have hprod : ∑ τ : OfflineStrategy n m, (μ.prod (semiRandomMeasure n m)).real (rect τ) =
      ∑ τ : OfflineStrategy n m, μ.real (σ ⁻¹' {τ}) * g τ :=
    Finset.sum_congr rfl fun τ _ ↦ measureReal_prod_prod _ _
  rw [hprod]
  calc
    ∑ τ : OfflineStrategy n m, μ.real (σ ⁻¹' {τ}) * g τ
        ≤ ∑ τ : OfflineStrategy n m, μ.real (σ ⁻¹' {τ}) * g (σ ω₁) := by
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      by_cases hτ : (σ ⁻¹' {τ}).Nonempty
      · exact mul_le_mul_of_nonneg_left (hmax τ (mem_filter.mpr ⟨mem_univ _, hτ⟩))
          measureReal_nonneg
      · simp [Set.not_nonempty_iff_eq_empty.mp hτ]
    _ = (∑ τ : OfflineStrategy n m, μ.real (σ ⁻¹' {τ})) * g (σ ω₁) := (Finset.sum_mul _ _ _).symm
    _ = g (σ ω₁) := by rw [hsum_prob, one_mul]

/-- Averaging / derandomization for offline strategies: for any auxiliary probability space
`(Ω, μ)`, graph property `P_graph`, and measurable randomized offline strategy `σ : Ω →
OfflineStrategy n m`, there exists a deterministic offline strategy `σ₀` whose success probability
is at least the joint randomized success probability. -/
theorem exists_deterministic_offlineStrategy_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ}
    (P_graph : SimpleGraph (Fin n) → Prop)
    (σ : Ω → OfflineStrategy n m) (hσ : Measurable σ) :
    ∃ σ₀ : OfflineStrategy n m,
      (μ.prod (semiRandomMeasure n m)).real
          {p : Ω × (Fin m → Fin n) | P_graph (processGraph (σ p.1) p.2)} ≤
        (semiRandomMeasure n m).real {u | P_graph (processGraph σ₀ u)} :=
  let ⟨ω₁, h⟩ := exists_outcome_prob_ge μ P_graph σ hσ
  ⟨σ ω₁, h⟩

/-- Averaging / derandomization for online strategies: for any auxiliary probability space
`(Ω, μ)`, graph property `P_graph`, and measurable family `σ : Ω → OfflineStrategy n m` of online
strategies, there exists a deterministic online strategy `σ₀` whose success probability is at least
the joint randomized success probability. -/
theorem exists_deterministic_onlineStrategy_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ}
    (P_graph : SimpleGraph (Fin n) → Prop)
    (σ : Ω → OfflineStrategy n m) (hσ : Measurable σ)
    (hon : ∀ ω : Ω, IsOnlineStrategy (σ ω)) :
    ∃ σ₀ : OfflineStrategy n m, IsOnlineStrategy σ₀ ∧
      (μ.prod (semiRandomMeasure n m)).real
          {p : Ω × (Fin m → Fin n) | P_graph (processGraph (σ p.1) p.2)} ≤
        (semiRandomMeasure n m).real {u | P_graph (processGraph σ₀ u)} :=
  let ⟨ω₁, h⟩ := exists_outcome_prob_ge μ P_graph σ hσ
  ⟨σ ω₁, hon ω₁, h⟩

end OnlineStrategy

/-! ### Threshold Round Counts `wOff` and `wOn`, Loop Padding, and Asymptotic Bridges -/

section Thresholds

/-- `AchievableOffline n H m` holds when there exists an `m`-round offline strategy on `Fin n` that
constructs an `H`-saturated graph with probability at least `1 / 2`. -/
def AchievableOffline (n : ℕ) {W : Type*} (H : SimpleGraph W) (m : ℕ) : Prop :=
  ∃ σ : OfflineStrategy n m,
    (1 / 2 : ℝ) ≤
      (semiRandomMeasure n m).real {u | SimpleGraph.IsSaturated H (processGraph σ u)}

theorem achievableOffline_def (n : ℕ) {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    AchievableOffline n H m =
      (∃ σ : OfflineStrategy n m,
        (1 / 2 : ℝ) ≤
          (semiRandomMeasure n m).real {u | SimpleGraph.IsSaturated H (processGraph σ u)}) := by
  rfl

@[simp, grind =]
theorem achievableOffline_iff {n m : ℕ} {W : Type*} {H : SimpleGraph W} :
    AchievableOffline n H m ↔
      ∃ σ : OfflineStrategy n m,
        (1 / 2 : ℝ) ≤
          (semiRandomMeasure n m).real {u | SimpleGraph.IsSaturated H (processGraph σ u)} := by
  rfl

/-- `AchievableOnline n H m` holds when there exists an `m`-round online strategy on `Fin n` that
constructs an `H`-saturated graph with probability at least `1 / 2`. -/
def AchievableOnline (n : ℕ) {W : Type*} (H : SimpleGraph W) (m : ℕ) : Prop :=
  ∃ σ : OfflineStrategy n m,
    IsOnlineStrategy σ ∧
      (1 / 2 : ℝ) ≤
        (semiRandomMeasure n m).real {u | SimpleGraph.IsSaturated H (processGraph σ u)}

theorem achievableOnline_def (n : ℕ) {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    AchievableOnline n H m =
      (∃ σ : OfflineStrategy n m,
        IsOnlineStrategy σ ∧
          (1 / 2 : ℝ) ≤
            (semiRandomMeasure n m).real {u | SimpleGraph.IsSaturated H (processGraph σ u)}) := by
  rfl

@[simp, grind =]
theorem achievableOnline_iff {n m : ℕ} {W : Type*} {H : SimpleGraph W} :
    AchievableOnline n H m ↔
      ∃ σ : OfflineStrategy n m,
        IsOnlineStrategy σ ∧
          (1 / 2 : ℝ) ≤
            (semiRandomMeasure n m).real {u | SimpleGraph.IsSaturated H (processGraph σ u)} := by
  rfl

/-- Every online-achievable round count `m` is also offline-achievable. -/
theorem AchievableOnline.achievableOffline {n m : ℕ} {W : Type*} {H : SimpleGraph W}
    (h : AchievableOnline n H m) : AchievableOffline n H m :=
  let ⟨σ, _, hprob⟩ := h; ⟨σ, hprob⟩

/-- Loop-padding extension of an `m₁`-round strategy `σ` to `m₂ ≥ m₁` rounds: plays `σ` on the
first `m₁` rounds and adds self-loops `v_t = u_t` on all remaining rounds `t ≥ m₁`. -/
def padStrategy {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : OfflineStrategy n m₁) :
    OfflineStrategy n m₂ :=
  fun u t ↦ if ht : t.val < m₁ then σ (restrictPrefix hm u) ⟨t.val, ht⟩ else u t

theorem padStrategy_def {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : OfflineStrategy n m₁) :
    padStrategy hm σ =
      fun u t ↦ if ht : t.val < m₁ then σ (restrictPrefix hm u) ⟨t.val, ht⟩ else u t := by
  rfl

/-- Loop-padding preserves `IsOnlineStrategy`. -/
theorem isOnlineStrategy_padStrategy {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {σ : OfflineStrategy n m₁} (hσ : IsOnlineStrategy σ) :
    IsOnlineStrategy (padStrategy hm σ) := by
  intro u u' t hu
  simp only [padStrategy_def]
  split_ifs with ht
  · refine hσ _ _ ⟨t.val, ht⟩ fun s hs ↦ ?_
    simpa only [restrictPrefix_apply] using hu ⟨s.val, s.isLt.trans_le hm⟩ hs
  · exact hu t le_rfl

/-- Because self-loops vanish in the underlying simple graph, `padStrategy hm σ` constructs the
exact same simple graph on `u` as `σ` constructs on `restrictPrefix hm u`. -/
theorem processGraph_padStrategy {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : OfflineStrategy n m₁)
    (u : Fin m₂ → Fin n) :
    processGraph (padStrategy hm σ) u = processGraph σ (restrictPrefix hm u) := by
  ext x y
  simp only [processGraph_adj_iff, padStrategy_def]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨t, hor⟩
    by_cases ht : t.val < m₁
    · simp only [ht, ↓reduceDIte] at hor
      exact ⟨⟨t.val, ht⟩, by simpa [restrictPrefix_apply] using hor⟩
    · simp only [ht, ↓reduceDIte] at hor
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hne rfl).elim
  · rintro ⟨t, hor⟩
    exact ⟨⟨t.val, t.isLt.trans_le hm⟩,
      by simp only [t.isLt, ↓reduceDIte]; simpa [restrictPrefix_apply] using hor⟩

private theorem measureReal_eq_integral_indicator {n m : ℕ} [NeZero n]
    (E : Set (Fin m → Fin n)) [DecidablePred (· ∈ E)] :
    (semiRandomMeasure n m).real E =
      ∫ u, (if u ∈ E then (1 : ℝ) else 0) ∂(semiRandomMeasure n m) := by
  rw [semiRandomMeasure_real_apply, integral_semiRandomMeasure, sum_boole]

private theorem prob_preimage_restrictPrefix {n m₁ m₂ : ℕ} [NeZero n] (hm : m₁ ≤ m₂)
    (E : Set (Fin m₁ → Fin n)) :
    (semiRandomMeasure n m₂).real {u | restrictPrefix hm u ∈ E} =
      (semiRandomMeasure n m₁).real E := by
  classical
  rw [measureReal_eq_integral_indicator, measureReal_eq_integral_indicator,
    integral_semiRandomMeasure_split hm]
  refine integral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
  dsimp only
  have hconst : (fun u₂ : Fin (m₂ - m₁) → Fin n ↦
      if splitTrajEquiv hm (u₁, u₂) ∈ {u | restrictPrefix hm u ∈ E} then (1 : ℝ) else 0) =
      fun _ ↦ if u₁ ∈ E then (1 : ℝ) else 0 := by
    ext u₂; simp only [Set.mem_ofPred_eq, restrictPrefix_splitTrajEquiv]
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- Monotonicity of `AchievableOffline` in the number of rounds `m` via self-loop padding. -/
theorem AchievableOffline.mono {n m₁ m₂ : ℕ} [NeZero n] {W : Type*} {H : SimpleGraph W}
    (hm : m₁ ≤ m₂) (h : AchievableOffline n H m₁) :
    AchievableOffline n H m₂ := by
  obtain ⟨σ, hprob⟩ := h
  refine ⟨padStrategy hm σ, ?_⟩
  have hset :
      {u : Fin m₂ → Fin n | SimpleGraph.IsSaturated H (processGraph (padStrategy hm σ) u)} =
        {u | restrictPrefix hm u ∈
          {u₁ : Fin m₁ → Fin n | SimpleGraph.IsSaturated H (processGraph σ u₁)}} := by
    ext u; simp [processGraph_padStrategy]
  rwa [hset, prob_preimage_restrictPrefix hm]

/-- Monotonicity of `AchievableOnline` in the number of rounds `m` via self-loop padding. -/
theorem AchievableOnline.mono {n m₁ m₂ : ℕ} [NeZero n] {W : Type*} {H : SimpleGraph W}
    (hm : m₁ ≤ m₂) (h : AchievableOnline n H m₁) :
    AchievableOnline n H m₂ := by
  obtain ⟨σ, hon, hprob⟩ := h
  refine ⟨padStrategy hm σ, isOnlineStrategy_padStrategy hm hon, ?_⟩
  have hset :
      {u : Fin m₂ → Fin n | SimpleGraph.IsSaturated H (processGraph (padStrategy hm σ) u)} =
        {u | restrictPrefix hm u ∈
          {u₁ : Fin m₁ → Fin n | SimpleGraph.IsSaturated H (processGraph σ u₁)}} := by
    ext u; simp [processGraph_padStrategy]
  rwa [hset, prob_preimage_restrictPrefix hm]

/-- Constant star strategy centered at `r : Fin n`: selects `v_t = r` in every round. -/
def constStarStrategy {n : ℕ} (m : ℕ) (r : Fin n) : OfflineStrategy n m :=
  fun _ _ ↦ r

theorem constStarStrategy_def {n : ℕ} (m : ℕ) (r : Fin n) :
    constStarStrategy m r = fun _ _ ↦ r := by
  rfl

/-- The constant star strategy `constStarStrategy m r` is an online strategy. -/
theorem isOnlineStrategy_constStarStrategy {n : ℕ} (m : ℕ) (r : Fin n) :
    IsOnlineStrategy (constStarStrategy m r) :=
  fun _ _ _ _ ↦ rfl

/-- Whenever every vertex `i ≠ r` is presented at least once in `u`, `constStarStrategy m r`
produces the exact star graph `SimpleGraph.starGraph r`. -/
theorem processGraph_constStarStrategy_eq_starGraph {n m : ℕ} (r : Fin n) (u : Fin m → Fin n)
    (hu : ∀ i : Fin n, i ≠ r → i ∉ unpresentedSet u) :
    processGraph (constStarStrategy m r) u = SimpleGraph.starGraph r := by
  ext x y
  rw [processGraph_adj_iff, SimpleGraph.starGraph_adj, constStarStrategy_def]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
    · exact .inr rfl
    · exact .inl rfl
  · rintro (rfl | rfl)
    · have hy : ¬ ∀ t : Fin m, u t ≠ y := by
        simpa only [mem_unpresentedSet_iff] using hu y hne.symm
      push Not at hy; obtain ⟨t, rfl⟩ := hy; exact ⟨t, .inr ⟨rfl, rfl⟩⟩
    · have hx : ¬ ∀ t : Fin m, u t ≠ x := by
        simpa only [mem_unpresentedSet_iff] using hu x hne
      push Not at hx; obtain ⟨t, rfl⟩ := hx; exact ⟨t, .inl ⟨rfl, rfl⟩⟩

/-- For every `n ≥ 1`, there exists a round count `m` at which triangle-saturation is online
achievable on `Fin n`. -/
theorem achievableOnline_triangle_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | AchievableOnline n (⊤ : SimpleGraph (Fin 3)) m}.Nonempty := by
  let _ : NeZero n := ⟨by omega⟩
  let r : Fin n := ⟨0, hn⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨0, constStarStrategy 0 r, isOnlineStrategy_constStarStrategy 0 r, ?_⟩
    have huniv : {u : Fin 0 → Fin 1 |
        SimpleGraph.IsSaturated (⊤ : SimpleGraph (Fin 3))
          (processGraph (constStarStrategy 0 r) u)} = Set.univ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← isTriangleSaturated_def]
      rw [processGraph_constStarStrategy_eq_starGraph r u
        (fun i hi ↦ (hi (Subsingleton.elim i r)).elim)]
      exact isTriangleSaturated_starGraph r
    rw [huniv, probReal_univ]; norm_num
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hnpos).mpr (by exact_mod_cast hn))
    have hbase_lt : 1 - 1 / (n : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hnpos)
    have htend : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt)
    obtain ⟨m, hm⟩ :=
      (htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ⟨m, constStarStrategy m r, isOnlineStrategy_constStarStrategy m r, ?_⟩
    have hsub : {u : Fin m → Fin n | unpresentedCount u = 0} ⊆
        {u | SimpleGraph.IsSaturated (⊤ : SimpleGraph (Fin 3))
          (processGraph (constStarStrategy m r) u)} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, ← isTriangleSaturated_def] at hu ⊢
      rw [processGraph_constStarStrategy_eq_starGraph r u]
      · exact isTriangleSaturated_starGraph r
      · intro i _; rw [mem_unpresentedSet_iff]; push Not; exact unpresentedCount_eq_zero_iff.mp hu i
    have hbad : (semiRandomMeasure n m).real {u : Fin m → Fin n | unpresentedCount u ≠ 0} ≤
        1 / 2 := by
      classical
      rw [measureReal_eq_integral_indicator]
      have hle_cnt : ∀ u : Fin m → Fin n,
          (if u ∈ {u : Fin m → Fin n | unpresentedCount u ≠ 0} then (1 : ℝ) else 0) ≤
            (unpresentedCount u : ℝ) := fun u ↦ by
        simp only [Set.mem_ofPred_eq]
        split_ifs with h
        · exact_mod_cast Nat.pos_of_ne_zero h
        · exact Nat.cast_nonneg _
      calc
        ∫ u, (if u ∈ {u : Fin m → Fin n | unpresentedCount u ≠ 0} then (1 : ℝ) else 0)
            ∂(semiRandomMeasure n m)
            ≤ ∫ u, (unpresentedCount u : ℝ) ∂(semiRandomMeasure n m) :=
          integral_mono Integrable.of_finite Integrable.of_finite hle_cnt
        _ = (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m := expect_unpresentedCount
        _ ≤ 1 / 2 := hm
    have hcompl : {u : Fin m → Fin n | unpresentedCount u = 0} =
        {u : Fin m → Fin n | unpresentedCount u ≠ 0}ᶜ := by ext u; simp
    have hgood : (1 / 2 : ℝ) ≤
        (semiRandomMeasure n m).real {u : Fin m → Fin n | unpresentedCount u = 0} := by
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; linarith
    exact hgood.trans (measureReal_mono hsub)

/-- For every `n ≥ 1`, there exists a round count `m` at which triangle-saturation is offline
achievable on `Fin n`. -/
theorem achievableOffline_triangle_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | AchievableOffline n (⊤ : SimpleGraph (Fin 3)) m}.Nonempty :=
  let ⟨m, hm⟩ := achievableOnline_triangle_nonempty hn; ⟨m, hm.achievableOffline⟩

/-- Minimum number of rounds $w_{\mathrm{off}}(n, H)$ required for an offline strategy on `Fin n`
to construct an `H`-saturated graph with probability at least `1 / 2`. -/
noncomputable def wOff (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {m : ℕ | AchievableOffline n H m}

theorem wOff_def (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    wOff n H = sInf {m : ℕ | AchievableOffline n H m} := by
  rfl

/-- Minimum number of rounds $w_{\mathrm{on}}(n, H)$ required for an online strategy on `Fin n`
to construct an `H`-saturated graph with probability at least `1 / 2`. -/
noncomputable def wOn (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {m : ℕ | AchievableOnline n H m}

theorem wOn_def (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    wOn n H = sInf {m : ℕ | AchievableOnline n H m} := by
  rfl

/-- When `{m | AchievableOffline n H m}` is nonempty, `wOff n H` itself is offline-achievable. -/
theorem achievableOffline_wOff {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (hne : {m : ℕ | AchievableOffline n H m}.Nonempty) :
    AchievableOffline n H (wOff n H) :=
  Nat.sInf_mem hne

/-- When `{m | AchievableOnline n H m}` is nonempty, `wOn n H` itself is online-achievable. -/
theorem achievableOnline_wOn {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (hne : {m : ℕ | AchievableOnline n H m}.Nonempty) :
    AchievableOnline n H (wOn n H) :=
  Nat.sInf_mem hne

/-- Upper bound criterion for `wOff`: if `m` rounds suffice offline, then `wOff n H ≤ m`. -/
theorem wOff_le_of_achievableOffline {n m : ℕ} {W : Type*} {H : SimpleGraph W}
    (h : AchievableOffline n H m) : wOff n H ≤ m :=
  Nat.sInf_le h

/-- Upper bound criterion for `wOn`: if `m` rounds suffice online, then `wOn n H ≤ m`. -/
theorem wOn_le_of_achievableOnline {n m : ℕ} {W : Type*} {H : SimpleGraph W}
    (h : AchievableOnline n H m) : wOn n H ≤ m :=
  Nat.sInf_le h

/-- Whenever `AchievableOnline n H` is nonempty, `wOff n H ≤ wOn n H`. -/
theorem wOff_le_wOn_of_nonempty {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (hne : {m : ℕ | AchievableOnline n H m}.Nonempty) :
    wOff n H ≤ wOn n H :=
  wOff_le_of_achievableOffline (achievableOnline_wOn hne).achievableOffline

/-- For every `n ≥ 1`, the offline triangle-saturation threshold is at most the online threshold:
`wOff n K_3 ≤ wOn n K_3`. -/
theorem wOff_le_wOn_triangle {n : ℕ} (hn : 1 ≤ n) :
    wOff n (⊤ : SimpleGraph (Fin 3)) ≤ wOn n (⊤ : SimpleGraph (Fin 3)) :=
  wOff_le_wOn_of_nonempty (achievableOnline_triangle_nonempty hn)

/-- Lower bound criterion for `wOff`: if `{m | AchievableOffline n H m}` is nonempty and every
`ℓ`-round offline strategy succeeds with probability `< 1 / 2`, then `ℓ < wOff n H`. -/
theorem lt_wOff_of_forall_prob_lt_half {n ℓ : ℕ} [NeZero n] {W : Type*} {H : SimpleGraph W}
    (hne : {m : ℕ | AchievableOffline n H m}.Nonempty)
    (h : ∀ σ : OfflineStrategy n ℓ,
      (semiRandomMeasure n ℓ).real {u | SimpleGraph.IsSaturated H (processGraph σ u)} < 1 / 2) :
    ℓ < wOff n H := by
  by_contra hle; push Not at hle
  obtain ⟨σ, hprob⟩ := (achievableOffline_wOff hne).mono hle
  exact (not_le_of_gt (h σ)) hprob

/-- Lower bound criterion for `wOn`: if `{m | AchievableOnline n H m}` is nonempty and every
`ℓ`-round online strategy succeeds with probability `< 1 / 2`, then `ℓ < wOn n H`. -/
theorem lt_wOn_of_forall_prob_lt_half {n ℓ : ℕ} [NeZero n] {W : Type*} {H : SimpleGraph W}
    (hne : {m : ℕ | AchievableOnline n H m}.Nonempty)
    (h : ∀ σ : OfflineStrategy n ℓ, IsOnlineStrategy σ →
      (semiRandomMeasure n ℓ).real {u | SimpleGraph.IsSaturated H (processGraph σ u)} < 1 / 2) :
    ℓ < wOn n H := by
  by_contra hle; push Not at hle
  obtain ⟨σ, hon, hprob⟩ := (achievableOnline_wOn hne).mono hle
  exact (not_le_of_gt (h σ hon)) hprob

/-- Asymptotic high-probability upper bound bridge for `wOff n K_3`: if a family of offline
strategies constructs a triangle-saturated graph after `u_fn n` rounds with probability tending to
`1`, then eventually `wOff n K_3 ≤ u_fn n`. -/
theorem eventually_wOff_triangle_le_of_whp (u_fn : ℕ → ℕ)
    (h : ∃ σ : ∀ n, OfflineStrategy n (u_fn n),
      Filter.Tendsto
        (fun n ↦ (semiRandomMeasure n (u_fn n)).real
          {u | IsTriangleSaturated (processGraph (σ n) u)})
        Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, wOff n (⊤ : SimpleGraph (Fin 3)) ≤ u_fn n := by
  obtain ⟨σ, htend⟩ := h
  filter_upwards [htend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hprob
  refine wOff_le_of_achievableOffline ⟨σ n, ?_⟩
  simpa only [isTriangleSaturated_def] using hprob

/-- Asymptotic high-probability upper bound bridge for `wOn n K_3`: if a family of online
strategies constructs a triangle-saturated graph after `u_fn n` rounds with probability tending to
`1`, then eventually `wOn n K_3 ≤ u_fn n`. -/
theorem eventually_wOn_triangle_le_of_whp (u_fn : ℕ → ℕ)
    (h : ∃ σ : ∀ n, OfflineStrategy n (u_fn n),
      (∀ n, IsOnlineStrategy (σ n)) ∧
        Filter.Tendsto
          (fun n ↦ (semiRandomMeasure n (u_fn n)).real
            {u | IsTriangleSaturated (processGraph (σ n) u)})
          Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, wOn n (⊤ : SimpleGraph (Fin 3)) ≤ u_fn n := by
  obtain ⟨σ, hon, htend⟩ := h
  filter_upwards [htend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hprob
  refine wOn_le_of_achievableOnline ⟨σ n, hon n, ?_⟩
  simpa only [isTriangleSaturated_def] using hprob

/-- Asymptotic high-probability lower bound bridge for `wOff n K_3`: if a sequence of trajectory
events `E n` holds with probability tending to `1` and eventually precludes triangle-saturation for
every `ℓ_fn n`-round offline strategy, then eventually `ℓ_fn n < wOff n K_3`. -/
theorem eventually_lt_wOff_triangle_of_whp (ℓ_fn : ℕ → ℕ)
    (h : ∃ E : ∀ n, Set (Fin (ℓ_fn n) → Fin n),
      Filter.Tendsto (fun n ↦ (semiRandomMeasure n (ℓ_fn n)).real (E n))
        Filter.atTop (nhds 1) ∧
        ∀ᶠ n in Filter.atTop, ∀ u ∈ E n, ∀ σ : OfflineStrategy n (ℓ_fn n),
          ¬ IsTriangleSaturated (processGraph σ u)) :
    ∀ᶠ n in Filter.atTop, ℓ_fn n < wOff n (⊤ : SimpleGraph (Fin 3)) := by
  obtain ⟨E, htend, hev⟩ := h
  filter_upwards [eventually_ge_atTop 1,
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hev] with n hn hprob hno
  let _ : NeZero n := ⟨by omega⟩
  refine lt_wOff_of_forall_prob_lt_half (achievableOffline_triangle_nonempty hn) fun σ ↦ ?_
  have hsub : {u : Fin (ℓ_fn n) → Fin n |
      SimpleGraph.IsSaturated (⊤ : SimpleGraph (Fin 3)) (processGraph σ u)} ⊆ (E n)ᶜ := by
    intro u hu he
    rw [Set.mem_ofPred_eq, ← isTriangleSaturated_def] at hu
    exact hno u he σ hu
  have hle : (semiRandomMeasure n (ℓ_fn n)).real
      {u | SimpleGraph.IsSaturated (⊤ : SimpleGraph (Fin 3)) (processGraph σ u)} ≤
      1 - (semiRandomMeasure n (ℓ_fn n)).real (E n) :=
    (measureReal_mono hsub).trans_eq (probReal_compl_eq_one_sub (Set.toFinite _).measurableSet)
  linarith

/-- Asymptotic lower bound bridge for `wOn n K_3`: if eventually every `ℓ_fn n`-round online
strategy constructs a triangle-saturated graph with probability strictly below `1 / 2`, then
eventually `ℓ_fn n < wOn n K_3`. -/
theorem eventually_lt_wOn_triangle_of_whp (ℓ_fn : ℕ → ℕ)
    (h : ∀ᶠ n in Filter.atTop, ∀ σ : OfflineStrategy n (ℓ_fn n), IsOnlineStrategy σ →
      (semiRandomMeasure n (ℓ_fn n)).real
        {u | IsTriangleSaturated (processGraph σ u)} < 1 / 2) :
    ∀ᶠ n in Filter.atTop, ℓ_fn n < wOn n (⊤ : SimpleGraph (Fin 3)) := by
  filter_upwards [eventually_ge_atTop 1, h] with n hn hlt
  let _ : NeZero n := ⟨by omega⟩
  refine lt_wOn_of_forall_prob_lt_half (achievableOnline_triangle_nonempty hn) fun σ hon ↦ ?_
  simpa only [← isTriangleSaturated_def] using hlt σ hon

/-- Universal `n - 1` lower bound on `wOff n K_3` for `n ≥ 1`: every triangle-saturated graph on
`Fin n` has at least `n - 1` edges, while `m` rounds add at most `m` edges. -/
theorem sub_one_le_wOff_triangle {n : ℕ} (hn : 1 ≤ n) :
    n - 1 ≤ wOff n (⊤ : SimpleGraph (Fin 3)) := by
  obtain ⟨σ, hprob⟩ := achievableOffline_wOff (achievableOffline_triangle_nonempty hn)
  have hne : {u : Fin (wOff n (⊤ : SimpleGraph (Fin 3))) → Fin n |
      SimpleGraph.IsSaturated (⊤ : SimpleGraph (Fin 3)) (processGraph σ u)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hprob
    linarith
  obtain ⟨u, hu⟩ := hne
  rw [Set.mem_ofPred_eq, ← isTriangleSaturated_def] at hu
  have hcard := sub_one_le_card_edgeFinset_of_isTriangleSaturated hu
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (card_edgeFinset_processGraph_le σ u)

/-- Universal `n - 1` lower bound on `wOn n K_3` for `n ≥ 1`. -/
theorem sub_one_le_wOn_triangle {n : ℕ} (hn : 1 ≤ n) :
    n - 1 ≤ wOn n (⊤ : SimpleGraph (Fin 3)) :=
  (sub_one_le_wOff_triangle hn).trans (wOff_le_wOn_triangle hn)

end Thresholds

/-! ### Shared Deterministic Structural Lemmas for Unpresented Sets and Cross-Pairs -/

section CrossPairs

/-- Any subset `S` of vertices unpresented during the first `s` rounds forms an independent set in
`processGraphPrefix σ u s`. -/
theorem isIndepSet_of_subset_unpresentedSetPrefix {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSetPrefix u s) :
    (processGraphPrefix σ u s).IsIndepSet (S : Set (Fin n)) := by
  intro x hx y hy _ hadj
  obtain ⟨_, t, ht, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := processGraphPrefix_adj_iff.mp hadj
  · exact (mem_unpresentedSetPrefix_iff.mp (hS hx)) t ht rfl
  · exact (mem_unpresentedSetPrefix_iff.mp (hS hy)) t ht rfl

/-- `unpresentedSetPrefix u s` is an independent set in `processGraphPrefix σ u s`. -/
theorem isIndepSet_unpresentedSetPrefix {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) :
    (processGraphPrefix σ u s).IsIndepSet (unpresentedSetPrefix u s : Set (Fin n)) :=
  isIndepSet_of_subset_unpresentedSetPrefix σ u s Subset.rfl

/-- Any subset `S` of vertices unpresented over all `m` rounds forms an independent set in
`processGraph σ u`. -/
theorem isIndepSet_of_subset_unpresentedSet {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSet u) :
    (processGraph σ u).IsIndepSet (S : Set (Fin n)) := by
  rw [← processGraphPrefix_self σ u]
  rw [← unpresentedSetPrefix_self u] at hS
  exact isIndepSet_of_subset_unpresentedSetPrefix σ u m hS

/-- `unpresentedSet u` is an independent set in `processGraph σ u`. -/
theorem isIndepSet_unpresentedSet {n m : ℕ} (σ : OfflineStrategy n m) (u : Fin m → Fin n) :
    (processGraph σ u).IsIndepSet (unpresentedSet u : Set (Fin n)) :=
  isIndepSet_of_subset_unpresentedSet σ u Subset.rfl

/-- Every edge in `processGraphPrefix σ u s` between `w` and a subset `S ⊆ unpresentedSetPrefix u s`
must be added in a round `t < s` in which `w` itself was presented, so `#(N(w) ∩ S)` is at most
`presentationCountPrefix u s w`. -/
theorem card_neighborFinset_inter_le_presentationCountPrefix {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSetPrefix u s)
    (w : Fin n) :
    #((processGraphPrefix σ u s).neighborFinset w ∩ S) ≤ presentationCountPrefix u s w := by
  have hsub : (processGraphPrefix σ u s).neighborFinset w ∩ S ⊆
      (Finset.univ.filter (fun t : Fin m ↦ t.val < s ∧ u t = w)).image (σ u) := by
    intro x hx
    obtain ⟨hwx, hxS⟩ := mem_inter.mp hx
    rw [SimpleGraph.mem_neighborFinset] at hwx
    obtain ⟨_, t, ht, ⟨hw, rfl⟩ | ⟨_, rfl⟩⟩ := processGraphPrefix_adj_iff.mp hwx
    · exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht, hw.symm⟩, rfl⟩
    · exact ((mem_unpresentedSetPrefix_iff.mp (hS hxS)) t ht rfl).elim
  rw [presentationCountPrefix_def]
  exact (card_le_card hsub).trans card_image_le

/-- Full-horizon specialization: for `S ⊆ unpresentedSet u`, `#(N_{G_m}(w) ∩ S)` is at most
`presentationCount u w`. -/
theorem card_neighborFinset_inter_le_presentationCount {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSet u) (w : Fin n) :
    #((processGraph σ u).neighborFinset w ∩ S) ≤ presentationCount u w := by
  rw [← neighborFinset_congr (processGraphPrefix_self σ u) w, ← presentationCountPrefix_self u w]
  rw [← unpresentedSetPrefix_self u] at hS
  exact card_neighborFinset_inter_le_presentationCountPrefix σ u m hS w

/-- Finset of cross-pairs `(a, b) ∈ S ×ˢ Sᶜ` that are closed non-edges in `G`. -/
def closedCrossPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ Sᶜ).filter (fun p ↦ IsClosedPair G p.1 p.2)

theorem closedCrossPairs_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    closedCrossPairs G S = (S ×ˢ Sᶜ).filter (fun p ↦ IsClosedPair G p.1 p.2) := by
  rfl

@[simp, grind =]
theorem mem_closedCrossPairs_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ closedCrossPairs G S ↔ p.1 ∈ S ∧ p.2 ∈ Sᶜ ∧ IsClosedPair G p.1 p.2 := by
  simp [closedCrossPairs_def, and_assoc]

/-- Graph-equality congruence for `closedCrossPairs`. -/
theorem closedCrossPairs_congr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [i₁ : DecidableRel G₁.Adj] [i₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (S : Finset (Fin n)) :
    closedCrossPairs G₁ S = closedCrossPairs G₂ S := by
  subst h; obtain rfl := Subsingleton.elim i₁ i₂; rfl

/-- Finset of cross-pairs `(a, b) ∈ S ×ˢ Sᶜ` that are edges of `G`. -/
def edgeCrossPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ Sᶜ).filter (fun p ↦ G.Adj p.1 p.2)

theorem edgeCrossPairs_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    edgeCrossPairs G S = (S ×ˢ Sᶜ).filter (fun p ↦ G.Adj p.1 p.2) := by
  rfl

@[simp, grind =]
theorem mem_edgeCrossPairs_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ edgeCrossPairs G S ↔ p.1 ∈ S ∧ p.2 ∈ Sᶜ ∧ G.Adj p.1 p.2 := by
  simp [edgeCrossPairs_def, and_assoc]

/-- Graph-equality congruence for `edgeCrossPairs`. -/
theorem edgeCrossPairs_congr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [i₁ : DecidableRel G₁.Adj] [i₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (S : Finset (Fin n)) :
    edgeCrossPairs G₁ S = edgeCrossPairs G₂ S := by
  subst h; obtain rfl := Subsingleton.elim i₁ i₂; rfl

/-- `edgeCrossPairs G S` and `closedCrossPairs G S` are disjoint because every closed pair is
non-adjacent in `G`. -/
theorem disjoint_edgeCrossPairs_closedCrossPairs {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Disjoint (edgeCrossPairs G S) (closedCrossPairs G S) := by
  refine Finset.disjoint_left.mpr fun p he hc ↦ ?_
  exact (isClosedPair_iff.mp (mem_closedCrossPairs_iff.mp hc).2.2).2.1
    (mem_edgeCrossPairs_iff.mp he).2.2

/-- Cardinality of the union of edge cross-pairs and closed cross-pairs. -/
theorem card_edgeCrossPairs_union_closedCrossPairs {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    #(edgeCrossPairs G S ∪ closedCrossPairs G S) =
      #(edgeCrossPairs G S) + #(closedCrossPairs G S) :=
  card_union_of_disjoint (disjoint_edgeCrossPairs_closedCrossPairs G S)

/-- The number of edge cross-pairs between `S` and `Sᶜ` is at most the total number of edges of
`G`. -/
theorem card_edgeCrossPairs_le_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    #(edgeCrossPairs G S) ≤ #G.edgeFinset := by
  refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
  · intro p hp; exact SimpleGraph.mem_edgeFinset.mpr (mem_edgeCrossPairs_iff.mp hp).2.2
  · intro p hp q hq heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact ((mem_compl.mp (mem_edgeCrossPairs_iff.mp hq).2.1)
        (h1 ▸ (mem_edgeCrossPairs_iff.mp hp).1)).elim

/-- Deterministic upper bound on closed cross-pairs when `S` is an independent set in `G`: every
common neighbor of `(a, b) ∈ closedCrossPairs G S` lies in `Sᶜ`, yielding
`#(closedCrossPairs G S) ≤ ∑ w ∈ Sᶜ, #(N(w) ∩ Sᶜ) * #(N(w) ∩ S)`. -/
theorem card_closedCrossPairs_le_sum_mul {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {S : Finset (Fin n)} (hInd : G.IsIndepSet (S : Set (Fin n))) :
    #(closedCrossPairs G S) ≤
      ∑ w ∈ Sᶜ, #(G.neighborFinset w ∩ Sᶜ) * #(G.neighborFinset w ∩ S) := by
  have hsub : closedCrossPairs G S ⊆
      Sᶜ.biUnion (fun w ↦ (G.neighborFinset w ∩ S) ×ˢ (G.neighborFinset w ∩ Sᶜ)) := by
    intro p hp
    obtain ⟨hp1, hp2, hc⟩ := mem_closedCrossPairs_iff.mp hp
    obtain ⟨w, hw_notMem, hwp2, hwp1⟩ :=
      hc.symm.exists_common_neighbor_notMem_of_isIndepSet hInd hp1
    refine mem_biUnion.mpr ⟨w, mem_compl.mpr hw_notMem, ?_⟩
    exact mem_product.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset w p.1).mpr hwp1, hp1⟩,
       mem_inter.mpr ⟨(G.mem_neighborFinset w p.2).mpr hwp2, hp2⟩⟩
  calc
    #(closedCrossPairs G S)
        ≤ ∑ w ∈ Sᶜ, #((G.neighborFinset w ∩ S) ×ˢ (G.neighborFinset w ∩ Sᶜ)) :=
      (card_le_card hsub).trans card_biUnion_le
    _ = ∑ w ∈ Sᶜ, #(G.neighborFinset w ∩ Sᶜ) * #(G.neighborFinset w ∩ S) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [card_product, Nat.mul_comm]

/-- Deterministic bound on `#(closedCrossPairs (processGraphPrefix σ u s) S)` for any unpresented
subset `S ⊆ unpresentedSetPrefix u s` and integer multiplicity cap `B` on `Sᶜ`. -/
theorem card_closedCrossPairs_processGraphPrefix_le {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSetPrefix u s)
    {B : ℕ} (hB : ∀ w ∈ Sᶜ, presentationCountPrefix u s w ≤ B) :
    #(closedCrossPairs (processGraphPrefix σ u s) S) ≤ B * (2 * s) := by
  set G := processGraphPrefix σ u s
  calc
    #(closedCrossPairs G S)
        ≤ ∑ w ∈ Sᶜ, #(G.neighborFinset w ∩ Sᶜ) * #(G.neighborFinset w ∩ S) :=
      card_closedCrossPairs_le_sum_mul G (isIndepSet_of_subset_unpresentedSetPrefix σ u s hS)
    _ ≤ ∑ w ∈ Sᶜ, B * G.degree w := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have h1 : #(G.neighborFinset w ∩ Sᶜ) ≤ G.degree w :=
        (card_le_card inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree w)
      have h2 : #(G.neighborFinset w ∩ S) ≤ B :=
        (card_neighborFinset_inter_le_presentationCountPrefix σ u s hS w).trans (hB w hw)
      exact (Nat.mul_le_mul h1 h2).trans_eq (Nat.mul_comm _ _)
    _ = B * ∑ w ∈ Sᶜ, G.degree w := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (2 * s) := Nat.mul_le_mul_left B (sum_degree_processGraphPrefix_le σ u s Sᶜ)

/-- Real-valued bound on `#(closedCrossPairs (processGraphPrefix σ u s) S)` for any unpresented
subset `S ⊆ unpresentedSetPrefix u s` and nonnegative real multiplicity cap `B` on `Sᶜ`. -/
theorem card_closedCrossPairs_processGraphPrefix_le_real {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) (s : ℕ) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSetPrefix u s)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ w ∈ Sᶜ, (presentationCountPrefix u s w : ℝ) ≤ B) :
    (#(closedCrossPairs (processGraphPrefix σ u s) S) : ℝ) ≤ B * (2 * (s : ℝ)) := by
  set G := processGraphPrefix σ u s
  have hsum_nat := card_closedCrossPairs_le_sum_mul G
    (isIndepSet_of_subset_unpresentedSetPrefix σ u s hS)
  calc
    (#(closedCrossPairs G S) : ℝ)
        ≤ ∑ w ∈ Sᶜ, (#(G.neighborFinset w ∩ Sᶜ) : ℝ) * (#(G.neighborFinset w ∩ S) : ℝ) := by
      exact_mod_cast hsum_nat
    _ ≤ ∑ w ∈ Sᶜ, B * (G.degree w : ℝ) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have h1 : (#(G.neighborFinset w ∩ Sᶜ) : ℝ) ≤ (G.degree w : ℝ) := by
        exact_mod_cast (card_le_card inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree w)
      have h2 : (#(G.neighborFinset w ∩ S) : ℝ) ≤ B :=
        (Nat.cast_le.mpr (card_neighborFinset_inter_le_presentationCountPrefix σ u s hS w)).trans
          (hB w hw)
      exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
    _ = B * ∑ w ∈ Sᶜ, (G.degree w : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (2 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast sum_degree_processGraphPrefix_le σ u s Sᶜ) hB₀

/-- Full-horizon integer bound on `#(closedCrossPairs (processGraph σ u) S)` for
`S ⊆ unpresentedSet u`. -/
theorem card_closedCrossPairs_processGraph_le {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSet u)
    {B : ℕ} (hB : ∀ w ∈ Sᶜ, presentationCount u w ≤ B) :
    #(closedCrossPairs (processGraph σ u) S) ≤ B * (2 * m) := by
  rw [← closedCrossPairs_congr (processGraphPrefix_self σ u) S]
  rw [← unpresentedSetPrefix_self u] at hS
  refine card_closedCrossPairs_processGraphPrefix_le σ u m hS fun w hw ↦ ?_
  rw [presentationCountPrefix_self]; exact hB w hw

/-- Full-horizon real-valued bound on `#(closedCrossPairs (processGraph σ u) S)` for
`S ⊆ unpresentedSet u`. -/
theorem card_closedCrossPairs_processGraph_le_real {n m : ℕ} (σ : OfflineStrategy n m)
    (u : Fin m → Fin n) {S : Finset (Fin n)} (hS : S ⊆ unpresentedSet u)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ w ∈ Sᶜ, (presentationCount u w : ℝ) ≤ B) :
    (#(closedCrossPairs (processGraph σ u) S) : ℝ) ≤ B * (2 * (m : ℝ)) := by
  rw [← closedCrossPairs_congr (processGraphPrefix_self σ u) S]
  rw [← unpresentedSetPrefix_self u] at hS
  refine card_closedCrossPairs_processGraphPrefix_le_real σ u m hS hB₀ fun w hw ↦ ?_
  rw [presentationCountPrefix_self]; exact hB w hw

/-- Single-step bound on newly closed cross-pairs when adding an edge `u₀ v₀` with `u₀ ∉ S`:
the number of cross-pairs in `S ×ˢ Sᶜ` newly closed in `G ⊔ SimpleGraph.edge u₀ v₀` is at most
`(if v₀ ∈ S then deg_G(u₀) else 0) + #(N_G(u₀) ∩ S) + #(N_G(v₀) ∩ S)`. -/
theorem card_sdiff_closedCrossPairs_sup_edge_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {S : Finset (Fin n)} {u₀ v₀ : Fin n} (hu₀ : u₀ ∉ S) :
    #(closedCrossPairs (G ⊔ SimpleGraph.edge u₀ v₀) S \ closedCrossPairs G S) ≤
      (if v₀ ∈ S then G.degree u₀ else 0) +
        #(G.neighborFinset u₀ ∩ S) + #(G.neighborFinset v₀ ∩ S) := by
  let A₁ : Finset (Fin n × Fin n) :=
    if v₀ ∈ S then (G.neighborFinset u₀).image (fun b ↦ (v₀, b)) else ∅
  let A₂ : Finset (Fin n × Fin n) := (G.neighborFinset u₀ ∩ S).image (fun a ↦ (a, v₀))
  let A₃ : Finset (Fin n × Fin n) := (G.neighborFinset v₀ ∩ S).image (fun a ↦ (a, u₀))
  have hsub : closedCrossPairs (G ⊔ SimpleGraph.edge u₀ v₀) S \ closedCrossPairs G S ⊆
      A₁ ∪ A₂ ∪ A₃ := by
    intro p hp
    rcases p with ⟨a, b⟩
    rw [Finset.mem_sdiff, mem_closedCrossPairs_iff, mem_closedCrossPairs_iff] at hp
    obtain ⟨⟨haS, hbSc, hc'⟩, hnc⟩ := hp
    have hnotc : ¬ IsClosedPair G a b := fun hc ↦ hnc ⟨haS, hbSc, hc⟩
    rcases isClosedPair_sup_edge_of_not_isClosedPair hnotc hc' with
      ⟨rfl, hub⟩ | ⟨rfl, _⟩ | ⟨rfl, hua⟩ | ⟨rfl, hva⟩
    · refine mem_union_left _ (mem_union_left _ ?_)
      dsimp only [A₁]
      rw [ite_eq_left_iff.mpr fun h ↦ (h haS).elim]
      exact mem_image.mpr ⟨b, (G.mem_neighborFinset u₀ b).mpr hub, rfl⟩
    · exact (hu₀ haS).elim
    · refine mem_union_left _ (mem_union_right _ ?_)
      exact mem_image.mpr ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset u₀ a).mpr hua, haS⟩, rfl⟩
    · refine mem_union_right _ ?_
      exact mem_image.mpr ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset v₀ a).mpr hva, haS⟩, rfl⟩
  have hA₁ : #A₁ ≤ if v₀ ∈ S then G.degree u₀ else 0 := by
    dsimp only [A₁]; split_ifs
    · exact card_image_le.trans_eq (G.card_neighborFinset_eq_degree u₀)
    · simp
  calc
    #(closedCrossPairs (G ⊔ SimpleGraph.edge u₀ v₀) S \ closedCrossPairs G S)
        ≤ #(A₁ ∪ A₂ ∪ A₃) := card_le_card hsub
    _ ≤ #(A₁ ∪ A₂) + #A₃ := card_union_le _ _
    _ ≤ #A₁ + #A₂ + #A₃ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (if v₀ ∈ S then G.degree u₀ else 0) +
          #(G.neighborFinset u₀ ∩ S) + #(G.neighborFinset v₀ ∩ S) :=
      Nat.add_le_add (Nat.add_le_add hA₁ card_image_le) card_image_le

/-- Pigeonhole witness for cross-pairs: if the total number of edge cross-pairs and closed
cross-pairs between `S` and `Sᶜ` is strictly less than `#S * #(Sᶜ)`, then there exist `a ∈ S` and
`b ∈ Sᶜ` that are distinct, non-adjacent in `G`, and not a closed pair in `G`. -/
theorem exists_not_adj_not_isClosedPair_of_edge_add_closed_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n))
    (hlt : #(edgeCrossPairs G S) + #(closedCrossPairs G S) < #S * #(Sᶜ)) :
    ∃ a ∈ S, ∃ b ∈ Sᶜ, a ≠ b ∧ ¬ G.Adj a b ∧ ¬ IsClosedPair G a b := by
  have hnot_sub : ¬ S ×ˢ Sᶜ ⊆ edgeCrossPairs G S ∪ closedCrossPairs G S := by
    intro hsub
    have hcard : #S * #(Sᶜ) ≤ #(edgeCrossPairs G S) + #(closedCrossPairs G S) :=
      (card_product S Sᶜ).symm.trans_le ((card_le_card hsub).trans (card_union_le _ _))
    exact (not_le_of_gt hlt) hcard
  obtain ⟨⟨a, b⟩, hab_mem, hab_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨haS, hbSc⟩ := mem_product.mp hab_mem
  rw [mem_union, not_or, mem_edgeCrossPairs_iff, mem_closedCrossPairs_iff] at hab_not
  have hab_ne : a ≠ b := fun h ↦ (mem_compl.mp hbSc) (h ▸ haS)
  exact ⟨a, haS, b, hbSc, hab_ne, fun hadj ↦ hab_not.1 ⟨haS, hbSc, hadj⟩,
    fun hc ↦ hab_not.2 ⟨haS, hbSc, hc⟩⟩

/-- Pigeonhole non-saturation criterion (requiring no triangle-freeness assumption on `G`): if
`#(edgeCrossPairs G S) + #(closedCrossPairs G S) < #S * #(Sᶜ)`, then `G` is not
triangle-saturated. -/
theorem not_isTriangleSaturated_of_edge_add_closed_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n))
    (hlt : #(edgeCrossPairs G S) + #(closedCrossPairs G S) < #S * #(Sᶜ)) :
    ¬ IsTriangleSaturated G := by
  obtain ⟨a, _, b, _, hab, hn, hnc⟩ :=
    exists_not_adj_not_isClosedPair_of_edge_add_closed_lt G S hlt
  exact not_isTriangleSaturated_of_not_adj_not_closed hab hn hnc

end CrossPairs

end Papers.arxiv_2608_14687
