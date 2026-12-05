module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Suguira, Kam-Fung Cheung, Michael
   G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama, "Urban
   transit network design using spanning tree: A case study of Canberra transit network",
   arXiv:2604.15754, https://arxiv.org/abs/2604.15754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicityConst
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Papers.arxiv_2604_15754.TreeSwap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shortest-Path Objective Decomposition Across Tree Swaps and Lower Bounds (`arXiv:2604.15754`)

Formalizes the objective decomposition of Section 2.3 (`form:objective_function`,
`eq:objective_function_rewritten`, `spt_tabu_search.tex` lines 370–403) and the demand-distance
lower bound `td` of Section 4 (`spt_tabu_search.tex` line 643):

1. **Passenger-kilometer objective and monotonicity**: `passengerKmObj G t d` evaluates total
   expected passenger-kilometers `∑ i, ∑ j, d i j * G.weightedDist t i j` on any graph `G`,
   decreases monotonically under graph inclusion (`passengerKmObj_le_of_le`), and is bounded below
   by `tdLowerBound t d` under triangle-inequality link distances (`tdLowerBound_le_passengerKmObj`,
   attained at `⊤ : SimpleGraph V`).
2. **Invariance of intra-subnetwork shortest paths**: for `T' = swapEdgeGraph T u v b₁ b₂`, any
   pair of vertices in the same bridge component of `s(u, v)` retains the exact same unique path,
   weighted distance, and induced-subtree weighted distance
   (`weightedDist_swapEdgeGraph_of_mem_left`, `weightedDist_swapEdgeGraph_of_mem_right`,
   `weightedDist_induce_bridgeReachSet_left`).
3. **Crossing-cut shortest path decomposition**: for `i ∈ T.bridgeReachSet u v` and
   `j ∈ T.bridgeReachSet v u`, the unique path in `T'` concatenates `i ⇝ b₁`, `s(b₁, b₂)`, and
   `b₂ ⇝ j`, yielding
   `T'.weightedDist t i j = T.weightedDist t i b₁ + t b₁ b₂ + T.weightedDist t b₂ j`.
4. **Objective decomposition & Eq. (15) erratum**: `passengerKmObj_swapEdgeGraph_eq` and
   `passengerKmObj_swapEdgeGraph_eq_asymmetric` decompose `Z(a, b | T)` into intra-subnetwork
   and crossing terms; `passengerKmObj_swapEdgeGraph_le_iff_crossing_le` shows candidate swaps for
   a fixed deleted edge depend only on the crossing term; and
   `eq15_intra_double_count_counterexample` witnesses on `pathGraph 3` that literal Eq. (15)
   double-counts intra-component demand.

## Main declarations

- `Papers.arxiv_2604_15754.passengerKmObj`, `Papers.arxiv_2604_15754.tdLowerBound`,
  `Papers.arxiv_2604_15754.passengerKmObj_le_of_le`,
  `Papers.arxiv_2604_15754.tdLowerBound_le_passengerKmObj`,
  `Papers.arxiv_2604_15754.passengerKmObj_top_eq_tdLowerBound`
- `Papers.arxiv_2604_15754.weightedDist_swapEdgeGraph_of_mem_left`,
  `Papers.arxiv_2604_15754.weightedDist_swapEdgeGraph_of_mem_right`,
  `Papers.arxiv_2604_15754.weightedDist_induce_bridgeReachSet_left`,
  `Papers.arxiv_2604_15754.weightedDist_swapEdgeGraph_of_mem_cross`
- `Papers.arxiv_2604_15754.intraComponentPassengerKm`,
  `Papers.arxiv_2604_15754.interCutPassengerKm`,
  `Papers.arxiv_2604_15754.interCutPassengerKmAsym`,
  `Papers.arxiv_2604_15754.passengerKmObj_swapEdgeGraph_eq`,
  `Papers.arxiv_2604_15754.passengerKmObj_swapEdgeGraph_eq_asymmetric`,
  `Papers.arxiv_2604_15754.passengerKmObj_swapEdgeGraph_le_iff_crossing_le`,
  `Papers.arxiv_2604_15754.eq15LiteralPassengerKm`,
  `Papers.arxiv_2604_15754.eq15_intra_double_count_counterexample`

## Formalization Notes

- Literal `eq:objective_function_rewritten` (`spt_tabu_search.tex` line 397) writes
  `c_{(ij)}(d_{(ij)} + d_{(ji)})` inside the two intra-component sums over all ordered pairs
  `i, j ∈ N(T_{-a}), i ≠ j`, double-counting intra-component passenger-kilometers by a factor of `2`
  relative to `form:objective_function` and `eq:tnd_sta_obj`
  (`eq15_intra_double_count_counterexample`).
-/

public section

namespace Papers.arxiv_2604_15754

open SimpleGraph

/-! ### Section 1: Passenger-Kilometer Objective, Graph Monotonicity, and `td` Lower Bound -/

section PassengerKmObjective

variable {V : Type*}

private lemma walk_weight_transfer {G H : SimpleGraph V} {w : V → V → ℝ} {u v : V}
    (p : G.Walk u v) (hp : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    (p.transfer H hp).weight w = p.weight w := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    rw [show ((Walk.cons hadj q).transfer H hp).weight w =
        w _ _ + (q.transfer H fun e he ↦ hp e (List.mem_cons_of_mem _ he)).weight w from rfl,
      ih, Walk.weight_cons]

private lemma walk_weight_mapLe {G H : SimpleGraph V} (hGH : G ≤ H) {w : V → V → ℝ} {u v : V}
    (p : G.Walk u v) : (p.mapLe hGH).weight w = p.weight w := by
  induction p with
  | nil => rfl
  | cons hadj q ih => simp [ih]

/-- Total expected passenger-kilometers `Z(G) = ∑ i, ∑ j, d i j * G.weightedDist t i j` on a
finite graph `G` with link distances `t` and OD demand `d` (`eq:tnd_sta_obj`,
`form:objective_function`). -/
@[expose] noncomputable def passengerKmObj [Fintype V] (G : SimpleGraph V) (t d : V → V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, d i j * G.weightedDist t i j

/-- Definitional formula for `passengerKmObj`. -/
theorem passengerKmObj_def [Fintype V] :
    @passengerKmObj V _ = fun G t d ↦ ∑ i : V, ∑ j : V, d i j * G.weightedDist t i j := rfl

/-- Pointwise evaluation formula for `passengerKmObj`. -/
@[simp, grind =]
theorem passengerKmObj_apply [Fintype V] (G : SimpleGraph V) (t d : V → V → ℝ) :
    passengerKmObj G t d = ∑ i : V, ∑ j : V, d i j * G.weightedDist t i j := rfl

/-- Diagonal terms `i = j` vanish under nonnegative edge weights, so `passengerKmObj` sums
strictly over ordered pairs `i ≠ j`. -/
theorem passengerKmObj_eq_offDiag [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t d : V → V → ℝ} (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y) :
    passengerKmObj G t d =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, d i j * G.weightedDist t i j := by
  rw [passengerKmObj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ d i j * G.weightedDist t i j)
    (Finset.mem_univ i), weightedDist_self ht i, mul_zero, zero_add]

/-- Nonnegativity of `passengerKmObj` when demands and active link distances are nonnegative. -/
theorem passengerKmObj_nonneg [Fintype V] {G : SimpleGraph V} {t d : V → V → ℝ}
    (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y) (hd : ∀ i j : V, 0 ≤ d i j) :
    0 ≤ passengerKmObj G t d := by
  rw [passengerKmObj_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hd i j) (weightedDist_nonneg ht i j)

/-- Shortest-path weighted distance does not increase when edges are added (`H ≤ G`). -/
theorem weightedDist_le_of_le {H G : SimpleGraph V} (hHG : H ≤ G) (hH : H.Connected)
    {t : V → V → ℝ} (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y) (u v : V) :
    G.weightedDist t u v ≤ H.weightedDist t u v := by
  rw [weightedDist_def, weightedDist_def]
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact q.weight_nonneg ht
  · obtain ⟨p⟩ := hH u v
    exact ⟨p.weight t, p, rfl⟩
  · rintro r ⟨p, rfl⟩
    exact ⟨p.mapLe hHG, walk_weight_mapLe hHG p⟩

/-- Adding edges cannot increase `passengerKmObj` when demands and edge distances are nonnegative
(`H ≤ G` with `H.Connected` implies `passengerKmObj G t d ≤ passengerKmObj H t d`). -/
theorem passengerKmObj_le_of_le [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    (hH : H.Connected) {t d : V → V → ℝ}
    (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y) (hd : ∀ i j : V, 0 ≤ d i j) :
    passengerKmObj G t d ≤ passengerKmObj H t d := by
  simp only [passengerKmObj_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (weightedDist_le_of_le hHG hH ht i j) (hd i j)

/-- Direct link-distance demand product `td = ∑ i, ∑ j, d i j * t i j`, the unconstrained TNDP
lower bound from Section 4 (`spt_tabu_search.tex` line 643). -/
@[expose] def tdLowerBound [Fintype V] (t d : V → V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, d i j * t i j

/-- Definitional formula for `tdLowerBound`. -/
theorem tdLowerBound_def [Fintype V] :
    @tdLowerBound V _ = fun t d ↦ ∑ i : V, ∑ j : V, d i j * t i j := rfl

/-- Pointwise evaluation formula for `tdLowerBound`. -/
@[simp, grind =]
theorem tdLowerBound_apply [Fintype V] (t d : V → V → ℝ) :
    tdLowerBound t d = ∑ i : V, ∑ j : V, d i j * t i j := rfl

/-- Under `t x x ≤ 0` and triangle inequality `t x z ≤ t x y + t y z`, every walk's weight is at
least the direct distance `t u v`. -/
theorem le_walk_weight_of_triangle {G : SimpleGraph V} {t : V → V → ℝ}
    (hdiag : ∀ x : V, t x x ≤ 0) (htri : ∀ x y z : V, t x z ≤ t x y + t y z) :
    ∀ {u v : V} (p : G.Walk u v), t u v ≤ p.weight t
  | u, _, .nil => by simpa using hdiag u
  | u, v, .cons (v := w) _ q => by
    rw [Walk.weight_cons]
    exact (htri u w v).trans (add_le_add_right (le_walk_weight_of_triangle hdiag htri q) _)

/-- Under `t x x ≤ 0` and triangle inequality `t x z ≤ t x y + t y z`, `G.weightedDist t u v` is at
least `t u v` on any connected graph `G`. -/
theorem le_weightedDist_of_triangle {G : SimpleGraph V} (hG : G.Connected) {t : V → V → ℝ}
    (hdiag : ∀ x : V, t x x ≤ 0) (htri : ∀ x y z : V, t x z ≤ t x y + t y z) (u v : V) :
    t u v ≤ G.weightedDist t u v := by
  rw [weightedDist_def]
  obtain ⟨p⟩ := hG u v
  refine le_csInf ⟨p.weight t, p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  exact le_walk_weight_of_triangle hdiag htri q

/-- **Section 4 Lower Bound**: `tdLowerBound t d ≤ passengerKmObj G t d` for every connected
network `G` when link distances satisfy zero diagonal and the triangle inequality. -/
theorem tdLowerBound_le_passengerKmObj [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {t d : V → V → ℝ} (hdiag : ∀ x : V, t x x ≤ 0)
    (htri : ∀ x y z : V, t x z ≤ t x y + t y z) (hd : ∀ i j : V, 0 ≤ d i j) :
    tdLowerBound t d ≤ passengerKmObj G t d := by
  simp only [tdLowerBound_apply, passengerKmObj_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_weightedDist_of_triangle hG hdiag htri i j) (hd i j)

/-- On the complete graph `⊤ : SimpleGraph V`, when `t x x = 0`, `0 ≤ t x y`, and `t` obeys the
triangle inequality, `passengerKmObj ⊤ t d` attains the lower bound `tdLowerBound t d`. -/
theorem passengerKmObj_top_eq_tdLowerBound [Fintype V] {t d : V → V → ℝ}
    (hdiag : ∀ x : V, t x x = 0) (ht_nonneg : ∀ x y : V, 0 ≤ t x y)
    (htri : ∀ x y z : V, t x z ≤ t x y + t y z) :
    passengerKmObj (⊤ : SimpleGraph V) t d = tdLowerBound t d := by
  classical
  simp only [passengerKmObj_apply, tdLowerBound_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : (⊤ : SimpleGraph V).weightedDist t i j = t i j := by
    by_cases hij : i = j
    · subst hij
      rw [weightedDist_self (fun _ _ _ ↦ ht_nonneg _ _), hdiag]
    · have hne : Nonempty V := ⟨i⟩
      have hconn : (⊤ : SimpleGraph V).Connected := connected_top
      refine le_antisymm ?_
        (le_weightedDist_of_triangle hconn (fun x ↦ (hdiag x).le) htri i j)
      exact weightedDist_adj_le (fun _ _ _ ↦ ht_nonneg _ _) ((top_adj i j).mpr hij)
  rw [hw]

end PassengerKmObjective

/-! ### Section 2: Path Invariance and Crossing-Cut Decomposition Under Link Swapping -/

section SwapPaths

variable {V : Type*} {T : SimpleGraph V}

/-- Reversing the deleted edge orientation and the candidate edge endpoints produces the identical
`swapEdgeGraph`. -/
theorem swapEdgeGraph_swap (T : SimpleGraph V) (u v b₁ b₂ : V) :
    swapEdgeGraph T v u b₂ b₁ = swapEdgeGraph T u v b₁ b₂ := by
  rw [swapEdgeGraph_def, swapEdgeGraph_def, Sym2.eq_swap, edge_comm]

private theorem walk_transfer_swapEdgeGraph_of_notMem {u v b₁ b₂ x y : V}
    (p : T.Walk x y) (havoid : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ (swapEdgeGraph T u v b₁ b₂).edgeSet := by
  intro e he
  have heT : e ∈ T.edgeSet := p.edges_subset_edgeSet he
  have hne : e ≠ s(u, v) := fun h ↦ havoid (h ▸ he)
  have hdel : e ∈ (T.deleteEdges {s(u, v)}).edgeSet := by
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨heT, hne⟩
  exact edgeSet_mono (le_sup_left : T.deleteEdges {s(u, v)} ≤ swapEdgeGraph T u v b₁ b₂) hdel

/-- Within `T.bridgeReachSet u v`, the unique path in `swapEdgeGraph T u v b₁ b₂` is the direct
transfer of the unique path in `T`, with identical support, edges, and weight. -/
theorem uniquePath_swapEdgeGraph_of_mem_left (hT : T.IsTree) {u v b₁ b₂ : V}
    (hadj : T.Adj u v) (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {i j : V} (hi : i ∈ T.bridgeReachSet u v) (hj : j ∈ T.bridgeReachSet u v) :
    let hT' := isTree_swapEdgeGraph hT hadj hb₁ hb₂
    ∃ hp : ∀ e ∈ (hT.uniquePath i j).edges, e ∈ (swapEdgeGraph T u v b₁ b₂).edgeSet,
      hT'.uniquePath i j = (hT.uniquePath i j).transfer (swapEdgeGraph T u v b₁ b₂) hp := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have havoid : s(u, v) ∉ (hT.uniquePath i j).edges :=
    hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet (hT.uniquePath_isPath i j) hi hj
  have hp := walk_transfer_swapEdgeGraph_of_notMem (b₁ := b₁) (b₂ := b₂) (hT.uniquePath i j) havoid
  refine ⟨hp, ?_⟩
  have hpath : ((hT.uniquePath i j).transfer (swapEdgeGraph T u v b₁ b₂) hp).IsPath := by
    rw [Walk.isPath_def, Walk.support_transfer]
    exact (hT.uniquePath_isPath i j).support_nodup
  exact ((isTree_swapEdgeGraph hT hadj hb₁ hb₂).uniquePath_eq_of_isPath hpath).symm

/-- Within `T.bridgeReachSet v u`, the unique path in `swapEdgeGraph T u v b₁ b₂` is the direct
transfer of the unique path in `T`. -/
theorem uniquePath_swapEdgeGraph_of_mem_right (hT : T.IsTree) {u v b₁ b₂ : V}
    (hadj : T.Adj u v) (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {i j : V} (hi : i ∈ T.bridgeReachSet v u) (hj : j ∈ T.bridgeReachSet v u) :
    let hT' := isTree_swapEdgeGraph hT hadj hb₁ hb₂
    ∃ hp : ∀ e ∈ (hT.uniquePath i j).edges, e ∈ (swapEdgeGraph T u v b₁ b₂).edgeSet,
      hT'.uniquePath i j = (hT.uniquePath i j).transfer (swapEdgeGraph T u v b₁ b₂) hp := by
  have hbr : T.IsBridge s(v, u) := hT.isBridge_of_adj hadj.symm
  have havoid : s(u, v) ∉ (hT.uniquePath i j).edges := by
    rw [Sym2.eq_swap]
    exact hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet (hT.uniquePath_isPath i j) hi hj
  have hp := walk_transfer_swapEdgeGraph_of_notMem (b₁ := b₁) (b₂ := b₂) (hT.uniquePath i j) havoid
  refine ⟨hp, ?_⟩
  have hpath : ((hT.uniquePath i j).transfer (swapEdgeGraph T u v b₁ b₂) hp).IsPath := by
    rw [Walk.isPath_def, Walk.support_transfer]
    exact (hT.uniquePath_isPath i j).support_nodup
  exact ((isTree_swapEdgeGraph hT hadj hb₁ hb₂).uniquePath_eq_of_isPath hpath).symm

/-- For vertices `i, j ∈ T.bridgeReachSet u v`, weighted distances in `swapEdgeGraph T u v b₁ b₂`
agree with those in `T` (first intra-subnetwork term of `eq:objective_function_rewritten`). -/
theorem weightedDist_swapEdgeGraph_of_mem_left (hT : T.IsTree) {u v b₁ b₂ : V}
    (hadj : T.Adj u v) (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {t : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    (htb : 0 ≤ t b₁ b₂ ∧ 0 ≤ t b₂ b₁)
    {i j : V} (hi : i ∈ T.bridgeReachSet u v) (hj : j ∈ T.bridgeReachSet u v) :
    (swapEdgeGraph T u v b₁ b₂).weightedDist t i j = T.weightedDist t i j := by
  have htT' : ∀ ⦃x y : V⦄, (swapEdgeGraph T u v b₁ b₂).Adj x y → 0 ≤ t x y := by
    intro x y hxy
    rcases (swapEdgeGraph_adj T u v b₁ b₂ x y).mp hxy with ⟨h, _⟩ | ⟨_, h⟩
    · exact htT h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact htb.1; exact htb.2]
  have hT' := isTree_swapEdgeGraph hT hadj hb₁ hb₂
  obtain ⟨hp, heq⟩ := uniquePath_swapEdgeGraph_of_mem_left hT hadj hb₁ hb₂ hi hj
  rw [hT'.weightedDist_eq_weight_uniquePath htT', hT.weightedDist_eq_weight_uniquePath htT, heq,
    walk_weight_transfer]

/-- For vertices `i, j ∈ T.bridgeReachSet v u`, weighted distances in `swapEdgeGraph T u v b₁ b₂`
agree with those in `T` (second intra-subnetwork term of `eq:objective_function_rewritten`). -/
theorem weightedDist_swapEdgeGraph_of_mem_right (hT : T.IsTree) {u v b₁ b₂ : V}
    (hadj : T.Adj u v) (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {t : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    (htb : 0 ≤ t b₁ b₂ ∧ 0 ≤ t b₂ b₁)
    {i j : V} (hi : i ∈ T.bridgeReachSet v u) (hj : j ∈ T.bridgeReachSet v u) :
    (swapEdgeGraph T u v b₁ b₂).weightedDist t i j = T.weightedDist t i j := by
  rw [← swapEdgeGraph_swap]
  exact weightedDist_swapEdgeGraph_of_mem_left hT hadj.symm hb₂ hb₁ htT htb.symm hi hj

/-- Shortest-path distances within `T.bridgeReachSet u v` equal distances computed inside the
induced subtree `T.induce (T.bridgeReachSet u v)` ("shortest path calculation carried out only
once within each subnetwork", `spt_tabu_search.tex` line 378). -/
theorem weightedDist_induce_bridgeReachSet_left (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {t : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    {i j : V} (hi : i ∈ T.bridgeReachSet u v) (hj : j ∈ T.bridgeReachSet u v) :
    (T.induce (T.bridgeReachSet u v)).weightedDist (fun a b ↦ t a.1 b.1) ⟨i, hi⟩ ⟨j, hj⟩ =
      T.weightedDist t i j := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have hTi : (T.induce (T.bridgeReachSet u v)).IsTree := hT.isTree_induce_bridgeReachSet u v
  let p := hT.uniquePath i j
  have hsupp : ∀ z ∈ p.support, z ∈ T.bridgeReachSet u v := fun z hz ↦
    hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath i j) hi hj hz
  let p' : (T.induce (T.bridgeReachSet u v)).Walk ⟨i, hi⟩ ⟨j, hj⟩ :=
    p.induce (T.bridgeReachSet u v) hsupp
  have hp'_map : p'.map (Embedding.induce (T.bridgeReachSet u v)).toHom = p :=
    Walk.map_induce p hsupp
  have hp'_path : p'.IsPath := by
    rw [Walk.isPath_def]
    have hnd : (p'.map (Embedding.induce (T.bridgeReachSet u v)).toHom).support.Nodup := by
      rw [hp'_map]
      exact (hT.uniquePath_isPath i j).support_nodup
    rw [Walk.support_map] at hnd
    exact List.Nodup.of_map _ hnd
  have hp'_uniq : hTi.uniquePath ⟨i, hi⟩ ⟨j, hj⟩ = p' :=
    (hTi.uniquePath_eq_of_isPath hp'_path).symm
  have hwt : ∀ {a b : T.bridgeReachSet u v} (q : (T.induce (T.bridgeReachSet u v)).Walk a b),
      q.weight (fun x y ↦ t x.1 y.1) =
        (q.map (Embedding.induce (T.bridgeReachSet u v)).toHom).weight t := by
    intro a b q
    induction q with
    | nil => simp
    | cons _ _ ih =>
      rw [Walk.map_cons, Walk.weight_cons, Walk.weight_cons, ih]
      rfl
  rw [show (T.induce (T.bridgeReachSet u v)).weightedDist (fun a b ↦ t a.1 b.1) ⟨i, hi⟩ ⟨j, hj⟩ =
      (hTi.uniquePath ⟨i, hi⟩ ⟨j, hj⟩).weight (fun a b ↦ t a.1 b.1) from
    hTi.weightedDist_eq_weight_uniquePath (fun _ _ h ↦ htT h) ⟨i, hi⟩ ⟨j, hj⟩,
    hp'_uniq, hwt, hp'_map, hT.weightedDist_eq_weight_uniquePath htT]
  rfl

/-- **Crossing-cut path distance formula**: for `i ∈ T.bridgeReachSet u v` and
`j ∈ T.bridgeReachSet v u`, the unique path in `swapEdgeGraph T u v b₁ b₂` splits across `s(b₁, b₂)`
and satisfies `T'.weightedDist t i j = T.weightedDist t i b₁ + t b₁ b₂ + T.weightedDist t b₂ j`. -/
theorem weightedDist_swapEdgeGraph_of_mem_cross (hT : T.IsTree) {u v b₁ b₂ : V}
    (hadj : T.Adj u v) (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {t : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    (htb : 0 ≤ t b₁ b₂ ∧ 0 ≤ t b₂ b₁)
    {i j : V} (hi : i ∈ T.bridgeReachSet u v) (hj : j ∈ T.bridgeReachSet v u) :
    (swapEdgeGraph T u v b₁ b₂).weightedDist t i j =
      T.weightedDist t i b₁ + t b₁ b₂ + T.weightedDist t b₂ j := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have hbr' : T.IsBridge s(v, u) := hT.isBridge_of_adj hadj.symm
  have hdisj := hbr.disjoint_bridgeReachSet
  have hne : b₁ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj hb₁ (h ▸ hb₂)
  have htT' : ∀ ⦃x y : V⦄, (swapEdgeGraph T u v b₁ b₂).Adj x y → 0 ≤ t x y := by
    intro x y hxy
    rcases (swapEdgeGraph_adj T u v b₁ b₂ x y).mp hxy with ⟨h, _⟩ | ⟨_, h⟩
    · exact htT h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact htb.1; exact htb.2]
  have hT' := isTree_swapEdgeGraph hT hadj hb₁ hb₂
  obtain ⟨hp₁, heq₁⟩ := uniquePath_swapEdgeGraph_of_mem_left hT hadj hb₁ hb₂ hi hb₁
  obtain ⟨hp₂, heq₂⟩ := uniquePath_swapEdgeGraph_of_mem_right hT hadj hb₁ hb₂ hb₂ hj
  have hb₁₂ : (swapEdgeGraph T u v b₁ b₂).Adj b₁ b₂ :=
    (swapEdgeGraph_adj T u v b₁ b₂ b₁ b₂).mpr (Or.inr ⟨hne, rfl⟩)
  let p₁ : (swapEdgeGraph T u v b₁ b₂).Walk i b₁ := hT'.uniquePath i b₁
  let p₂ : (swapEdgeGraph T u v b₁ b₂).Walk b₂ j := hT'.uniquePath b₂ j
  have hp₁_mem : ∀ z ∈ p₁.support, z ∈ T.bridgeReachSet u v := by
    intro z hz
    have hz' : z ∈ (hT.uniquePath i b₁).support := by
      simpa [p₁, heq₁, Walk.support_transfer] using hz
    exact hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath i b₁) hi hb₁ hz'
  have hp₂_mem : ∀ z ∈ p₂.support, z ∈ T.bridgeReachSet v u := by
    intro z hz
    have hz' : z ∈ (hT.uniquePath b₂ j).support := by
      simpa [p₂, heq₂, Walk.support_transfer] using hz
    exact hbr'.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath b₂ j) hb₂ hj hz'
  have hpath : (p₁.append (Walk.cons hb₁₂ p₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨(hT'.uniquePath_isPath i b₁).support_nodup,
      (hT'.uniquePath_isPath b₂ j).support_nodup, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    exact Set.disjoint_left.mp hdisj (hp₁_mem x hx) (hp₂_mem x hy)
  have huniq := hT'.uniquePath_eq_of_isPath hpath
  rw [hT'.weightedDist_eq_weight_uniquePath htT', ← huniq, Walk.weight_append, Walk.weight_cons,
    ← hT'.weightedDist_eq_weight_uniquePath htT' i b₁,
    ← hT'.weightedDist_eq_weight_uniquePath htT' b₂ j,
    weightedDist_swapEdgeGraph_of_mem_left hT hadj hb₁ hb₂ htT htb hi hb₁,
    weightedDist_swapEdgeGraph_of_mem_right hT hadj hb₁ hb₂ htT htb hb₂ hj,
    add_assoc]

end SwapPaths

/-! ### Section 3: Objective Decomposition and Eq. (15) Erratum -/

section ObjectiveDecomposition

variable {V : Type*}

/-- Intra-component passenger-kilometer contribution within a vertex subset `S : Finset V`
(repaired first and second sums of `eq:objective_function_rewritten`). -/
@[expose] noncomputable def intraComponentPassengerKm [DecidableEq V] (S : Finset V)
    (G : SimpleGraph V) (t d : V → V → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, d i j * G.weightedDist t i j

/-- Definitional formula for `intraComponentPassengerKm`. -/
theorem intraComponentPassengerKm_def [DecidableEq V] :
    @intraComponentPassengerKm V _ = fun S G t d ↦
      ∑ i ∈ S, ∑ j ∈ S.erase i, d i j * G.weightedDist t i j := rfl

/-- Pointwise evaluation formula for `intraComponentPassengerKm`. -/
@[simp, grind =]
theorem intraComponentPassengerKm_apply [DecidableEq V] (S : Finset V) (G : SimpleGraph V)
    (t d : V → V → ℝ) :
    intraComponentPassengerKm S G t d =
      ∑ i ∈ S, ∑ j ∈ S.erase i, d i j * G.weightedDist t i j := rfl

/-- Crossing-cut passenger-kilometer contribution for symmetric link distances
(`eq:objective_function_rewritten`, third term). -/
@[expose] noncomputable def interCutPassengerKm (S₁ S₂ : Finset V) (T : SimpleGraph V)
    (t d : V → V → ℝ) (b₁ b₂ : V) : ℝ :=
  ∑ i ∈ S₁, ∑ j ∈ S₂,
    ((T.weightedDist t i b₁ + T.weightedDist t b₂ j) * (d i j + d j i) +
      t b₁ b₂ * (d i j + d j i))

/-- Definitional formula for `interCutPassengerKm`. -/
theorem interCutPassengerKm_def :
    @interCutPassengerKm V = fun S₁ S₂ T t d b₁ b₂ ↦
      ∑ i ∈ S₁, ∑ j ∈ S₂,
        ((T.weightedDist t i b₁ + T.weightedDist t b₂ j) * (d i j + d j i) +
          t b₁ b₂ * (d i j + d j i)) := rfl

/-- Pointwise evaluation formula for `interCutPassengerKm`. -/
@[simp, grind =]
theorem interCutPassengerKm_apply (S₁ S₂ : Finset V) (T : SimpleGraph V) (t d : V → V → ℝ)
    (b₁ b₂ : V) :
    interCutPassengerKm S₁ S₂ T t d b₁ b₂ =
      ∑ i ∈ S₁, ∑ j ∈ S₂,
        ((T.weightedDist t i b₁ + T.weightedDist t b₂ j) * (d i j + d j i) +
          t b₁ b₂ * (d i j + d j i)) := rfl

/-- Asymmetric crossing-cut passenger-kilometer contribution when `t i j` is not assumed symmetric
(`spt_tabu_search.tex` line 402). -/
@[expose] noncomputable def interCutPassengerKmAsym (S₁ S₂ : Finset V) (T : SimpleGraph V)
    (t d : V → V → ℝ) (b₁ b₂ : V) : ℝ :=
  ∑ i ∈ S₁, ∑ j ∈ S₂,
    (d i j * (T.weightedDist t i b₁ + t b₁ b₂ + T.weightedDist t b₂ j) +
      d j i * (T.weightedDist t j b₂ + t b₂ b₁ + T.weightedDist t b₁ i))

/-- Definitional formula for `interCutPassengerKmAsym`. -/
theorem interCutPassengerKmAsym_def :
    @interCutPassengerKmAsym V = fun S₁ S₂ T t d b₁ b₂ ↦
      ∑ i ∈ S₁, ∑ j ∈ S₂,
        (d i j * (T.weightedDist t i b₁ + t b₁ b₂ + T.weightedDist t b₂ j) +
          d j i * (T.weightedDist t j b₂ + t b₂ b₁ + T.weightedDist t b₁ i)) := rfl

/-- Pointwise evaluation formula for `interCutPassengerKmAsym`. -/
@[simp, grind =]
theorem interCutPassengerKmAsym_apply (S₁ S₂ : Finset V) (T : SimpleGraph V) (t d : V → V → ℝ)
    (b₁ b₂ : V) :
    interCutPassengerKmAsym S₁ S₂ T t d b₁ b₂ =
      ∑ i ∈ S₁, ∑ j ∈ S₂,
        (d i j * (T.weightedDist t i b₁ + t b₁ b₂ + T.weightedDist t b₂ j) +
          d j i * (T.weightedDist t j b₂ + t b₂ b₁ + T.weightedDist t b₁ i)) := rfl

private theorem sum_finset_partition_split [Fintype V] [DecidableEq V] (S₁ S₂ : Finset V)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ) (f : V → V → ℝ) :
    ∑ i : V, ∑ j : V, f i j =
      (∑ i ∈ S₁, ∑ j ∈ S₁, f i j) + (∑ i ∈ S₂, ∑ j ∈ S₂, f i j) +
        ∑ i ∈ S₁, ∑ j ∈ S₂, (f i j + f j i) := by
  have houter : ∀ g : V → ℝ, ∑ i : V, g i = ∑ i ∈ S₁, g i + ∑ i ∈ S₂, g i := fun g ↦ by
    rw [← Finset.sum_union hdisj, hunion]
  calc
    ∑ i : V, ∑ j : V, f i j
      = ∑ i ∈ S₁, (∑ j ∈ S₁, f i j + ∑ j ∈ S₂, f i j) +
          ∑ i ∈ S₂, (∑ j ∈ S₁, f i j + ∑ j ∈ S₂, f i j) := by
        rw [houter]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ houter _)
          (Finset.sum_congr rfl fun i _ ↦ houter _)
    _ = (∑ i ∈ S₁, ∑ j ∈ S₁, f i j) + (∑ i ∈ S₁, ∑ j ∈ S₂, f i j) +
          ((∑ i ∈ S₂, ∑ j ∈ S₁, f i j) + (∑ i ∈ S₂, ∑ j ∈ S₂, f i j)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i ∈ S₁, ∑ j ∈ S₁, f i j) + (∑ i ∈ S₂, ∑ j ∈ S₂, f i j) +
          ((∑ i ∈ S₁, ∑ j ∈ S₂, f i j) + (∑ i ∈ S₁, ∑ j ∈ S₂, f j i)) := by
        rw [Finset.sum_comm (s := S₂) (t := S₁) (f := fun i j ↦ f i j)]
        ring
    _ = (∑ i ∈ S₁, ∑ j ∈ S₁, f i j) + (∑ i ∈ S₂, ∑ j ∈ S₂, f i j) +
          ∑ i ∈ S₁, ∑ j ∈ S₂, (f i j + f j i) := by
        simp only [Finset.sum_add_distrib]

/-- **Repaired Objective Decomposition (`form:objective_function` and
`eq:objective_function_rewritten`, general asymmetric case)**: `Z(a, b | T)` decomposes cleanly
into the two invariant intra-subnetwork sums on `T` and the crossing term
`interCutPassengerKmAsym`. -/
theorem passengerKmObj_swapEdgeGraph_eq_asymmetric [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v b₁ b₂ : V} (hadj : T.Adj u v)
    (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {t d : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    (htb : 0 ≤ t b₁ b₂ ∧ 0 ≤ t b₂ b₁) :
    passengerKmObj (swapEdgeGraph T u v b₁ b₂) t d =
      intraComponentPassengerKm (Set.toFinite (T.bridgeReachSet u v)).toFinset T t d +
        intraComponentPassengerKm (Set.toFinite (T.bridgeReachSet v u)).toFinset T t d +
        interCutPassengerKmAsym (Set.toFinite (T.bridgeReachSet u v)).toFinset
          (Set.toFinite (T.bridgeReachSet v u)).toFinset T t d b₁ b₂ := by
  set S₁ := (Set.toFinite (T.bridgeReachSet u v)).toFinset
  set S₂ := (Set.toFinite (T.bridgeReachSet v u)).toFinset
  have hpart := tree_deleteEdge_partition hT hadj
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_coe.mp (by simpa [S₁, S₂] using hpart.2.2.1)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    apply Finset.coe_injective
    simp [S₁, S₂, hpart.2.2.2.1]
  have htT' : ∀ ⦃x y : V⦄, (swapEdgeGraph T u v b₁ b₂).Adj x y → 0 ≤ t x y := by
    intro x y hxy
    rcases (swapEdgeGraph_adj T u v b₁ b₂ x y).mp hxy with ⟨h, _⟩ | ⟨_, h⟩
    · exact htT h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact htb.1; exact htb.2]
  rw [passengerKmObj_apply,
    sum_finset_partition_split S₁ S₂ hdisj hunion
      (fun i j ↦ d i j * (swapEdgeGraph T u v b₁ b₂).weightedDist t i j)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [intraComponentPassengerKm_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase S₁ (fun j ↦ d i j * (swapEdgeGraph T u v b₁ b₂).weightedDist t i j)
      hi, weightedDist_self htT' i, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : i ∈ T.bridgeReachSet u v := by simpa [S₁] using hi
    have hj' : j ∈ T.bridgeReachSet u v := by
      simpa [S₁] using Finset.mem_of_mem_erase hj
    rw [weightedDist_swapEdgeGraph_of_mem_left hT hadj hb₁ hb₂ htT htb hi' hj']
  · rw [intraComponentPassengerKm_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase S₂ (fun j ↦ d i j * (swapEdgeGraph T u v b₁ b₂).weightedDist t i j)
      hi, weightedDist_self htT' i, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : i ∈ T.bridgeReachSet v u := by simpa [S₂] using hi
    have hj' : j ∈ T.bridgeReachSet v u := by
      simpa [S₂] using Finset.mem_of_mem_erase hj
    rw [weightedDist_swapEdgeGraph_of_mem_right hT hadj hb₁ hb₂ htT htb hi' hj']
  · rw [interCutPassengerKmAsym_apply]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : i ∈ T.bridgeReachSet u v := by simpa [S₁] using hi
    have hj' : j ∈ T.bridgeReachSet v u := by simpa [S₂] using hj
    have hcross1 := weightedDist_swapEdgeGraph_of_mem_cross hT hadj hb₁ hb₂ htT htb hi' hj'
    have hcross2 : (swapEdgeGraph T u v b₁ b₂).weightedDist t j i =
        T.weightedDist t j b₂ + t b₂ b₁ + T.weightedDist t b₁ i := by
      rw [← swapEdgeGraph_swap]
      exact weightedDist_swapEdgeGraph_of_mem_cross hT hadj.symm hb₂ hb₁ htT htb.symm hj' hi'
    rw [hcross1, hcross2]

/-- **Repaired Objective Decomposition (Symmetric link distances,
`eq:objective_function_rewritten`)**: when link distances are symmetric (`t x y = t y x`),
`Z(a, b | T)` splits into the two fixed intra-component sums plus `interCutPassengerKm`. -/
theorem passengerKmObj_swapEdgeGraph_eq [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v b₁ b₂ : V} (hadj : T.Adj u v)
    (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    {t d : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    (ht_symm : ∀ x y : V, t x y = t y x) (htb : 0 ≤ t b₁ b₂) :
    passengerKmObj (swapEdgeGraph T u v b₁ b₂) t d =
      intraComponentPassengerKm (Set.toFinite (T.bridgeReachSet u v)).toFinset T t d +
        intraComponentPassengerKm (Set.toFinite (T.bridgeReachSet v u)).toFinset T t d +
        interCutPassengerKm (Set.toFinite (T.bridgeReachSet u v)).toFinset
          (Set.toFinite (T.bridgeReachSet v u)).toFinset T t d b₁ b₂ := by
  have htb2 : 0 ≤ t b₁ b₂ ∧ 0 ≤ t b₂ b₁ := ⟨htb, ht_symm b₁ b₂ ▸ htb⟩
  rw [passengerKmObj_swapEdgeGraph_eq_asymmetric hT hadj hb₁ hb₂ htT htb2]
  refine congrArg _ ?_
  rw [interCutPassengerKmAsym_apply, interCutPassengerKm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs1 : T.weightedDist t j b₂ = T.weightedDist t b₂ j := weightedDist_symm ht_symm j b₂
  have hs2 : T.weightedDist t b₁ i = T.weightedDist t i b₁ := weightedDist_symm ht_symm b₁ i
  rw [hs1, hs2, ht_symm b₂ b₁]
  ring

/-- **Algorithmic speedup of Section 2.3**: for a fixed removed link `s(u, v)`, comparing two
candidate reconnecting links `s(b₁, b₂)` and `s(b₁', b₂')` depends solely on `interCutPassengerKm`,
without recomputing within-subnetwork shortest paths (`spt_tabu_search.tex` lines 378–403). -/
theorem passengerKmObj_swapEdgeGraph_le_iff_crossing_le [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v b₁ b₂ b₁' b₂' : V} (hadj : T.Adj u v)
    (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    (hb₁' : b₁' ∈ T.bridgeReachSet u v) (hb₂' : b₂' ∈ T.bridgeReachSet v u)
    {t d : V → V → ℝ} (htT : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ t x y)
    (ht_symm : ∀ x y : V, t x y = t y x) (htb : 0 ≤ t b₁ b₂) (htb' : 0 ≤ t b₁' b₂') :
    passengerKmObj (swapEdgeGraph T u v b₁ b₂) t d ≤
      passengerKmObj (swapEdgeGraph T u v b₁' b₂') t d ↔
        interCutPassengerKm (Set.toFinite (T.bridgeReachSet u v)).toFinset
          (Set.toFinite (T.bridgeReachSet v u)).toFinset T t d b₁ b₂ ≤
        interCutPassengerKm (Set.toFinite (T.bridgeReachSet u v)).toFinset
          (Set.toFinite (T.bridgeReachSet v u)).toFinset T t d b₁' b₂' := by
  classical
  rw [passengerKmObj_swapEdgeGraph_eq hT hadj hb₁ hb₂ htT ht_symm htb,
    passengerKmObj_swapEdgeGraph_eq hT hadj hb₁' hb₂' htT ht_symm htb']
  exact add_le_add_iff_left _

/-- Literal `eq:objective_function_rewritten` formula from `spt_tabu_search.tex` line 397, which
sums `c_{(ij)}(d_{(ij)} + d_{(ji)})` inside the first two intra-component terms over all ordered
pairs `i ≠ j`. -/
@[expose] noncomputable def eq15LiteralPassengerKm [DecidableEq V] (S₁ S₂ : Finset V)
    (T : SimpleGraph V) (t d : V → V → ℝ) (b₁ b₂ : V) : ℝ :=
  (∑ i ∈ S₁, ∑ j ∈ S₁.erase i, T.weightedDist t i j * (d i j + d j i)) +
    (∑ i ∈ S₂, ∑ j ∈ S₂.erase i, T.weightedDist t i j * (d i j + d j i)) +
    interCutPassengerKm S₁ S₂ T t d b₁ b₂

/-- Definitional formula for `eq15LiteralPassengerKm`. -/
theorem eq15LiteralPassengerKm_def [DecidableEq V] :
    @eq15LiteralPassengerKm V _ = fun S₁ S₂ T t d b₁ b₂ ↦
      (∑ i ∈ S₁, ∑ j ∈ S₁.erase i, T.weightedDist t i j * (d i j + d j i)) +
        (∑ i ∈ S₂, ∑ j ∈ S₂.erase i, T.weightedDist t i j * (d i j + d j i)) +
        interCutPassengerKm S₁ S₂ T t d b₁ b₂ := rfl

/-- Pointwise evaluation formula for `eq15LiteralPassengerKm`. -/
@[simp, grind =]
theorem eq15LiteralPassengerKm_apply [DecidableEq V] (S₁ S₂ : Finset V)
    (T : SimpleGraph V) (t d : V → V → ℝ) (b₁ b₂ : V) :
    eq15LiteralPassengerKm S₁ S₂ T t d b₁ b₂ =
      (∑ i ∈ S₁, ∑ j ∈ S₁.erase i, T.weightedDist t i j * (d i j + d j i)) +
        (∑ i ∈ S₂, ∑ j ∈ S₂.erase i, T.weightedDist t i j * (d i j + d j i)) +
        interCutPassengerKm S₁ S₂ T t d b₁ b₂ := rfl

private lemma pathGraph_three_bridgeReachSet_one_two :
    (pathGraph 3).bridgeReachSet 1 2 = ({0, 1} : Finset (Fin 3)) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hbr := hT.isBridge_of_adj h12
  ext x
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    fin_cases x
    · left; rfl
    · right; rfl
    · exact absurd hx hbr.notMem_bridgeReachSet
  · rintro (rfl | rfl)
    · have h01 : ((pathGraph 3).deleteEdges {s(1, 2)}).Adj 1 0 :=
        deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩
      exact mem_bridgeReachSet.mpr h01.reachable
    · exact (pathGraph 3).self_mem_bridgeReachSet 1 2

private lemma pathGraph_three_bridgeReachSet_two_one :
    (pathGraph 3).bridgeReachSet 2 1 = ({2} : Finset (Fin 3)) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hbr := hT.isBridge_of_adj h12
  ext x
  simp only [Finset.mem_coe, Finset.mem_singleton]
  constructor
  · intro hx
    fin_cases x
    · exfalso
      have h0 : (0 : Fin 3) ∈ (pathGraph 3).bridgeReachSet 1 2 := by
        rw [pathGraph_three_bridgeReachSet_one_two]; decide
      exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet h0 hx
    · exfalso
      exact hbr.notMem_bridgeReachSet_swap hx
    · rfl
  · rintro rfl
    exact (pathGraph 3).self_mem_bridgeReachSet 2 1

/-- Counterexample on `pathGraph 3` showing that literal `eq:objective_function_rewritten`
double-counts the intra-component passenger-kilometers (`eq15Literal = passengerKmObj + 2`). -/
theorem eq15_intra_double_count_counterexample :
    let T : SimpleGraph (Fin 3) := pathGraph 3
    let t : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let d : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
    let S₁ := (Set.toFinite (T.bridgeReachSet 1 2)).toFinset
    let S₂ := (Set.toFinite (T.bridgeReachSet 2 1)).toFinset
    eq15LiteralPassengerKm S₁ S₂ T t d 1 2 = passengerKmObj (swapEdgeGraph T 1 2 1 2) t d + 2 ∧
      eq15LiteralPassengerKm S₁ S₂ T t d 1 2 ≠ passengerKmObj (swapEdgeGraph T 1 2 1 2) t d := by
  intro T t d S₁ S₂
  have hT : T.IsTree := isTree_pathGraph.mpr (by decide)
  have h12 : T.Adj 1 2 := by simp [T, pathGraph_adj]
  have hb₁ : (1 : Fin 3) ∈ T.bridgeReachSet 1 2 := T.self_mem_bridgeReachSet 1 2
  have hb₂ : (2 : Fin 3) ∈ T.bridgeReachSet 2 1 := T.self_mem_bridgeReachSet 2 1
  have hS₁ : S₁ = {0, 1} := by
    apply Finset.coe_injective
    simp [S₁, T, pathGraph_three_bridgeReachSet_one_two]
  have hS₂ : S₂ = {2} := by
    apply Finset.coe_injective
    simp [S₂, T, pathGraph_three_bridgeReachSet_two_one]
  have hdist01 : T.weightedDist t 0 1 = 1 := by
    have h01 : T.Adj 0 1 := by simp [T, pathGraph_adj]
    have hp : (Walk.cons h01 Walk.nil : T.Walk 0 1).IsPath := by
      rw [Walk.isPath_def]
      simp
    rw [hT.weightedDist_eq_weight_uniquePath (fun _ _ _ ↦ zero_le_one),
      ← hT.uniquePath_eq_of_isPath hp]
    simp
  have hdist10 : T.weightedDist t 1 0 = 1 := by
    rw [weightedDist_symm (fun _ _ ↦ rfl), hdist01]
  have he0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have he1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have hintra1 : intraComponentPassengerKm S₁ T t d = 2 := by
    rw [intraComponentPassengerKm_apply, hS₁, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [he0, he1, d, hdist01, hdist10]
    norm_num
  have hintra2 : intraComponentPassengerKm S₂ T t d = 0 := by
    rw [intraComponentPassengerKm_apply, hS₂]
    simp
  have hlit1 : ∑ i ∈ S₁, ∑ j ∈ S₁.erase i, T.weightedDist t i j * (d i j + d j i) = 4 := by
    rw [hS₁, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [he0, he1, d, hdist01, hdist10]
    norm_num
  have hlit2 : ∑ i ∈ S₂, ∑ j ∈ S₂.erase i, T.weightedDist t i j * (d i j + d j i) = 0 := by
    rw [hS₂]
    simp
  have hdecomp : passengerKmObj (swapEdgeGraph T 1 2 1 2) t d =
      intraComponentPassengerKm S₁ T t d + intraComponentPassengerKm S₂ T t d +
        interCutPassengerKm S₁ S₂ T t d 1 2 :=
    passengerKmObj_swapEdgeGraph_eq hT h12 hb₁ hb₂ (t := t) (d := d)
      (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) zero_le_one
  have heq : eq15LiteralPassengerKm S₁ S₂ T t d 1 2 =
      passengerKmObj (swapEdgeGraph T 1 2 1 2) t d + 2 := by
    rw [eq15LiteralPassengerKm_apply, hdecomp, hintra1, hintra2, hlit1, hlit2]
    ring
  exact ⟨heq, by linarith⟩

end ObjectiveDecomposition

end Papers.arxiv_2604_15754
