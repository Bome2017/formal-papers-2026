module

/- Source paper attribution (adapted work):
   Adapted from: Oleksiy Dovgoshey and Olga Rovenska, "On the Graph Corresponding
   to Center of Distances of Metric Space", arXiv:2610.11596 (v1),
   https://arxiv.org/abs/2610.11596. Copyright (c) 2026 Oleksiy Dovgoshey and
   Olga Rovenska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Foundational Definitions and Elementary Properties of Central Graphs

This module develops under standard Lean axioms the foundational objects and elementary theorems
for centers of distances, central graphs, and graph-theoretic preliminaries used in the study of
central graphs of metric spaces and ultrametric spaces.

## Main declarations

- **Center of distances and distance set**:
  `Papers.arxiv_2610_11596.centerOfDistances`,
  `Papers.arxiv_2610_11596.centerOfDistances_def`,
  `Papers.arxiv_2610_11596.mem_centerOfDistances_iff`,
  `Papers.arxiv_2610_11596.nonneg_of_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.exists_dist_eq_of_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.exists_dist_right_eq_of_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.distanceSet`,
  `Papers.arxiv_2610_11596.distanceSet_def`,
  `Papers.arxiv_2610_11596.mem_distanceSet_iff`,
  `Papers.arxiv_2610_11596.dist_mem_distanceSet`,
  `Papers.arxiv_2610_11596.zero_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.singleton_zero_subset_centerOfDistances`,
  `Papers.arxiv_2610_11596.centerOfDistances_subset_distanceSet`,
  `Papers.arxiv_2610_11596.finite_distanceSet`,
  `Papers.arxiv_2610_11596.finite_centerOfDistances`,
  `Papers.arxiv_2610_11596.ncard_centerOfDistances_le_card`,
  `Papers.arxiv_2610_11596.ncard_centerOfDistances_le_natCard`,
  `Papers.arxiv_2610_11596.one_le_ncard_centerOfDistances`.
- **Central graphs and `$k$-central` / `bicentral` predicates**:
  `Papers.arxiv_2610_11596.centralGraph`,
  `Papers.arxiv_2610_11596.centralGraph_def`,
  `Papers.arxiv_2610_11596.centralGraph_adj`,
  `Papers.arxiv_2610_11596.centralGraph_adj_of_ne`,
  `Papers.arxiv_2610_11596.centerOfDistances_congr_isometryEquiv`,
  `Papers.arxiv_2610_11596.distanceSet_congr_isometryEquiv`,
  `Papers.arxiv_2610_11596.centralGraphIsoOfIsometryEquiv`,
  `Papers.arxiv_2610_11596.centralGraphIsoOfIsometryEquiv_apply`,
  `Papers.arxiv_2610_11596.centralGraphIsoOfIsometryEquiv_symm_apply`,
  `Papers.arxiv_2610_11596.IsKCentral`,
  `Papers.arxiv_2610_11596.isKCentral_def`,
  `Papers.arxiv_2610_11596.isKCentral_iff`,
  `Papers.arxiv_2610_11596.isKCentral_iff_ncard_eq`,
  `Papers.arxiv_2610_11596.isKCentral_of_ncard_eq`,
  `Papers.arxiv_2610_11596.IsBicentral`,
  `Papers.arxiv_2610_11596.isBicentral_def`,
  `Papers.arxiv_2610_11596.isBicentral_iff`,
  `Papers.arxiv_2610_11596.isBicentral_iff_ncard_eq_two`,
  `Papers.arxiv_2610_11596.isKCentral_congr_isometryEquiv`,
  `Papers.arxiv_2610_11596.isBicentral_congr_isometryEquiv`.
- **Graph-theoretic bridges, disjoint copies, trees, stars, and complete `$k$-partite` graphs**:
  `Papers.arxiv_2610_11596.ncard_edgeSet_eq_card_edgeFinset`,
  `Papers.arxiv_2610_11596.ncard_neighborSet_eq_degree`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_congr`,
  `Papers.arxiv_2610_11596.ncard_neighborSet_congr`,
  `Papers.arxiv_2610_11596.two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_sum`,
  `Papers.arxiv_2610_11596.eq_top_iff_compl_eq_bot`,
  `Papers.arxiv_2610_11596.eq_bot_iff_compl_eq_top`,
  `Papers.arxiv_2610_11596.copiesGraph`,
  `Papers.arxiv_2610_11596.copiesGraph_def`,
  `Papers.arxiv_2610_11596.copiesGraph_adj`,
  `Papers.arxiv_2610_11596.copiesGraphSigmaIso`,
  `Papers.arxiv_2610_11596.copiesGraphSigmaIso_apply`,
  `Papers.arxiv_2610_11596.copiesGraphSigmaIso_symm_apply`,
  `Papers.arxiv_2610_11596.copiesGraphOneIso`,
  `Papers.arxiv_2610_11596.copiesGraphOneIso_apply`,
  `Papers.arxiv_2610_11596.copiesGraphOneIso_symm_apply`,
  `Papers.arxiv_2610_11596.copiesGraphSuccIso`,
  `Papers.arxiv_2610_11596.copiesGraphSuccIso_apply_zero`,
  `Papers.arxiv_2610_11596.copiesGraphSuccIso_apply_succ`,
  `Papers.arxiv_2610_11596.copiesGraphSuccIso_symm_inl`,
  `Papers.arxiv_2610_11596.copiesGraphSuccIso_symm_inr`,
  `Papers.arxiv_2610_11596.copiesGraphCongr`,
  `Papers.arxiv_2610_11596.copiesGraphCongr_apply`,
  `Papers.arxiv_2610_11596.copiesGraphCongr_symm_apply`,
  `Papers.arxiv_2610_11596.ncard_neighborSet_copiesGraph`,
  `Papers.arxiv_2610_11596.degree_copiesGraph`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_copiesGraph`,
  `Papers.arxiv_2610_11596.card_edgeFinset_copiesGraph`,
  `Papers.arxiv_2610_11596.connectedComponent_decomposition`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_eq_sum_connectedComponents`,
  `Papers.arxiv_2610_11596.isTree_tfae_of_connected`,
  `Papers.arxiv_2610_11596.isTree_tfae_of_connected_fintype`,
  `Papers.arxiv_2610_11596.exists_spanning_tree_of_connected`,
  `Papers.arxiv_2610_11596.isStar_iff_exists_eq_starGraph`,
  `Papers.arxiv_2610_11596.isStar_iff_exists_center_all_adj_no_noncenter_adj`,
  `Papers.arxiv_2610_11596.isStar_congr`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_of_isStar`,
  `Papers.arxiv_2610_11596.IsCompleteKPartite`,
  `Papers.arxiv_2610_11596.isCompleteKPartite_def`,
  `Papers.arxiv_2610_11596.isCompleteKPartite_iff`,
  `Papers.arxiv_2610_11596.IsCompleteKPartite.ne_bot`,
  `Papers.arxiv_2610_11596.IsCompleteKPartite.connected`,
  `Papers.arxiv_2610_11596.IsCompleteKPartite.isCompleteMultipartite`,
  `Papers.arxiv_2610_11596.isCompleteKPartite_congr`,
  `Papers.arxiv_2610_11596.exists_isCompleteKPartite_iff`.

## Source correspondence

Corresponds to Oleksiy Dovgoshey and Olga Rovenska, *"On the Graph Corresponding to Center of
Distances of Metric Space"*, `arXiv:2610.11596v1`:
- Section 1, Definition 1.1: `Papers.arxiv_2610_11596.centerOfDistances`.
- Section 1, Definition 1.2: `Papers.arxiv_2610_11596.centralGraph`,
  `Papers.arxiv_2610_11596.IsKCentral`, `Papers.arxiv_2610_11596.IsBicentral`.
- Section 2, Definition 2.1: `MetricSpace`, `IsUltrametricDist`, `Metric.diam`.
- Section 2, Definition 2.2: `Papers.arxiv_2610_11596.distanceSet`.
- Section 2, Definition 2.3: `SimpleGraph.Iso` and graph-isomorphism transfer
  (`Papers.arxiv_2610_11596.centralGraphIsoOfIsometryEquiv`).
- Section 2, Definition 2.4: graph complement `Gᶜ`.
- Section 2, Remark 2.5:
  `Papers.arxiv_2610_11596.eq_top_iff_compl_eq_bot`,
  `Papers.arxiv_2610_11596.eq_bot_iff_compl_eq_top`.
- Section 2, Definition 2.6: `SimpleGraph.Connected`.
- Section 2, Definition 2.7: disjoint unions (`SimpleGraph.sum`,
  `SimpleGraph.sigmaGraph`) and `Papers.arxiv_2610_11596.copiesGraph`.
- Section 2, Proposition 2.8:
  `Papers.arxiv_2610_11596.connectedComponent_decomposition`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_eq_sum_connectedComponents`.
- Section 2, Definition 2.9: `SimpleGraph.IsTree`.
- Section 2, Proposition 2.10:
  `Papers.arxiv_2610_11596.isTree_tfae_of_connected`,
  `Papers.arxiv_2610_11596.isTree_tfae_of_connected_fintype`.
- Section 2, Theorem 2.11:
  `Papers.arxiv_2610_11596.exists_spanning_tree_of_connected`.
- Section 2, Definition 2.12: `SimpleGraph.IsStar`,
  `Papers.arxiv_2610_11596.isStar_iff_exists_eq_starGraph`,
  `Papers.arxiv_2610_11596.isStar_iff_exists_center_all_adj_no_noncenter_adj`.
- Section 2, Definition 2.13:
  `Papers.arxiv_2610_11596.IsCompleteKPartite`,
  `Papers.arxiv_2610_11596.exists_isCompleteKPartite_iff`.
- Section 3, Lemma 3.1:
  `Papers.arxiv_2610_11596.zero_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.singleton_zero_subset_centerOfDistances`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

/-! ### 1. Center of Distances, Distance Set, and Basic Cardinality Bounds -/

section CenterAndDistanceSet

/-- The center of distances of a pseudometric space `Y`: the set of all nonnegative real numbers `t`
such that for every `p : Y`, the distance equation `dist y p = t` has a solution `y : Y`. -/
def centerOfDistances (Y : Type*) [PseudoMetricSpace Y] : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∀ p : Y, ∃ y : Y, dist y p = t}

/-- Definitional expansion of `centerOfDistances`. -/
lemma centerOfDistances_def (Y : Type*) [PseudoMetricSpace Y] :
    centerOfDistances Y = {t : ℝ | 0 ≤ t ∧ ∀ p : Y, ∃ y : Y, dist y p = t} := rfl

/-- Membership characterization for `centerOfDistances`. -/
@[simp, grind =]
lemma mem_centerOfDistances_iff {Y : Type*} [PseudoMetricSpace Y] {t : ℝ} :
    t ∈ centerOfDistances Y ↔ 0 ≤ t ∧ ∀ p : Y, ∃ y : Y, dist y p = t := Iff.rfl

/-- Every element of `centerOfDistances Y` is nonnegative. -/
lemma nonneg_of_mem_centerOfDistances {Y : Type*} [PseudoMetricSpace Y] {t : ℝ}
    (ht : t ∈ centerOfDistances Y) : 0 ≤ t := ht.1

/-- Every element `t ∈ centerOfDistances Y` is realized as `dist y p = t` for any `p : Y`. -/
lemma exists_dist_eq_of_mem_centerOfDistances {Y : Type*} [PseudoMetricSpace Y] {t : ℝ}
    (ht : t ∈ centerOfDistances Y) (p : Y) : ∃ y : Y, dist y p = t := ht.2 p

/-- Every element `t ∈ centerOfDistances Y` is realized as `dist p y = t` for any `p : Y`. -/
lemma exists_dist_right_eq_of_mem_centerOfDistances {Y : Type*} [PseudoMetricSpace Y] {t : ℝ}
    (ht : t ∈ centerOfDistances Y) (p : Y) : ∃ y : Y, dist p y = t := by
  obtain ⟨y, hy⟩ := ht.2 p
  exact ⟨y, by rw [dist_comm, hy]⟩

/-- The distance set of a pseudometric space `Y`: all realized pairwise distances `dist x y`. -/
def distanceSet (Y : Type*) [PseudoMetricSpace Y] : Set ℝ :=
  Set.range fun p : Y × Y ↦ dist p.1 p.2

/-- Definitional expansion of `distanceSet`. -/
lemma distanceSet_def (Y : Type*) [PseudoMetricSpace Y] :
    distanceSet Y = Set.range fun p : Y × Y ↦ dist p.1 p.2 := rfl

/-- Membership characterization for `distanceSet`. -/
@[simp, grind =]
lemma mem_distanceSet_iff {Y : Type*} [PseudoMetricSpace Y] {t : ℝ} :
    t ∈ distanceSet Y ↔ ∃ x y : Y, dist x y = t :=
  ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, y, h⟩, fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩⟩

/-- The distance between any two points of `Y` belongs to `distanceSet Y`. -/
lemma dist_mem_distanceSet {Y : Type*} [PseudoMetricSpace Y] (x y : Y) :
    dist x y ∈ distanceSet Y :=
  mem_distanceSet_iff.mpr ⟨x, y, rfl⟩

/-- Zero always belongs to the center of distances of a metric space. -/
theorem zero_mem_centerOfDistances (Y : Type*) [MetricSpace Y] :
    (0 : ℝ) ∈ centerOfDistances Y :=
  ⟨le_rfl, fun p ↦ ⟨p, dist_self p⟩⟩

/-- The singleton `{0}` is a subset of `centerOfDistances Y` for every metric space `Y`. -/
theorem singleton_zero_subset_centerOfDistances (Y : Type*) [MetricSpace Y] :
    ({0} : Set ℝ) ⊆ centerOfDistances Y := by
  intro t ht
  rw [Set.mem_singleton_iff.mp ht]
  exact zero_mem_centerOfDistances Y

/-- For every nonempty metric space `Y`, `centerOfDistances Y ⊆ distanceSet Y`. -/
theorem centerOfDistances_subset_distanceSet (Y : Type*) [MetricSpace Y] [Nonempty Y] :
    centerOfDistances Y ⊆ distanceSet Y := by
  intro t ht
  obtain ⟨p⟩ := ‹Nonempty Y›
  obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances ht p
  exact mem_distanceSet_iff.mpr ⟨y, p, hy⟩

/-- Every finite metric space has a finite distance set. -/
theorem finite_distanceSet (Y : Type*) [MetricSpace Y] [Finite Y] :
    (distanceSet Y).Finite :=
  Set.finite_range _

/-- Every nonempty finite metric space has a finite center of distances. -/
theorem finite_centerOfDistances (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y] :
    (centerOfDistances Y).Finite :=
  (finite_distanceSet Y).subset (centerOfDistances_subset_distanceSet Y)

/-- The cardinality of `centerOfDistances Y` is at most `Fintype.card Y` for any nonempty finite
metric space `Y`. -/
theorem ncard_centerOfDistances_le_card (Y : Type*) [MetricSpace Y] [Fintype Y] [Nonempty Y] :
    (centerOfDistances Y).ncard ≤ Fintype.card Y := by
  obtain ⟨p⟩ := ‹Nonempty Y›
  have hsub : centerOfDistances Y ⊆ (fun y : Y ↦ dist y p) '' Set.univ := fun t ht ↦ by
    obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances ht p
    exact ⟨y, Set.mem_univ y, hy⟩
  exact (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans
    ((Set.ncard_image_le Set.finite_univ).trans (by simp))

/-- The cardinality of `centerOfDistances Y` is at most `Nat.card Y` for any nonempty finite
metric space `Y`. -/
theorem ncard_centerOfDistances_le_natCard (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y] :
    (centerOfDistances Y).ncard ≤ Nat.card Y := by
  have := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card]
  exact ncard_centerOfDistances_le_card Y

/-- Any metric space with a finite center of distances has `1 ≤ (centerOfDistances Y).ncard`. -/
theorem one_le_ncard_centerOfDistances {Y : Type*} [MetricSpace Y]
    (h : (centerOfDistances Y).Finite) : 1 ≤ (centerOfDistances Y).ncard :=
  (Set.ncard_pos h).mpr ⟨0, zero_mem_centerOfDistances Y⟩

end CenterAndDistanceSet

/-! ### 2. Central Graphs, Isometry Invariance, and $k$-Centrality -/

section CentralGraph

/-- The central graph of a pseudometric space `Y`: distinct vertices `u, v : Y` are adjacent if
and only if `dist u v ∈ centerOfDistances Y`. -/
def centralGraph (Y : Type*) [PseudoMetricSpace Y] : SimpleGraph Y where
  Adj u v := u ≠ v ∧ dist u v ∈ centerOfDistances Y
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `centralGraph`. -/
lemma centralGraph_def (Y : Type*) [PseudoMetricSpace Y] :
    centralGraph Y =
      { Adj := fun u v ↦ u ≠ v ∧ dist u v ∈ centerOfDistances Y
        symm := (centralGraph Y).symm
        loopless := (centralGraph Y).loopless } := rfl

/-- Adjacency characterization in `centralGraph Y`. -/
@[simp, grind =]
lemma centralGraph_adj {Y : Type*} [PseudoMetricSpace Y] {u v : Y} :
    (centralGraph Y).Adj u v ↔ u ≠ v ∧ dist u v ∈ centerOfDistances Y := Iff.rfl

/-- For distinct vertices `u ≠ v` in a metric space `Y`, adjacency in `centralGraph Y` reduces to
`dist u v ∈ centerOfDistances Y`. -/
lemma centralGraph_adj_of_ne {Y : Type*} [MetricSpace Y] {u v : Y} (hne : u ≠ v) :
    (centralGraph Y).Adj u v ↔ dist u v ∈ centerOfDistances Y := by
  simp [hne]

/-- Surjective isometries preserve `centerOfDistances`. -/
theorem centerOfDistances_congr_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    centerOfDistances X = centerOfDistances Y := by
  ext t
  simp only [mem_centerOfDistances_iff]
  refine ⟨fun ⟨ht, hall⟩ ↦ ⟨ht, fun p ↦ ?_⟩, fun ⟨ht, hall⟩ ↦ ⟨ht, fun p ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := hall (e.symm p)
    refine ⟨e y, ?_⟩
    have hp : e (e.symm p) = p := e.apply_symm_apply p
    rw [← hp, e.dist_eq]
    exact hy
  · obtain ⟨y, hy⟩ := hall (e p)
    refine ⟨e.symm y, ?_⟩
    rw [← e.dist_eq, e.apply_symm_apply]
    exact hy

/-- Surjective isometries preserve `distanceSet`. -/
theorem distanceSet_congr_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    distanceSet X = distanceSet Y := by
  ext t
  simp only [mem_distanceSet_iff]
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨e x, e y, by rwa [e.dist_eq]⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨e.symm x, e.symm y, ?_⟩⟩
  rw [← e.dist_eq, e.apply_symm_apply, e.apply_symm_apply]
  exact hxy

/-- An isometric bijection `e : X ≃ᵢ Y` induces a graph isomorphism
`centralGraph X ≃g centralGraph Y`. -/
def centralGraphIsoOfIsometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : centralGraph X ≃g centralGraph Y where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [IsometryEquiv.coe_toEquiv, centralGraph_adj, ne_eq,
      e.injective.eq_iff, e.dist_eq, centerOfDistances_congr_isometryEquiv e]

/-- Evaluation of `centralGraphIsoOfIsometryEquiv`. -/
@[simp]
lemma centralGraphIsoOfIsometryEquiv_apply {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (x : X) :
    centralGraphIsoOfIsometryEquiv e x = e x := rfl

/-- Evaluation of `(centralGraphIsoOfIsometryEquiv e).symm`. -/
@[simp]
lemma centralGraphIsoOfIsometryEquiv_symm_apply {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (y : Y) :
    (centralGraphIsoOfIsometryEquiv e).symm y = e.symm y := rfl

/-- A metric space `Y` (or its central graph) is `k`-central if `centerOfDistances Y` is finite of
cardinality `k`. -/
def IsKCentral (Y : Type*) [MetricSpace Y] (k : ℕ) : Prop :=
  (centerOfDistances Y).Finite ∧ (centerOfDistances Y).ncard = k

/-- Definitional expansion of `IsKCentral`. -/
lemma isKCentral_def (Y : Type*) [MetricSpace Y] (k : ℕ) :
    IsKCentral Y k = ((centerOfDistances Y).Finite ∧ (centerOfDistances Y).ncard = k) := rfl

/-- Characterization of `IsKCentral`. -/
@[simp, grind =]
lemma isKCentral_iff {Y : Type*} [MetricSpace Y] {k : ℕ} :
    IsKCentral Y k ↔ (centerOfDistances Y).Finite ∧ (centerOfDistances Y).ncard = k := Iff.rfl

/-- On a nonempty finite metric space, `IsKCentral Y k` reduces to
`(centerOfDistances Y).ncard = k`. -/
lemma isKCentral_iff_ncard_eq {Y : Type*} [MetricSpace Y] [Finite Y] [Nonempty Y] {k : ℕ} :
    IsKCentral Y k ↔ (centerOfDistances Y).ncard = k :=
  and_iff_right (finite_centerOfDistances Y)

/-- A nonzero `ncard` equality `(centerOfDistances Y).ncard = k` implies finiteness and
`IsKCentral`. -/
lemma isKCentral_of_ncard_eq {Y : Type*} [MetricSpace Y] {k : ℕ} (hk : k ≠ 0)
    (hc : (centerOfDistances Y).ncard = k) : IsKCentral Y k :=
  ⟨Set.finite_of_ncard_pos (hc ▸ Nat.pos_of_ne_zero hk), hc⟩

/-- A metric space `Y` (or its central graph) is bicentral if it is `2`-central. -/
def IsBicentral (Y : Type*) [MetricSpace Y] : Prop :=
  IsKCentral Y 2

/-- Definitional expansion of `IsBicentral`. -/
lemma isBicentral_def (Y : Type*) [MetricSpace Y] :
    IsBicentral Y = IsKCentral Y 2 := rfl

/-- Characterization of `IsBicentral` as `IsKCentral Y 2`. -/
@[simp, grind =]
lemma isBicentral_iff {Y : Type*} [MetricSpace Y] :
    IsBicentral Y ↔ IsKCentral Y 2 := Iff.rfl

/-- A metric space is bicentral if and only if `(centerOfDistances Y).ncard = 2`. -/
lemma isBicentral_iff_ncard_eq_two {Y : Type*} [MetricSpace Y] :
    IsBicentral Y ↔ (centerOfDistances Y).ncard = 2 :=
  ⟨fun h ↦ h.2, fun h ↦ isKCentral_of_ncard_eq (by decide) h⟩

/-- Isometric invariance of `IsKCentral`. -/
lemma isKCentral_congr_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (k : ℕ) : IsKCentral X k ↔ IsKCentral Y k := by
  simp only [isKCentral_iff, centerOfDistances_congr_isometryEquiv e]

/-- Isometric invariance of `IsBicentral`. -/
lemma isBicentral_congr_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) : IsBicentral X ↔ IsBicentral Y :=
  isKCentral_congr_isometryEquiv e 2

end CentralGraph

/-! ### 3. Graph-Theoretic Preliminaries and Canonical Bridges -/

section GraphBridges

/-- For a finite graph with a `Fintype` edge set, `G.edgeSet.ncard` equals `G.edgeFinset.card`. -/
lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- For a finite graph with decidable adjacency, `(G.neighborSet v).ncard` equals `G.degree v`. -/
lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v :=
  G.ncard_neighborSet v

/-- Graph isomorphisms preserve `edgeSet.ncard`. -/
lemma ncard_edgeSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard :=
  Nat.card_congr e.mapEdgeSet

/-- Graph isomorphisms preserve `(neighborSet v).ncard`. -/
lemma ncard_neighborSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard :=
  Nat.card_congr (e.mapNeighborSet v)

/-- The handshaking formula expressed via `Set.ncard` without `DecidableRel` typeclasses. -/
lemma two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset]
  simp_rw [ncard_neighborSet_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges.symm

/-- Edge cardinality of a binary disjoint sum of finite graphs. -/
lemma ncard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have : Finite G.edgeSet := Set.Finite.to_subtype (Set.toFinite _)
  have : Finite H.edgeSet := Set.Finite.to_subtype (Set.toFinite _)
  simp_rw [← Nat.card_coe_set_eq]
  rw [Nat.card_congr SimpleGraph.edgeSetSumEquiv, Nat.card_sum]

/-- A simple graph is complete if and only if its complement is edgeless. -/
theorem eq_top_iff_compl_eq_bot {V : Type*} (G : SimpleGraph V) : G = ⊤ ↔ Gᶜ = ⊥ :=
  compl_eq_bot.symm

/-- A simple graph is edgeless if and only if its complement is complete. -/
theorem eq_bot_iff_compl_eq_top {V : Type*} (G : SimpleGraph V) : G = ⊥ ↔ Gᶜ = ⊤ :=
  compl_eq_top.symm

/-- The disjoint union of `k` copies of a simple graph `G` on `Fin k × V`. -/
def copiesGraph {V : Type*} (k : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin k × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ G.irrefl h⟩

/-- Decidable adjacency instance for `copiesGraph`. -/
instance instDecidableRelCopiesGraphAdj {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (copiesGraph k G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ G.Adj x.2 y.2))

/-- Definitional expansion of `copiesGraph`. -/
lemma copiesGraph_def {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    copiesGraph k G =
      { Adj := fun x y ↦ x.1 = y.1 ∧ G.Adj x.2 y.2
        symm := (copiesGraph k G).symm
        loopless := (copiesGraph k G).loopless } := rfl

/-- Adjacency characterization in `copiesGraph k G`. -/
@[simp, grind =]
lemma copiesGraph_adj {V : Type*} {k : ℕ} {G : SimpleGraph V} {x y : Fin k × V} :
    (copiesGraph k G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := Iff.rfl

/-- `copiesGraph k G` is isomorphic to the indexed disjoint union `SimpleGraph.sigmaGraph` of
`k` constant copies of `G`. -/
def copiesGraphSigmaIso {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    copiesGraph k G ≃g SimpleGraph.sigmaGraph (fun _ : Fin k ↦ G) where
  toEquiv := (Equiv.sigmaEquivProd (Fin k) V).symm
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [Equiv.sigmaEquivProd_symm_apply, SimpleGraph.sigmaGraph_adj_mk, copiesGraph_adj]
    constructor
    · rintro ⟨rfl, hadj⟩
      exact ⟨rfl, hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨rfl, hadj⟩

/-- Evaluation of `copiesGraphSigmaIso`. -/
@[simp]
lemma copiesGraphSigmaIso_apply {V : Type*} (k : ℕ) (G : SimpleGraph V) (x : Fin k × V) :
    copiesGraphSigmaIso k G x = ⟨x.1, x.2⟩ := rfl

/-- Evaluation of `(copiesGraphSigmaIso k G).symm`. -/
@[simp]
lemma copiesGraphSigmaIso_symm_apply {V : Type*} (k : ℕ) (G : SimpleGraph V)
    (x : Σ _ : Fin k, V) :
    (copiesGraphSigmaIso k G).symm x = (x.1, x.2) := rfl

/-- One copy `copiesGraph 1 G` is isomorphic to `G`. -/
def copiesGraphOneIso {V : Type*} (G : SimpleGraph V) : copiesGraph 1 G ≃g G where
  toFun x := x.2
  invFun v := (0, v)
  left_inv x := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change G.Adj x.2 y.2 ↔ (copiesGraph 1 G).Adj x y
    simp only [copiesGraph_adj, Subsingleton.elim x.1 y.1, true_and]

/-- Evaluation of `copiesGraphOneIso`. -/
@[simp]
lemma copiesGraphOneIso_apply {V : Type*} (G : SimpleGraph V) (x : Fin 1 × V) :
    copiesGraphOneIso G x = x.2 := rfl

/-- Evaluation of `(copiesGraphOneIso G).symm`. -/
@[simp]
lemma copiesGraphOneIso_symm_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    (copiesGraphOneIso G).symm v = (0, v) := rfl

/-- `copiesGraph (k + 1) G` is isomorphic to `G ⊕g copiesGraph k G`. -/
def copiesGraphSuccIso {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    copiesGraph (k + 1) G ≃g G ⊕g copiesGraph k G where
  toFun x := Fin.cases (.inl x.2) (fun i ↦ .inr (i, x.2)) x.1
  invFun
    | .inl v => (0, v)
    | .inr y => (y.1.succ, y.2)
  left_inv := by
    rintro ⟨i, v⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        simp [copiesGraph_adj, (Fin.succ_ne_zero j).symm]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp [copiesGraph_adj, Fin.succ_ne_zero i]
      | succ j => simp [Fin.succ_inj]

/-- Evaluation of `copiesGraphSuccIso` at copy `0`. -/
@[simp]
lemma copiesGraphSuccIso_apply_zero {V : Type*} (k : ℕ) (G : SimpleGraph V) (v : V) :
    copiesGraphSuccIso k G (0, v) = .inl v := rfl

/-- Evaluation of `copiesGraphSuccIso` at copy `i.succ`. -/
@[simp]
lemma copiesGraphSuccIso_apply_succ {V : Type*} (k : ℕ) (G : SimpleGraph V) (i : Fin k) (v : V) :
    copiesGraphSuccIso k G (i.succ, v) = .inr (i, v) := rfl

/-- Evaluation of `(copiesGraphSuccIso k G).symm` on `.inl v`. -/
@[simp]
lemma copiesGraphSuccIso_symm_inl {V : Type*} (k : ℕ) (G : SimpleGraph V) (v : V) :
    (copiesGraphSuccIso k G).symm (.inl v) = (0, v) := rfl

/-- Evaluation of `(copiesGraphSuccIso k G).symm` on `.inr y`. -/
@[simp]
lemma copiesGraphSuccIso_symm_inr {V : Type*} (k : ℕ) (G : SimpleGraph V) (y : Fin k × V) :
    (copiesGraphSuccIso k G).symm (.inr y) = (y.1.succ, y.2) := rfl

/-- Congruence of `copiesGraph` under graph isomorphisms. -/
def copiesGraphCongr {V W : Type*} (k : ℕ) {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : copiesGraph k G ≃g copiesGraph k H where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin k)) e.toEquiv
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp [e.map_rel_iff]

/-- Evaluation of `copiesGraphCongr`. -/
@[simp]
lemma copiesGraphCongr_apply {V W : Type*} (k : ℕ) {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : Fin k × V) :
    copiesGraphCongr k e x = (x.1, e x.2) := rfl

/-- Evaluation of `(copiesGraphCongr k e).symm`. -/
@[simp]
lemma copiesGraphCongr_symm_apply {V W : Type*} (k : ℕ) {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (y : Fin k × W) :
    (copiesGraphCongr k e).symm y = (y.1, e.symm y.2) := rfl

/-- The neighbor cardinality of `(i, v)` in `copiesGraph k G` equals the neighbor cardinality of
`v` in `G`. -/
lemma ncard_neighborSet_copiesGraph {V : Type*} (k : ℕ) (G : SimpleGraph V) (x : Fin k × V) :
    ((copiesGraph k G).neighborSet x).ncard = (G.neighborSet x.2).ncard := by
  simp_rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.1.2, (copiesGraph_adj.mp y.2).2⟩
      invFun := fun w ↦ ⟨(x.1, w.1), copiesGraph_adj.mpr ⟨rfl, w.2⟩⟩
      left_inv := by
        rintro ⟨⟨i, v⟩, hv⟩
        exact Subtype.ext (Prod.ext (copiesGraph_adj.mp hv).1 rfl)
      right_inv := fun _ ↦ rfl }

/-- The degree of `(i, v)` in `copiesGraph k G` equals `G.degree v`. -/
lemma degree_copiesGraph {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : Fin k × V) :
    (copiesGraph k G).degree x = G.degree x.2 := by
  rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
  exact ncard_neighborSet_copiesGraph k G x

/-- The number of edges in `copiesGraph k G` is `k * G.edgeSet.ncard`. -/
theorem ncard_edgeSet_copiesGraph {V : Type*} [Finite V] (k : ℕ) (G : SimpleGraph V) :
    (copiesGraph k G).edgeSet.ncard = k * G.edgeSet.ncard := by
  induction k with
  | zero =>
    have hempty : (copiesGraph 0 G).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with | _ a b => exact Fin.elim0 a.1
    simp [hempty]
  | succ k ih =>
    rw [ncard_edgeSet_congr (copiesGraphSuccIso k G), ncard_edgeSet_sum, ih, Nat.succ_mul,
      Nat.add_comm]

/-- Finset version of `ncard_edgeSet_copiesGraph`. -/
theorem card_edgeFinset_copiesGraph {V : Type*} [Finite V] (k : ℕ) (G : SimpleGraph V)
    [Fintype (copiesGraph k G).edgeSet] [Fintype G.edgeSet] :
    (copiesGraph k G).edgeFinset.card = k * G.edgeFinset.card := by
  rw [← ncard_edgeSet_eq_card_edgeFinset, ← ncard_edgeSet_eq_card_edgeFinset,
    ncard_edgeSet_copiesGraph]

/-- Every simple graph is isomorphic to the indexed disjoint union of its connected components. -/
theorem connectedComponent_decomposition {V : Type*} (G : SimpleGraph V) :
    Nonempty (G ≃g SimpleGraph.sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph) :=
  ⟨G.connectedComponentSigmaIso⟩

/-- The edge count of a finite simple graph equals the sum of edge counts of its connected
components. -/
theorem ncard_edgeSet_eq_sum_connectedComponents {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    G.edgeSet.ncard = ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard :=
  (G.sum_connectedComponent_ncard_edgeSet).symm

/-- For a finite connected simple graph `G`, being a tree, having a unique path between every pair
of vertices, and satisfying `Nat.card V = 1 + G.edgeSet.ncard` are equivalent. -/
theorem isTree_tfae_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    List.TFAE
      [ G.IsTree,
        ∀ u v : V, ∃! p : G.Walk u v, p.IsPath,
        Nat.card V = 1 + G.edgeSet.ncard ] := by
  tfae_have 1 ↔ 2 := by
    rw [SimpleGraph.isTree_iff_existsUnique_path]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG.nonempty, h⟩⟩
  tfae_have 1 ↔ 3 := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq]
    exact ⟨fun h ↦ by omega, fun h ↦ ⟨hG, by omega⟩⟩
  tfae_finish

/-- `Fintype` variant of the three-way tree characterization for finite connected graphs. -/
theorem isTree_tfae_of_connected_fintype {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    List.TFAE
      [ G.IsTree,
        ∀ u v : V, ∃! p : G.Walk u v, p.IsPath,
        Fintype.card V = 1 + G.edgeSet.ncard ] := by
  simpa only [← Nat.card_eq_fintype_card] using isTree_tfae_of_connected hG

/-- Every connected graph admits a spanning tree. -/
theorem exists_spanning_tree_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree :=
  hG.exists_isTree_le

/-- A graph is a star graph if and only if it equals `SimpleGraph.starGraph c` for some center
`c : V`. -/
theorem isStar_iff_exists_eq_starGraph {V : Type*} {G : SimpleGraph V} :
    G.IsStar ↔ ∃ c : V, G = SimpleGraph.starGraph c := by
  rw [SimpleGraph.isStar_iff_exists_center_adj_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · ext u v
    rw [hc u v, SimpleGraph.starGraph_adj]
  · intro u v
    rw [hc, SimpleGraph.starGraph_adj]

/-- A graph is a star graph if and only if there exists a center `c : V` adjacent to every other
vertex while no two vertices distinct from `c` are adjacent. -/
theorem isStar_iff_exists_center_all_adj_no_noncenter_adj {V : Type*} {G : SimpleGraph V} :
    G.IsStar ↔
      ∃ c : V, (∀ v : V, v ≠ c → G.Adj c v) ∧ ∀ u w : V, u ≠ c → w ≠ c → ¬ G.Adj u w := by
  rw [SimpleGraph.isStar_iff_exists_center_adj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun v hv ↦ (hc c v).mpr ⟨hv.symm, Or.inl rfl⟩, fun u w hu hw hadj ↦ ?_⟩
    obtain ⟨_, huc | hwc⟩ := (hc u w).mp hadj
    · exact hu huc
    · exact hw hwc
  · rintro ⟨c, h1, h2⟩
    refine ⟨c, fun u v ↦ ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne, huc⟩ ↦ ?_⟩⟩
    · by_contra hnc
      push Not at hnc
      exact h2 u v hnc.1 hnc.2 hadj
    · rcases huc with rfl | rfl
      · exact h1 v hne.symm
      · exact (h1 u hne).symm

/-- Graph isomorphisms preserve `SimpleGraph.IsStar`. -/
theorem isStar_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsStar ↔ H.IsStar := by
  simp only [SimpleGraph.isStar_iff, e.isTree_iff]
  constructor
  · rintro ⟨hT, c, hc⟩
    refine ⟨hT, e c, fun v hv ↦ ?_⟩
    have hne : e.symm v ≠ c := fun h ↦ hv (by rw [← h, e.apply_symm_apply])
    have hadj : G.Adj c (e.symm v) := hc (e.symm v) hne
    rw [← e.map_rel_iff] at hadj
    simpa only [e.apply_symm_apply] using hadj
  · rintro ⟨hT, c, hc⟩
    refine ⟨hT, e.symm c, fun v hv ↦ ?_⟩
    have hne : e v ≠ c := fun h ↦ hv (by rw [← h, e.symm_apply_apply])
    have hadj : H.Adj c (e v) := hc (e v) hne
    rw [← e.apply_symm_apply c, e.map_rel_iff] at hadj
    exact hadj

/-- A finite star graph has `Fintype.card V - 1` edges. -/
theorem ncard_edgeSet_of_isStar {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsStar) :
    G.edgeSet.ncard = Fintype.card V - 1 := by
  have htree := h.isTree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at htree
  omega

/-- A simple graph `G` is complete `k`-partite if `2 ≤ k` and `V` is partitioned into `k` nonempty
parts `X i` such that vertices are adjacent if and only if they belong to distinct parts. -/
def IsCompleteKPartite {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ X : Fin k → Set V,
    (∀ i, (X i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
    (⋃ i, X i) = Set.univ ∧
    ∀ u v, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ X i ∧ v ∈ X j

/-- Definitional expansion of `IsCompleteKPartite`. -/
lemma isCompleteKPartite_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsCompleteKPartite G k =
      (2 ≤ k ∧ ∃ X : Fin k → Set V,
        (∀ i, (X i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
        (⋃ i, X i) = Set.univ ∧
        ∀ u v, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ X i ∧ v ∈ X j) := rfl

/-- Characterization of `IsCompleteKPartite`. -/
lemma isCompleteKPartite_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsCompleteKPartite G k ↔
      2 ≤ k ∧ ∃ X : Fin k → Set V,
        (∀ i, (X i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
        (⋃ i, X i) = Set.univ ∧
        ∀ u v, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ X i ∧ v ∈ X j := Iff.rfl

/-- Every complete `k`-partite graph (with `2 ≤ k`) has at least one edge. -/
theorem IsCompleteKPartite.ne_bot {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsCompleteKPartite G k) : G ≠ ⊥ := by
  obtain ⟨hk, X, hne, _, _, hadj⟩ := h
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨u, hu⟩ := hne i₀
  obtain ⟨v, hv⟩ := hne i₁
  exact SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨u, v, (hadj u v).mpr ⟨i₀, i₁, hi, hu, hv⟩⟩

/-- Every complete `k`-partite graph is connected. -/
theorem IsCompleteKPartite.connected {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsCompleteKPartite G k) : G.Connected := by
  obtain ⟨hk, X, hne, _, huniv, hadj⟩ := h
  let i₀ : Fin k := ⟨0, by omega⟩
  obtain ⟨w₀, _⟩ := hne i₀
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨w₀⟩ }
  have hu : u ∈ ⋃ i, X i := by rw [huniv]; trivial
  have hv : v ∈ ⋃ i, X i := by rw [huniv]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  by_cases hij : i = j
  · subst hij
    let l : Fin k := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hli : l ≠ i := by
      dsimp only [l]
      split_ifs with h0
      · simp [h0, Fin.ext_iff]
      · exact Ne.symm h0
    obtain ⟨w, hw⟩ := hne l
    have huw : G.Adj u w := (hadj u w).mpr ⟨i, l, hli.symm, hi, hw⟩
    have hwv : G.Adj w v := (hadj w v).mpr ⟨l, i, hli, hw, hj⟩
    exact huw.reachable.trans hwv.reachable
  · exact ((hadj u v).mpr ⟨i, j, hij, hi, hj⟩).reachable

/-- Every complete `k`-partite graph is complete multipartite in the sense of
`SimpleGraph.IsCompleteMultipartite`. -/
theorem IsCompleteKPartite.isCompleteMultipartite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsCompleteKPartite G k) : G.IsCompleteMultipartite := by
  obtain ⟨_, X, _, hdisj, huniv, hadj⟩ := h
  refine ⟨fun u v w huv hvw hadj_uw ↦ ?_⟩
  have hu : ∃ i, u ∈ X i := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ u)
  have hv : ∃ j, v ∈ X j := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
  have hw : ∃ l, w ∈ X l := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ w)
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  obtain ⟨l, hl⟩ := hw
  have hij : i = j := by
    by_contra hne
    exact huv ((hadj u v).mpr ⟨i, j, hne, hi, hj⟩)
  have hjl : j = l := by
    by_contra hne
    exact hvw ((hadj v w).mpr ⟨j, l, hne, hj, hl⟩)
  subst hij hjl
  obtain ⟨a, b, hab, hua, hwb⟩ := (hadj u w).mp hadj_uw
  have hai : a = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hua hi
  have hbi : b = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hwb hl
  exact hab (hai.trans hbi.symm)

/-- Graph isomorphisms preserve `IsCompleteKPartite`. -/
theorem isCompleteKPartite_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : IsCompleteKPartite G k ↔ IsCompleteKPartite H k := by
  refine ⟨fun ⟨hk, X, hne, hdisj, huniv, hadj⟩ ↦ ?_, fun ⟨hk, X, hne, hdisj, huniv, hadj⟩ ↦ ?_⟩
  · refine ⟨hk, fun i ↦ e '' X i, fun i ↦ (hne i).image e, ?_, ?_, fun u v ↦ ?_⟩
    · intro i j hij
      exact Set.disjoint_image_of_injective e.injective (hdisj hij)
    · ext w
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      have hw : e.symm w ∈ ⋃ i, X i := huniv ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
      exact ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
    · rw [← e.symm.map_rel_iff, hadj]
      constructor
      · rintro ⟨i, j, hij, hu, hv⟩
        exact ⟨i, j, hij, ⟨e.symm u, hu, e.apply_symm_apply u⟩,
          ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
      · rintro ⟨i, j, hij, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
        exact ⟨i, j, hij, by simpa using ha, by simpa using hb⟩
  · refine ⟨hk, fun i ↦ e.symm '' X i, fun i ↦ (hne i).image e.symm, ?_, ?_, fun u v ↦ ?_⟩
    · intro i j hij
      exact Set.disjoint_image_of_injective e.symm.injective (hdisj hij)
    · ext u
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      have hu : e u ∈ ⋃ i, X i := huniv ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      exact ⟨i, e u, hi, e.symm_apply_apply u⟩
    · rw [← e.map_rel_iff, hadj]
      constructor
      · rintro ⟨i, j, hij, hu, hv⟩
        exact ⟨i, j, hij, ⟨e u, hu, e.symm_apply_apply u⟩, ⟨e v, hv, e.symm_apply_apply v⟩⟩
      · rintro ⟨i, j, hij, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
        exact ⟨i, j, hij, by simpa using ha, by simpa using hb⟩

/-- On a finite vertex type, a graph is complete `k`-partite for some `k ≥ 2` if and only if it is
nonempty and complete multipartite. -/
theorem exists_isCompleteKPartite_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    (∃ k : ℕ, IsCompleteKPartite G k) ↔ G ≠ ⊥ ∧ G.IsCompleteMultipartite := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨hk.ne_bot, hk.isCompleteMultipartite⟩
  · rintro ⟨hbot, hcm⟩
    classical
    let Q := Quotient hcm.setoid
    have : Finite Q := Quotient.finite _
    let _ : Fintype Q := Fintype.ofFinite Q
    let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
    obtain ⟨u₀, v₀, huv₀⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hbot
    have hqne : Quotient.mk hcm.setoid u₀ ≠ Quotient.mk hcm.setoid v₀ := by
      intro hq
      have hr : ¬ G.Adj u₀ v₀ := Quotient.exact hq
      exact hr huv₀
    have hnt : Nontrivial Q := ⟨⟨_, _, hqne⟩⟩
    have hk : 2 ≤ Fintype.card Q := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    refine ⟨Fintype.card Q, hk, fun i ↦ {x : V | Quotient.mk hcm.setoid x = e i}, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨x, hx⟩ := Quotient.exists_rep (e i)
      exact ⟨x, hx⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact hij (e.injective (hxi.symm.trans hxj))
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨e.symm (Quotient.mk hcm.setoid x), (e.apply_symm_apply _).symm⟩
    · intro u v
      constructor
      · intro hadj
        refine ⟨e.symm (Quotient.mk hcm.setoid u), e.symm (Quotient.mk hcm.setoid v), ?_, ?_, ?_⟩
        · intro heq
          have hq : Quotient.mk hcm.setoid u = Quotient.mk hcm.setoid v := e.symm.injective heq
          exact (Quotient.exact hq : ¬ G.Adj u v) hadj
        · exact (e.apply_symm_apply _).symm
        · exact (e.apply_symm_apply _).symm
      · rintro ⟨i, j, hij, hu, hv⟩
        change Quotient.mk hcm.setoid u = e i at hu
        change Quotient.mk hcm.setoid v = e j at hv
        by_contra hnadj
        have hq : Quotient.mk hcm.setoid u = Quotient.mk hcm.setoid v := Quotient.sound hnadj
        exact hij (e.injective (hu.symm.trans (hq.trans hv)))

end GraphBridges

end Papers.arxiv_2610_11596
