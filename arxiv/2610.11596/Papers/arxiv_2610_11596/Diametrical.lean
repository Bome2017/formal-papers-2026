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

public import Papers.arxiv_2610_11596.Defs

/-!
# Diametrical Graphs and Empty or Complete Central Graphs

This module develops under standard Lean axioms the theory of diametrical graphs, the ultrametric
diametrical-graph theorem, intrinsic graph-theoretic diametricality, and the characterizations of
empty and complete central graphs of metric spaces.

## Main declarations

- **Diametrical graphs and intrinsic diametrical graphs**:
  `Papers.arxiv_2610_11596.diametricalGraph`,
  `Papers.arxiv_2610_11596.diametricalGraph_def`,
  `Papers.arxiv_2610_11596.diametricalGraph_adj`,
  `Papers.arxiv_2610_11596.diametricalGraphIsoOfIsometryEquiv`,
  `Papers.arxiv_2610_11596.diametricalGraphIsoOfIsometryEquiv_apply`,
  `Papers.arxiv_2610_11596.diametricalGraphIsoOfIsometryEquiv_symm_apply`,
  `Papers.arxiv_2610_11596.diam_univ_pos`,
  `Papers.arxiv_2610_11596.dist_le_diam_univ`,
  `Papers.arxiv_2610_11596.exists_ne_dist_eq_diam_univ`,
  `Papers.arxiv_2610_11596.diametricalGraph_ne_bot`,
  `Papers.arxiv_2610_11596.diametricalGraph_adj_iff_dist_eq`,
  `Papers.arxiv_2610_11596.diam_univ_pos_of_two_le_card`,
  `Papers.arxiv_2610_11596.exists_ne_dist_eq_diam_univ_of_two_le_card`,
  `Papers.arxiv_2610_11596.diametricalGraph_ne_bot_of_two_le_card`,
  `Papers.arxiv_2610_11596.diametricalGraph_adj_iff_dist_eq_of_two_le_card`,
  `Papers.arxiv_2610_11596.isCompleteMultipartite_diametricalGraph`,
  `Papers.arxiv_2610_11596.exists_isCompleteKPartite_diametricalGraph`,
  `Papers.arxiv_2610_11596.diam_univ_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.diametricalGraph_le_centralGraph`,
  `Papers.arxiv_2610_11596.connected_diametricalGraph`,
  `Papers.arxiv_2610_11596.isCompleteMultipartite_diametricalGraph_of_two_le_card`,
  `Papers.arxiv_2610_11596.exists_isCompleteKPartite_diametricalGraph_of_two_le_card`,
  `Papers.arxiv_2610_11596.diam_univ_mem_centerOfDistances_of_two_le_card`,
  `Papers.arxiv_2610_11596.diametricalGraph_le_centralGraph_of_two_le_card`,
  `Papers.arxiv_2610_11596.connected_diametricalGraph_of_two_le_card`,
  `Papers.arxiv_2610_11596.IsIntrinsicDiametricalGraph`,
  `Papers.arxiv_2610_11596.isIntrinsicDiametricalGraph_def`,
  `Papers.arxiv_2610_11596.isIntrinsicDiametricalGraph_iff`,
  `Papers.arxiv_2610_11596.isIntrinsicDiametricalGraph_cycleGraph_four`,
  `Papers.arxiv_2610_11596.not_connected_diametricalGraph_threePointReal`,
  `Papers.arxiv_2610_11596.not_isIntrinsicDiametricalGraph_pathGraph_three`.
- **Empty and complete central graphs**:
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_iff_centerOfDistances_eq_singleton`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_iff_exists_neighborSet_eq_empty`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_tfae_of_nonempty`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_tfae`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_tfae_fintype`,
  `Papers.arxiv_2610_11596.one_le_ncard_neighborSet_centralGraph_of_ne_bot`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_iff`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_tfae_of_finite_distanceSet`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_iff_ncard_distanceSet_eq_ncard_centerOfDistances`,
  `Papers.arxiv_2610_11596.distanceSet_eq_centerOfDistances_iff_ncard_eq`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_tfae_of_finite`.

## Source correspondence

Corresponds to Oleksiy Dovgoshey and Olga Rovenska, *"On the Graph Corresponding to Center of
Distances of Metric Space"*, `arXiv:2610.11596v1`:
- Section 2, Definition 2.14: `Papers.arxiv_2610_11596.diametricalGraph`.
- Section 2, Theorem 2.15:
  `Papers.arxiv_2610_11596.isCompleteMultipartite_diametricalGraph`,
  `Papers.arxiv_2610_11596.exists_isCompleteKPartite_diametricalGraph`,
  `Papers.arxiv_2610_11596.diam_univ_mem_centerOfDistances`,
  `Papers.arxiv_2610_11596.diametricalGraph_le_centralGraph`,
  `Papers.arxiv_2610_11596.connected_diametricalGraph`.
- Section 2, Remark 2.16:
  `Papers.arxiv_2610_11596.IsIntrinsicDiametricalGraph`,
  `Papers.arxiv_2610_11596.isIntrinsicDiametricalGraph_cycleGraph_four`,
  `Papers.arxiv_2610_11596.not_connected_diametricalGraph_threePointReal`,
  `Papers.arxiv_2610_11596.not_isIntrinsicDiametricalGraph_pathGraph_three`.
- Section 3, Proposition 3.2:
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_iff_centerOfDistances_eq_singleton`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_iff_exists_neighborSet_eq_empty`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_tfae_of_nonempty`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_tfae`,
  `Papers.arxiv_2610_11596.centralGraph_eq_bot_tfae_fintype`,
  `Papers.arxiv_2610_11596.one_le_ncard_neighborSet_centralGraph_of_ne_bot`.
- Section 3, Proposition 3.4:
  `Papers.arxiv_2610_11596.centralGraph_eq_top_iff`.
- Section 3, Corollary 3.5:
  `Papers.arxiv_2610_11596.centralGraph_eq_top_tfae_of_finite_distanceSet`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_iff_ncard_distanceSet_eq_ncard_centerOfDistances`,
  `Papers.arxiv_2610_11596.distanceSet_eq_centerOfDistances_iff_ncard_eq`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_tfae_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

/-! ### 1. Diametrical Graphs, Ultrametric Theorem, and Intrinsic Diametricality -/

section DiametricalGraph

/-- The diametrical graph of a pseudometric space `Y`: distinct vertices `u, v : Y` are adjacent if
and only if `dist u v = Metric.diam (Set.univ : Set Y)`. -/
def diametricalGraph (Y : Type*) [PseudoMetricSpace Y] : SimpleGraph Y where
  Adj u v := u ≠ v ∧ dist u v = Metric.diam (Set.univ : Set Y)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `diametricalGraph`. -/
lemma diametricalGraph_def (Y : Type*) [PseudoMetricSpace Y] :
    diametricalGraph Y =
      { Adj := fun u v ↦ u ≠ v ∧ dist u v = Metric.diam (Set.univ : Set Y)
        symm := (diametricalGraph Y).symm
        loopless := (diametricalGraph Y).loopless } := rfl

/-- Adjacency characterization in `diametricalGraph Y`. -/
@[simp, grind =]
lemma diametricalGraph_adj {Y : Type*} [PseudoMetricSpace Y] {u v : Y} :
    (diametricalGraph Y).Adj u v ↔ u ≠ v ∧ dist u v = Metric.diam (Set.univ : Set Y) := Iff.rfl

/-- An isometric bijection `e : X ≃ᵢ Y` induces a graph isomorphism
`diametricalGraph X ≃g diametricalGraph Y`. -/
def diametricalGraphIsoOfIsometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : diametricalGraph X ≃g diametricalGraph Y where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [IsometryEquiv.coe_toEquiv, diametricalGraph_adj, ne_eq,
      e.injective.eq_iff, e.dist_eq, e.diam_univ]

/-- Evaluation of `diametricalGraphIsoOfIsometryEquiv`. -/
@[simp]
lemma diametricalGraphIsoOfIsometryEquiv_apply {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (x : X) :
    diametricalGraphIsoOfIsometryEquiv e x = e x := rfl

/-- Evaluation of `(diametricalGraphIsoOfIsometryEquiv e).symm`. -/
@[simp]
lemma diametricalGraphIsoOfIsometryEquiv_symm_apply {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (y : Y) :
    (diametricalGraphIsoOfIsometryEquiv e).symm y = e.symm y := rfl

/-- A finite nontrivial metric space has strictly positive diameter. -/
theorem diam_univ_pos (Y : Type*) [MetricSpace Y] [Finite Y] [Nontrivial Y] :
    0 < Metric.diam (Set.univ : Set Y) :=
  Metric.diam_pos Set.nontrivial_univ Set.finite_univ.isCompact.isBounded

/-- In a finite metric space, every pairwise distance is at most the diameter. -/
theorem dist_le_diam_univ {Y : Type*} [MetricSpace Y] [Finite Y] (x y : Y) :
    dist x y ≤ Metric.diam (Set.univ : Set Y) :=
  Metric.dist_le_diam_of_mem Set.finite_univ.isCompact.isBounded (Set.mem_univ x) (Set.mem_univ y)

/-- In a finite nontrivial metric space, the diameter is achieved by a pair of distinct points. -/
theorem exists_ne_dist_eq_diam_univ (Y : Type*) [MetricSpace Y] [Finite Y] [Nontrivial Y] :
    ∃ u v : Y, u ≠ v ∧ dist u v = Metric.diam (Set.univ : Set Y) := by
  obtain ⟨⟨u, v⟩, hmax⟩ := Finite.exists_max (fun p : Y × Y ↦ dist p.1 p.2)
  have hdiam_le : Metric.diam (Set.univ : Set Y) ≤ dist u v :=
    Metric.diam_le_of_forall_dist_le_of_nonempty Set.univ_nonempty fun x _ y _ ↦ hmax (x, y)
  have heq : dist u v = Metric.diam (Set.univ : Set Y) :=
    le_antisymm (dist_le_diam_univ u v) hdiam_le
  have hpos : 0 < dist u v := heq ▸ diam_univ_pos Y
  exact ⟨u, v, dist_pos.mp hpos, heq⟩

/-- The diametrical graph of a finite nontrivial metric space has at least one edge. -/
theorem diametricalGraph_ne_bot (Y : Type*) [MetricSpace Y] [Finite Y] [Nontrivial Y] :
    diametricalGraph Y ≠ ⊥ := by
  obtain ⟨u, v, hne, heq⟩ := exists_ne_dist_eq_diam_univ Y
  exact SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨u, v, diametricalGraph_adj.mpr ⟨hne, heq⟩⟩

/-- In a finite nontrivial metric space, adjacency in `diametricalGraph Y` is equivalent to
`dist u v = Metric.diam (Set.univ : Set Y)`. -/
theorem diametricalGraph_adj_iff_dist_eq {Y : Type*} [MetricSpace Y] [Finite Y] [Nontrivial Y]
    {u v : Y} :
    (diametricalGraph Y).Adj u v ↔ dist u v = Metric.diam (Set.univ : Set Y) := by
  rw [diametricalGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact dist_pos.mp (h ▸ diam_univ_pos Y)

/-- Convenience specialization of `diam_univ_pos` for `[Fintype Y]` with `2 ≤ Fintype.card Y`. -/
theorem diam_univ_pos_of_two_le_card (Y : Type*) [MetricSpace Y] [Fintype Y]
    (hcard : 2 ≤ Fintype.card Y) : 0 < Metric.diam (Set.univ : Set Y) := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact diam_univ_pos Y

/-- Convenience specialization of `exists_ne_dist_eq_diam_univ` for `2 ≤ Fintype.card Y`. -/
theorem exists_ne_dist_eq_diam_univ_of_two_le_card (Y : Type*) [MetricSpace Y] [Fintype Y]
    (hcard : 2 ≤ Fintype.card Y) :
    ∃ u v : Y, u ≠ v ∧ dist u v = Metric.diam (Set.univ : Set Y) := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne_dist_eq_diam_univ Y

/-- Convenience specialization of `diametricalGraph_ne_bot` for `2 ≤ Fintype.card Y`. -/
theorem diametricalGraph_ne_bot_of_two_le_card (Y : Type*) [MetricSpace Y] [Fintype Y]
    (hcard : 2 ≤ Fintype.card Y) : diametricalGraph Y ≠ ⊥ := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact diametricalGraph_ne_bot Y

/-- Convenience specialization of `diametricalGraph_adj_iff_dist_eq` for `2 ≤ Fintype.card Y`. -/
theorem diametricalGraph_adj_iff_dist_eq_of_two_le_card (Y : Type*) [MetricSpace Y] [Fintype Y]
    (hcard : 2 ≤ Fintype.card Y) {u v : Y} :
    (diametricalGraph Y).Adj u v ↔ dist u v = Metric.diam (Set.univ : Set Y) := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact diametricalGraph_adj_iff_dist_eq

/-- The diametrical graph of a finite nontrivial ultrametric space is complete multipartite. -/
theorem isCompleteMultipartite_diametricalGraph (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y]
    [Finite Y] [Nontrivial Y] :
    (diametricalGraph Y).IsCompleteMultipartite := by
  refine ⟨fun u v w huv hvw hadj ↦ ?_⟩
  rw [diametricalGraph_adj_iff_dist_eq] at huv hvw hadj
  have hlt1 : dist u v < Metric.diam (Set.univ : Set Y) :=
    lt_of_le_of_ne (dist_le_diam_univ u v) huv
  have hlt2 : dist v w < Metric.diam (Set.univ : Set Y) :=
    lt_of_le_of_ne (dist_le_diam_univ v w) hvw
  have hlt : dist u w < Metric.diam (Set.univ : Set Y) :=
    lt_of_le_of_lt (dist_triangle_max u v w) (max_lt hlt1 hlt2)
  exact hlt.ne hadj

/-- The diametrical graph of a finite nontrivial ultrametric space is complete `k`-partite for
some `k ≥ 2`. -/
theorem exists_isCompleteKPartite_diametricalGraph (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Finite Y] [Nontrivial Y] :
    ∃ k : ℕ, IsCompleteKPartite (diametricalGraph Y) k :=
  exists_isCompleteKPartite_iff.mpr
    ⟨diametricalGraph_ne_bot Y, isCompleteMultipartite_diametricalGraph Y⟩

/-- The diameter of a finite nontrivial ultrametric space belongs to its center of distances. -/
theorem diam_univ_mem_centerOfDistances (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y]
    [Finite Y] [Nontrivial Y] :
    Metric.diam (Set.univ : Set Y) ∈ centerOfDistances Y := by
  refine mem_centerOfDistances_iff.mpr ⟨Metric.diam_nonneg, fun p ↦ ?_⟩
  obtain ⟨u, v, _, huv⟩ := exists_ne_dist_eq_diam_univ Y
  have htri : Metric.diam (Set.univ : Set Y) ≤ max (dist u p) (dist p v) :=
    huv ▸ dist_triangle_max u p v
  rcases le_max_iff.mp htri with hup | hpv
  · exact ⟨u, le_antisymm (dist_le_diam_univ u p) hup⟩
  · exact ⟨v, le_antisymm (dist_le_diam_univ v p) (by rwa [dist_comm])⟩

/-- In a finite nontrivial ultrametric space, the diametrical graph is a spanning subgraph of the
central graph. -/
theorem diametricalGraph_le_centralGraph (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y]
    [Finite Y] [Nontrivial Y] :
    diametricalGraph Y ≤ centralGraph Y := by
  intro u v huv
  rw [diametricalGraph_adj] at huv
  exact centralGraph_adj.mpr ⟨huv.1, huv.2 ▸ diam_univ_mem_centerOfDistances Y⟩

/-- The diametrical graph of a finite nontrivial ultrametric space is connected. -/
theorem connected_diametricalGraph (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y]
    [Finite Y] [Nontrivial Y] :
    (diametricalGraph Y).Connected := by
  obtain ⟨k, hk⟩ := exists_isCompleteKPartite_diametricalGraph Y
  exact hk.connected

/-- `Fintype` specialization of `isCompleteMultipartite_diametricalGraph`. -/
theorem isCompleteMultipartite_diametricalGraph_of_two_le_card (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] (hcard : 2 ≤ Fintype.card Y) :
    (diametricalGraph Y).IsCompleteMultipartite := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact isCompleteMultipartite_diametricalGraph Y

/-- `Fintype` specialization of `exists_isCompleteKPartite_diametricalGraph`. -/
theorem exists_isCompleteKPartite_diametricalGraph_of_two_le_card (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] (hcard : 2 ≤ Fintype.card Y) :
    ∃ k : ℕ, IsCompleteKPartite (diametricalGraph Y) k := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_isCompleteKPartite_diametricalGraph Y

/-- `Fintype` specialization of `diam_univ_mem_centerOfDistances`. -/
theorem diam_univ_mem_centerOfDistances_of_two_le_card (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] (hcard : 2 ≤ Fintype.card Y) :
    Metric.diam (Set.univ : Set Y) ∈ centerOfDistances Y := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact diam_univ_mem_centerOfDistances Y

/-- `Fintype` specialization of `diametricalGraph_le_centralGraph`. -/
theorem diametricalGraph_le_centralGraph_of_two_le_card (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] (hcard : 2 ≤ Fintype.card Y) :
    diametricalGraph Y ≤ centralGraph Y := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact diametricalGraph_le_centralGraph Y

/-- `Fintype` specialization of `connected_diametricalGraph`. -/
theorem connected_diametricalGraph_of_two_le_card (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] (hcard : 2 ≤ Fintype.card Y) :
    (diametricalGraph Y).Connected := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact connected_diametricalGraph Y

/-- Graph-theoretic diametricality in the intrinsic sense: a connected simple graph `H` in which
every vertex `u` has a unique antipodal vertex `v` attaining the maximum graph distance over all
distinct pairs. -/
def IsIntrinsicDiametricalGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∀ u : V, ∃! v : V, ∀ x y : V, x ≠ y → H.edist x y ≤ H.edist u v

/-- Definitional expansion of `IsIntrinsicDiametricalGraph`. -/
lemma isIntrinsicDiametricalGraph_def {V : Type*} (H : SimpleGraph V) :
    IsIntrinsicDiametricalGraph H =
      (H.Connected ∧ ∀ u : V, ∃! v : V, ∀ x y : V, x ≠ y → H.edist x y ≤ H.edist u v) := rfl

/-- Characterization of `IsIntrinsicDiametricalGraph`. -/
@[simp, grind =]
lemma isIntrinsicDiametricalGraph_iff {V : Type*} (H : SimpleGraph V) :
    IsIntrinsicDiametricalGraph H ↔
      H.Connected ∧ ∀ u : V, ∃! v : V, ∀ x y : V, x ≠ y → H.edist x y ≤ H.edist u v := Iff.rfl

/-- Positive witness for intrinsic diametricality: the `4`-cycle `cycleGraph 4` is an intrinsic
diametrical graph. -/
theorem isIntrinsicDiametricalGraph_cycleGraph_four :
    IsIntrinsicDiametricalGraph (SimpleGraph.cycleGraph 4) := by
  have hle : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).edist x y ≤ 2 := by
    intro x y
    fin_cases x <;> fin_cases y
    · simp
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · exact SimpleGraph.Walk.edist_le (G := SimpleGraph.cycleGraph 4)
        (SimpleGraph.Walk.cons (u := 0) (v := 1) (w := 2)
          (by decide) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil))
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · simp
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · exact SimpleGraph.Walk.edist_le (G := SimpleGraph.cycleGraph 4)
        (SimpleGraph.Walk.cons (u := 1) (v := 2) (w := 3)
          (by decide) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil))
    · exact SimpleGraph.Walk.edist_le (G := SimpleGraph.cycleGraph 4)
        (SimpleGraph.Walk.cons (u := 2) (v := 1) (w := 0)
          (by decide) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil))
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · simp
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · exact SimpleGraph.Walk.edist_le (G := SimpleGraph.cycleGraph 4)
        (SimpleGraph.Walk.cons (u := 3) (v := 2) (w := 1)
          (by decide) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil))
    · exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)).le (by decide)
    · simp
  have hge : ∀ u : Fin 4, 2 ≤ (SimpleGraph.cycleGraph 4).edist u (u + 2) := by
    intro u
    have hne : u ≠ u + 2 := by fin_cases u <;> decide
    have hnadj : ¬ (SimpleGraph.cycleGraph 4).Adj u (u + 2) := by fin_cases u <;> decide
    have h0 : (SimpleGraph.cycleGraph 4).edist u (u + 2) ≠ 0 :=
      SimpleGraph.edist_eq_zero_iff.not.mpr hne
    have h1 : (SimpleGraph.cycleGraph 4).edist u (u + 2) ≠ 1 :=
      SimpleGraph.edist_eq_one_iff_adj.not.mpr hnadj
    cases hd : (SimpleGraph.cycleGraph 4).edist u (u + 2) with
    | top => simp
    | coe n =>
      rw [hd] at h0 h1
      have hn0 : n ≠ 0 := by exact_mod_cast h0
      have hn1 : n ≠ 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : 2 ≤ n)
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, fun u ↦ ⟨u + 2, fun x y _ ↦ ?_, fun v hv ↦ ?_⟩⟩
  · exact (hle x y).trans (hge u)
  · have h2le : 2 ≤ (SimpleGraph.cycleGraph 4).edist u v :=
      (hge u).trans (hv u (u + 2) (by fin_cases u <;> decide))
    have hne : v ≠ u := by
      intro h
      rw [h, SimpleGraph.edist_self] at h2le
      exact absurd h2le (by decide)
    have hnadj : ¬ (SimpleGraph.cycleGraph 4).Adj u v := by
      intro h
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr h] at h2le
      exact absurd h2le (by decide)
    fin_cases u <;> fin_cases v
    · exact False.elim (hne rfl)
    · exact False.elim (hnadj (by decide))
    · rfl
    · exact False.elim (hnadj (by decide))
    · exact False.elim (hnadj (by decide))
    · exact False.elim (hne rfl)
    · exact False.elim (hnadj (by decide))
    · rfl
    · rfl
    · exact False.elim (hnadj (by decide))
    · exact False.elim (hne rfl)
    · exact False.elim (hnadj (by decide))
    · exact False.elim (hnadj (by decide))
    · rfl
    · exact False.elim (hnadj (by decide))
    · exact False.elim (hne rfl)

/-- Separating witness between metric diametrical graphs and intrinsic diametrical graphs: on the
three-point real subspace `{0, 1, 2} ⊆ ℝ`, `diametricalGraph` is disconnected and hence not an
intrinsic diametrical graph. -/
theorem not_connected_diametricalGraph_threePointReal :
    let S : Set ℝ := {0, 1, 2}
    ¬ (diametricalGraph S).Connected ∧ ¬ IsIntrinsicDiametricalGraph (diametricalGraph S) := by
  intro S
  have hS_fin : S.Finite := (Set.finite_singleton (2 : ℝ)).insert 1 |>.insert 0
  have : Finite S := hS_fin.to_subtype
  let p0 : S := ⟨0, by simp [S]⟩
  let p1 : S := ⟨1, by simp [S]⟩
  let p2 : S := ⟨2, by simp [S]⟩
  have hdiam_le : Metric.diam (Set.univ : Set S) ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun ⟨x, hx⟩ _ ⟨y, hy⟩ _ ↦ ?_
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      norm_num [Subtype.dist_eq, Real.dist_eq]
  have hdiam_ge : 2 ≤ Metric.diam (Set.univ : Set S) := by
    have h2 : dist p0 p2 = 2 := by norm_num [p0, p2, Subtype.dist_eq, Real.dist_eq]
    exact h2 ▸ dist_le_diam_univ p0 p2
  have hdiam : Metric.diam (Set.univ : Set S) = 2 := le_antisymm hdiam_le hdiam_ge
  have hiso : (diametricalGraph S).IsIsolated p1 := by
    rintro ⟨y, hy⟩ ⟨_, hdist⟩
    rw [hdiam] at hdist
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num [p1, Subtype.dist_eq, Real.dist_eq] at hdist
  have hnt : Nontrivial S := ⟨⟨p0, p1, fun h ↦ by
    have hval := congrArg Subtype.val h
    norm_num [p0, p1] at hval⟩⟩
  have hnconn : ¬ (diametricalGraph S).Connected := fun hc ↦
    hc.preconnected.not_isIsolated p1 hiso
  exact ⟨hnconn, fun h ↦ hnconn h.1⟩

/-- Negative witness for intrinsic diametricality: `pathGraph 3` is connected (and isometric to
`{0, 1, 2} ⊆ ℝ`) yet is not an intrinsic diametrical graph because the midpoint `1` has no vertex
at graph distance `2`. -/
theorem not_isIntrinsicDiametricalGraph_pathGraph_three :
    ¬ IsIntrinsicDiametricalGraph (SimpleGraph.pathGraph 3) := by
  intro ⟨_, huniq⟩
  obtain ⟨v, hv, _⟩ := huniq 1
  have h02 : (SimpleGraph.pathGraph 3).edist 0 2 ≤ (SimpleGraph.pathGraph 3).edist 1 v :=
    hv 0 2 (by decide)
  have h1v : (SimpleGraph.pathGraph 3).edist 1 v ≤ 1 := by
    fin_cases v
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (by simp [SimpleGraph.pathGraph_adj])).le
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (by simp [SimpleGraph.pathGraph_adj])).le
  have h02_gt : 1 < (SimpleGraph.pathGraph 3).edist 0 2 := by
    have hne : (0 : Fin 3) ≠ 2 := by decide
    have hnadj : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by simp [SimpleGraph.pathGraph_adj]
    have h0 : (SimpleGraph.pathGraph 3).edist 0 2 ≠ 0 :=
      SimpleGraph.edist_eq_zero_iff.not.mpr hne
    have h1 : (SimpleGraph.pathGraph 3).edist 0 2 ≠ 1 :=
      SimpleGraph.edist_eq_one_iff_adj.not.mpr hnadj
    cases hd : (SimpleGraph.pathGraph 3).edist 0 2 with
    | top => simp
    | coe n =>
      rw [hd] at h0 h1
      have hn0 : n ≠ 0 := by exact_mod_cast h0
      have hn1 : n ≠ 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : 1 < n)
  exact absurd (h02.trans h1v) (not_le_of_gt h02_gt)

end DiametricalGraph

/-! ### 2. Empty and Complete Central Graphs -/

section EmptyAndCompleteCentralGraphs

/-- A central graph of a nonempty metric space is edgeless if and only if its center of distances
is `{0}`. -/
theorem centralGraph_eq_bot_iff_centerOfDistances_eq_singleton (Y : Type*) [MetricSpace Y]
    [Nonempty Y] :
    centralGraph Y = ⊥ ↔ centerOfDistances Y = {0} := by
  constructor
  · intro hbot
    apply Set.Subset.antisymm _ (singleton_zero_subset_centerOfDistances Y)
    intro t ht
    obtain ⟨p⟩ := ‹Nonempty Y›
    obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances ht p
    by_cases hyp : y = p
    · subst hyp
      simp [← hy]
    · have hadj : (centralGraph Y).Adj y p := centralGraph_adj.mpr ⟨hyp, hy ▸ ht⟩
      rw [hbot] at hadj
      exact False.elim hadj
  · intro hC
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v hadj
    rw [centralGraph_adj, hC, Set.mem_singleton_iff, dist_eq_zero] at hadj
    exact hadj.1 hadj.2

/-- A central graph of a nonempty metric space is edgeless if and only if some vertex has empty
neighbor set. -/
theorem centralGraph_eq_bot_iff_exists_neighborSet_eq_empty (Y : Type*) [MetricSpace Y]
    [Nonempty Y] :
    centralGraph Y = ⊥ ↔ ∃ v₀ : Y, (centralGraph Y).neighborSet v₀ = ∅ := by
  constructor
  · intro hbot
    obtain ⟨v₀⟩ := ‹Nonempty Y›
    refine ⟨v₀, ?_⟩
    rw [hbot]
    exact SimpleGraph.neighborSet_bot
  · rintro ⟨v₀, hv₀⟩
    rw [centralGraph_eq_bot_iff_centerOfDistances_eq_singleton]
    apply Set.Subset.antisymm _ (singleton_zero_subset_centerOfDistances Y)
    intro t ht
    obtain ⟨y, hy⟩ := exists_dist_right_eq_of_mem_centerOfDistances ht v₀
    by_cases hyv : v₀ = y
    · subst hyv
      simp [← hy]
    · have hmem : y ∈ (centralGraph Y).neighborSet v₀ :=
        (SimpleGraph.mem_neighborSet _ _ _).mpr (centralGraph_adj.mpr ⟨hyv, hy ▸ ht⟩)
      rw [hv₀] at hmem
      exact False.elim hmem

/-- Three-way characterization of when the central graph of a nonempty metric space is edgeless
(arbitrary cardinality). -/
theorem centralGraph_eq_bot_tfae_of_nonempty (Y : Type*) [MetricSpace Y] [Nonempty Y] :
    List.TFAE
      [ centralGraph Y = ⊥,
        ∃ v₀ : Y, (centralGraph Y).neighborSet v₀ = ∅,
        centerOfDistances Y = {0} ] := by
  tfae_have 1 ↔ 2 := centralGraph_eq_bot_iff_exists_neighborSet_eq_empty Y
  tfae_have 1 ↔ 3 := centralGraph_eq_bot_iff_centerOfDistances_eq_singleton Y
  tfae_finish

/-- Three-way characterization of when the central graph of a finite nonempty metric space is
edgeless. -/
theorem centralGraph_eq_bot_tfae (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y] :
    List.TFAE
      [ centralGraph Y = ⊥,
        ∃ v₀ : Y, ((centralGraph Y).neighborSet v₀).ncard = 0,
        centerOfDistances Y = {0} ] := by
  tfae_have 1 ↔ 2 := by
    rw [centralGraph_eq_bot_iff_exists_neighborSet_eq_empty]
    refine exists_congr fun v₀ ↦ ?_
    exact (Set.ncard_eq_zero (Set.toFinite _)).symm
  tfae_have 1 ↔ 3 := centralGraph_eq_bot_iff_centerOfDistances_eq_singleton Y
  tfae_finish

/-- `Fintype` and `degree` version of the three-way characterization of an edgeless central
graph. -/
theorem centralGraph_eq_bot_tfae_fintype (Y : Type*) [MetricSpace Y] [Fintype Y] [Nonempty Y]
    [DecidableRel (centralGraph Y).Adj] :
    List.TFAE
      [ centralGraph Y = ⊥,
        ∃ v₀ : Y, (centralGraph Y).degree v₀ = 0,
        centerOfDistances Y = {0} ] := by
  simpa only [ncard_neighborSet_eq_degree] using centralGraph_eq_bot_tfae Y

/-- In a nonempty finite metric space with a nonempty central graph, every vertex has at least
one neighbor in `centralGraph Y`. -/
theorem one_le_ncard_neighborSet_centralGraph_of_ne_bot (Y : Type*) [MetricSpace Y] [Finite Y]
    [Nonempty Y] (h : centralGraph Y ≠ ⊥) (v : Y) :
    1 ≤ ((centralGraph Y).neighborSet v).ncard := by
  refine Nat.one_le_iff_ne_zero.mpr fun hv ↦ h ?_
  exact ((centralGraph_eq_bot_tfae Y).out 2 1).mp (Exists.intro v hv)

/-- A central graph of a nonempty metric space is complete if and only if `distanceSet Y =
centerOfDistances Y`. -/
theorem centralGraph_eq_top_iff (Y : Type*) [MetricSpace Y] [Nonempty Y] :
    centralGraph Y = ⊤ ↔ distanceSet Y = centerOfDistances Y := by
  constructor
  · intro htop
    apply Set.Subset.antisymm _ (centerOfDistances_subset_distanceSet Y)
    intro t ht
    obtain ⟨x, y, hxy⟩ := mem_distanceSet_iff.mp ht
    by_cases heq : x = y
    · subst heq
      rw [← hxy, dist_self]
      exact zero_mem_centerOfDistances Y
    · have hadj : (centralGraph Y).Adj x y := by
        rw [htop]
        exact (SimpleGraph.top_adj x y).mpr heq
      exact hxy ▸ (centralGraph_adj.mp hadj).2
  · intro hDC
    ext u v
    rw [centralGraph_adj, SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    rw [← hDC]
    exact dist_mem_distanceSet u v

/-- Three-way characterization of when the central graph of a nonempty metric space with finite
distance set is complete. -/
theorem centralGraph_eq_top_tfae_of_finite_distanceSet (Y : Type*) [MetricSpace Y] [Nonempty Y]
    (hD : (distanceSet Y).Finite) :
    List.TFAE
      [ centralGraph Y = ⊤,
        distanceSet Y = centerOfDistances Y,
        (distanceSet Y).ncard = (centerOfDistances Y).ncard ] := by
  tfae_have 1 ↔ 2 := centralGraph_eq_top_iff Y
  tfae_have 2 → 3 := fun h ↦ congrArg Set.ncard h
  tfae_have 3 → 2 := fun h ↦
    (Set.eq_of_subset_of_ncard_le (centerOfDistances_subset_distanceSet Y) h.le hD).symm
  tfae_finish

/-- For a nonempty metric space with finite distance set, `centralGraph Y = ⊤` is equivalent to
`(distanceSet Y).ncard = (centerOfDistances Y).ncard`. -/
theorem centralGraph_eq_top_iff_ncard_distanceSet_eq_ncard_centerOfDistances (Y : Type*)
    [MetricSpace Y] [Nonempty Y] (hD : (distanceSet Y).Finite) :
    centralGraph Y = ⊤ ↔ (distanceSet Y).ncard = (centerOfDistances Y).ncard :=
  (centralGraph_eq_top_tfae_of_finite_distanceSet Y hD).out 1 3

/-- For a nonempty metric space with finite distance set, `distanceSet Y = centerOfDistances Y` is
equivalent to `(distanceSet Y).ncard = (centerOfDistances Y).ncard`. -/
theorem distanceSet_eq_centerOfDistances_iff_ncard_eq (Y : Type*) [MetricSpace Y] [Nonempty Y]
    (hD : (distanceSet Y).Finite) :
    distanceSet Y = centerOfDistances Y ↔ (distanceSet Y).ncard = (centerOfDistances Y).ncard :=
  (centralGraph_eq_top_tfae_of_finite_distanceSet Y hD).out 2 3

/-- Specialization of the completeness equivalence to nonempty finite metric spaces. -/
theorem centralGraph_eq_top_tfae_of_finite (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y] :
    List.TFAE
      [ centralGraph Y = ⊤,
        distanceSet Y = centerOfDistances Y,
        (distanceSet Y).ncard = (centerOfDistances Y).ncard ] :=
  centralGraph_eq_top_tfae_of_finite_distanceSet Y (finite_distanceSet Y)

end EmptyAndCompleteCentralGraphs

end Papers.arxiv_2610_11596
