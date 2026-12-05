module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, and Kien Trung
Nguyen, "A Crawling Metric on the Space of Subtrees of a Tree", arXiv:2610.24448v1
(submitted 2026-10-17; updated 2026-10-20), https://arxiv.org/abs/2610.24448.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_24448.Defs
public import PaperLib.Analysis.MetricGraph.TreeMeasure

/-!
# The Crawling Metric on the Space of Subtrees of a Finite Metric Tree

This module formalizes Section 2 of Tran, Quang, Tam, and Nguyen (arXiv:2610.24448v1),
establishing the bridge, join-length, metric-space, factor-sharpness, and isometric-embedding
results for the space `Papers.arxiv_2610_24448.Subtree G` of nonempty closed connected subtrees
of a finite metric tree `G`:

1. **Unique bridges, join length, and bridge covering**: `Subtree.existsUnique_bridge`,
   `Subtree.bridge_len_eq`, `Subtree.sup_len_eq`, and `Subtree.bridge_covering`.
2. **Metric space structure**: `eq_of_crawlingDist_eq_zero`, `crawlingDist_triangle`,
   `Subtree.instMetricSpace`, and `Subtree.dist_eq_crawlingDist`.
3. **Sharpness of `1 / 2` and canonical isometric embedding**:
   `crawlingDistLambda_isMetric_iff`, `Subtree.dist_singleton`, and `Subtree.isometry_singleton`.
4. **Segment translation formulas and Figure 1 witness**: `Subtree.ofSegmentGraphIcc`,
   `crawlingDist_segmentGraph_disjoint_translate`,
   `crawlingDist_segmentGraph_overlap_translate`, and `fig1Subtree_metric_bridge_witness`.

## Main declarations

- `Papers.arxiv_2610_24448.Subtree.existsUnique_bridge`,
  `Papers.arxiv_2610_24448.Subtree.bridge_subset_metricSegment`,
  `Papers.arxiv_2610_24448.Subtree.bridge_subset_range_path`,
  `Papers.arxiv_2610_24448.Subtree.bridge_len_eq`,
  `Papers.arxiv_2610_24448.Subtree.bridge_len_pos`,
  `Papers.arxiv_2610_24448.Subtree.sup_len_eq`,
  `Papers.arxiv_2610_24448.Subtree.bridge_covering`,
  `Papers.arxiv_2610_24448.Subtree.segment`
- `Papers.arxiv_2610_24448.eq_of_crawlingDistLambda_eq_zero`,
  `Papers.arxiv_2610_24448.eq_of_crawlingDist_eq_zero`,
  `Papers.arxiv_2610_24448.crawlingDist_triangle`,
  `Papers.arxiv_2610_24448.Subtree.instMetricSpace`,
  `Papers.arxiv_2610_24448.Subtree.dist_eq_crawlingDist`
- `Papers.arxiv_2610_24448.crawlingDistLambda_isMetric_iff`,
  `Papers.arxiv_2610_24448.Subtree.dist_singleton`,
  `Papers.arxiv_2610_24448.Subtree.isometry_singleton`
- `Papers.arxiv_2610_24448.instFactIsMetricTreeSegmentGraph`,
  `Papers.arxiv_2610_24448.Subtree.ofSegmentGraphIcc`,
  `Papers.arxiv_2610_24448.crawlingDist_segmentGraph_disjoint_translate`,
  `Papers.arxiv_2610_24448.crawlingDist_segmentGraph_overlap_translate`
- `Papers.arxiv_2610_24448.fig1Subtree_metric_bridge_witness`

## Source correspondence (arXiv:2610.24448v1)

- Section 2, Lemma 2.1 (Bridge): `Subtree.existsUnique_bridge`,
  `Subtree.bridge_subset_metricSegment`, `Subtree.bridge_subset_range_path`,
  `Subtree.bridge_len_eq`, `Subtree.bridge_len_pos`.
- Section 2, Equation (1) (join-length identity): `Subtree.sup_len_eq`.
- Section 2, Example 2.3: `Subtree.ofSegmentGraphIcc`,
  `crawlingDist_segmentGraph_disjoint_translate`,
  `crawlingDist_segmentGraph_overlap_translate`.
- Section 2, Lemma 2.4 (Bridge covering): `Subtree.bridge_covering`.
- Section 2, Theorem 2.5: `eq_of_crawlingDist_eq_zero`, `crawlingDist_triangle`,
  `Subtree.instMetricSpace`, `Subtree.dist_eq_crawlingDist`.
- Section 2, Proposition 2.6: `crawlingDistLambda_isMetric_iff`.
- Section 2, Proposition 2.7: `Subtree.isometry_singleton`, `Subtree.dist_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24448

open MetricGraph MeasureTheory Set
open scoped symmDiff

/-! ### 1. Bridges, Join Length, and Bridge Covering -/

namespace Subtree

section BridgesAndJoin

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- For disjoint subtrees `X` and `Y` of `G`, there exists a unique endpoint pair
`pq ∈ X × Y` whose metric segment `[pq.1, pq.2]` meets `X` only at `pq.1` and meets `Y` only at
`pq.2`. -/
theorem existsUnique_bridge {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    ∃! pq : G.Point × G.Point, pq.1 ∈ X ∧ pq.2 ∈ Y ∧
      Metric.metricSegment G.Point pq.1 pq.2 ∩ X = {pq.1} ∧
      Metric.metricSegment G.Point pq.1 pq.2 ∩ Y = {pq.2} := by
  simpa only [SetLike.mem_coe] using Metric.IsRealTree.existsUnique_bridge
    X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY

/-- Every metric segment joining `x ∈ X` to `y ∈ Y` contains the bridge `X.bridge Y`. -/
theorem bridge_subset_metricSegment {X Y : Subtree G} {x y : G.Point}
    (hx : x ∈ X) (hy : y ∈ Y) :
    X.bridge Y ⊆ Metric.metricSegment G.Point x y := by
  by_cases hXY : Disjoint (X : Set G.Point) Y
  · rw [bridge_of_disjoint hXY]
    exact Metric.IsRealTree.metricSegment_bridgeEndpoints_subset
      X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY hx hy
  · rw [bridge_of_not_disjoint hXY]
    exact Set.empty_subset _

/-- Every continuous path from `x ∈ X` to `y ∈ Y` contains the bridge `X.bridge Y`. -/
theorem bridge_subset_range_path {X Y : Subtree G} {x y : G.Point}
    (hx : x ∈ X) (hy : y ∈ Y) (γ : Path x y) :
    X.bridge Y ⊆ Set.range γ := by
  by_cases hXY : Disjoint (X : Set G.Point) Y
  · rw [bridge_of_disjoint hXY]
    exact Metric.IsRealTree.metricSegment_bridgeEndpoints_subset_range_path
      X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY hx hy γ
  · rw [bridge_of_not_disjoint hXY]
    exact Set.empty_subset _

/-- Real length of the bridge `X.bridge Y` equals the gap distance `X.gapDist Y`. -/
@[simp, grind =]
theorem bridge_len_eq (X Y : Subtree G) :
    G.lengthMeasure.real (X.bridge Y) = X.gapDist Y := by
  by_cases hXY : Disjoint (X : Set G.Point) Y
  · rw [bridge_of_disjoint hXY, G.lengthMeasure_real_metricSegment,
      X.gapDist_eq_dist_bridgeEndpoints hXY]
  · rw [bridge_of_not_disjoint hXY, measureReal_empty,
      (X.gapDist_eq_zero_iff Y).mpr (Set.not_disjoint_iff_nonempty_inter.mp hXY)]

/-- For disjoint subtrees `X` and `Y`, `X.bridge Y` has strictly positive real length. -/
theorem bridge_len_pos {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    0 < G.lengthMeasure.real (X.bridge Y) := by
  rw [bridge_len_eq]
  exact (X.gapDist_pos_iff Y).mpr hXY

/-- Length of the join `X ⊔ Y` equals `G.lengthMeasure.real (X ∪ Y) + X.gapDist Y`. -/
theorem sup_len_eq (X Y : Subtree G) :
    (X ⊔ Y).len = G.lengthMeasure.real ((X : Set G.Point) ∪ Y) + X.gapDist Y := by
  rw [len_def, coe_sup]
  by_cases hXY : Disjoint (X : Set G.Point) Y
  · have hunion : (X : Set G.Point) ∪ X.bridge Y ∪ Y =
        ((X : Set G.Point) ∪ Y) ∪ X.bridge Y := by
      ext z; simp only [mem_union]; tauto
    have hinter_sub : ((X : Set G.Point) ∪ Y) ∩ X.bridge Y ⊆
        {(X.bridgeEndpoints Y hXY).1, (X.bridgeEndpoints Y hXY).2} := by
      rintro z ⟨hzX | hzY, hzB⟩
      · have hmem : z ∈ X.bridge Y ∩ (X : Set G.Point) := ⟨hzB, hzX⟩
        rw [bridge_inter_left hXY, Set.mem_singleton_iff] at hmem
        exact Or.inl hmem
      · have hmem : z ∈ X.bridge Y ∩ (Y : Set G.Point) := ⟨hzB, hzY⟩
        rw [bridge_inter_right hXY, Set.mem_singleton_iff] at hmem
        exact Or.inr hmem
    have hinter_zero : G.lengthMeasure (((X : Set G.Point) ∪ Y) ∩ X.bridge Y) = 0 := by
      refine measure_mono_null hinter_sub ?_
      have hle : G.lengthMeasure
          ({(X.bridgeEndpoints Y hXY).1, (X.bridgeEndpoints Y hXY).2} : Set G.Point) ≤ 0 := by
        rw [← Set.singleton_union]
        exact (measure_union_le _ _).trans_eq
          (by rw [G.lengthMeasure_singleton, G.lengthMeasure_singleton, add_zero])
      exact nonpos_iff_eq_zero.mp hle
    have hadd := measure_union_add_inter₀ ((X : Set G.Point) ∪ Y)
      (isClosed_bridge X Y).measurableSet.nullMeasurableSet (μ := G.lengthMeasure)
    rw [hinter_zero, add_zero] at hadd
    rw [hunion, Measure.real_def, hadd,
      ENNReal.toReal_add (G.lengthMeasure_ne_top _) (G.lengthMeasure_ne_top _),
      ← Measure.real_def, ← Measure.real_def, bridge_len_eq]
  · rw [bridge_of_not_disjoint hXY, union_empty,
      (X.gapDist_eq_zero_iff Y).mpr (Set.not_disjoint_iff_nonempty_inter.mp hXY), add_zero]

/-- Bridge covering property: for subtrees `X, Y, Z` with `Disjoint X Z`, the open interior of
`X.bridge Z` is contained in `Y ∪ X.bridge Y ∪ Y.bridge Z`. -/
theorem bridge_covering (X Y Z : Subtree G) (hXZ : Disjoint (X : Set G.Point) Z) :
    X.bridge Z \ {(X.bridgeEndpoints Z hXZ).1, (X.bridgeEndpoints Z hXZ).2} ⊆
      (Y : Set G.Point) ∪ X.bridge Y ∪ Y.bridge Z := by
  simp only [bridge_def, bridgeEndpoints_def]
  exact Metric.IsRealTree.bridge_covering X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected Z.isCompact_carrier Z.isConnected hXZ

/-- The geodesic segment subtree `[x, y]` joining `x` and `y` in `G`. -/
noncomputable def segment (x y : G.Point) : Subtree G where
  carrier := Metric.metricSegment G.Point x y
  isClosed := (Metric.IsRealTree.isCompact_metricSegment x y).isClosed
  isConnected := Metric.IsRealTree.isConnected_metricSegment x y

/-- Definitional unfolding of `Subtree.segment`. -/
lemma segment_def (x y : G.Point) :
    ((segment x y : Subtree G) : Set G.Point) = Metric.metricSegment G.Point x y := rfl

@[simp, grind =]
lemma coe_segment (x y : G.Point) :
    ((segment x y : Subtree G) : Set G.Point) = Metric.metricSegment G.Point x y := rfl

@[simp, grind =]
lemma mem_segment_iff (x y z : G.Point) :
    z ∈ (segment x y : Subtree G) ↔ z ∈ Metric.metricSegment G.Point x y := Iff.rfl

@[simp, grind =]
lemma len_segment (x y : G.Point) : (segment x y : Subtree G).len = dist x y := by
  rw [len_def, coe_segment, G.lengthMeasure_real_metricSegment]

end BridgesAndJoin

end Subtree

/-! ### 2. Metric Space Structure, Sharpness of `1 / 2`, and Isometric Embedding -/

section MetricAxioms

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

private lemma lengthMeasure_real_disjoint_union (A B : Set G.Point)
    (hBm : MeasurableSet B) (hd : Disjoint A B) :
    G.lengthMeasure.real (A ∪ B) = G.lengthMeasure.real A + G.lengthMeasure.real B := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    measure_union hd hBm, ENNReal.toReal_add (G.lengthMeasure_ne_top A) (G.lengthMeasure_ne_top B)]

private lemma lengthMeasure_real_symmDiff_triangle (A B C : Set G.Point) :
    G.lengthMeasure.real (A ∆ C) ≤
      G.lengthMeasure.real (A ∆ B) + G.lengthMeasure.real (B ∆ C) := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    rcases hx with ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩
    · by_cases hxB : x ∈ B
      · exact Or.inr (Or.inl ⟨hxB, hxC⟩)
      · exact Or.inl (Or.inl ⟨hxA, hxB⟩)
    · by_cases hxB : x ∈ B
      · exact Or.inl (Or.inr ⟨hxB, hxA⟩)
      · exact Or.inr (Or.inr ⟨hxC, hxB⟩)
  exact (measureReal_mono hsub (G.lengthMeasure_ne_top _)).trans (measureReal_union_le _ _)

private lemma lengthMeasure_real_symmDiff_add_eq_of_disjoint {X Y Z : Subtree G}
    (hXZ : Disjoint (X : Set G.Point) Z) :
    G.lengthMeasure.real ((X : Set G.Point) ∆ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) ∆ Z) =
      X.len + Z.len +
        2 * G.lengthMeasure.real ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) := by
  have hXm := X.measurableSet_carrier
  have hYm := Y.measurableSet_carrier
  have hZm := Z.measurableSet_carrier
  have hX_split : (X : Set G.Point) =
      ((X : Set G.Point) \ Y) ∪ ((X : Set G.Point) ∩ Y) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have hZ_split : (Z : Set G.Point) =
      ((Z : Set G.Point) \ Y) ∪ ((Z : Set G.Point) ∩ Y) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have hYX_split : (Y : Set G.Point) \ X =
      ((Y : Set G.Point) ∩ Z) ∪ ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) := by
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hxY, hxX⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inl ⟨hxY, hxZ⟩
      · exact Or.inr ⟨hxY, fun h ↦ h.elim hxX hxZ⟩
    · rintro (⟨hxY, hxZ⟩ | ⟨hxY, hxXZ⟩)
      · exact ⟨hxY, Set.disjoint_right.mp hXZ hxZ⟩
      · exact ⟨hxY, fun hxX ↦ hxXZ (Or.inl hxX)⟩
  have hYZ_split : (Y : Set G.Point) \ Z =
      ((Y : Set G.Point) ∩ X) ∪ ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) := by
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hxY, hxZ⟩
      by_cases hxX : x ∈ X
      · exact Or.inl ⟨hxY, hxX⟩
      · exact Or.inr ⟨hxY, fun h ↦ h.elim hxX hxZ⟩
    · rintro (⟨hxY, hxX⟩ | ⟨hxY, hxXZ⟩)
      · exact ⟨hxY, Set.disjoint_left.mp hXZ hxX⟩
      · exact ⟨hxY, fun hxZ ↦ hxXZ (Or.inr hxZ)⟩
  have hmX : X.len =
      G.lengthMeasure.real ((X : Set G.Point) \ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) ∩ X) := by
    rw [Subtree.len_def]; conv_lhs => rw [hX_split]
    rw [lengthMeasure_real_disjoint_union ((X : Set G.Point) \ Y) ((X : Set G.Point) ∩ Y)
      (hXm.inter hYm) (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2),
      Set.inter_comm (X : Set G.Point)]
  have hmZ : Z.len =
      G.lengthMeasure.real ((Z : Set G.Point) \ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) ∩ Z) := by
    rw [Subtree.len_def]; conv_lhs => rw [hZ_split]
    rw [lengthMeasure_real_disjoint_union ((Z : Set G.Point) \ Y) ((Z : Set G.Point) ∩ Y)
      (hZm.inter hYm) (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2),
      Set.inter_comm (Z : Set G.Point)]
  have hmYX : G.lengthMeasure.real ((Y : Set G.Point) \ X) =
      G.lengthMeasure.real ((Y : Set G.Point) ∩ Z) +
        G.lengthMeasure.real ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) := by
    conv_lhs => rw [hYX_split]
    exact lengthMeasure_real_disjoint_union _ _ (hYm.diff (hXm.union hZm))
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Or.inr hx₁.2))
  have hmYZ : G.lengthMeasure.real ((Y : Set G.Point) \ Z) =
      G.lengthMeasure.real ((Y : Set G.Point) ∩ X) +
        G.lengthMeasure.real ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) := by
    conv_lhs => rw [hYZ_split]
    exact lengthMeasure_real_disjoint_union _ _ (hYm.diff (hXm.union hZm))
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Or.inl hx₁.2))
  have hm_sd1 : G.lengthMeasure.real ((X : Set G.Point) ∆ Y) =
      G.lengthMeasure.real ((X : Set G.Point) \ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) \ X) := by
    change G.lengthMeasure.real (((X : Set G.Point) \ Y) ∪ ((Y : Set G.Point) \ X)) = _
    exact lengthMeasure_real_disjoint_union _ _ (hYm.diff hXm) disjoint_sdiff_sdiff
  have hm_sd2 : G.lengthMeasure.real ((Y : Set G.Point) ∆ Z) =
      G.lengthMeasure.real ((Y : Set G.Point) \ Z) +
        G.lengthMeasure.real ((Z : Set G.Point) \ Y) := by
    change G.lengthMeasure.real (((Y : Set G.Point) \ Z) ∪ ((Z : Set G.Point) \ Y)) = _
    exact lengthMeasure_real_disjoint_union _ _ (hZm.diff hYm) disjoint_sdiff_sdiff
  linarith

private lemma subset_of_crawlingDistLambda_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {X Y : Subtree G} (h : crawlingDistLambda lam X Y = 0) :
    (X : Set G.Point) ⊆ Y := by
  have h1 : 0 ≤ lam * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) :=
    mul_nonneg hlam.le MeasureTheory.measureReal_nonneg
  have h2 : 0 ≤ X.gapDist Y := X.gapDist_nonneg Y
  rw [crawlingDistLambda_def] at h
  have hgap : X.gapDist Y = 0 := by linarith
  have hsd : G.lengthMeasure.real ((X : Set G.Point) ∆ Y) = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hlam.ne'
  obtain ⟨z, hzX, hzY⟩ := (X.gapDist_eq_zero_iff Y).mp hgap
  intro x hxX
  by_contra hxY
  have hne_xz : x ≠ z := fun heq ↦ hxY (heq ▸ hzY)
  have hX_nt : (X : Set G.Point).Nontrivial := ⟨x, hxX, z, hzX, hne_xz⟩
  have hpos := G.lengthMeasure_real_diff_pos_of_isPreconnected_nontrivial
    X.isConnected_carrier.isPreconnected hX_nt Y.isClosed_carrier ⟨x, hxX, hxY⟩
  have hle : G.lengthMeasure.real ((X : Set G.Point) \ Y) ≤
      G.lengthMeasure.real ((X : Set G.Point) ∆ Y) :=
    measureReal_mono Set.subset_union_left (G.lengthMeasure_ne_top _)
  linarith

/-- If `crawlingDistLambda lam X Y = 0` for `0 < lam`, then `X = Y`. -/
theorem eq_of_crawlingDistLambda_eq_zero {lam : ℝ} (hlam : 0 < lam) {X Y : Subtree G}
    (h : crawlingDistLambda lam X Y = 0) : X = Y := by
  refine Subtree.coe_inj.mp (Set.Subset.antisymm ?_ ?_)
  · exact subset_of_crawlingDistLambda_eq_zero hlam h
  · rw [crawlingDistLambda_comm] at h
    exact subset_of_crawlingDistLambda_eq_zero hlam h

/-- Separation axiom for `crawlingDist`: `crawlingDist X Y = 0 → X = Y`. -/
theorem eq_of_crawlingDist_eq_zero {X Y : Subtree G} (h : crawlingDist X Y = 0) : X = Y :=
  eq_of_crawlingDistLambda_eq_zero (by norm_num) h

/-- Triangle inequality for `crawlingDist`:
`crawlingDist X Z ≤ crawlingDist X Y + crawlingDist Y Z`. -/
theorem crawlingDist_triangle (X Y Z : Subtree G) :
    crawlingDist X Z ≤ crawlingDist X Y + crawlingDist Y Z := by
  by_cases hXZ : Disjoint (X : Set G.Point) Z
  · let p := (X.bridgeEndpoints Z hXZ).1
    let q := (X.bridgeEndpoints Z hXZ).2
    let P_int : Set G.Point := X.bridge Z \ {p, q}
    have hP_int_sub_P : P_int ⊆ X.bridge Z := sdiff_subset
    have hP_sub_int : X.bridge Z ⊆ P_int ∪ {p, q} := fun b hb ↦ by
      by_cases hbpq : b ∈ ({p, q} : Set G.Point)
      · exact Or.inr hbpq
      · exact Or.inl ⟨hb, hbpq⟩
    have hpq_zero : G.lengthMeasure ({p, q} : Set G.Point) = 0 := by
      have hle : G.lengthMeasure ({p, q} : Set G.Point) ≤ 0 := by
        rw [← Set.singleton_union]
        exact (measure_union_le _ _).trans_eq
          (by rw [G.lengthMeasure_singleton, G.lengthMeasure_singleton, add_zero])
      exact nonpos_iff_eq_zero.mp hle
    have hP_int_len : G.lengthMeasure.real P_int = X.gapDist Z := by
      rw [← Subtree.bridge_len_eq X Z]
      refine le_antisymm (measureReal_mono hP_int_sub_P (G.lengthMeasure_ne_top _)) ?_
      have hle := measureReal_mono hP_sub_int (G.lengthMeasure_ne_top _)
      have hunion := measureReal_union_le (μ := G.lengthMeasure) P_int ({p, q} : Set G.Point)
      have hpq_real : G.lengthMeasure.real ({p, q} : Set G.Point) = 0 := by
        rw [Measure.real_def, hpq_zero, ENNReal.toReal_zero]
      linarith
    have hP_int_cov : P_int ⊆
        ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) ∪ X.bridge Y ∪ Y.bridge Z := by
      intro b hb
      have hcov := Subtree.bridge_covering X Y Z hXZ hb
      rcases hcov with (hbY | hbXY) | hbYZ
      · have hbX : b ∉ X := Set.disjoint_left.mp (Subtree.disjoint_bridge_left hXZ) hb
        have hbZ : b ∉ Z := Set.disjoint_left.mp (Subtree.disjoint_bridge_right hXZ) hb
        exact Or.inl (Or.inl ⟨hbY, fun h ↦ h.elim hbX hbZ⟩)
      · exact Or.inl (Or.inr hbXY)
      · exact Or.inr hbYZ
    have hkey : X.gapDist Z ≤
        G.lengthMeasure.real ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) +
          X.gapDist Y + Y.gapDist Z := by
      rw [← hP_int_len]
      refine (measureReal_mono hP_int_cov (G.lengthMeasure_ne_top _)).trans ?_
      have hu1 := measureReal_union_le (μ := G.lengthMeasure)
        (((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) ∪ X.bridge Y) (Y.bridge Z)
      have hu2 := measureReal_union_le (μ := G.lengthMeasure)
        ((Y : Set G.Point) \ ((X : Set G.Point) ∪ Z)) (X.bridge Y)
      rw [Subtree.bridge_len_eq] at hu1 hu2
      linarith
    have hXZ_sd : (X : Set G.Point) ∆ Z = (X : Set G.Point) ∪ Z := by
      ext x; simp only [mem_symmDiff, mem_union]
      exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl hx.1) (fun hx ↦ Or.inr hx.1),
        fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, Set.disjoint_left.mp hXZ hx⟩)
          (fun hx ↦ Or.inr ⟨hx, Set.disjoint_right.mp hXZ hx⟩)⟩
    have hXZ_sd_len : G.lengthMeasure.real ((X : Set G.Point) ∆ Z) = X.len + Z.len := by
      rw [hXZ_sd, lengthMeasure_real_disjoint_union _ _ Z.measurableSet_carrier hXZ,
        ← Subtree.len_def, ← Subtree.len_def]
    have hsum := lengthMeasure_real_symmDiff_add_eq_of_disjoint hXZ (Y := Y)
    rw [crawlingDist_eq, crawlingDist_eq, crawlingDist_eq, hXZ_sd_len]
    linarith
  · rw [crawlingDist_eq_of_not_disjoint hXZ, crawlingDist_eq, crawlingDist_eq]
    have hsd := lengthMeasure_real_symmDiff_triangle (X : Set G.Point) Y Z
    linarith [X.gapDist_nonneg Y, Y.gapDist_nonneg Z]

namespace Subtree

/-- Canonical `MetricSpace` structure on `Subtree G` induced by `crawlingDist`. -/
noncomputable instance instMetricSpace : MetricSpace (Subtree G) where
  dist := crawlingDist
  dist_self := crawlingDist_self
  dist_comm := crawlingDist_comm
  dist_triangle := crawlingDist_triangle
  eq_of_dist_eq_zero := eq_of_crawlingDist_eq_zero

/-- Definitional equality `dist X Y = crawlingDist X Y` on `Subtree G`. -/
@[grind =]
lemma dist_eq_crawlingDist (X Y : Subtree G) : dist X Y = crawlingDist X Y := rfl

end Subtree

/-- On a finite metric tree with at least one edge (`[Nonempty BEdge]`), the parameterized
distance `crawlingDistLambda lam` (`0 < lam`) defines a metric on `Subtree G` if and only if
`1 / 2 ≤ lam`. -/
theorem crawlingDistLambda_isMetric_iff [Nonempty BEdge] (lam : ℝ) (hlam : 0 < lam) :
    ((∀ X Y : Subtree G, 0 ≤ crawlingDistLambda lam X Y) ∧
      (∀ X Y : Subtree G, crawlingDistLambda lam X Y = 0 ↔ X = Y) ∧
      (∀ X Y : Subtree G, crawlingDistLambda lam X Y = crawlingDistLambda lam Y X) ∧
      (∀ X Y Z : Subtree G,
        crawlingDistLambda lam X Z ≤ crawlingDistLambda lam X Y + crawlingDistLambda lam Y Z)) ↔
      1 / 2 ≤ lam := by
  constructor
  · rintro ⟨-, -, -, htri⟩
    obtain ⟨e⟩ := ‹Nonempty BEdge›
    let a : G.Point := .vertex (G.src e)
    let b : G.Point := .vertex (G.tgt e)
    let X : Subtree G := Subtree.singleton a
    let Y : Subtree G := Subtree.segment a b
    let Z : Subtree G := Subtree.singleton b
    have hc : dist a b = G.edgeLen e := G.dist_src_tgt_eq_edgeLen_of_isRealTree e
    have hc_pos : 0 < dist a b := by rw [hc]; exact G.edgeLen_pos e
    have haY : a ∈ (Y : Set G.Point) := Metric.left_mem_metricSegment a b
    have hbY : b ∈ (Y : Set G.Point) := Metric.right_mem_metricSegment a b
    have hd_XZ : crawlingDistLambda lam X Z = dist a b := by
      have hsd_sub : (X : Set G.Point) ∆ Z ⊆ {a, b} := by
        intro z hz
        rcases hz with ⟨hzX, _⟩ | ⟨hzZ, _⟩
        · exact Or.inl ((Subtree.mem_singleton_iff _ _).mp hzX)
        · exact Or.inr ((Subtree.mem_singleton_iff _ _).mp hzZ)
      have hsd_zero : G.lengthMeasure.real ((X : Set G.Point) ∆ Z) = 0 := by
        have hle : G.lengthMeasure ((X : Set G.Point) ∆ Z) ≤ 0 := by
          refine (measure_mono hsd_sub).trans ?_
          rw [← Set.singleton_union]
          exact (measure_union_le _ _).trans_eq
            (by rw [G.lengthMeasure_singleton, G.lengthMeasure_singleton, add_zero])
        rw [Measure.real_def, nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
      rw [crawlingDistLambda_def, hsd_zero, mul_zero, zero_add, Subtree.gapDist_singleton]
    have hd_XY : crawlingDistLambda lam X Y = lam * dist a b := by
      have hnot : ¬ Disjoint (X : Set G.Point) Y :=
        Set.not_disjoint_iff.mpr ⟨a, Set.mem_singleton a, haY⟩
      have hsd : (X : Set G.Point) ∆ Y = (Y : Set G.Point) \ {a} := by
        dsimp only [X]
        rw [Subtree.coe_singleton]
        ext z; simp only [mem_symmDiff, mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨rfl, hzY⟩ ↦ absurd haY hzY) id, fun h ↦ Or.inr h⟩
      have hunion : (Y : Set G.Point) = ((Y : Set G.Point) \ {a}) ∪ {a} :=
        (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr haY)).symm
      have hm_diff : G.lengthMeasure.real ((Y : Set G.Point) \ {a}) = dist a b := by
        have hsum := lengthMeasure_real_disjoint_union ((Y : Set G.Point) \ {a}) {a}
          isClosed_singleton.measurableSet disjoint_sdiff_self_left
        rw [← hunion, G.lengthMeasure_real_singleton a, add_zero, ← Subtree.len_def,
          Subtree.len_segment] at hsum
        exact hsum.symm
      rw [crawlingDistLambda_eq_of_not_disjoint lam hnot, hsd, hm_diff]
    have hd_YZ : crawlingDistLambda lam Y Z = lam * dist a b := by
      have hnot : ¬ Disjoint (Y : Set G.Point) Z :=
        Set.not_disjoint_iff.mpr ⟨b, hbY, Set.mem_singleton b⟩
      have hsd : (Y : Set G.Point) ∆ Z = (Y : Set G.Point) \ {b} := by
        dsimp only [Z]
        rw [Subtree.coe_singleton]
        ext z; simp only [mem_symmDiff, mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim id (fun ⟨rfl, hzY⟩ ↦ absurd hbY hzY), fun h ↦ Or.inl h⟩
      have hunion : (Y : Set G.Point) = ((Y : Set G.Point) \ {b}) ∪ {b} :=
        (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hbY)).symm
      have hm_diff : G.lengthMeasure.real ((Y : Set G.Point) \ {b}) = dist a b := by
        have hsum := lengthMeasure_real_disjoint_union ((Y : Set G.Point) \ {b}) {b}
          isClosed_singleton.measurableSet disjoint_sdiff_self_left
        rw [← hunion, G.lengthMeasure_real_singleton b, add_zero, ← Subtree.len_def,
          Subtree.len_segment] at hsum
        exact hsum.symm
      rw [crawlingDistLambda_eq_of_not_disjoint lam hnot, hsd, hm_diff]
    have hineq := htri X Y Z
    rw [hd_XZ, hd_XY, hd_YZ] at hineq
    nlinarith
  · intro hhalf
    refine ⟨fun X Y ↦ crawlingDistLambda_nonneg hlam.le X Y,
      fun X Y ↦ ⟨eq_of_crawlingDistLambda_eq_zero hlam,
        fun hXY ↦ hXY ▸ crawlingDistLambda_self lam X⟩,
      fun X Y ↦ crawlingDistLambda_comm lam X Y,
      fun X Y Z ↦ ?_⟩
    have hsplit : ∀ A B : Subtree G, crawlingDistLambda lam A B =
        crawlingDist A B + (lam - 1 / 2) * G.lengthMeasure.real ((A : Set G.Point) ∆ B) :=
      fun A B ↦ by rw [crawlingDist_eq, crawlingDistLambda_def]; ring
    rw [hsplit X Z, hsplit X Y, hsplit Y Z]
    have h1 := crawlingDist_triangle X Y Z
    have h2 : (lam - 1 / 2) * G.lengthMeasure.real ((X : Set G.Point) ∆ Z) ≤
        (lam - 1 / 2) * (G.lengthMeasure.real ((X : Set G.Point) ∆ Y) +
          G.lengthMeasure.real ((Y : Set G.Point) ∆ Z)) :=
      mul_le_mul_of_nonneg_left
        (lengthMeasure_real_symmDiff_triangle (X : Set G.Point) Y Z) (sub_nonneg.mpr hhalf)
    linarith

namespace Subtree

/-- Distance between singleton subtrees `{x}` and `{y}` equals `dist x y`. -/
@[simp, grind =]
lemma dist_singleton (x y : G.Point) :
    dist (singleton x : Subtree G) (singleton y) = dist x y := by
  rw [dist_eq_crawlingDist, crawlingDist_eq, coe_singleton, coe_singleton]
  have hsub : ({x} : Set G.Point) ∆ {y} ⊆ {x, y} := by
    intro z hz
    rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hzero : G.lengthMeasure.real (({x} : Set G.Point) ∆ {y}) = 0 := by
    have hle : G.lengthMeasure (({x} : Set G.Point) ∆ {y}) ≤ 0 := by
      refine (measure_mono hsub).trans ?_
      rw [← Set.singleton_union]
      exact (measure_union_le _ _).trans_eq
        (by rw [G.lengthMeasure_singleton, G.lengthMeasure_singleton, add_zero])
    rw [Measure.real_def, nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
  rw [hzero, mul_zero, zero_add, gapDist_singleton]

/-- Canonical isometric embedding `x ↦ {x}` of `G.Point` into `Subtree G`. -/
theorem isometry_singleton : Isometry (singleton : G.Point → Subtree G) :=
  Isometry.of_dist_eq dist_singleton

end Subtree

end MetricAxioms

/-! ### 3. Translation Formulas on `segmentGraph M hM` -/

section SegmentExample

/-- `Fact` instance witnessing that `segmentGraph M hM` (`0 < M`) is a finite metric tree. -/
instance instFactIsMetricTreeSegmentGraph (M : ℝ) (hM : 0 < M) :
    Fact (segmentGraph M hM).IsMetricTree :=
  ⟨isMetricTree_segmentGraph M hM⟩

private lemma metricSegment_edgeMap_eq_image_Icc {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] (e : BEdge) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ G.edgeLen e) :
    Metric.metricSegment G.Point (G.edgeMap e a) (G.edgeMap e b) =
      G.edgeMap e '' Set.Icc a b := by
  have ha_icc : a ∈ Set.Icc 0 (G.edgeLen e) := ⟨ha, hab.trans hb⟩
  have hb_icc : b ∈ Set.Icc 0 (G.edgeLen e) := ⟨ha.trans hab, hb⟩
  have hconv := Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (Metric.IsRealTree.isGeodesicallyConvex_metricSegment
      (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)))
  rw [G.metricSegment_src_tgt_eq_closedEdgeSet e] at hconv
  ext z; constructor
  · intro hz
    have hz_closed : z ∈ G.closedEdgeSet e :=
      hconv _ ((G.mem_closedEdgeSet_iff e).mpr ⟨a, ha_icc, rfl⟩)
        _ ((G.mem_closedEdgeSet_iff e).mpr ⟨b, hb_icc, rfl⟩) hz
    obtain ⟨t, ht, rfl⟩ := (G.mem_closedEdgeSet_iff e).mp hz_closed
    rw [Metric.mem_metricSegment_iff,
      G.dist_edgeMap_eq_abs_sub_of_isRealTree e ha_icc ht,
      G.dist_edgeMap_eq_abs_sub_of_isRealTree e ht hb_icc,
      G.dist_edgeMap_eq_abs_sub_of_isRealTree e ha_icc hb_icc,
      abs_of_nonneg (sub_nonneg.mpr hab)] at hz
    have hat : a ≤ t := by
      by_contra hlt; push Not at hlt
      rw [abs_of_neg (sub_neg.mpr hlt)] at hz
      linarith [le_abs_self (b - t)]
    have htb : t ≤ b := by
      by_contra hlt; push Not at hlt
      rw [abs_of_neg (sub_neg.mpr hlt)] at hz
      linarith [le_abs_self (t - a)]
    exact ⟨t, ⟨hat, htb⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have ht_icc : t ∈ Set.Icc 0 (G.edgeLen e) := ⟨ha.trans ht.1, ht.2.trans hb⟩
    rw [Metric.mem_metricSegment_iff,
      G.dist_edgeMap_eq_abs_sub_of_isRealTree e ha_icc ht_icc,
      G.dist_edgeMap_eq_abs_sub_of_isRealTree e ht_icc hb_icc,
      G.dist_edgeMap_eq_abs_sub_of_isRealTree e ha_icc hb_icc,
      abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr ht.2),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

private lemma lengthMeasure_real_edgeMap_image_Icc {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] (e : BEdge) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ G.edgeLen e) :
    G.lengthMeasure.real (G.edgeMap e '' Set.Icc a b) = b - a := by
  rw [← metricSegment_edgeMap_eq_image_Icc G e ha hab hb, G.lengthMeasure_real_metricSegment,
    G.dist_edgeMap_eq_abs_sub_of_isRealTree e ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩,
    abs_of_nonneg (sub_nonneg.mpr hab)]

namespace Subtree

/-- Subtree of `segmentGraph M hM` corresponding to a closed subinterval `[a, b] ⊆ [0, M]` with
`a ≤ b`. -/
noncomputable def ofSegmentGraphIcc {M : ℝ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) : Subtree (segmentGraph M hM) :=
  Subtree.segment
    ((segmentGraphIccIsometryEquiv M hM).symm ⟨a, ha, hab.trans hb⟩)
    ((segmentGraphIccIsometryEquiv M hM).symm ⟨b, ha.trans hab, hb⟩)

lemma ofSegmentGraphIcc_def {M : ℝ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    ofSegmentGraphIcc hM ha hab hb =
      Subtree.segment
        ((segmentGraphIccIsometryEquiv M hM).symm ⟨a, ha, hab.trans hb⟩)
        ((segmentGraphIccIsometryEquiv M hM).symm ⟨b, ha.trans hab, hb⟩) := rfl

@[simp, grind =]
lemma coe_ofSegmentGraphIcc {M : ℝ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    ((ofSegmentGraphIcc hM ha hab hb : Subtree (segmentGraph M hM)) :
      Set (segmentGraph M hM).Point) = (segmentGraph M hM).edgeMap () '' Set.Icc a b := by
  rw [ofSegmentGraphIcc_def, coe_segment, segmentGraphIccIsometryEquiv_symm_apply,
    segmentGraphIccIsometryEquiv_symm_apply]
  exact metricSegment_edgeMap_eq_image_Icc (segmentGraph M hM) () ha hab
    (by simpa [segmentGraph_edgeLen] using hb)

@[simp, grind =]
lemma len_ofSegmentGraphIcc {M : ℝ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    (ofSegmentGraphIcc hM ha hab hb : Subtree (segmentGraph M hM)).len = b - a := by
  rw [len_def, coe_ofSegmentGraphIcc]
  exact lengthMeasure_real_segmentGraph_image_Icc hM ha hab hb

end Subtree

private lemma lengthMeasure_real_symmDiff_of_inter {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] (X Y : Subtree G) :
    G.lengthMeasure.real ((X : Set G.Point) ∆ Y) =
      X.len + Y.len - 2 * G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
  have hXm := X.measurableSet_carrier
  have hYm := Y.measurableSet_carrier
  have hX_split : (X : Set G.Point) =
      ((X : Set G.Point) \ Y) ∪ ((X : Set G.Point) ∩ Y) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have hY_split : (Y : Set G.Point) =
      ((Y : Set G.Point) \ X) ∪ ((X : Set G.Point) ∩ Y) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have hmX : X.len = G.lengthMeasure.real ((X : Set G.Point) \ Y) +
      G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
    rw [Subtree.len_def]; conv_lhs => rw [hX_split]
    exact lengthMeasure_real_disjoint_union _ _ (hXm.inter hYm)
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2)
  have hmY : Y.len = G.lengthMeasure.real ((Y : Set G.Point) \ X) +
      G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
    rw [Subtree.len_def]; conv_lhs => rw [hY_split]
    exact lengthMeasure_real_disjoint_union _ _ (hXm.inter hYm)
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.1)
  have hsd : G.lengthMeasure.real ((X : Set G.Point) ∆ Y) =
      G.lengthMeasure.real ((X : Set G.Point) \ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) \ X) := by
    change G.lengthMeasure.real (((X : Set G.Point) \ Y) ∪ ((Y : Set G.Point) \ X)) = _
    exact lengthMeasure_real_disjoint_union _ _ (hYm.diff hXm) disjoint_sdiff_sdiff
  linarith

private lemma segmentGraph_image_Icc_inter {M : ℝ} (hM : 0 < M) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ M) (hc : 0 ≤ c) (hd : d ≤ M) :
    ((segmentGraph M hM).edgeMap () '' Set.Icc a b) ∩
        ((segmentGraph M hM).edgeMap () '' Set.Icc c d) =
      (segmentGraph M hM).edgeMap () '' (Set.Icc a b ∩ Set.Icc c d) := by
  have hinj : Set.InjOn ((segmentGraph M hM).edgeMap ()) (Set.Icc 0 M) :=
    ((segmentGraph M hM).injOn_edgeMap_Icc_iff ()).mpr Bool.false_ne_true
  ext z; constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
    have hu_icc : u ∈ Set.Icc 0 M := ⟨ha.trans hu.1, hu.2.trans hb⟩
    have hv_icc : v ∈ Set.Icc 0 M := ⟨hc.trans hv.1, hv.2.trans hd⟩
    have hEq := hinj hv_icc hu_icc huv
    exact ⟨u, ⟨hu, hEq ▸ hv⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, ⟨u, hv, rfl⟩⟩

/-- Disjoint translation example on `segmentGraph M hM`: `[0, L]` and `[L + δ, 2 * L + δ]` have
crawling distance `L + δ`. -/
theorem crawlingDist_segmentGraph_disjoint_translate {M : ℝ} (hM : 0 < M)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hM_ge : 2 * L + δ ≤ M) :
    crawlingDist
      (Subtree.ofSegmentGraphIcc hM le_rfl hL (by linarith))
      (Subtree.ofSegmentGraphIcc hM (by linarith : 0 ≤ L + δ)
        (by linarith : L + δ ≤ 2 * L + δ) hM_ge) = L + δ := by
  let X := Subtree.ofSegmentGraphIcc hM le_rfl hL (by linarith)
  let Y := Subtree.ofSegmentGraphIcc hM (by linarith : 0 ≤ L + δ)
    (by linarith : L + δ ≤ 2 * L + δ) hM_ge
  have hinter_eq : (X : Set (segmentGraph M hM).Point) ∩ Y =
      (segmentGraph M hM).edgeMap () '' (Set.Icc 0 L ∩ Set.Icc (L + δ) (2 * L + δ)) := by
    simp only [X, Y, Subtree.coe_ofSegmentGraphIcc]
    exact segmentGraph_image_Icc_inter hM le_rfl (by linarith) (by linarith) hM_ge
  have hinter_sub : (X : Set (segmentGraph M hM).Point) ∩ Y ⊆
      {(segmentGraph M hM).edgeMap () L} := by
    rw [hinter_eq]
    rintro _ ⟨t, ⟨⟨_, htL⟩, ⟨hLt, _⟩⟩, rfl⟩
    have ht_eq : t = L := by linarith
    rw [ht_eq, Set.mem_singleton_iff]
  have hinter_zero : (segmentGraph M hM).lengthMeasure.real
      ((X : Set (segmentGraph M hM).Point) ∩ Y) = 0 := by
    have hle : (segmentGraph M hM).lengthMeasure ((X : Set (segmentGraph M hM).Point) ∩ Y) ≤ 0 :=
      (measure_mono hinter_sub).trans_eq ((segmentGraph M hM).lengthMeasure_singleton _)
    rw [Measure.real_def, nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
  have hsd : (segmentGraph M hM).lengthMeasure.real ((X : Set (segmentGraph M hM).Point) ∆ Y) =
      2 * L := by
    rw [lengthMeasure_real_symmDiff_of_inter, hinter_zero]
    simp only [X, Y, Subtree.len_ofSegmentGraphIcc]
    ring
  have hgap : X.gapDist Y = δ := by
    have hle : X.gapDist Y ≤ δ := by
      have hp : (segmentGraph M hM).edgeMap () L ∈ (X : Set (segmentGraph M hM).Point) := by
        simp only [X, Subtree.coe_ofSegmentGraphIcc]; exact ⟨L, ⟨hL, le_rfl⟩, rfl⟩
      have hq : (segmentGraph M hM).edgeMap () (L + δ) ∈ (Y : Set (segmentGraph M hM).Point) := by
        simp only [Y, Subtree.coe_ofSegmentGraphIcc]; exact ⟨L + δ, ⟨le_rfl, by linarith⟩, rfl⟩
      refine (Metric.setDist_le_dist_of_mem hp hq).trans_eq ?_
      rw [dist_segmentGraph_edgeMap_eq_abs_sub M hM ⟨hL, by linarith⟩
        ⟨by linarith, by linarith⟩, add_sub_cancel_left, abs_of_nonneg hδ]
    have hge : δ ≤ X.gapDist Y := by
      rw [Subtree.gapDist_def]
      refine (Metric.le_setDist X.nonempty_carrier Y.nonempty_carrier).mpr ?_
      simp only [X, Y, Subtree.coe_ofSegmentGraphIcc]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [dist_segmentGraph_edgeMap_eq_abs_sub M hM ⟨hu.1, hu.2.trans (by linarith)⟩
        ⟨(by linarith : 0 ≤ L + δ).trans hv.1, hv.2.trans hM_ge⟩,
        abs_of_nonneg (by linarith [hu.2, hv.1])]
      linarith [hu.2, hv.1]
    exact le_antisymm hle hge
  rw [crawlingDist_eq, hsd, hgap]
  ring

/-- Overlapping translation example on `segmentGraph M hM`: `[0, L]` and `[s, L + s]` (`0 ≤ s ≤ L`)
have crawling distance `s`. -/
theorem crawlingDist_segmentGraph_overlap_translate {M : ℝ} (hM : 0 < M)
    {L s : ℝ} (hs0 : 0 ≤ s) (hsL : s ≤ L) (hM_ge : L + s ≤ M) :
    crawlingDist
      (Subtree.ofSegmentGraphIcc hM le_rfl (hs0.trans hsL) (by linarith))
      (Subtree.ofSegmentGraphIcc hM hs0 (by linarith) hM_ge) = s := by
  let X := Subtree.ofSegmentGraphIcc hM le_rfl (hs0.trans hsL) (by linarith)
  let Y := Subtree.ofSegmentGraphIcc hM hs0 (by linarith) hM_ge
  have hinter_eq : (X : Set (segmentGraph M hM).Point) ∩ Y =
      (segmentGraph M hM).edgeMap () '' Set.Icc s L := by
    simp only [X, Y, Subtree.coe_ofSegmentGraphIcc]
    rw [segmentGraph_image_Icc_inter hM le_rfl (by linarith) hs0 hM_ge]
    congr 1; ext t; simp only [mem_inter_iff, mem_Icc]
    exact ⟨fun ⟨⟨_, htL⟩, ⟨hst, _⟩⟩ ↦ ⟨hst, htL⟩,
      fun ⟨hst, htL⟩ ↦ ⟨⟨hs0.trans hst, htL⟩, ⟨hst, htL.trans (by linarith)⟩⟩⟩
  have hnot_disj : ¬ Disjoint (X : Set (segmentGraph M hM).Point) Y := by
    refine Set.not_disjoint_iff.mpr ⟨(segmentGraph M hM).edgeMap () s, ?_⟩
    rw [← mem_inter_iff, hinter_eq]
    exact ⟨s, ⟨le_rfl, hsL⟩, rfl⟩
  have hinter_len : (segmentGraph M hM).lengthMeasure.real
      ((X : Set (segmentGraph M hM).Point) ∩ Y) = L - s := by
    rw [hinter_eq]
    exact lengthMeasure_real_segmentGraph_image_Icc hM hs0 hsL (by linarith)
  have hsd : (segmentGraph M hM).lengthMeasure.real ((X : Set (segmentGraph M hM).Point) ∆ Y) =
      2 * s := by
    rw [lengthMeasure_real_symmDiff_of_inter, hinter_len]
    simp only [X, Y, Subtree.len_ofSegmentGraphIcc]
    ring
  rw [crawlingDist_eq_of_not_disjoint hnot_disj, hsd]
  ring

end SegmentExample

/-! ### 4. Concrete Branching Witness on Figure 1 -/

section Fig1Witness

private lemma fig1Tree_edgeMap_ne_edge_two_and_vertex_three (e : Fin 4) (he : e ≠ 2) (u : ℝ) :
    (∀ s, fig1Tree.edgeMap e u ≠ .edge 2 s) ∧ fig1Tree.edgeMap e u ≠ .vertex 3 := by
  by_cases hu0 : u ≤ 0
  · rw [fig1Tree.edgeMap_of_le_zero e hu0]
    refine And.intro (fun _ h ↦ by cases h) (fun h ↦ ?_)
    injection h with hv; revert hv; rw [fig1Tree_def]
    fin_cases e <;> decide
  · by_cases hul : fig1Tree.edgeLen e ≤ u
    · rw [fig1Tree.edgeMap_of_ge_edgeLen e hul]
      refine And.intro (fun _ h ↦ by cases h) (fun h ↦ ?_)
      injection h with hv; revert hv; rw [fig1Tree_def]
      fin_cases e <;> first | decide | exact absurd rfl he
    · rw [fig1Tree.edgeMap_of_mem_Ioo e ⟨not_le.mp hu0, not_le.mp hul⟩]
      exact And.intro (fun _ h ↦ by injection h with hee _; exact he hee) (fun h ↦ by cases h)

private lemma fig1Tree_edgeMap_two_mem_fig1Subtree_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    fig1Tree.edgeMap 2 t ∈ fig1Subtree ↔ t ≤ 2 := by
  have hlen2 : fig1Tree.edgeLen 2 = 4 := rfl
  have htgt2 : fig1Tree.tgt 2 = 3 := rfl
  constructor
  · intro hmem
    change fig1Tree.edgeMap 2 t ∈ (fig1Subtree : Set fig1Tree.Point) at hmem
    rw [fig1Subtree_def] at hmem
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    · rcases eq_or_lt_of_le ht.2 with rfl | ht4
      · rw [← hlen2, fig1Tree.edgeMap_edgeLen 2, htgt2] at hmem
        rcases hmem with (((⟨u, _, hu_eq⟩ | ⟨u, _, hu_eq⟩) | ⟨u, hu, hu_eq⟩) | ⟨u, _, hu_eq⟩)
        · exact absurd hu_eq (fig1Tree_edgeMap_ne_edge_two_and_vertex_three 0 (by decide) u).2
        · exact absurd hu_eq (fig1Tree_edgeMap_ne_edge_two_and_vertex_three 1 (by decide) u).2
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · rw [fig1Tree.edgeMap_zero 2] at hu_eq; cases hu_eq
          · rw [fig1Tree.edgeMap_of_mem_Ioo 2 ⟨hu0, by linarith [hu.2, hlen2]⟩] at hu_eq
            cases hu_eq
        · exact absurd hu_eq (fig1Tree_edgeMap_ne_edge_two_and_vertex_three 3 (by decide) u).2
      · have hpt : fig1Tree.edgeMap 2 t = .edge 2 ⟨t, ht0, by linarith [hlen2]⟩ :=
          fig1Tree.edgeMap_of_mem_Ioo 2 ⟨ht0, by linarith [hlen2]⟩
        rcases hmem with (((⟨u, _, hu_eq⟩ | ⟨u, _, hu_eq⟩) | ⟨u, hu, hu_eq⟩) | ⟨u, _, hu_eq⟩)
        · exact absurd (hu_eq.trans hpt)
            ((fig1Tree_edgeMap_ne_edge_two_and_vertex_three 0 (by decide) u).1 _)
        · exact absurd (hu_eq.trans hpt)
            ((fig1Tree_edgeMap_ne_edge_two_and_vertex_three 1 (by decide) u).1 _)
        · have hinj : Set.InjOn (fig1Tree.edgeMap 2) (Set.Icc 0 4) := by
            rw [← hlen2]; exact (fig1Tree.injOn_edgeMap_Icc_iff 2).mpr (by decide)
          linarith [hinj ⟨hu.1, by linarith [hu.2]⟩ ht hu_eq, hu.2]
        · exact absurd (hu_eq.trans hpt)
            ((fig1Tree_edgeMap_ne_edge_two_and_vertex_three 3 (by decide) u).1 _)
  · intro ht2
    change fig1Tree.edgeMap 2 t ∈ (fig1Subtree : Set fig1Tree.Point)
    rw [fig1Subtree_def]; exact Or.inl (Or.inr ⟨t, ⟨ht.1, ht2⟩, rfl⟩)

private lemma fig1_edgeMap_two_bridgeEndpoints
    {Z : Subtree fig1Tree} {a b : ℝ} (ha2 : 2 < a) (hab : a ≤ b) (hb4 : b ≤ 4)
    (hZ : (Z : Set fig1Tree.Point) = fig1Tree.edgeMap 2 '' Set.Icc a b) :
    ∃ hXZ : Disjoint (fig1Subtree : Set fig1Tree.Point) Z,
      fig1Subtree.bridgeEndpoints Z hXZ = (fig1Tree.edgeMap 2 2, fig1Tree.edgeMap 2 a) := by
  have hlen2 : fig1Tree.edgeLen 2 = 4 := rfl
  have hinj : Set.InjOn (fig1Tree.edgeMap 2) (Set.Icc 0 4) := by
    rw [← hlen2]; exact (fig1Tree.injOn_edgeMap_Icc_iff 2).mpr (by decide)
  have hXZ : Disjoint (fig1Subtree : Set fig1Tree.Point) Z := by
    rw [Set.disjoint_right]; rintro z hzZ hzX; rw [hZ] at hzZ; obtain ⟨t, ht, rfl⟩ := hzZ
    linarith [(fig1Tree_edgeMap_two_mem_fig1Subtree_iff ⟨by linarith [ht.1], ht.2.trans hb4⟩).mp
      hzX, ht.1]
  refine ⟨hXZ, ?_⟩
  have hpX : fig1Tree.edgeMap 2 2 ∈ fig1Subtree :=
    (fig1Tree_edgeMap_two_mem_fig1Subtree_iff ⟨by norm_num, by norm_num⟩).mpr le_rfl
  have hqZ : fig1Tree.edgeMap 2 a ∈ Z := by
    change fig1Tree.edgeMap 2 a ∈ (Z : Set fig1Tree.Point); rw [hZ]; exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hseg : Metric.metricSegment fig1Tree.Point
      (fig1Tree.edgeMap 2 2) (fig1Tree.edgeMap 2 a) = fig1Tree.edgeMap 2 '' Set.Icc 2 a :=
    metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (by norm_num) ha2.le (by rw [hlen2]; linarith)
  have hPX : Metric.metricSegment fig1Tree.Point
      (fig1Tree.edgeMap 2 2) (fig1Tree.edgeMap 2 a) ∩ (fig1Subtree : Set fig1Tree.Point) =
      {fig1Tree.edgeMap 2 2} := by
    rw [hseg]; ext z; refine ⟨fun ⟨⟨t, ht, htz⟩, hzX⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← htz] at hzX ⊢
      have ht_le := (fig1Tree_edgeMap_two_mem_fig1Subtree_iff
        ⟨by linarith [ht.1], ht.2.trans (hab.trans hb4)⟩).mp hzX
      rw [le_antisymm ht_le ht.1, Set.mem_singleton_iff]
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨⟨2, ⟨le_rfl, ha2.le⟩, rfl⟩, hpX⟩
  have hPZ : Metric.metricSegment fig1Tree.Point
      (fig1Tree.edgeMap 2 2) (fig1Tree.edgeMap 2 a) ∩ (Z : Set fig1Tree.Point) =
      {fig1Tree.edgeMap 2 a} := by
    rw [hseg, hZ]; ext z; refine ⟨fun ⟨⟨u, hu, huz⟩, ⟨v, hv, hvz⟩⟩ ↦ ?_, fun h ↦ ?_⟩
    · have huv := hinj ⟨by linarith [hu.1], hu.2.trans (hab.trans hb4)⟩
        ⟨by linarith [hv.1], hv.2.trans hb4⟩ (huz.trans hvz.symm)
      rw [← huz, le_antisymm hu.2 (huv ▸ hv.1), Set.mem_singleton_iff]
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨⟨a, ⟨ha2.le, le_rfl⟩, rfl⟩, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  exact (Subtree.eq_bridgeEndpoints_of_inter_eq hXZ hpX hqZ hPX hPZ).symm

/-- Concrete positive nontrivial witness on `fig1Tree`: `fig1Subtree` (length `7`) and the
disjoint subtree `Z` covering `[3, 4]` on edge `2` (length `1`, containing vertex `3`) have gap
distance `1`, crawling distance `5`, and non-empty open bridge `(2, 3)` on edge `2` covered
non-vacuously by `Y ∪ fig1Subtree.bridge Y ∪ Y.bridge Z` for `Y = [9 / 4, 11 / 4]` on edge `2`. -/
theorem fig1Subtree_metric_bridge_witness :
    let Y : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 (9 / 4))
      (fig1Tree.edgeMap 2 (11 / 4))
    let Z : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 3) (fig1Tree.edgeMap 2 4)
    ∃ hXZ : Disjoint (fig1Subtree : Set fig1Tree.Point) Z,
      Nontrivial (Z : Set fig1Tree.Point) ∧
      (Point.vertex 3 : fig1Tree.Point) ∈ Z ∧
      Z.len = 1 ∧
      fig1Subtree.bridgeEndpoints Z hXZ = (fig1Tree.edgeMap 2 2, fig1Tree.edgeMap 2 3) ∧
      fig1Subtree.gapDist Z = 1 ∧
      dist fig1Subtree Z = 5 ∧
      fig1Tree.edgeMap 2 (5 / 2) ∈ fig1Subtree.bridge Z \
        {(fig1Subtree.bridgeEndpoints Z hXZ).1, (fig1Subtree.bridgeEndpoints Z hXZ).2} ∧
      fig1Tree.edgeMap 2 (17 / 8) ∈
        fig1Subtree.bridge Y \ ((Y : Set fig1Tree.Point) ∪ Y.bridge Z) ∧
      fig1Tree.edgeMap 2 (5 / 2) ∈ Y ∧
      fig1Tree.edgeMap 2 (23 / 8) ∈
        Y.bridge Z \ ((Y : Set fig1Tree.Point) ∪ fig1Subtree.bridge Y) ∧
      fig1Subtree.bridge Z \
        {(fig1Subtree.bridgeEndpoints Z hXZ).1, (fig1Subtree.bridgeEndpoints Z hXZ).2} ⊆
        (Y : Set fig1Tree.Point) ∪ fig1Subtree.bridge Y ∪ Y.bridge Z := by
  let Y : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 (9 / 4))
    (fig1Tree.edgeMap 2 (11 / 4))
  let Z : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 3) (fig1Tree.edgeMap 2 4)
  have hlen2 : fig1Tree.edgeLen 2 = 4 := rfl
  have htgt2 : fig1Tree.tgt 2 = 3 := rfl
  have hinj : Set.InjOn (fig1Tree.edgeMap 2) (Set.Icc 0 4) := by
    rw [← hlen2]; exact (fig1Tree.injOn_edgeMap_Icc_iff 2).mpr (by decide)
  have hY_coe : (Y : Set fig1Tree.Point) = fig1Tree.edgeMap 2 '' Set.Icc (9 / 4) (11 / 4) := by
    rw [Subtree.coe_segment]
    exact metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (by norm_num) (by norm_num)
      (by rw [hlen2]; norm_num)
  have hZ_coe : (Z : Set fig1Tree.Point) = fig1Tree.edgeMap 2 '' Set.Icc 3 4 := by
    rw [Subtree.coe_segment]
    exact metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (by norm_num) (by norm_num) (by rw [hlen2])
  obtain ⟨hXZ, hbe_XZ⟩ := fig1_edgeMap_two_bridgeEndpoints
    (Z := Z) (by norm_num) (by norm_num) le_rfl hZ_coe
  obtain ⟨hXY, hbe_XY⟩ := fig1_edgeMap_two_bridgeEndpoints
    (Z := Y) (by norm_num) (by norm_num) (by norm_num) hY_coe
  have hYZ : Disjoint (Y : Set fig1Tree.Point) Z := by
    rw [Set.disjoint_left, hY_coe, hZ_coe]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    linarith [hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], hv.2⟩ huv.symm,
      hu.2, hv.1]
  have hbe_YZ : Y.bridgeEndpoints Z hYZ =
      (fig1Tree.edgeMap 2 (11 / 4), fig1Tree.edgeMap 2 3) := by
    have hpY : fig1Tree.edgeMap 2 (11 / 4) ∈ Y := by
      change fig1Tree.edgeMap 2 (11 / 4) ∈ (Y : Set fig1Tree.Point)
      rw [hY_coe]; exact ⟨11 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hqZ : fig1Tree.edgeMap 2 3 ∈ Z := by
      change fig1Tree.edgeMap 2 3 ∈ (Z : Set fig1Tree.Point)
      rw [hZ_coe]; exact ⟨3, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hseg := metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (a := 11 / 4) (b := 3)
      (by norm_num) (by norm_num) (by rw [hlen2]; norm_num)
    have hPY : Metric.metricSegment fig1Tree.Point
        (fig1Tree.edgeMap 2 (11 / 4)) (fig1Tree.edgeMap 2 3) ∩ (Y : Set fig1Tree.Point) =
        {fig1Tree.edgeMap 2 (11 / 4)} := by
      rw [hseg, hY_coe]; ext z; refine ⟨fun ⟨⟨u, hu, huz⟩, ⟨v, hv, hvz⟩⟩ ↦ ?_, fun h ↦ ?_⟩
      · have heq := hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩
          ⟨by linarith [hv.1], by linarith [hv.2]⟩ (huz.trans hvz.symm)
        rw [← huz, le_antisymm (heq ▸ hv.2) hu.1, Set.mem_singleton_iff]
      · rw [Set.mem_singleton_iff.mp h]
        exact ⟨⟨11 / 4, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨11 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩⟩
    have hPZ : Metric.metricSegment fig1Tree.Point
        (fig1Tree.edgeMap 2 (11 / 4)) (fig1Tree.edgeMap 2 3) ∩ (Z : Set fig1Tree.Point) =
        {fig1Tree.edgeMap 2 3} := by
      rw [hseg, hZ_coe]; ext z; refine ⟨fun ⟨⟨u, hu, huz⟩, ⟨v, hv, hvz⟩⟩ ↦ ?_, fun h ↦ ?_⟩
      · have heq := hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩
          ⟨by linarith [hv.1], hv.2⟩ (huz.trans hvz.symm)
        rw [← huz, le_antisymm hu.2 (heq ▸ hv.1), Set.mem_singleton_iff]
      · rw [Set.mem_singleton_iff.mp h]
        exact ⟨⟨3, ⟨by norm_num, le_rfl⟩, rfl⟩, ⟨3, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
    exact (Subtree.eq_bridgeEndpoints_of_inter_eq hYZ hpY hqZ hPY hPZ).symm
  have hZ_len : Z.len = 1 := by
    rw [Subtree.len_def, hZ_coe, lengthMeasure_real_edgeMap_image_Icc fig1Tree 2
      (by norm_num) (by norm_num) (by rw [hlen2])]; norm_num
  have hgap : fig1Subtree.gapDist Z = 1 := by
    rw [Subtree.gapDist_eq_dist_bridgeEndpoints hXZ, hbe_XZ,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ⟨by norm_num, by rw [hlen2]; norm_num⟩
        ⟨by norm_num, by rw [hlen2]; norm_num⟩]; norm_num
  have hdist : dist fig1Subtree Z = 5 := by
    have hdisj_sd : (fig1Subtree : Set fig1Tree.Point) ∆ Z =
        (fig1Subtree : Set fig1Tree.Point) ∪ Z := by
      ext z; simp only [mem_symmDiff, mem_union]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
        fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, Set.disjoint_left.mp hXZ h1⟩)
          (fun h2 ↦ Or.inr ⟨h2, Set.disjoint_right.mp hXZ h2⟩)⟩
    rw [Subtree.dist_eq_crawlingDist, crawlingDist_eq, hdisj_sd,
      lengthMeasure_real_disjoint_union _ _ Z.measurableSet_carrier hXZ,
      ← Subtree.len_def, ← Subtree.len_def, fig1Subtree_len, hZ_len, hgap]; norm_num
  have hbr_XZ : fig1Subtree.bridge Z = fig1Tree.edgeMap 2 '' Set.Icc 2 3 := by
    rw [Subtree.bridge_of_disjoint hXZ, hbe_XZ]
    exact metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (by norm_num) (by norm_num)
      (by rw [hlen2]; norm_num)
  have hbr_XY : fig1Subtree.bridge Y = fig1Tree.edgeMap 2 '' Set.Icc 2 (9 / 4) := by
    rw [Subtree.bridge_of_disjoint hXY, hbe_XY]
    exact metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (by norm_num) (by norm_num)
      (by rw [hlen2]; norm_num)
  have hbr_YZ : Y.bridge Z = fig1Tree.edgeMap 2 '' Set.Icc (11 / 4) 3 := by
    rw [Subtree.bridge_of_disjoint hYZ, hbe_YZ]
    exact metricSegment_edgeMap_eq_image_Icc fig1Tree 2 (by norm_num) (by norm_num)
      (by rw [hlen2]; norm_num)
  refine ⟨hXZ, ?_, ?_, hZ_len, hbe_XZ, hgap, hdist, ?_, ?_, ?_, ?_,
    Subtree.bridge_covering fig1Subtree Y Z hXZ⟩
  · refine ⟨⟨fig1Tree.edgeMap 2 3, by rw [hZ_coe]; exact ⟨3, ⟨le_rfl, by norm_num⟩, rfl⟩⟩,
      ⟨fig1Tree.edgeMap 2 4, by rw [hZ_coe]; exact ⟨4, ⟨by norm_num, le_rfl⟩, rfl⟩⟩, fun h ↦ ?_⟩
    have heq := hinj ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (congrArg Subtype.val h)
    norm_num at heq
  · change (Point.vertex 3 : fig1Tree.Point) ∈ (Z : Set fig1Tree.Point)
    rw [hZ_coe, ← htgt2, ← hlen2, ← fig1Tree.edgeMap_edgeLen 2]
    exact ⟨4, ⟨by norm_num, le_rfl⟩, rfl⟩
  · refine ⟨by rw [hbr_XZ]; exact ⟨5 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
    rw [hbe_XZ]; rintro (h | h) <;>
      { have := hinj ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h; norm_num at this }
  · refine ⟨by rw [hbr_XY]; exact ⟨17 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
    rintro (hY | hYZ_mem)
    · rw [hY_coe] at hY; obtain ⟨u, hu, hu_eq⟩ := hY
      linarith [hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu_eq,
        hu.1]
    · rw [hbr_YZ] at hYZ_mem; obtain ⟨u, hu, hu_eq⟩ := hYZ_mem
      linarith [hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu_eq,
        hu.1]
  · change fig1Tree.edgeMap 2 (5 / 2) ∈ (Y : Set fig1Tree.Point)
    rw [hY_coe]; exact ⟨5 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  · refine ⟨by rw [hbr_YZ]; exact ⟨23 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
    rintro (hY | hXY_mem)
    · rw [hY_coe] at hY; obtain ⟨u, hu, hu_eq⟩ := hY
      linarith [hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu_eq,
        hu.2]
    · rw [hbr_XY] at hXY_mem; obtain ⟨u, hu, hu_eq⟩ := hXY_mem
      linarith [hinj ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu_eq,
        hu.2]

end Fig1Witness

end Papers.arxiv_2610_24448
