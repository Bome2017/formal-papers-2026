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

public import Papers.arxiv_2610_24448.Metric

/-!
# Geodesics Among Subtrees of Fixed Length

This module formalizes Section 4 of Tran, Quang, Tam, and Nguyen (arXiv:2610.24448v1),
constructing constant-speed geodesics inside the fixed-length subspace
`Papers.arxiv_2610_24448.SubtreeOfLen G L` for `0 < L` via synchronized tubular growth and
shrinkage inside the join `X ⊔ Y`:

1. **Fixed-length metric identities**: `SubtreeOfLen.lengthMeasure_real_sdiff_eq`,
   `SubtreeOfLen.dist_eq_sdiff_add_gapDist`, and `SubtreeOfLen.sup_len_sub_eq_dist`.
2. **Tubular subtrees inside the join**: `Subtree.growInSup` (representing
   $G(r) = \{z \in X \vee Y : d_T(z, X) \le r\}$ and $S(s)$ by swapping `X` and `Y`), together
   with monotonicity, boundary identifications, and the `infDist_le_sup_len` radius bound.
3. **Radius selection, simultaneous positions, and geodesic theorem**: `crawlGrowRadius`,
   `crawlShrinkRadius`, `crawlPosition`, `simultaneousCrawl`,
   `simultaneousCrawl_isGeodesicSegment`, and `simultaneousCrawl_spec`.
4. **Geodesic space theorem**: `nonempty_subtreeOfLen`, `instIsGeodesicSpaceSubtreeOfLen`, and
   `subtreeOfLen_nonempty_and_isGeodesicSpace`.
5. **Concrete branching witness on `fig1Tree`**: `fig1_geodesic_length_two_witness`.

## Main declarations

- `Papers.arxiv_2610_24448.SubtreeOfLen.lengthMeasure_real_sdiff_eq`,
  `Papers.arxiv_2610_24448.SubtreeOfLen.dist_eq_sdiff_add_gapDist`,
  `Papers.arxiv_2610_24448.SubtreeOfLen.sup_len_sub_eq_dist`
- `Papers.arxiv_2610_24448.Subtree.growInSup`, `Papers.arxiv_2610_24448.Subtree.growInSup_def`,
  `Papers.arxiv_2610_24448.Subtree.coe_growInSup`,
  `Papers.arxiv_2610_24448.Subtree.mem_growInSup_iff`,
  `Papers.arxiv_2610_24448.Subtree.le_growInSup`,
  `Papers.arxiv_2610_24448.Subtree.growInSup_le_sup`,
  `Papers.arxiv_2610_24448.Subtree.growInSup_mono`,
  `Papers.arxiv_2610_24448.Subtree.growInSup_zero`,
  `Papers.arxiv_2610_24448.Subtree.infDist_le_sup_len`,
  `Papers.arxiv_2610_24448.Subtree.growInSup_eq_sup_of_sup_len_le`
- `Papers.arxiv_2610_24448.crawlGrowRadius`, `Papers.arxiv_2610_24448.crawlGrowRadius_def`,
  `Papers.arxiv_2610_24448.crawlGrowRadius_zero`,
  `Papers.arxiv_2610_24448.crawlGrowRadius_monotoneOn`,
  `Papers.arxiv_2610_24448.crawlGrowRadius_spec`,
  `Papers.arxiv_2610_24448.crawlShrinkRadius`, `Papers.arxiv_2610_24448.crawlShrinkRadius_def`,
  `Papers.arxiv_2610_24448.crawlShrinkRadius_dist`,
  `Papers.arxiv_2610_24448.crawlShrinkRadius_antitoneOn`,
  `Papers.arxiv_2610_24448.crawlShrinkRadius_spec`,
  `Papers.arxiv_2610_24448.crawlPosition`, `Papers.arxiv_2610_24448.crawlPosition_def`,
  `Papers.arxiv_2610_24448.coe_crawlPosition`, `Papers.arxiv_2610_24448.crawlPosition_zero`,
  `Papers.arxiv_2610_24448.crawlPosition_dist`, `Papers.arxiv_2610_24448.dist_crawlPosition_le`,
  `Papers.arxiv_2610_24448.simultaneousCrawl`, `Papers.arxiv_2610_24448.simultaneousCrawl_def`,
  `Papers.arxiv_2610_24448.simultaneousCrawl_zero`,
  `Papers.arxiv_2610_24448.simultaneousCrawl_one`,
  `Papers.arxiv_2610_24448.simultaneousCrawl_le_sup`,
  `Papers.arxiv_2610_24448.simultaneousCrawl_isGeodesicSegment`,
  `Papers.arxiv_2610_24448.simultaneousCrawl_spec`
- `Papers.arxiv_2610_24448.nonempty_subtreeOfLen`,
  `Papers.arxiv_2610_24448.instIsGeodesicSpaceSubtreeOfLen`,
  `Papers.arxiv_2610_24448.isGeodesicSpace_subtreeOfLen`,
  `Papers.arxiv_2610_24448.subtreeOfLen_nonempty_and_isGeodesicSpace`
- `Papers.arxiv_2610_24448.fig1_geodesic_length_two_witness`

## Source correspondence (arXiv:2610.24448v1)

- Section 4 (opening identities): `SubtreeOfLen.lengthMeasure_real_sdiff_eq`,
  `SubtreeOfLen.dist_eq_sdiff_add_gapDist`, `SubtreeOfLen.sup_len_sub_eq_dist`.
- Section 4 ($G(r)$, $S(s)$, $r(a)$, $s(a)$, $F_a$, $H$): `Subtree.growInSup`, `crawlGrowRadius`,
  `crawlShrinkRadius`, `crawlPosition`, `simultaneousCrawl`.
- Section 4, Theorem 4.1: `simultaneousCrawl_isGeodesicSegment`, `simultaneousCrawl_spec`.
- Section 4, Corollary 4.2: `nonempty_subtreeOfLen`, `instIsGeodesicSpaceSubtreeOfLen`,
  `isGeodesicSpace_subtreeOfLen`, `subtreeOfLen_nonempty_and_isGeodesicSpace`.
- Concrete branching witness (Figure 1, Theorem 4.1): `fig1_geodesic_length_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24448

open MetricGraph MeasureTheory Set
open scoped symmDiff

/-! ### 1. Fixed-Length Identities -/

section FixedLengthIdentities

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

private lemma lengthMeasure_real_disjoint_union {A B : Set G.Point}
    (hBm : MeasurableSet B) (hd : Disjoint A B) :
    G.lengthMeasure.real (A ∪ B) = G.lengthMeasure.real A + G.lengthMeasure.real B := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    measure_union hd hBm, ENNReal.toReal_add (G.lengthMeasure_ne_top A) (G.lengthMeasure_ne_top B)]

private lemma lengthMeasure_real_sdiff_add_inter (X Y : Subtree G) :
    X.len = G.lengthMeasure.real ((X : Set G.Point) \ Y) +
      G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
  have hsplit : (X : Set G.Point) = ((X : Set G.Point) \ Y) ∪ ((X : Set G.Point) ∩ Y) := by
    ext z; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  rw [Subtree.len_def]; conv_lhs => rw [hsplit]
  exact lengthMeasure_real_disjoint_union
    (X.measurableSet_carrier.inter Y.measurableSet_carrier)
    (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2)

private lemma lengthMeasure_real_symmDiff_eq_sdiff_add (X Y : Subtree G) :
    G.lengthMeasure.real ((X : Set G.Point) ∆ Y) =
      G.lengthMeasure.real ((X : Set G.Point) \ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) \ X) := by
  change G.lengthMeasure.real (((X : Set G.Point) \ Y) ∪ ((Y : Set G.Point) \ X)) = _
  exact lengthMeasure_real_disjoint_union (Y.measurableSet_carrier.diff X.measurableSet_carrier)
    disjoint_sdiff_sdiff

private lemma lengthMeasure_real_union_eq_sdiff_add (X Y : Subtree G) :
    G.lengthMeasure.real ((X : Set G.Point) ∪ Y) =
      G.lengthMeasure.real ((X : Set G.Point) \ Y) + Y.len := by
  have hsplit : (X : Set G.Point) ∪ Y = ((X : Set G.Point) \ Y) ∪ Y := by
    ext z; simp only [mem_union, mem_sdiff]; tauto
  rw [hsplit, Subtree.len_def]
  exact lengthMeasure_real_disjoint_union Y.measurableSet_carrier disjoint_sdiff_self_left

private lemma subtree_dist_eq_sup_len_sub_half_add (X Y : Subtree G) :
    dist X Y = (X ⊔ Y).len - (1 / 2 : ℝ) * (X.len + Y.len) := by
  have hX := lengthMeasure_real_sdiff_add_inter X Y
  have hY := lengthMeasure_real_sdiff_add_inter Y X
  have hsd := lengthMeasure_real_symmDiff_eq_sdiff_add X Y
  have hunion := lengthMeasure_real_union_eq_sdiff_add X Y
  rw [Set.inter_comm (Y : Set G.Point) X] at hY
  rw [Subtree.dist_eq_crawlingDist, crawlingDist_eq, Subtree.sup_len_eq]
  linarith

namespace SubtreeOfLen

/-- On `SubtreeOfLen G L`, the two relative complements `X \ Y` and `Y \ X` have equal length. -/
theorem lengthMeasure_real_sdiff_eq {L : ℝ} (X Y : SubtreeOfLen G L) :
    G.lengthMeasure.real ((X.1 : Set G.Point) \ Y.1) =
      G.lengthMeasure.real ((Y.1 : Set G.Point) \ X.1) := by
  have hX := lengthMeasure_real_sdiff_add_inter X.1 Y.1
  have hY := lengthMeasure_real_sdiff_add_inter Y.1 X.1
  rw [Set.inter_comm (Y.1 : Set G.Point) X.1] at hY
  linarith [X.2, Y.2]

/-- On `SubtreeOfLen G L`, `dist X Y = G.lengthMeasure.real (X \ Y) + X.1.gapDist Y.1`. -/
theorem dist_eq_sdiff_add_gapDist {L : ℝ} (X Y : SubtreeOfLen G L) :
    dist X Y = G.lengthMeasure.real ((X.1 : Set G.Point) \ Y.1) + X.1.gapDist Y.1 := by
  rw [Subtype.dist_eq, Subtree.dist_eq_crawlingDist, crawlingDist_eq,
    lengthMeasure_real_symmDiff_eq_sdiff_add, ← lengthMeasure_real_sdiff_eq X Y]
  ring

/-- On `SubtreeOfLen G L`, `(X.1 ⊔ Y.1).len - L = dist X Y`. -/
theorem sup_len_sub_eq_dist {L : ℝ} (X Y : SubtreeOfLen G L) :
    (X.1 ⊔ Y.1).len - L = dist X Y := by
  rw [Subtype.dist_eq, subtree_dist_eq_sup_len_sub_half_add, X.2, Y.2]
  ring

end SubtreeOfLen

end FixedLengthIdentities

/-! ### 2. Tubular Subtrees Inside the Join `X ⊔ Y` -/

namespace Subtree

section TubularGrow

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- Tubular subtree `G(r) = {z ∈ X ⊔ Y : d_T(z, X) ≤ r}` of radius `r ≥ 0` inside `X ⊔ Y`. -/
noncomputable def growInSup (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) : Subtree G where
  carrier :=
    ((X ⊔ Y : Subtree G) : Set G.Point) ∩ {z : G.Point | Metric.infDist z (X : Set G.Point) ≤ r}
  isClosed := (X ⊔ Y).isClosed_carrier.inter (G.isClosed_infDist_le (X : Set G.Point) r)
  isConnected := G.isConnected_inter_infDist_le X.isCompact_carrier X.isConnected_carrier
    (X ⊔ Y).isConnected_carrier.isPreconnected (le_sup_left : X ≤ X ⊔ Y) hr

/-- Definitional unfolding of `Subtree.growInSup`. -/
lemma growInSup_def (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) :
    ((growInSup X Y hr : Subtree G) : Set G.Point) =
      ((X ⊔ Y : Subtree G) : Set G.Point) ∩
        {z : G.Point | Metric.infDist z (X : Set G.Point) ≤ r} := rfl

@[simp, grind =]
lemma coe_growInSup (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) :
    ((growInSup X Y hr : Subtree G) : Set G.Point) =
      ((X ⊔ Y : Subtree G) : Set G.Point) ∩
        {z : G.Point | Metric.infDist z (X : Set G.Point) ≤ r} := rfl

@[simp, grind =]
lemma mem_growInSup_iff (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) (z : G.Point) :
    z ∈ growInSup X Y hr ↔ z ∈ X ⊔ Y ∧ Metric.infDist z (X : Set G.Point) ≤ r := Iff.rfl

/-- `X` is contained in `X.growInSup Y hr`. -/
theorem le_growInSup (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) : X ≤ growInSup X Y hr :=
  fun _ hz ↦ ⟨(le_sup_left : X ≤ X ⊔ Y) hz, by simpa [Metric.infDist_zero_of_mem hz] using hr⟩

/-- `X.growInSup Y hr` is contained in `X ⊔ Y`. -/
theorem growInSup_le_sup (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) : growInSup X Y hr ≤ X ⊔ Y :=
  fun _ hz ↦ hz.1

/-- Monotonicity of `Subtree.growInSup` in the radius `r`. -/
theorem growInSup_mono (X Y : Subtree G) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hle : r₁ ≤ r₂) : growInSup X Y hr₁ ≤ growInSup X Y hr₂ :=
  fun _ ⟨hz, hdist⟩ ↦ ⟨hz, hdist.trans hle⟩

/-- At radius `0`, `X.growInSup Y le_rfl` coincides with `X`. -/
@[simp]
theorem growInSup_zero (X Y : Subtree G) : growInSup X Y le_rfl = X := by
  refine le_antisymm ?_ (le_growInSup X Y le_rfl)
  intro z ⟨_, hdist⟩
  obtain ⟨x, hx, hzx⟩ := X.isCompact_carrier.exists_infDist_eq_dist X.nonempty_carrier z
  have h0 : dist z x = 0 := le_antisymm (hzx ▸ hdist) dist_nonneg
  exact (dist_eq_zero.mp h0).symm ▸ hx

/-- At any radius `r ≥ 0` equal to `0`, `X.growInSup Y hr = X`. -/
theorem growInSup_eq_left_of_eq_zero (X Y : Subtree G) {r : ℝ} (hr : 0 ≤ r) (hr0 : r = 0) :
    growInSup X Y hr = X := by
  subst hr0; exact growInSup_zero X Y

/-- Every point of `X ⊔ Y` lies within distance `(X ⊔ Y).len` of `X`. -/
theorem infDist_le_sup_len (X Y : Subtree G) {z : G.Point} (hz : z ∈ X ⊔ Y) :
    Metric.infDist z (X : Set G.Point) ≤ (X ⊔ Y).len := by
  obtain ⟨x, hx⟩ := X.nonempty_carrier
  have hx_sup : x ∈ ((X ⊔ Y : Subtree G) : Set G.Point) := (le_sup_left : X ≤ X ⊔ Y) hx
  have hseg : Metric.metricSegment G.Point z x ⊆ ((X ⊔ Y : Subtree G) : Set G.Point) :=
    (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (X ⊔ Y).isGeodesicallyConvex_carrier) z hz x hx_sup
  calc Metric.infDist z (X : Set G.Point)
      ≤ dist z x := Metric.infDist_le_dist_of_mem hx
    _ = G.lengthMeasure.real (Metric.metricSegment G.Point z x) :=
        (G.lengthMeasure_real_metricSegment z x).symm
    _ ≤ (X ⊔ Y).len := by
        rw [Subtree.len_def]
        exact measureReal_mono hseg (G.lengthMeasure_ne_top _)

/-- Once the radius reaches `(X ⊔ Y).len`, `X.growInSup Y _` fills all of `X ⊔ Y`. -/
theorem growInSup_eq_sup_of_sup_len_le (X Y : Subtree G) {r : ℝ} (hr : (X ⊔ Y).len ≤ r) :
    growInSup X Y ((X ⊔ Y).len_nonneg.trans hr) = X ⊔ Y :=
  le_antisymm (growInSup_le_sup X Y _) fun _ hz ↦ ⟨hz, (infDist_le_sup_len X Y hz).trans hr⟩

end TubularGrow

end Subtree

/-! ### 3. Radius Selection, Simultaneous Positions, and Geodesic Theorem -/

section SimultaneousCrawl

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- Existence of a monotone radius schedule `r(a)` on `[0, dist X Y]` with `r(0) = 0` and
`μ(G(r(a))) = L + a`. -/
theorem exists_monotone_crawl_radius {L : ℝ} (X Y : SubtreeOfLen G L) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ MonotoneOn r (Set.Icc 0 (dist X Y)) ∧
      ∀ a ∈ Set.Icc 0 (dist X Y), r a ∈ Set.Icc 0 (X.1 ⊔ Y.1).len ∧
        G.lengthMeasure.real (((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) ∩
          {z : G.Point | Metric.infDist z (X.1 : Set G.Point) ≤ r a}) = L + a := by
  let Z : Set G.Point := ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point)
  let R : ℝ := (X.1 ⊔ Y.1).len
  let φ : ℝ → ℝ := fun r ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z (X.1 : Set G.Point) ≤ r})
  have hcont : ContinuousOn φ (Set.Icc 0 R) :=
    (G.continuousOn_lengthMeasure_real_inter_infDist_le
      X.1.isCompact_carrier X.1.isConnected_carrier Z).mono Set.Icc_subset_Ici_self
  have hmono : MonotoneOn φ (Set.Icc 0 R) :=
    (G.monotoneOn_lengthMeasure_real_inter_infDist_le (X.1 : Set G.Point) Z).mono
      Set.Icc_subset_Ici_self
  have h0 : φ 0 = L := by
    have hgr : (Subtree.growInSup X.1 Y.1 le_rfl).len = L := by rw [Subtree.growInSup_zero, X.2]
    rwa [Subtree.len_def, Subtree.coe_growInSup] at hgr
  have hR_eq : φ R = L + dist X Y := by
    have hgr : (Subtree.growInSup X.1 Y.1 (X.1 ⊔ Y.1).len_nonneg).len = L + dist X Y := by
      rw [Subtree.growInSup_eq_sup_of_sup_len_le X.1 Y.1 le_rfl]
      linarith [SubtreeOfLen.sup_len_sub_eq_dist X Y]
    rwa [Subtree.len_def, Subtree.coe_growInSup] at hgr
  exact exists_monotone_rightInverse_Icc (X.1 ⊔ Y.1).len_nonneg dist_nonneg hcont hmono h0 hR_eq

/-- Existence of an antitone radius schedule `s(a)` on `[0, dist X Y]` with `s(dist X Y) = 0` and
`μ(S(s(a))) = L + dist X Y - a`. -/
theorem exists_antitone_crawl_radius {L : ℝ} (X Y : SubtreeOfLen G L) :
    ∃ s : ℝ → ℝ, s (dist X Y) = 0 ∧ AntitoneOn s (Set.Icc 0 (dist X Y)) ∧
      ∀ a ∈ Set.Icc 0 (dist X Y), s a ∈ Set.Icc 0 (X.1 ⊔ Y.1).len ∧
        G.lengthMeasure.real (((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) ∩
          {z : G.Point | Metric.infDist z (Y.1 : Set G.Point) ≤ s a}) = L + dist X Y - a := by
  let Z : Set G.Point := ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point)
  let R : ℝ := (X.1 ⊔ Y.1).len
  let ψ : ℝ → ℝ := fun s ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z (Y.1 : Set G.Point) ≤ s})
  have hcont : ContinuousOn ψ (Set.Icc 0 R) :=
    (G.continuousOn_lengthMeasure_real_inter_infDist_le
      Y.1.isCompact_carrier Y.1.isConnected_carrier Z).mono Set.Icc_subset_Ici_self
  have hmono : MonotoneOn ψ (Set.Icc 0 R) :=
    (G.monotoneOn_lengthMeasure_real_inter_infDist_le (Y.1 : Set G.Point) Z).mono
      Set.Icc_subset_Ici_self
  have h0 : ψ 0 = L := by
    have hgr : (Subtree.growInSup Y.1 X.1 le_rfl).len = L := by rw [Subtree.growInSup_zero, Y.2]
    rwa [Subtree.len_def, Subtree.coe_growInSup, sup_comm Y.1 X.1] at hgr
  have hR_eq : ψ R = L + dist X Y := by
    have hsup : (Y.1 ⊔ X.1).len ≤ R := by rw [sup_comm]
    have hgr := Subtree.growInSup_eq_sup_of_sup_len_le Y.1 X.1 hsup
    have hgr_len :
        (Subtree.growInSup Y.1 X.1 ((Y.1 ⊔ X.1).len_nonneg.trans hsup)).len = L + dist X Y := by
      rw [hgr, sup_comm]; linarith [SubtreeOfLen.sup_len_sub_eq_dist X Y]
    rwa [Subtree.len_def, Subtree.coe_growInSup, sup_comm Y.1 X.1] at hgr_len
  exact exists_antitone_rightInverse_Icc (X.1 ⊔ Y.1).len_nonneg dist_nonneg hcont hmono h0 hR_eq

/-- Monotone growth radius `r(a)` for `X, Y : SubtreeOfLen G L` (`a ∈ [0, dist X Y]`). -/
noncomputable def crawlGrowRadius {L : ℝ} (X Y : SubtreeOfLen G L) : ℝ → ℝ :=
  (exists_monotone_crawl_radius X Y).choose

lemma crawlGrowRadius_def {L : ℝ} (X Y : SubtreeOfLen G L) :
    crawlGrowRadius X Y = (exists_monotone_crawl_radius X Y).choose := rfl

/-- Antitone shrinkage radius `s(a)` for `X, Y : SubtreeOfLen G L` (`a ∈ [0, dist X Y]`). -/
noncomputable def crawlShrinkRadius {L : ℝ} (X Y : SubtreeOfLen G L) : ℝ → ℝ :=
  (exists_antitone_crawl_radius X Y).choose

lemma crawlShrinkRadius_def {L : ℝ} (X Y : SubtreeOfLen G L) :
    crawlShrinkRadius X Y = (exists_antitone_crawl_radius X Y).choose := rfl

@[simp]
lemma crawlGrowRadius_zero {L : ℝ} (X Y : SubtreeOfLen G L) :
    crawlGrowRadius X Y 0 = 0 :=
  (exists_monotone_crawl_radius X Y).choose_spec.1

/-- `crawlGrowRadius X Y` is monotone on `[0, dist X Y]`. -/
lemma crawlGrowRadius_monotoneOn {L : ℝ} (X Y : SubtreeOfLen G L) :
    MonotoneOn (crawlGrowRadius X Y) (Set.Icc 0 (dist X Y)) :=
  (exists_monotone_crawl_radius X Y).choose_spec.2.1

/-- Range and length specification for `crawlGrowRadius X Y a` (`a ∈ [0, dist X Y]`). -/
lemma crawlGrowRadius_spec {L : ℝ} (X Y : SubtreeOfLen G L) {a : ℝ}
    (ha : a ∈ Set.Icc 0 (dist X Y)) :
    crawlGrowRadius X Y a ∈ Set.Icc 0 (X.1 ⊔ Y.1).len ∧
      G.lengthMeasure.real (((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) ∩
        {z : G.Point | Metric.infDist z (X.1 : Set G.Point) ≤ crawlGrowRadius X Y a}) = L + a :=
  (exists_monotone_crawl_radius X Y).choose_spec.2.2 a ha

@[simp]
lemma crawlShrinkRadius_dist {L : ℝ} (X Y : SubtreeOfLen G L) :
    crawlShrinkRadius X Y (dist X Y) = 0 :=
  (exists_antitone_crawl_radius X Y).choose_spec.1

/-- `crawlShrinkRadius X Y` is antitone on `[0, dist X Y]`. -/
lemma crawlShrinkRadius_antitoneOn {L : ℝ} (X Y : SubtreeOfLen G L) :
    AntitoneOn (crawlShrinkRadius X Y) (Set.Icc 0 (dist X Y)) :=
  (exists_antitone_crawl_radius X Y).choose_spec.2.1

/-- Range and length specification for `crawlShrinkRadius X Y a` (`a ∈ [0, dist X Y]`). -/
lemma crawlShrinkRadius_spec {L : ℝ} (X Y : SubtreeOfLen G L) {a : ℝ}
    (ha : a ∈ Set.Icc 0 (dist X Y)) :
    crawlShrinkRadius X Y a ∈ Set.Icc 0 (X.1 ⊔ Y.1).len ∧
      G.lengthMeasure.real (((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) ∩
        {z : G.Point | Metric.infDist z (Y.1 : Set G.Point) ≤ crawlShrinkRadius X Y a}) =
        L + dist X Y - a :=
  (exists_antitone_crawl_radius X Y).choose_spec.2.2 a ha

private lemma infDist_eq_bridge_endpoints_of_mem_bridge {X Y : Subtree G}
    (hXY : Disjoint (X : Set G.Point) Y) {w : G.Point}
    (hw : w ∈ Metric.metricSegment G.Point (X.bridgeEndpoints Y hXY).1
      (X.bridgeEndpoints Y hXY).2) :
    Metric.infDist w (X : Set G.Point) = dist (X.bridgeEndpoints Y hXY).1 w ∧
      Metric.infDist w (Y : Set G.Point) = dist w (X.bridgeEndpoints Y hXY).2 := by
  let p := (X.bridgeEndpoints Y hXY).1
  let q := (X.bridgeEndpoints Y hXY).2
  have hpX : p ∈ (X : Set G.Point) := X.bridgeEndpoints_fst_mem Y hXY
  have hqY : q ∈ (Y : Set G.Point) := X.bridgeEndpoints_snd_mem Y hXY
  have hsub : ∀ x ∈ (X : Set G.Point), ∀ y ∈ (Y : Set G.Point),
      Metric.metricSegment G.Point p q ⊆ Metric.metricSegment G.Point x y := fun x hx y hy ↦
    Metric.IsRealTree.metricSegment_bridgeEndpoints_subset
      X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY hx hy
  have hwpq := Metric.mem_metricSegment_iff.mp hw
  refine ⟨le_antisymm ((Metric.infDist_le_dist_of_mem hpX).trans_eq (dist_comm w p))
      ((Metric.le_infDist X.nonempty_carrier).2 fun x hx ↦ ?_),
    le_antisymm (Metric.infDist_le_dist_of_mem hqY)
      ((Metric.le_infDist Y.nonempty_carrier).2 fun y hy ↦ ?_)⟩
  · have hpx :=
      Metric.mem_metricSegment_iff.mp (hsub x hx q hqY (Metric.left_mem_metricSegment p q))
    have hwx := Metric.mem_metricSegment_iff.mp (hsub x hx q hqY hw)
    rw [dist_comm w x]
    linarith [dist_nonneg (x := x) (y := p)]
  · have hqy :=
      Metric.mem_metricSegment_iff.mp (hsub p hpX y hy (Metric.right_mem_metricSegment p q))
    have hwy := Metric.mem_metricSegment_iff.mp (hsub p hpX y hy hw)
    linarith [dist_nonneg (x := q) (y := y)]

private lemma metricSegment_subset_of_mem_bridge {a b c : G.Point}
    (hc : c ∈ Metric.metricSegment G.Point a b) :
    Metric.metricSegment G.Point a c ⊆ Metric.metricSegment G.Point a b := by
  intro w hw
  rw [Metric.mem_metricSegment_iff] at hw hc ⊢
  linarith [dist_triangle a w b, dist_triangle w c b]

private lemma removed_len_eq {L : ℝ} (X Y : SubtreeOfLen G L) {a : ℝ}
    (ha : a ∈ Set.Icc 0 (dist X Y)) (hs : 0 ≤ crawlShrinkRadius X Y a) :
    G.lengthMeasure.real
        (((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \
          (Subtree.growInSup Y.1 X.1 hs : Set G.Point)) = a := by
  let Sa := Subtree.growInSup Y.1 X.1 hs
  let Ra : Set G.Point := ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \ Sa
  have hSa_sub : (Sa : Set G.Point) ⊆ ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) := by
    intro z hz; dsimp only [Sa] at hz
    rw [Subtree.coe_growInSup, sup_comm] at hz
    exact hz.1
  have hRa_meas : MeasurableSet Ra :=
    (X.1 ⊔ Y.1).measurableSet_carrier.diff Sa.measurableSet_carrier
  have hZ_sum : (X.1 ⊔ Y.1).len = Sa.len + G.lengthMeasure.real Ra := by
    rw [Subtree.len_def]; conv_lhs => rw [(Set.union_sdiff_cancel hSa_sub).symm]
    rw [Subtree.len_def]
    exact lengthMeasure_real_disjoint_union hRa_meas disjoint_sdiff_self_right
  have hSa_len : Sa.len = L + dist X Y - a := by
    dsimp only [Sa]; rw [Subtree.len_def, Subtree.coe_growInSup, sup_comm]
    exact (crawlShrinkRadius_spec X Y ha).2
  linarith [SubtreeOfLen.sup_len_sub_eq_dist X Y]

/-- Nothing is removed before it is reached: `R_a ⊆ G_a` for `a ∈ [0, dist X Y]`. -/
theorem sdiff_shrink_subset_grow {L : ℝ} (X Y : SubtreeOfLen G L) {a : ℝ}
    (ha : a ∈ Set.Icc 0 (dist X Y))
    (hr : 0 ≤ crawlGrowRadius X Y a) (hs : 0 ≤ crawlShrinkRadius X Y a) :
    ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \ (Subtree.growInSup Y.1 X.1 hs : Set G.Point) ⊆
      (Subtree.growInSup X.1 Y.1 hr : Set G.Point) := by
  intro x ⟨hxZ, hxS⟩
  have hx_infY : crawlShrinkRadius X Y a < Metric.infDist x (Y.1 : Set G.Point) := by
    by_contra hle
    exact hxS ⟨by rw [sup_comm]; exact hxZ, not_lt.mp hle⟩
  have hxY : x ∉ (Y.1 : Set G.Point) := fun hxY ↦ by
    rw [Metric.infDist_zero_of_mem hxY] at hx_infY
    linarith
  have hx_cases := hxZ
  rw [Subtree.coe_sup] at hx_cases
  rcases hx_cases with (hxX | hxB) | hxY'
  · exact Subtree.le_growInSup X.1 Y.1 hr hxX
  · have hXY : Disjoint (X.1 : Set G.Point) Y.1 := by
      by_contra hnot
      rw [Subtree.bridge_of_not_disjoint hnot] at hxB
      exact hxB
    let p := (X.1.bridgeEndpoints Y.1 hXY).1
    let q := (X.1.bridgeEndpoints Y.1 hXY).2
    rw [Subtree.bridge_of_disjoint hXY] at hxB
    have hpx_sub : Metric.metricSegment G.Point p x ⊆
        ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \
          (Subtree.growInSup Y.1 X.1 hs : Set G.Point) := by
      intro w hw
      have hwB : w ∈ Metric.metricSegment G.Point p q := metricSegment_subset_of_mem_bridge hxB hw
      have hwZ : w ∈ ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) := by
        rw [Subtree.coe_sup, Subtree.bridge_of_disjoint hXY]
        exact Or.inl (Or.inr hwB)
      refine ⟨hwZ, fun hwS ↦ ?_⟩
      have hw_infY : Metric.infDist w (Y.1 : Set G.Point) = dist w q :=
        (infDist_eq_bridge_endpoints_of_mem_bridge hXY hwB).2
      have hx_infY_eq : Metric.infDist x (Y.1 : Set G.Point) = dist x q :=
        (infDist_eq_bridge_endpoints_of_mem_bridge hXY hxB).2
      have hwx := Metric.mem_metricSegment_iff.mp hw
      have hxp := Metric.mem_metricSegment_iff.mp hxB
      have hwp := Metric.mem_metricSegment_iff.mp hwB
      have hle_dist : dist x q ≤ dist w q := by linarith [dist_nonneg (x := w) (y := x)]
      have hwS_le : Metric.infDist w (Y.1 : Set G.Point) ≤ crawlShrinkRadius X Y a := hwS.2
      linarith
    have hRa_len := removed_len_eq X Y ha hs
    have hpx_le_a : dist p x ≤ a := by
      rw [← G.lengthMeasure_real_metricSegment p x, ← hRa_len]
      exact measureReal_mono hpx_sub (G.lengthMeasure_ne_top _)
    by_contra hxG
    have hx_infX_gt : crawlGrowRadius X Y a < Metric.infDist x (X.1 : Set G.Point) := by
      by_contra hle
      exact hxG ⟨hxZ, not_lt.mp hle⟩
    have hx_infX_eq : Metric.infDist x (X.1 : Set G.Point) = dist p x :=
      (infDist_eq_bridge_endpoints_of_mem_bridge hXY hxB).1
    have hxq_pos : 0 < dist x q := dist_pos.mpr fun h ↦ hxY (h ▸ X.1.bridgeEndpoints_snd_mem Y hXY)
    have hr_lt : crawlGrowRadius X Y a < dist p q := by
      have hxp := Metric.mem_metricSegment_iff.mp hxB
      linarith
    have hbridge := (G.inter_infDist_le_eq_union_bridge_segment
      X.1.isCompact_carrier X.1.isConnected
      Y.1.isCompact_carrier Y.1.isConnected hXY hr hr_lt).2
    have hunion_eq : (X.1 : Set G.Point) ∪
        Metric.metricSegment G.Point
          (Metric.IsRealTree.bridgeEndpoints X.1.isCompact_carrier X.1.isConnected
            Y.1.isCompact_carrier Y.1.isConnected hXY).1
          (Metric.IsRealTree.bridgeEndpoints X.1.isCompact_carrier X.1.isConnected
            Y.1.isCompact_carrier Y.1.isConnected hXY).2 ∪ Y.1 =
        ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) := by
      rw [Subtree.coe_sup, Subtree.bridge_of_disjoint hXY, Subtree.bridgeEndpoints_def]
    rw [hunion_eq, (crawlGrowRadius_spec X Y ha).2, ← Subtree.len_def, X.2] at hbridge
    linarith
  · exact absurd hxY' hxY

/-- Length conservation: `G.lengthMeasure.real (G_a ∩ S_a) = L` for `a ∈ [0, dist X Y]`. -/
theorem grow_inter_shrink_len_eq {L : ℝ} (X Y : SubtreeOfLen G L) {a : ℝ}
    (ha : a ∈ Set.Icc 0 (dist X Y))
    (hr : 0 ≤ crawlGrowRadius X Y a) (hs : 0 ≤ crawlShrinkRadius X Y a) :
    G.lengthMeasure.real
        ((Subtree.growInSup X.1 Y.1 hr : Set G.Point) ∩
          (Subtree.growInSup Y.1 X.1 hs : Set G.Point)) = L := by
  let Ga := Subtree.growInSup X.1 Y.1 hr
  let Sa := Subtree.growInSup Y.1 X.1 hs
  let Ra : Set G.Point := ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \ Sa
  have hRa_sub : Ra ⊆ (Ga : Set G.Point) := sdiff_shrink_subset_grow X Y ha hr hs
  have hGa_sub : (Ga : Set G.Point) ⊆ ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) :=
    Subtree.growInSup_le_sup X.1 Y.1 hr
  have hGa_split : (Ga : Set G.Point) = ((Ga : Set G.Point) ∩ Sa) ∪ Ra := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_cases hzS : z ∈ (Sa : Set G.Point)
      · exact Or.inl ⟨hz, hzS⟩
      · exact Or.inr ⟨hGa_sub hz, hzS⟩
    · rcases hz with ⟨hzG, _⟩ | hzR
      · exact hzG
      · exact hRa_sub hzR
  have hRa_meas : MeasurableSet Ra :=
    (X.1 ⊔ Y.1).measurableSet_carrier.diff Sa.measurableSet_carrier
  have hRa_len := removed_len_eq X Y ha hs
  have hGa_sum : Ga.len =
      G.lengthMeasure.real ((Ga : Set G.Point) ∩ Sa) + G.lengthMeasure.real Ra := by
    rw [Subtree.len_def]; conv_lhs => rw [hGa_split]
    exact lengthMeasure_real_disjoint_union hRa_meas
      (Set.disjoint_left.mpr fun _ ⟨_, hzS⟩ hzR ↦ hzR.2 hzS)
  have hGa_len : Ga.len = L + a := by
    rw [Subtree.len_def, Subtree.coe_growInSup]
    exact (crawlGrowRadius_spec X Y ha).2
  linarith

/-- Intermediate subtree `F_a = G(r(a)) ∩ S(s(a)) ∈ SubtreeOfLen G L` for `a ∈ [0, dist X Y]`
and `0 < L`. -/
noncomputable def crawlPosition {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    (a : ℝ) (ha : a ∈ Set.Icc 0 (dist X Y)) : SubtreeOfLen G L :=
  let hr : 0 ≤ crawlGrowRadius X Y a := (crawlGrowRadius_spec X Y ha).1.1
  let hs : 0 ≤ crawlShrinkRadius X Y a := (crawlShrinkRadius_spec X Y ha).1.1
  let Ga := Subtree.growInSup X.1 Y.1 hr
  let Sa := Subtree.growInSup Y.1 X.1 hs
  have hlen : G.lengthMeasure.real ((Ga : Set G.Point) ∩ Sa) = L :=
    grow_inter_shrink_len_eq X Y ha hr hs
  have hne : ((Ga : Set G.Point) ∩ Sa).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hlen
    linarith
  ⟨Ga.inter Sa hne, by rw [Subtree.len_def, Subtree.coe_inter]; exact hlen⟩

lemma crawlPosition_def {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    (a : ℝ) (ha : a ∈ Set.Icc 0 (dist X Y)) :
    ((crawlPosition hL X Y a ha).1 : Set G.Point) =
      (Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y ha).1.1 : Set G.Point) ∩
        (Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y ha).1.1 : Set G.Point) := rfl

@[simp, grind =]
lemma coe_crawlPosition {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    (a : ℝ) (ha : a ∈ Set.Icc 0 (dist X Y)) :
    ((crawlPosition hL X Y a ha).1 : Set G.Point) =
      (Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y ha).1.1 : Set G.Point) ∩
        (Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y ha).1.1 : Set G.Point) := rfl

private lemma eq_sup_of_le_sup_of_len_eq {X Y Z : Subtree G} (hZ : Z ≤ X ⊔ Y)
    (hlen : (X ⊔ Y).len ≤ Z.len) :
    (Z : Set G.Point) = ((X ⊔ Y : Subtree G) : Set G.Point) :=
  G.eq_of_isClosed_isConnected_subset_lengthMeasure_eq (X ⊔ Y).isClosed_carrier
    (X ⊔ Y).isConnected_carrier Z.isClosed_carrier Z.isConnected_carrier hZ
    (by simpa only [Subtree.len_def] using hlen)

/-- At parameter `a = 0`, `crawlPosition hL X Y 0 _ = X`. -/
theorem crawlPosition_zero {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) :
    crawlPosition hL X Y 0 ⟨le_rfl, dist_nonneg⟩ = X := by
  ext z
  have ha0 : (0 : ℝ) ∈ Set.Icc 0 (dist X Y) := ⟨le_rfl, dist_nonneg⟩
  have hG0 : (Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y ha0).1.1 : Set G.Point) =
      (X.1 : Set G.Point) :=
    congrArg (fun T : Subtree G ↦ (T : Set G.Point))
      (Subtree.growInSup_eq_left_of_eq_zero X.1 Y.1 _ (crawlGrowRadius_zero X Y))
  let S0 := Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y ha0).1.1
  have hS0 : (S0 : Set G.Point) = ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) := by
    refine eq_sup_of_le_sup_of_len_eq (fun w hw ↦ ?_) ?_
    · change w ∈ (S0 : Set G.Point) at hw
      dsimp only [S0] at hw; rw [Subtree.coe_growInSup, sup_comm] at hw; exact hw.1
    · have h1 : S0.len = L + dist X Y := by
        dsimp only [S0]; rw [Subtree.len_def, Subtree.coe_growInSup, sup_comm]
        simpa using (crawlShrinkRadius_spec X Y ha0).2
      linarith [SubtreeOfLen.sup_len_sub_eq_dist X Y]
  change z ∈ ((crawlPosition hL X Y 0 ha0).1 : Set G.Point) ↔ z ∈ (X.1 : Set G.Point)
  rw [coe_crawlPosition, hG0, hS0, Set.mem_inter_iff]
  exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, (le_sup_left : X.1 ≤ X.1 ⊔ Y.1) hz⟩⟩

/-- At parameter `a = dist X Y`, `crawlPosition hL X Y (dist X Y) _ = Y`. -/
theorem crawlPosition_dist {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) :
    crawlPosition hL X Y (dist X Y) ⟨dist_nonneg, le_rfl⟩ = Y := by
  ext z
  have ham : dist X Y ∈ Set.Icc 0 (dist X Y) := ⟨dist_nonneg, le_rfl⟩
  have hSm : (Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y ham).1.1 : Set G.Point) =
      (Y.1 : Set G.Point) :=
    congrArg (fun T : Subtree G ↦ (T : Set G.Point))
      (Subtree.growInSup_eq_left_of_eq_zero Y.1 X.1 _ (crawlShrinkRadius_dist X Y))
  let Gm := Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y ham).1.1
  have hGm : (Gm : Set G.Point) = ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) := by
    refine eq_sup_of_le_sup_of_len_eq (Subtree.growInSup_le_sup X.1 Y.1 _) ?_
    have h1 : Gm.len = L + dist X Y := by
      dsimp only [Gm]; rw [Subtree.len_def, Subtree.coe_growInSup]
      exact (crawlGrowRadius_spec X Y ham).2
    linarith [SubtreeOfLen.sup_len_sub_eq_dist X Y]
  change z ∈ ((crawlPosition hL X Y (dist X Y) ham).1 : Set G.Point) ↔ z ∈ (Y.1 : Set G.Point)
  rw [coe_crawlPosition, hGm, hSm, Set.mem_inter_iff]
  exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨(le_sup_right : Y.1 ≤ X.1 ⊔ Y.1) hz, hz⟩⟩

private lemma crawlPosition_eq_sdiff {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    {a : ℝ} (ha : a ∈ Set.Icc 0 (dist X Y)) :
    ((crawlPosition hL X Y a ha).1 : Set G.Point) =
      (Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y ha).1.1 : Set G.Point) \
        (((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \
          (Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y ha).1.1 : Set G.Point)) := by
  ext z; rw [coe_crawlPosition]
  refine ⟨fun ⟨hzG, hzS⟩ ↦ ⟨hzG, fun ⟨_, h⟩ ↦ h hzS⟩, fun ⟨hzG, hzR⟩ ↦ ⟨hzG, ?_⟩⟩
  by_contra hzS
  exact hzR ⟨Subtree.growInSup_le_sup X.1 Y.1 _ hzG, hzS⟩

private lemma dist_crawlPosition_le_of_sub_lt {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 (dist X Y)) (hb : b ∈ Set.Icc 0 (dist X Y))
    (hab : a ≤ b) (hstep : b - a < L) :
    dist (crawlPosition hL X Y a ha) (crawlPosition hL X Y b hb) ≤ b - a := by
  let Ga := Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y ha).1.1
  let Gb := Subtree.growInSup X.1 Y.1 (crawlGrowRadius_spec X Y hb).1.1
  let Sa := Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y ha).1.1
  let Sb := Subtree.growInSup Y.1 X.1 (crawlShrinkRadius_spec X Y hb).1.1
  let Ra : Set G.Point := ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \ Sa
  let Rb : Set G.Point := ((X.1 ⊔ Y.1 : Subtree G) : Set G.Point) \ Sb
  let Fa := crawlPosition hL X Y a ha
  let Fb := crawlPosition hL X Y b hb
  have hGa_sub_Gb : (Ga : Set G.Point) ⊆ Gb :=
    Subtree.growInSup_mono X.1 Y.1 _ _ (crawlGrowRadius_monotoneOn X Y ha hb hab)
  have hSb_sub_Sa : (Sb : Set G.Point) ⊆ Sa :=
    Subtree.growInSup_mono Y.1 X.1 _ _ (crawlShrinkRadius_antitoneOn X Y ha hb hab)
  have hRa_sub_Rb : Ra ⊆ Rb := fun z ⟨hzZ, hzS⟩ ↦ ⟨hzZ, fun hzSb ↦ hzS (hSb_sub_Sa hzSb)⟩
  have hFa_coe : (Fa.1 : Set G.Point) = (Ga : Set G.Point) \ Ra := crawlPosition_eq_sdiff hL X Y ha
  have hFb_coe : (Fb.1 : Set G.Point) = (Gb : Set G.Point) \ Rb := crawlPosition_eq_sdiff hL X Y hb
  have hsd_sub : (Fa.1 : Set G.Point) ∆ Fb.1 ⊆
      ((Gb : Set G.Point) \ Ga) ∪ (Rb \ Ra) := by
    intro z hz
    rw [hFa_coe, hFb_coe] at hz
    rcases hz with ⟨⟨hzGa, hzRa⟩, hzFb⟩ | ⟨⟨hzGb, hzRb⟩, hzFa⟩
    · refine Or.inr ⟨?_, hzRa⟩
      by_contra hzRb
      exact hzFb ⟨hGa_sub_Gb hzGa, hzRb⟩
    · refine Or.inl ⟨hzGb, fun hzGa ↦ hzFa ⟨hzGa, fun hzRa ↦ hzRb (hRa_sub_Rb hzRa)⟩⟩
  have hG_diff_len : G.lengthMeasure.real ((Gb : Set G.Point) \ Ga) = b - a := by
    have hsplit : (Gb : Set G.Point) = (Ga : Set G.Point) ∪ ((Gb : Set G.Point) \ Ga) :=
      (Set.union_sdiff_cancel hGa_sub_Gb).symm
    have hsum : Gb.len = Ga.len + G.lengthMeasure.real ((Gb : Set G.Point) \ Ga) := by
      rw [Subtree.len_def]; conv_lhs => rw [hsplit]
      rw [Subtree.len_def]
      exact lengthMeasure_real_disjoint_union
        (Gb.measurableSet_carrier.diff Ga.measurableSet_carrier) disjoint_sdiff_self_right
    have hGa_len : Ga.len = L + a := by
      dsimp only [Ga]; rw [Subtree.len_def, Subtree.coe_growInSup]
      exact (crawlGrowRadius_spec X Y ha).2
    have hGb_len : Gb.len = L + b := by
      dsimp only [Gb]; rw [Subtree.len_def, Subtree.coe_growInSup]
      exact (crawlGrowRadius_spec X Y hb).2
    linarith
  have hR_diff_len : G.lengthMeasure.real (Rb \ Ra) = b - a := by
    have hsplit : Rb = Ra ∪ (Rb \ Ra) := (Set.union_sdiff_cancel hRa_sub_Rb).symm
    have hRa_meas : MeasurableSet Ra :=
      (X.1 ⊔ Y.1).measurableSet_carrier.diff Sa.measurableSet_carrier
    have hRb_meas : MeasurableSet Rb :=
      (X.1 ⊔ Y.1).measurableSet_carrier.diff Sb.measurableSet_carrier
    have hsum : G.lengthMeasure.real Rb =
        G.lengthMeasure.real Ra + G.lengthMeasure.real (Rb \ Ra) := by
      conv_lhs => rw [hsplit]
      exact lengthMeasure_real_disjoint_union (hRb_meas.diff hRa_meas) disjoint_sdiff_self_right
    have hRa_len := removed_len_eq X Y ha (crawlShrinkRadius_spec X Y ha).1.1
    have hRb_len := removed_len_eq X Y hb (crawlShrinkRadius_spec X Y hb).1.1
    linarith
  have hsd_le : G.lengthMeasure.real ((Fa.1 : Set G.Point) ∆ Fb.1) ≤ 2 * (b - a) := by
    refine (measureReal_mono hsd_sub (G.lengthMeasure_ne_top _)).trans ?_
    have hunion := measureReal_union_le (μ := G.lengthMeasure)
      ((Gb : Set G.Point) \ Ga) (Rb \ Ra)
    linarith
  have hnot_disj : ¬ Disjoint (Fa.1 : Set G.Point) Fb.1 := by
    intro hdisj
    have hsd_eq : G.lengthMeasure.real ((Fa.1 : Set G.Point) ∆ Fb.1) = 2 * L := by
      have hunion : (Fa.1 : Set G.Point) ∆ Fb.1 = (Fa.1 : Set G.Point) ∪ Fb.1 := by
        ext z; simp only [mem_symmDiff, mem_union]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
          fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, Set.disjoint_left.mp hdisj h1⟩)
            (fun h2 ↦ Or.inr ⟨h2, Set.disjoint_right.mp hdisj h2⟩)⟩
      rw [hunion, lengthMeasure_real_disjoint_union Fb.1.measurableSet_carrier hdisj,
        ← Subtree.len_def, ← Subtree.len_def, Fa.2, Fb.2]
      ring
    linarith
  rw [Subtype.dist_eq, Subtree.dist_eq_crawlingDist, crawlingDist_eq_of_not_disjoint hnot_disj]
  linarith

/-- Lipschitz bound along `crawlPosition`: `dist F_a F_b ≤ b - a` for `0 ≤ a ≤ b ≤ dist X Y`. -/
theorem dist_crawlPosition_le {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 (dist X Y)) (hb : b ∈ Set.Icc 0 (dist X Y)) (hab : a ≤ b) :
    dist (crawlPosition hL X Y a ha) (crawlPosition hL X Y b hb) ≤ b - a := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / L)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : (b - a) / (N : ℝ) < L := by
    have hlt : (b - a) / L < (N : ℝ) := lt_trans hn (by simp [N])
    rw [div_lt_iff₀ hL] at hlt
    exact (div_lt_iff₀ hN_pos).2 (by linarith)
  let c : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
  have hc_mem : ∀ k ≤ N, c k ∈ Set.Icc 0 (dist X Y) := fun k hk ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    have hlo : a ≤ c k := by
      dsimp only [c]
      linarith [mul_nonneg hk0 (div_nonneg hba0 hN_pos.le)]
    have hhi : c k ≤ b := by
      have hmul : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hkN (div_nonneg hba0 hN_pos.le)
      rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
      dsimp only [c]
      linarith
    exact ⟨ha.1.trans hlo, hhi.trans hb.2⟩
  have hchain : ∀ k (hk : k ≤ N),
      dist (crawlPosition hL X Y a ha) (crawlPosition hL X Y (c k) (hc_mem k hk)) ≤ c k - a := by
    intro k hk
    induction k with
    | zero =>
      have hc0 : c 0 = a := by simp [c]
      have hpt : crawlPosition hL X Y (c 0) (hc_mem 0 hk) = crawlPosition hL X Y a ha := by
        congr 1
      rw [hpt, dist_self, hc0, sub_self]
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      have hih := ih hk'
      have hle_ck : c k ≤ c (k + 1) := by
        dsimp only [c]
        have hnonneg : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
        push_cast
        linarith
      have hdiff : c (k + 1) - c k = (b - a) / (N : ℝ) := by
        dsimp only [c]; push_cast; ring
      have hlocal := dist_crawlPosition_le_of_sub_lt hL X Y (hc_mem k hk') (hc_mem (k + 1) hk)
        hle_ck (hdiff ▸ hstep)
      have htri := dist_triangle (crawlPosition hL X Y a ha)
        (crawlPosition hL X Y (c k) (hc_mem k hk'))
        (crawlPosition hL X Y (c (k + 1)) (hc_mem (k + 1) hk))
      linarith
  have hcN : c N = b := by
    dsimp only [c]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hfinal := hchain N le_rfl
  have hptN : crawlPosition hL X Y (c N) (hc_mem N le_rfl) = crawlPosition hL X Y b hb := by
    congr 1
  rwa [hptN, hcN] at hfinal

/-- Constant-speed continuous crawl `H(t) = F_{m t}` (`0 ≤ t ≤ 1`, clamped outside `[0, 1]` via
`Set.projIcc`) between two fixed-length subtrees `X, Y : SubtreeOfLen G L` (`0 < L`). -/
noncomputable def simultaneousCrawl {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) (t : ℝ) :
    SubtreeOfLen G L :=
  let u := (Set.projIcc (0 : ℝ) 1 zero_le_one t).1
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  crawlPosition hL X Y (dist X Y * u)
    ⟨mul_nonneg dist_nonneg hu.1, mul_le_of_le_one_right dist_nonneg hu.2⟩

/-- Definitional unfolding of `simultaneousCrawl` in terms of `crawlPosition`. -/
lemma simultaneousCrawl_def {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) (t : ℝ) :
    simultaneousCrawl hL X Y t =
      crawlPosition hL X Y (dist X Y * (Set.projIcc (0 : ℝ) 1 zero_le_one t).1)
        ⟨mul_nonneg dist_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one t).2.1,
          mul_le_of_le_one_right dist_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one t).2.2⟩ :=
  rfl

private lemma simultaneousCrawl_of_mem_Icc {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    simultaneousCrawl hL X Y t =
      crawlPosition hL X Y (dist X Y * t)
        ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩ := by
  rw [simultaneousCrawl_def]; congr 1
  rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)]

/-- At `t = 0`, `simultaneousCrawl hL X Y 0 = X`. -/
@[simp]
theorem simultaneousCrawl_zero {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) :
    simultaneousCrawl hL X Y 0 = X := by
  refine (simultaneousCrawl_of_mem_Icc hL X Y ⟨le_rfl, zero_le_one⟩).trans ?_
  refine Eq.trans ?_ (crawlPosition_zero hL X Y)
  congr 1; exact mul_zero _

/-- At `t = 1`, `simultaneousCrawl hL X Y 1 = Y`. -/
@[simp]
theorem simultaneousCrawl_one {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) :
    simultaneousCrawl hL X Y 1 = Y := by
  refine (simultaneousCrawl_of_mem_Icc hL X Y ⟨zero_le_one, le_rfl⟩).trans ?_
  refine Eq.trans ?_ (crawlPosition_dist hL X Y)
  congr 1; exact mul_one _

private lemma crawlPosition_le_sup {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L)
    (a : ℝ) (ha : a ∈ Set.Icc 0 (dist X Y)) :
    (crawlPosition hL X Y a ha).1 ≤ X.1 ⊔ Y.1 := by
  intro z hz
  change z ∈ ((crawlPosition hL X Y a ha).1 : Set G.Point) at hz
  rw [coe_crawlPosition] at hz
  exact Subtree.growInSup_le_sup X.1 Y.1 _ hz.1

/-- Every position along `simultaneousCrawl hL X Y` remains inside the join `X.1 ⊔ Y.1`. -/
theorem simultaneousCrawl_le_sup {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) (t : ℝ) :
    (simultaneousCrawl hL X Y t).1 ≤ X.1 ⊔ Y.1 := by
  rw [simultaneousCrawl_def]
  exact crawlPosition_le_sup hL X Y _ _

/-- `simultaneousCrawl hL X Y` is a constant-speed geodesic segment from `X` to `Y` inside
`SubtreeOfLen G L` (`0 < L`). -/
theorem simultaneousCrawl_isGeodesicSegment {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) :
    TauCeti.IsGeodesicSegment (simultaneousCrawl hL X Y) X Y := by
  refine TauCeti.isGeodesicSegment_of_dist_le
    (simultaneousCrawl_zero hL X Y) (simultaneousCrawl_one hL X Y) fun s hs t ht hst ↦ ?_
  rw [simultaneousCrawl_of_mem_Icc hL X Y hs, simultaneousCrawl_of_mem_Icc hL X Y ht]
  have hle := dist_crawlPosition_le hL X Y
    ⟨mul_nonneg dist_nonneg hs.1, mul_le_of_le_one_right dist_nonneg hs.2⟩
    ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩
    (mul_le_mul_of_nonneg_left hst (dist_nonneg (x := X) (y := Y)))
  linarith

/-- Explicit specification of `simultaneousCrawl`: endpoints `H 0 = X`, `H 1 = Y`, and
`dist (H s) (H t) = |t - s| * dist X Y` on `[0, 1]`. -/
theorem simultaneousCrawl_spec {L : ℝ} (hL : 0 < L) (X Y : SubtreeOfLen G L) :
    simultaneousCrawl hL X Y 0 = X ∧
      simultaneousCrawl hL X Y 1 = Y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (simultaneousCrawl hL X Y s) (simultaneousCrawl hL X Y t) = |t - s| * dist X Y := by
  have hgeo := simultaneousCrawl_isGeodesicSegment hL X Y
  exact ⟨hgeo.source, hgeo.target, fun s hs t ht ↦ by rw [hgeo.dist_eq s hs t ht, abs_sub_comm]⟩

end SimultaneousCrawl

/-! ### 4. Geodesic Space Structure on `SubtreeOfLen G L` (Corollary 4.2) -/

section GeodesicSpace

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- For every `0 ≤ L ≤ (⊤ : Subtree G).len`, `SubtreeOfLen G L` is nonempty. -/
theorem nonempty_subtreeOfLen {L : ℝ} (hL0 : 0 ≤ L) (hL_le : L ≤ (⊤ : Subtree G).len) :
    Nonempty (SubtreeOfLen G L) := by
  have hL_le' : L ≤ G.lengthMeasure.real Set.univ := by
    simpa [Subtree.len_def, Subtree.coe_top] using hL_le
  obtain ⟨X, hXc, hXconn, hXL⟩ := G.exists_isClosed_isConnected_lengthMeasure_real_eq hL0 hL_le'
  exact ⟨⟨⟨X, hXc, hXconn⟩, by rw [Subtree.len_def]; exact hXL⟩⟩

/-- For every `0 < L`, `SubtreeOfLen G L` is a geodesic metric space
(`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpaceSubtreeOfLen {L : ℝ} [Fact (0 < L)] :
    TauCeti.IsGeodesicSpace (SubtreeOfLen G L) :=
  ⟨fun X Y ↦ ⟨simultaneousCrawl Fact.out X Y, simultaneousCrawl_isGeodesicSegment Fact.out X Y⟩⟩

/-- For every `0 < L`, `SubtreeOfLen G L` satisfies `TauCeti.IsGeodesicSpace`. -/
theorem isGeodesicSpace_subtreeOfLen {L : ℝ} (hL : 0 < L) :
    TauCeti.IsGeodesicSpace (SubtreeOfLen G L) :=
  let _ : Fact (0 < L) := ⟨hL⟩
  inferInstance

/-- For every `0 < L ≤ (⊤ : Subtree G).len`, `SubtreeOfLen G L` is a nonempty geodesic metric
space. -/
theorem subtreeOfLen_nonempty_and_isGeodesicSpace {L : ℝ} (hL0 : 0 < L)
    (hL_le : L ≤ (⊤ : Subtree G).len) :
    Nonempty (SubtreeOfLen G L) ∧ TauCeti.IsGeodesicSpace (SubtreeOfLen G L) :=
  ⟨nonempty_subtreeOfLen hL0.le hL_le, isGeodesicSpace_subtreeOfLen hL0⟩

end GeodesicSpace

/-! ### 5. Concrete Branching Witness on `fig1Tree` -/

section Fig1GeodesicWitness

private lemma fig1Tree_edgeMap_mem_segment_Icc (e : Fin 4) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ fig1Tree.edgeLen e) :
    ∀ t ∈ Set.Icc a b,
      fig1Tree.edgeMap e t ∈
        (Subtree.segment (fig1Tree.edgeMap e a) (fig1Tree.edgeMap e b) : Set fig1Tree.Point) := by
  intro t ht
  have ha_icc : a ∈ Set.Icc 0 (fig1Tree.edgeLen e) := ⟨ha, hab.trans hb⟩
  have hb_icc : b ∈ Set.Icc 0 (fig1Tree.edgeLen e) := ⟨ha.trans hab, hb⟩
  have ht_icc : t ∈ Set.Icc 0 (fig1Tree.edgeLen e) := ⟨ha.trans ht.1, ht.2.trans hb⟩
  rw [Subtree.coe_segment, Metric.mem_metricSegment_iff,
    fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree e ha_icc ht_icc,
    fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree e ht_icc hb_icc,
    fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree e ha_icc hb_icc,
    abs_of_nonneg (sub_nonneg.mpr ht.1),
    abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

private lemma fig1Tree_segment_subset_closedEdgeSet (e : Fin 4) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (fig1Tree.edgeLen e)) (hb : b ∈ Set.Icc 0 (fig1Tree.edgeLen e)) :
    (Subtree.segment (fig1Tree.edgeMap e a) (fig1Tree.edgeMap e b) : Set fig1Tree.Point) ⊆
      fig1Tree.closedEdgeSet e := by
  have hconv := Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (Metric.IsRealTree.isGeodesicallyConvex_metricSegment
      (Point.vertex (fig1Tree.src e) : fig1Tree.Point) (.vertex (fig1Tree.tgt e)))
  rw [fig1Tree.metricSegment_src_tgt_eq_closedEdgeSet e] at hconv
  rw [Subtree.coe_segment]
  exact hconv _ ((fig1Tree.mem_closedEdgeSet_iff e).mpr ⟨a, ha, rfl⟩)
    _ ((fig1Tree.mem_closedEdgeSet_iff e).mpr ⟨b, hb, rfl⟩)

/-- Concrete branching geodesic witness on `fig1Tree`: in `SubtreeOfLen fig1Tree 2`, edge `1`
(`[0, 2]`) and edge `2` (`[0, 2]`) are distinct subtrees at distance `2`, and the simultaneous
crawl `H` reaches a midpoint `H (1 / 2)` at distance `(1 / 2) * dist A B` from both `A` and `B`. -/
theorem fig1_geodesic_length_two_witness :
    ∃ A B : SubtreeOfLen fig1Tree 2,
      let H := simultaneousCrawl (by norm_num : (0 : ℝ) < 2) A B
      0 < (2 : ℝ) ∧ (2 : ℝ) ≤ (⊤ : Subtree fig1Tree).len ∧ A ≠ B ∧
        dist A B = 2 ∧
        dist (H (1 / 2)) A = (1 / 2) * dist A B ∧
        dist (H (1 / 2)) B = (1 / 2) * dist A B := by
  have hlen1 : fig1Tree.edgeLen 1 = 2 := by rw [fig1Tree_def]; rfl
  have hlen2 : fig1Tree.edgeLen 2 = 4 := by rw [fig1Tree_def]; rfl
  have htop : (2 : ℝ) ≤ (⊤ : Subtree fig1Tree).len := by
    rw [Subtree.len_top, Fin.sum_univ_four]
    have hl0 : fig1Tree.edgeLen 0 = 3 := by rw [fig1Tree_def]; rfl
    have hl3 : fig1Tree.edgeLen 3 = 3 / 2 := by rw [fig1Tree_def]; rfl
    linarith
  let A₀ : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 1 0) (fig1Tree.edgeMap 1 2)
  let B₀ : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 0) (fig1Tree.edgeMap 2 2)
  have hA_len : A₀.len = 2 := by
    dsimp only [A₀]
    rw [Subtree.len_segment,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 1
        ⟨le_rfl, hlen1.symm ▸ by norm_num⟩ ⟨by norm_num, hlen1.symm ▸ le_rfl⟩]
    norm_num
  have hB_len : B₀.len = 2 := by
    dsimp only [B₀]
    rw [Subtree.len_segment,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2
        ⟨le_rfl, hlen2.symm ▸ by norm_num⟩ ⟨by norm_num, hlen2.symm ▸ by norm_num⟩]
    norm_num
  let A : SubtreeOfLen fig1Tree 2 := ⟨A₀, hA_len⟩
  let B : SubtreeOfLen fig1Tree 2 := ⟨B₀, hB_len⟩
  have hA_ne_B : A ≠ B := by
    intro heq
    have hmemA : fig1Tree.edgeMap 1 1 ∈ (A₀ : Set fig1Tree.Point) :=
      fig1Tree_edgeMap_mem_segment_Icc 1 le_rfl (by norm_num) (hlen1.symm ▸ le_rfl)
        1 ⟨by norm_num, by norm_num⟩
    have hmemB : fig1Tree.edgeMap 1 1 ∈ (B₀ : Set fig1Tree.Point) := by
      have hsub := congrArg (fun X : SubtreeOfLen fig1Tree 2 ↦ (X.1 : Set fig1Tree.Point)) heq
      exact hsub ▸ hmemA
    have hmemC : fig1Tree.edgeMap 1 1 ∈ fig1Tree.closedEdgeSet 2 :=
      fig1Tree_segment_subset_closedEdgeSet 2
        ⟨le_rfl, hlen2.symm ▸ by norm_num⟩ ⟨by norm_num, hlen2.symm ▸ by norm_num⟩ hmemB
    have hpt1 : fig1Tree.edgeMap 1 1 =
        Point.edge 1 ⟨1, by norm_num, by rw [hlen1]; norm_num⟩ :=
      fig1Tree.edgeMap_of_mem_Ioo 1 ⟨by norm_num, by rw [hlen1]; norm_num⟩
    rw [fig1Tree.closedEdgeSet_eq_insert_union 2] at hmemC
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hmemC
    rcases hmemC with (h | h) | ⟨s, hs⟩ <;> rw [hpt1] at * <;> cases ‹_›
  have hv2A : (Point.vertex 2 : fig1Tree.Point) ∈ (A₀ : Set fig1Tree.Point) := by
    have htgt1 : fig1Tree.tgt 1 = 2 := by rw [fig1Tree_def]; rfl
    rw [← htgt1, ← fig1Tree.edgeMap_edgeLen 1, hlen1]
    exact fig1Tree_edgeMap_mem_segment_Icc 1 le_rfl (by norm_num) (hlen1.symm ▸ le_rfl)
      2 ⟨by norm_num, le_rfl⟩
  have hv2B : (Point.vertex 2 : fig1Tree.Point) ∈ (B₀ : Set fig1Tree.Point) := by
    have hsrc2 : fig1Tree.src 2 = 2 := by rw [fig1Tree_def]; rfl
    rw [← hsrc2, ← fig1Tree.edgeMap_zero 2]
    exact fig1Tree_edgeMap_mem_segment_Icc 2 le_rfl (by norm_num) (hlen2.symm ▸ by norm_num)
      0 ⟨le_rfl, by norm_num⟩
  have hgap : A₀.gapDist B₀ = 0 := (A₀.gapDist_eq_zero_iff B₀).2 ⟨.vertex 2, hv2A, hv2B⟩
  have hinter_sub : (A₀ : Set fig1Tree.Point) ∩ B₀ ⊆ {.vertex 2} := by
    intro z ⟨hzA, hzB⟩
    have hzC1 := fig1Tree_segment_subset_closedEdgeSet 1
      ⟨le_rfl, hlen1.symm ▸ by norm_num⟩ ⟨by norm_num, hlen1.symm ▸ le_rfl⟩ hzA
    have hzC2 := fig1Tree_segment_subset_closedEdgeSet 2
      ⟨le_rfl, hlen2.symm ▸ by norm_num⟩ ⟨by norm_num, hlen2.symm ▸ by norm_num⟩ hzB
    rw [fig1Tree.closedEdgeSet_eq_insert_union 1] at hzC1
    rw [fig1Tree.closedEdgeSet_eq_insert_union 2] at hzC2
    have hsrc1 : fig1Tree.src 1 = 0 := by rw [fig1Tree_def]; rfl
    have htgt1 : fig1Tree.tgt 1 = 2 := by rw [fig1Tree_def]; rfl
    have hsrc2 : fig1Tree.src 2 = 2 := by rw [fig1Tree_def]; rfl
    have htgt2 : fig1Tree.tgt 2 = 3 := by rw [fig1Tree_def]; rfl
    rw [hsrc1, htgt1] at hzC1; rw [hsrc2, htgt2] at hzC2
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hzC1 hzC2
    rcases hzC1 with (rfl | rfl) | ⟨s₁, rfl⟩
    · rcases hzC2 with (h | h) | ⟨_, h⟩ <;> cases h
    · rfl
    · rcases hzC2 with (h | h) | ⟨_, h⟩ <;> cases h
  have hinter_zero : fig1Tree.lengthMeasure.real ((A₀ : Set fig1Tree.Point) ∩ B₀) = 0 := by
    have hle : fig1Tree.lengthMeasure ((A₀ : Set fig1Tree.Point) ∩ B₀) ≤ 0 :=
      (measure_mono hinter_sub).trans_eq (fig1Tree.lengthMeasure_singleton _)
    rw [Measure.real_def, nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
  have hsdiff_len : fig1Tree.lengthMeasure.real ((A₀ : Set fig1Tree.Point) \ B₀) = 2 := by
    linarith [lengthMeasure_real_sdiff_add_inter A₀ B₀, hA_len]
  have hdistAB : dist A B = 2 := by
    rw [SubtreeOfLen.dist_eq_sdiff_add_gapDist]
    change fig1Tree.lengthMeasure.real ((A₀ : Set fig1Tree.Point) \ B₀) + A₀.gapDist B₀ = 2
    rw [hsdiff_len, hgap, add_zero]
  have hgeo := simultaneousCrawl_isGeodesicSegment (by norm_num : (0 : ℝ) < 2) A B
  have hdist_left : dist (simultaneousCrawl (by norm_num : (0 : ℝ) < 2) A B (1 / 2)) A =
      (1 / 2) * dist A B := by
    rw [dist_comm, hgeo.dist_source_apply ⟨by norm_num, by norm_num⟩]
  have hdist_right : dist (simultaneousCrawl (by norm_num : (0 : ℝ) < 2) A B (1 / 2)) B =
      (1 / 2) * dist A B := by
    rw [hgeo.dist_apply_target ⟨by norm_num, by norm_num⟩]; ring
  exact ⟨A, B, by norm_num, htop, hA_ne_B, hdistAB, hdist_left, hdist_right⟩

end Fig1GeodesicWitness

end Papers.arxiv_2610_24448
