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

public import PaperLib.Analysis.MetricGraph.BorelMeasure
public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.MetricGraph.TreeConvexity

/-!
# Subtrees of a Finite Metric Tree, Bridges, Length, and the Crawling Metric

This module establishes the foundational definitions and basic API for the space of subtrees of a
finite metric tree `G : MetricGraph V BEdge Ray` (`[Fact G.IsMetricTree]`), all placed inside
`namespace Papers.arxiv_2610_24448`:

1. **Subtree carrier and topological/geometric properties**: `Papers.arxiv_2610_24448.Subtree`
   (nonempty, closed, connected subsets of `G.Point`), `SetLike`, compactness, Borel measurability,
   and geodesic convexity.
2. **Canonical constructors, bridges, and join-semilattice structure**: `Subtree.singleton`,
   `Subtree.top` with `OrderTop`, `Subtree.inter`, `Subtree.bridgeEndpoints`, `Subtree.bridge`,
   `Subtree.join` with `SemilatticeSup`.
3. **Length, gap distance, crawling metric, and fixed-length subspace**: `Subtree.len`,
   `Subtree.gapDist`, `crawlingDistLambda`, `crawlingDist`, and `SubtreeOfLen`.
4. **Concrete branching witness**: `fig1Tree`, `fig1Subtree`, and `fig1Subtree_len` realizing the
   five-vertex, four-edge tree and subtree of length `7`.

## Main declarations

- `Papers.arxiv_2610_24448.Subtree`, `Papers.arxiv_2610_24448.Subtree.instSetLike`,
  `Papers.arxiv_2610_24448.Subtree.coe_inj`, `Papers.arxiv_2610_24448.Subtree.nonempty_carrier`,
  `Papers.arxiv_2610_24448.Subtree.isClosed_carrier`,
  `Papers.arxiv_2610_24448.Subtree.isConnected_carrier`,
  `Papers.arxiv_2610_24448.Subtree.isCompact_carrier`,
  `Papers.arxiv_2610_24448.Subtree.measurableSet_carrier`,
  `Papers.arxiv_2610_24448.Subtree.isGeodesicallyConvex_carrier`
- `Papers.arxiv_2610_24448.Subtree.singleton`, `Papers.arxiv_2610_24448.Subtree.top`,
  `Papers.arxiv_2610_24448.Subtree.instOrderTop`, `Papers.arxiv_2610_24448.Subtree.inter`,
  `Papers.arxiv_2610_24448.Subtree.bridgeEndpoints`,
  `Papers.arxiv_2610_24448.Subtree.eq_bridgeEndpoints_of_inter_eq`,
  `Papers.arxiv_2610_24448.Subtree.bridge`, `Papers.arxiv_2610_24448.Subtree.isClosed_bridge`,
  `Papers.arxiv_2610_24448.Subtree.bridge_of_disjoint`,
  `Papers.arxiv_2610_24448.Subtree.bridge_of_not_disjoint`,
  `Papers.arxiv_2610_24448.Subtree.disjoint_bridge_left`,
  `Papers.arxiv_2610_24448.Subtree.disjoint_bridge_right`,
  `Papers.arxiv_2610_24448.Subtree.bridge_inter_left`,
  `Papers.arxiv_2610_24448.Subtree.bridge_inter_right`, `Papers.arxiv_2610_24448.Subtree.join`,
  `Papers.arxiv_2610_24448.Subtree.instPartialOrder`,
  `Papers.arxiv_2610_24448.Subtree.instSemilatticeSup`
- `Papers.arxiv_2610_24448.Subtree.len`, `Papers.arxiv_2610_24448.Subtree.len_nonneg`,
  `Papers.arxiv_2610_24448.Subtree.len_top`, `Papers.arxiv_2610_24448.Subtree.len_mono`,
  `Papers.arxiv_2610_24448.Subtree.gapDist`, `Papers.arxiv_2610_24448.Subtree.gapDist_nonneg`,
  `Papers.arxiv_2610_24448.Subtree.gapDist_comm`,
  `Papers.arxiv_2610_24448.Subtree.gapDist_eq_zero_iff`,
  `Papers.arxiv_2610_24448.Subtree.gapDist_pos_iff`,
  `Papers.arxiv_2610_24448.Subtree.exists_mem_gapDist_eq_dist`
- `Papers.arxiv_2610_24448.crawlingDistLambda`,
  `Papers.arxiv_2610_24448.crawlingDistLambda_nonneg`,
  `Papers.arxiv_2610_24448.crawlingDistLambda_comm`,
  `Papers.arxiv_2610_24448.crawlingDistLambda_eq_of_not_disjoint`,
  `Papers.arxiv_2610_24448.crawlingDist`, `Papers.arxiv_2610_24448.crawlingDist_nonneg`,
  `Papers.arxiv_2610_24448.crawlingDist_comm`,
  `Papers.arxiv_2610_24448.crawlingDist_eq_of_not_disjoint`,
  `Papers.arxiv_2610_24448.SubtreeOfLen`
- `Papers.arxiv_2610_24448.fig1Tree`, `Papers.arxiv_2610_24448.instFactIsMetricTreeFig1Tree`,
  `Papers.arxiv_2610_24448.fig1Subtree`, `Papers.arxiv_2610_24448.fig1Subtree_len`

## Source correspondence (arXiv:2610.24448v1)

- Section 2 (opening definitions): `Subtree`, `Subtree.gapDist`, `Subtree.len`.
- Section 2, Figure 1: `fig1Tree`, `instFactIsMetricTreeFig1Tree`, `fig1Subtree`,
  `fig1Subtree_len`.
- Section 2, Lemma 2.1 (Bridge) and join paragraph: `Subtree.bridgeEndpoints`,
  `Subtree.eq_bridgeEndpoints_of_inter_eq`, `Subtree.bridge`, `Subtree.join`,
  `Subtree.instSemilatticeSup`.
- Section 2, Definition 2.2 (Crawling metric): `crawlingDist`.
- Section 2, Proposition 2.6 (parameterized family): `crawlingDistLambda`.
- Section 4 (fixed-length subspace $\mathcal{S}_L$): `SubtreeOfLen`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24448

open MetricGraph MeasureTheory Set
open scoped symmDiff

/-! ### 1. Subtrees of a Finite Metric Tree -/

/-- A *subtree* of a finite metric tree `G` is a nonempty, closed, connected subset of
`G.Point`. -/
@[ext]
structure Subtree {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] where
  /-- Underlying subset of `G.Point`. -/
  carrier : Set G.Point
  /-- Closedness of the subtree carrier in `G.Point`. -/
  isClosed : IsClosed carrier
  /-- Nonemptiness and connectedness of the subtree carrier in `G.Point`. -/
  isConnected : _root_.IsConnected carrier

namespace Subtree

section CarrierAPI

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- `SetLike` instance identifying a subtree with its carrier subset of `G.Point`. -/
instance instSetLike : SetLike (Subtree G) G.Point where
  coe := Subtree.carrier
  coe_injective p q h := by cases p; cases q; congr

@[simp]
lemma coe_mk (s : Set G.Point) (hc : IsClosed s) (hconn : _root_.IsConnected s) :
    ((⟨s, hc, hconn⟩ : Subtree G) : Set G.Point) = s := rfl

@[simp]
lemma mem_carrier {X : Subtree G} {x : G.Point} : x ∈ X.carrier ↔ x ∈ X := Iff.rfl

/-- Coercion from `Subtree G` to `Set G.Point` is injective. -/
@[norm_cast]
theorem coe_inj {X Y : Subtree G} : (X : Set G.Point) = Y ↔ X = Y := SetLike.coe_set_eq

/-- Every subtree carrier is nonempty. -/
theorem nonempty_carrier (X : Subtree G) : (X : Set G.Point).Nonempty := X.isConnected.nonempty

/-- Every subtree carrier is closed in `G.Point`. -/
theorem isClosed_carrier (X : Subtree G) : IsClosed (X : Set G.Point) := X.isClosed

/-- Every subtree carrier is connected in `G.Point`. -/
theorem isConnected_carrier (X : Subtree G) : _root_.IsConnected (X : Set G.Point) := X.isConnected

/-- Every subtree carrier is compact in `G.Point`. -/
theorem isCompact_carrier (X : Subtree G) : IsCompact (X : Set G.Point) := by
  have : Fact G.IsCompactGraph := ⟨(Fact.out : G.IsMetricTree).isCompactGraph⟩
  have : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  exact X.isClosed.isCompact

/-- Every subtree carrier is Borel measurable in `G.Point`. -/
theorem measurableSet_carrier (X : Subtree G) : MeasurableSet (X : Set G.Point) :=
  X.isClosed.measurableSet

/-- Every subtree carrier is geodesically convex in `G.Point`. -/
theorem isGeodesicallyConvex_carrier (X : Subtree G) :
    Metric.IsGeodesicallyConvex (X : Set G.Point) :=
  Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp X.isConnected.isPreconnected

end CarrierAPI

/-! ### 2. Canonical Constructors, Bridges, and Join-Semilattice Structure -/

section TopDef

/-- The whole tree `G` viewed as a subtree (`Set.univ`). -/
def top {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] : Subtree G where
  carrier := Set.univ
  isClosed := isClosed_univ
  isConnected := by
    have : PathConnectedSpace G.Point := G.pathConnectedSpace_of_isMetricTree Fact.out
    exact isConnected_univ

end TopDef

section ConstructorsAndOrder

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- Partial order on `Subtree G` induced by carrier inclusion (`X ≤ Y ↔ (X : Set G.Point) ⊆ Y`). -/
instance instPartialOrder : PartialOrder (Subtree G) := .ofSetLike (Subtree G)

/-- `OrderTop` instance on `Subtree G` with top element `Subtree.top G`. -/
instance instOrderTop : OrderTop (Subtree G) where
  top := Subtree.top G
  le_top _ _ _ := Set.mem_univ _

lemma top_def : (⊤ : Subtree G) = Subtree.top G := rfl

@[simp, grind =]
lemma coe_top : ((⊤ : Subtree G) : Set G.Point) = Set.univ := rfl

@[simp]
lemma mem_top (x : G.Point) : x ∈ (⊤ : Subtree G) := Set.mem_univ x

/-- The degenerate subtree `{x}` consisting of a single point `x : G.Point`. -/
def singleton (x : G.Point) : Subtree G where
  carrier := {x}
  isClosed := isClosed_singleton
  isConnected := isConnected_singleton

@[simp, grind =]
lemma coe_singleton (x : G.Point) : ((singleton x : Subtree G) : Set G.Point) = {x} := rfl

@[simp, grind =]
lemma mem_singleton_iff (x y : G.Point) : y ∈ singleton x ↔ y = x := Set.mem_singleton_iff

/-- Intersection of two overlapping subtrees as a subtree. -/
def inter (X Y : Subtree G) (hne : ((X : Set G.Point) ∩ Y).Nonempty) : Subtree G where
  carrier := (X : Set G.Point) ∩ Y
  isClosed := X.isClosed.inter Y.isClosed
  isConnected := Metric.IsRealTree.isConnected_inter_of_nonempty X.isConnected Y.isConnected hne

@[simp, grind =]
lemma coe_inter (X Y : Subtree G) (hne : ((X : Set G.Point) ∩ Y).Nonempty) :
    ((X.inter Y hne : Subtree G) : Set G.Point) = (X : Set G.Point) ∩ Y := rfl

@[simp, grind =]
lemma mem_inter_iff (X Y : Subtree G) (hne : ((X : Set G.Point) ∩ Y).Nonempty) (x : G.Point) :
    x ∈ X.inter Y hne ↔ x ∈ X ∧ x ∈ Y := Iff.rfl

/-- Unique bridge endpoint pair `(p, q) ∈ X × Y` when `X` and `Y` are disjoint subtrees. -/
noncomputable def bridgeEndpoints (X Y : Subtree G) (hXY : Disjoint (X : Set G.Point) Y) :
    G.Point × G.Point :=
  Metric.IsRealTree.bridgeEndpoints X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected hXY

/-- Definitional unfolding of `Subtree.bridgeEndpoints`. -/
lemma bridgeEndpoints_def (X Y : Subtree G) (hXY : Disjoint (X : Set G.Point) Y) :
    X.bridgeEndpoints Y hXY = Metric.IsRealTree.bridgeEndpoints X.isCompact_carrier X.isConnected
      Y.isCompact_carrier Y.isConnected hXY := rfl

/-- The left bridge endpoint lies in `X`. -/
theorem bridgeEndpoints_fst_mem (X Y : Subtree G) (hXY : Disjoint (X : Set G.Point) Y) :
    (X.bridgeEndpoints Y hXY).1 ∈ X :=
  Metric.IsRealTree.bridgeEndpoints_fst_mem X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected hXY

/-- The right bridge endpoint lies in `Y`. -/
theorem bridgeEndpoints_snd_mem (X Y : Subtree G) (hXY : Disjoint (X : Set G.Point) Y) :
    (X.bridgeEndpoints Y hXY).2 ∈ Y :=
  Metric.IsRealTree.bridgeEndpoints_snd_mem X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected hXY

/-- Uniqueness of `Subtree.bridgeEndpoints` from the endpoint intersection conditions alone. -/
theorem eq_bridgeEndpoints_of_inter_eq {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y)
    {p q : G.Point} (hp : p ∈ X) (hq : q ∈ Y)
    (hPX : Metric.metricSegment G.Point p q ∩ (X : Set G.Point) = {p})
    (hPY : Metric.metricSegment G.Point p q ∩ (Y : Set G.Point) = {q}) :
    (p, q) = X.bridgeEndpoints Y hXY :=
  Metric.IsRealTree.eq_bridgeEndpoints_of_inter_eq X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected hXY hp hq hPX hPY

/-- The bridge between subtrees `X` and `Y`: the unique metric segment `[p, q]` joining `X` to `Y`
when they are disjoint, and `∅` otherwise. -/
noncomputable def bridge (X Y : Subtree G) : Set G.Point :=
  Metric.IsRealTree.bridge X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected

/-- Definitional unfolding of `Subtree.bridge`. -/
lemma bridge_def (X Y : Subtree G) :
    X.bridge Y = Metric.IsRealTree.bridge X.isCompact_carrier X.isConnected
      Y.isCompact_carrier Y.isConnected := rfl

/-- For disjoint subtrees `X` and `Y`, `X.bridge Y` is the metric segment joining their bridge
endpoints. -/
@[simp]
theorem bridge_of_disjoint {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    X.bridge Y =
      Metric.metricSegment G.Point (X.bridgeEndpoints Y hXY).1 (X.bridgeEndpoints Y hXY).2 :=
  Metric.IsRealTree.bridge_of_disjoint X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected hXY

/-- For overlapping subtrees `X` and `Y`, `X.bridge Y` is empty. -/
@[simp]
theorem bridge_of_not_disjoint {X Y : Subtree G} (hXY : ¬ Disjoint (X : Set G.Point) Y) :
    X.bridge Y = ∅ :=
  Metric.IsRealTree.bridge_of_not_disjoint X.isCompact_carrier X.isConnected
    Y.isCompact_carrier Y.isConnected hXY

/-- Every subtree bridge is closed in `G.Point`. -/
theorem isClosed_bridge (X Y : Subtree G) : IsClosed (X.bridge Y) := by
  by_cases hXY : Disjoint (X : Set G.Point) Y
  · rw [bridge_of_disjoint hXY]
    exact (Metric.IsRealTree.isCompact_metricSegment _ _).isClosed
  · rw [bridge_of_not_disjoint hXY]
    exact isClosed_empty

/-- For disjoint subtrees `X` and `Y`, `X.bridge Y` meets `X` only at its left endpoint. -/
theorem bridge_inter_left {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    X.bridge Y ∩ (X : Set G.Point) = {(X.bridgeEndpoints Y hXY).1} := by
  rw [bridge_of_disjoint hXY]
  exact Metric.IsRealTree.metricSegment_bridgeEndpoints_inter_left
    X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY

/-- For disjoint subtrees `X` and `Y`, `X.bridge Y` meets `Y` only at its right endpoint. -/
theorem bridge_inter_right {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    X.bridge Y ∩ (Y : Set G.Point) = {(X.bridgeEndpoints Y hXY).2} := by
  rw [bridge_of_disjoint hXY]
  exact Metric.IsRealTree.metricSegment_bridgeEndpoints_inter_right
    X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY

/-- The open interior of the bridge between disjoint subtrees `X` and `Y` is disjoint from `X`. -/
theorem disjoint_bridge_left {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    Disjoint (X.bridge Y \ {(X.bridgeEndpoints Y hXY).1, (X.bridgeEndpoints Y hXY).2})
      (X : Set G.Point) := by
  rw [Set.disjoint_left]
  rintro b ⟨hbP, hbpq⟩ hbX
  have hmem : b ∈ X.bridge Y ∩ (X : Set G.Point) := ⟨hbP, hbX⟩
  rw [bridge_inter_left hXY, Set.mem_singleton_iff] at hmem
  exact hbpq (Or.inl hmem)

/-- The open interior of the bridge between disjoint subtrees `X` and `Y` is disjoint from `Y`. -/
theorem disjoint_bridge_right {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    Disjoint (X.bridge Y \ {(X.bridgeEndpoints Y hXY).1, (X.bridgeEndpoints Y hXY).2})
      (Y : Set G.Point) := by
  rw [Set.disjoint_left]
  rintro b ⟨hbP, hbpq⟩ hbY
  have hmem : b ∈ X.bridge Y ∩ (Y : Set G.Point) := ⟨hbP, hbY⟩
  rw [bridge_inter_right hXY, Set.mem_singleton_iff] at hmem
  exact hbpq (Or.inr hmem)

/-- The join `X ∨ Y = X ∪ P ∪ Y` of two subtrees, the smallest subtree containing `X ∪ Y`. -/
noncomputable def join (X Y : Subtree G) : Subtree G where
  carrier := (X : Set G.Point) ∪ X.bridge Y ∪ Y
  isClosed := (X.isClosed.union (isClosed_bridge X Y)).union Y.isClosed
  isConnected := by
    by_cases hXY : Disjoint (X : Set G.Point) Y
    · have hB_conn : _root_.IsConnected (X.bridge Y) := by
        rw [bridge_of_disjoint hXY]
        exact Metric.IsRealTree.isConnected_metricSegment _ _
      have hXB : ((X : Set G.Point) ∩ X.bridge Y).Nonempty := by
        refine ⟨(X.bridgeEndpoints Y hXY).1, X.bridgeEndpoints_fst_mem Y hXY, ?_⟩
        rw [bridge_of_disjoint hXY]
        exact Metric.left_mem_metricSegment _ _
      have hBY : (((X : Set G.Point) ∪ X.bridge Y) ∩ Y).Nonempty := by
        refine ⟨(X.bridgeEndpoints Y hXY).2, Or.inr ?_, X.bridgeEndpoints_snd_mem Y hXY⟩
        rw [bridge_of_disjoint hXY]
        exact Metric.right_mem_metricSegment _ _
      exact (X.isConnected.union hXB hB_conn).union hBY Y.isConnected
    · rw [bridge_of_not_disjoint hXY, Set.union_empty]
      exact X.isConnected.union (Set.not_disjoint_iff_nonempty_inter.mp hXY) Y.isConnected

/-- `SemilatticeSup` instance on `Subtree G` with supremum `Subtree.join`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (Subtree G) :=
  { instPartialOrder with
    sup := Subtree.join
    le_sup_left := fun X Y _ hx ↦ Or.inl (Or.inl hx)
    le_sup_right := fun X Y _ hy ↦ Or.inr hy
    sup_le := fun X Y Z hXZ hYZ ↦ by
      rintro z ((hz | hz) | hz)
      · exact hXZ hz
      · by_cases hXY : Disjoint (X : Set G.Point) Y
        · rw [bridge_of_disjoint hXY] at hz
          exact (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
            Z.isGeodesicallyConvex_carrier)
            _ (hXZ (X.bridgeEndpoints_fst_mem Y hXY))
            _ (hYZ (X.bridgeEndpoints_snd_mem Y hXY)) hz
        · rw [bridge_of_not_disjoint hXY] at hz
          exact hz.elim
      · exact hYZ hz }

lemma sup_def (X Y : Subtree G) : X ⊔ Y = X.join Y := rfl

@[simp, grind =]
lemma coe_sup (X Y : Subtree G) :
    ((X ⊔ Y : Subtree G) : Set G.Point) = (X : Set G.Point) ∪ X.bridge Y ∪ Y := rfl

lemma coe_join (X Y : Subtree G) :
    ((X.join Y : Subtree G) : Set G.Point) = (X : Set G.Point) ∪ X.bridge Y ∪ Y := rfl

lemma le_iff_subset {X Y : Subtree G} : X ≤ Y ↔ (X : Set G.Point) ⊆ Y := Iff.rfl

end ConstructorsAndOrder

/-! ### 3. Length, Gap Distance, Crawling Metric, and Fixed-Length Subspace -/

section LengthAndGap

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- Total length $\mu(X)$ of a subtree `X`. -/
noncomputable def len (X : Subtree G) : ℝ := G.lengthMeasure.real (X : Set G.Point)

/-- Definitional unfolding of `Subtree.len`. -/
lemma len_def (X : Subtree G) : X.len = G.lengthMeasure.real (X : Set G.Point) := rfl

/-- The length of every subtree is nonnegative. -/
lemma len_nonneg (X : Subtree G) : 0 ≤ X.len := MeasureTheory.measureReal_nonneg

@[simp, grind =]
lemma len_singleton (x : G.Point) : (singleton x : Subtree G).len = 0 := by
  rw [len_def, coe_singleton, G.lengthMeasure_real_singleton]

/-- Total length of the whole-tree subtree `⊤ : Subtree G` equals the sum of edge lengths. -/
theorem len_top [Fintype BEdge] : (⊤ : Subtree G).len = ∑ e : BEdge, G.edgeLen e := by
  have := (Fact.out : G.IsMetricTree).isEmpty_ray
  rw [len_def, coe_top, G.lengthMeasure_real_univ]

/-- Total length of `⊤ : Subtree G` as a `tsum` over `BEdge` without requiring `[Fintype BEdge]`. -/
theorem len_top_eq_tsum : (⊤ : Subtree G).len = ∑' e : BEdge, G.edgeLen e := by
  have := (Fact.out : G.IsMetricTree).finite_bEdge
  cases nonempty_fintype BEdge
  rw [tsum_fintype, len_top]

/-- Length of subtrees is monotone with respect to inclusion. -/
@[gcongr]
theorem len_mono {X Y : Subtree G} (h : X ≤ Y) : X.len ≤ Y.len := by
  have := (Fact.out : G.IsMetricTree).finite_bEdge
  have := (Fact.out : G.IsMetricTree).isEmpty_ray
  exact MeasureTheory.measureReal_mono (le_iff_subset.mp h)
    (MeasureTheory.measure_ne_top G.lengthMeasure _)

/-- Gap distance $d_T(X, Y) = \min \{ d_T(x, y) : x \in X,\, y \in Y \}$ between subtrees. -/
noncomputable def gapDist (X Y : Subtree G) : ℝ := Metric.setDist (X : Set G.Point) Y

/-- Definitional unfolding of `Subtree.gapDist`. -/
lemma gapDist_def (X Y : Subtree G) : X.gapDist Y = Metric.setDist (X : Set G.Point) Y := rfl

/-- Gap distance between subtrees is nonnegative. -/
lemma gapDist_nonneg (X Y : Subtree G) : 0 ≤ X.gapDist Y := Metric.setDist_nonneg _ _

/-- Gap distance between subtrees is symmetric. -/
lemma gapDist_comm (X Y : Subtree G) : X.gapDist Y = Y.gapDist X := Metric.setDist_comm _ _

@[simp, grind =]
lemma gapDist_self (X : Subtree G) : X.gapDist X = 0 :=
  Metric.setDist_eq_zero_of_inter_nonempty (by simpa using X.nonempty_carrier)

/-- Two subtrees have zero gap distance if and only if they intersect. -/
theorem gapDist_eq_zero_iff (X Y : Subtree G) :
    X.gapDist Y = 0 ↔ ((X : Set G.Point) ∩ Y).Nonempty :=
  Metric.setDist_eq_zero_iff_of_isCompact
    X.isCompact_carrier X.nonempty_carrier Y.isCompact_carrier Y.nonempty_carrier

/-- Two subtrees have strictly positive gap distance if and only if they are disjoint. -/
theorem gapDist_pos_iff (X Y : Subtree G) :
    0 < X.gapDist Y ↔ Disjoint (X : Set G.Point) Y :=
  Metric.setDist_pos_iff_disjoint_of_isCompact
    X.isCompact_carrier X.nonempty_carrier Y.isCompact_carrier Y.nonempty_carrier

/-- Compactness realizes `X.gapDist Y` as `dist x y` for some `x ∈ X` and `y ∈ Y`. -/
theorem exists_mem_gapDist_eq_dist (X Y : Subtree G) :
    ∃ x ∈ X, ∃ y ∈ Y, X.gapDist Y = dist x y :=
  X.isCompact_carrier.exists_mem_setDist_eq_dist
    X.nonempty_carrier Y.isCompact_carrier Y.nonempty_carrier

/-- For disjoint subtrees `X` and `Y`, `X.gapDist Y` equals the distance between their bridge
endpoints. -/
theorem gapDist_eq_dist_bridgeEndpoints {X Y : Subtree G} (hXY : Disjoint (X : Set G.Point) Y) :
    X.gapDist Y = dist (X.bridgeEndpoints Y hXY).1 (X.bridgeEndpoints Y hXY).2 :=
  Metric.IsRealTree.setDist_eq_dist_bridgeEndpoints
    X.isCompact_carrier X.isConnected Y.isCompact_carrier Y.isConnected hXY

@[simp, grind =]
lemma gapDist_singleton (x y : G.Point) :
    (singleton x : Subtree G).gapDist (singleton y) = dist x y := by
  rw [gapDist_def, coe_singleton, coe_singleton, Metric.setDist_singleton_left,
    Metric.infDist_singleton]

end LengthAndGap

end Subtree

section CrawlingMetric

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- Parameterized crawling distance $d_\lambda(X, Y) := \lambda \mu(X \triangle Y) + d_T(X, Y)$ on
subtrees of `G`. -/
noncomputable def crawlingDistLambda (lam : ℝ) (X Y : Subtree G) : ℝ :=
  lam * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) + X.gapDist Y

/-- Definitional unfolding of `crawlingDistLambda`. -/
lemma crawlingDistLambda_def (lam : ℝ) (X Y : Subtree G) :
    crawlingDistLambda lam X Y =
      lam * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) + X.gapDist Y := rfl

/-- When `0 ≤ lam`, `crawlingDistLambda lam X Y` is nonnegative. -/
theorem crawlingDistLambda_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (X Y : Subtree G) :
    0 ≤ crawlingDistLambda lam X Y :=
  add_nonneg (mul_nonneg hlam MeasureTheory.measureReal_nonneg) (X.gapDist_nonneg Y)

@[simp, grind =]
lemma crawlingDistLambda_self (lam : ℝ) (X : Subtree G) : crawlingDistLambda lam X X = 0 := by
  simp [crawlingDistLambda_def]

/-- Symmetry of `crawlingDistLambda`. -/
theorem crawlingDistLambda_comm (lam : ℝ) (X Y : Subtree G) :
    crawlingDistLambda lam X Y = crawlingDistLambda lam Y X := by
  rw [crawlingDistLambda_def, crawlingDistLambda_def, symmDiff_comm, X.gapDist_comm Y]

/-- For overlapping subtrees `X` and `Y`, `crawlingDistLambda lam X Y` reduces to
`lam * G.lengthMeasure.real (X ∆ Y)`. -/
theorem crawlingDistLambda_eq_of_not_disjoint (lam : ℝ) {X Y : Subtree G}
    (h : ¬ Disjoint (X : Set G.Point) Y) :
    crawlingDistLambda lam X Y = lam * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) := by
  rw [crawlingDistLambda_def,
    (X.gapDist_eq_zero_iff Y).mpr (Set.not_disjoint_iff_nonempty_inter.mp h), add_zero]

/-- The crawling metric $d(X, Y) := \frac{1}{2} \mu(X \triangle Y) + d_T(X, Y)$ on subtrees of a
finite metric tree `G`. -/
noncomputable def crawlingDist (X Y : Subtree G) : ℝ := crawlingDistLambda (1 / 2) X Y

/-- Definitional unfolding of `crawlingDist` as `crawlingDistLambda (1 / 2)`. -/
lemma crawlingDist_def (X Y : Subtree G) :
    crawlingDist X Y = crawlingDistLambda (1 / 2) X Y := rfl

/-- Explicit formula `crawlingDist X Y = (1 / 2) * μ(X ∆ Y) + X.gapDist Y`. -/
lemma crawlingDist_eq (X Y : Subtree G) :
    crawlingDist X Y = (1 / 2 : ℝ) * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) + X.gapDist Y :=
  rfl

/-- `crawlingDist` is always nonnegative. -/
theorem crawlingDist_nonneg (X Y : Subtree G) : 0 ≤ crawlingDist X Y :=
  crawlingDistLambda_nonneg (by norm_num) X Y

@[simp, grind =]
lemma crawlingDist_self (X : Subtree G) : crawlingDist X X = 0 :=
  crawlingDistLambda_self (1 / 2) X

/-- Symmetry of `crawlingDist`. -/
theorem crawlingDist_comm (X Y : Subtree G) : crawlingDist X Y = crawlingDist Y X :=
  crawlingDistLambda_comm (1 / 2) X Y

/-- For overlapping subtrees `X` and `Y`, `crawlingDist X Y` equals
`(1 / 2) * G.lengthMeasure.real (X ∆ Y)`. -/
theorem crawlingDist_eq_of_not_disjoint {X Y : Subtree G} (h : ¬ Disjoint (X : Set G.Point) Y) :
    crawlingDist X Y = (1 / 2 : ℝ) * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) :=
  crawlingDistLambda_eq_of_not_disjoint (1 / 2) h

end CrawlingMetric

/-- Subspace $\mathcal{S}_L = \{ X \in \mathcal{S} : \mu(X) = L \}$ of subtrees of fixed total
length `L`. -/
abbrev SubtreeOfLen {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (L : ℝ) :=
  { X : Subtree G // X.len = L }

/-! ### 4. Figure 1 Concrete Branching Witness -/

section Fig1Witness

/-- Five-vertex, four-edge branching tree from Figure 1, with edge lengths `3, 2, 4, 3/2`. -/
noncomputable def fig1Tree : MetricGraph (Fin 5) (Fin 4) Empty :=
  ofEdgeLen
    (fun | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 2)
    (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4)
    (fun | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 3 / 2)
    (by intro e; fin_cases e <;> norm_num)
    Empty.elim

lemma fig1Tree_def :
    fig1Tree = ofEdgeLen
      (fun | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 2)
      (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4)
      (fun | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 3 / 2)
      (by intro e; fin_cases e <;> norm_num)
      Empty.elim := rfl

private lemma fig1Tree_walkFromZero (v : Fin 5) : Nonempty (fig1Tree.Walk 0 v) := by
  fin_cases v
  · exact ⟨Walk.nil 0⟩
  · exact ⟨Walk.consFwd (G := fig1Tree) 0 rfl rfl (Walk.nil 1)⟩
  · exact ⟨Walk.consFwd (G := fig1Tree) 1 rfl rfl (Walk.nil 2)⟩
  · exact ⟨Walk.consFwd (G := fig1Tree) 1 rfl rfl (Walk.consFwd 2 rfl rfl (Walk.nil 3))⟩
  · exact ⟨Walk.consFwd (G := fig1Tree) 1 rfl rfl (Walk.consFwd 3 rfl rfl (Walk.nil 4))⟩

/-- `Fact` instance witnessing that `fig1Tree` is a finite metric tree. -/
instance instFactIsMetricTreeFig1Tree : Fact fig1Tree.IsMetricTree := by
  refine ⟨(isMetricTree_iff_card_eq fig1Tree).mpr ⟨⟨⟨0⟩, fun u v ↦ ?_⟩, inferInstance, by decide⟩⟩
  obtain ⟨p⟩ := fig1Tree_walkFromZero u
  obtain ⟨q⟩ := fig1Tree_walkFromZero v
  exact ⟨p.reverse.append q⟩

/-- Concrete branching subtree $X$ of `fig1Tree` from Figure 1, covering `[0, 3/2]`
on edge `0`, all of edge `1` (`[0, 2]`), `[0, 2]` on edge `2`, and all of edge `3` (`[0, 3/2]`). -/
noncomputable def fig1Subtree : Subtree fig1Tree :=
  let s0 := fig1Tree.edgeMap 0 '' Set.Icc 0 (3 / 2)
  let s1 := fig1Tree.edgeMap 1 '' Set.Icc 0 2
  let s2 := fig1Tree.edgeMap 2 '' Set.Icc 0 2
  let s3 := fig1Tree.edgeMap 3 '' Set.Icc 0 (3 / 2)
  have h01 : (s0 ∩ s1).Nonempty := ⟨.vertex 0,
    ⟨0, ⟨le_rfl, by norm_num⟩, fig1Tree.edgeMap_zero 0⟩,
    ⟨0, ⟨le_rfl, by norm_num⟩, fig1Tree.edgeMap_zero 1⟩⟩
  have hv2_1 : (Point.vertex 2 : fig1Tree.Point) ∈ s1 :=
    ⟨2, ⟨by norm_num, le_rfl⟩, by
      have hlen : fig1Tree.edgeLen 1 = 2 := rfl
      have htgt : fig1Tree.tgt 1 = 2 := rfl
      rw [← hlen, fig1Tree.edgeMap_edgeLen 1, htgt]⟩
  have h12 : ((s0 ∪ s1) ∩ s2).Nonempty := ⟨.vertex 2, Or.inr hv2_1,
    ⟨0, ⟨le_rfl, by norm_num⟩, fig1Tree.edgeMap_zero 2⟩⟩
  have h23 : ((s0 ∪ s1 ∪ s2) ∩ s3).Nonempty := ⟨.vertex 2, Or.inl (Or.inr hv2_1),
    ⟨0, ⟨le_rfl, by norm_num⟩, fig1Tree.edgeMap_zero 3⟩⟩
  { carrier := s0 ∪ s1 ∪ s2 ∪ s3
    isClosed :=
      (((isCompact_Icc.image (fig1Tree.continuous_edgeMap 0)).isClosed.union
        (isCompact_Icc.image (fig1Tree.continuous_edgeMap 1)).isClosed).union
        (isCompact_Icc.image (fig1Tree.continuous_edgeMap 2)).isClosed).union
        (isCompact_Icc.image (fig1Tree.continuous_edgeMap 3)).isClosed
    isConnected :=
      ((((isConnected_Icc (by norm_num)).image (fig1Tree.edgeMap 0)
          (fig1Tree.continuous_edgeMap 0).continuousOn).union h01
        ((isConnected_Icc (by norm_num)).image (fig1Tree.edgeMap 1)
          (fig1Tree.continuous_edgeMap 1).continuousOn)).union h12
        ((isConnected_Icc (by norm_num)).image (fig1Tree.edgeMap 2)
          (fig1Tree.continuous_edgeMap 2).continuousOn)).union h23
        ((isConnected_Icc (by norm_num)).image (fig1Tree.edgeMap 3)
          (fig1Tree.continuous_edgeMap 3).continuousOn) }

lemma fig1Subtree_def :
    (fig1Subtree : Set fig1Tree.Point) =
      (fig1Tree.edgeMap 0 '' Set.Icc 0 (3 / 2)) ∪
      (fig1Tree.edgeMap 1 '' Set.Icc 0 2) ∪
      (fig1Tree.edgeMap 2 '' Set.Icc 0 2) ∪
      (fig1Tree.edgeMap 3 '' Set.Icc 0 (3 / 2)) := rfl

private noncomputable def fig1PieceLen : Fin 4 → ℝ
  | 0 => 3 / 2
  | 1 => 2
  | 2 => 2
  | 3 => 3 / 2

private lemma fig1Subtree_eq_iUnion :
    (fig1Subtree : Set fig1Tree.Point) =
      ⋃ e : Fin 4, fig1Tree.edgeMap e '' Set.Icc 0 (fig1PieceLen e) := by
  rw [fig1Subtree_def]; ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨e, he⟩
    fin_cases e <;> simp only [fig1PieceLen] at he
    · exact Or.inl (Or.inl (Or.inl he))
    · exact Or.inl (Or.inl (Or.inr he))
    · exact Or.inl (Or.inr he)
    · exact Or.inr he

private lemma preimage_edgeMap_image_inter_Ioo_of_ne {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) {e e' : BEdge} (hne : e ≠ e') (s : Set ℝ) :
    G.edgeMap e ⁻¹' (G.edgeMap e' '' s) ∩ Set.Ioo 0 (G.edgeLen e) = ∅ := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨u, -, hu⟩ ht
  rw [G.edgeMap_of_mem_Ioo e ht] at hu
  by_cases hu0 : u ≤ 0
  · rw [G.edgeMap_of_le_zero e' hu0] at hu; cases hu
  · by_cases hul : G.edgeLen e' ≤ u
    · rw [G.edgeMap_of_ge_edgeLen e' hul] at hu; cases hu
    · rw [G.edgeMap_of_mem_Ioo e' ⟨not_le.mp hu0, not_le.mp hul⟩] at hu
      injection hu with hee _
      exact hne hee.symm

private lemma volume_real_preimage_edgeMap_image_Icc {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) (e : BEdge) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ G.edgeLen e) :
    volume.real (G.edgeMap e ⁻¹' (G.edgeMap e '' Set.Icc 0 b) ∩ Set.Ioo 0 (G.edgeLen e)) = b := by
  let A := G.edgeMap e ⁻¹' (G.edgeMap e '' Set.Icc 0 b) ∩ Set.Ioo 0 (G.edgeLen e)
  have hsub₁ : Set.Ioo 0 b ⊆ A := fun t ht ↦
    ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ht.1, ht.2.trans_le hb⟩
  have hsub₂ : A ⊆ Set.Ioc 0 b := by
    rintro t ⟨⟨u, hu, hu_eq⟩, ht⟩
    rw [G.edgeMap_of_mem_Ioo e ht] at hu_eq
    have hu_pos : 0 < u := by
      by_contra hle; rw [G.edgeMap_of_le_zero e (not_lt.mp hle)] at hu_eq; cases hu_eq
    have hu_lt : u < G.edgeLen e := by
      by_contra hle; rw [G.edgeMap_of_ge_edgeLen e (not_lt.mp hle)] at hu_eq; cases hu_eq
    rw [G.edgeMap_of_mem_Ioo e ⟨hu_pos, hu_lt⟩] at hu_eq
    injection hu_eq with _ hval
    have hut : u = t := Subtype.mk.inj hval
    exact ⟨ht.1, hut ▸ hu.2⟩
  have hvol : volume A = ENNReal.ofReal b := le_antisymm
    ((measure_mono hsub₂).trans_eq (by rw [Real.volume_Ioc, sub_zero]))
    ((by rw [Real.volume_Ioo, sub_zero] : ENNReal.ofReal b = volume (Set.Ioo 0 b)).trans_le
      (measure_mono hsub₁))
  rw [Measure.real_def, hvol, ENNReal.toReal_ofReal hb0]

private lemma fig1_edgeMeasure_real (e : Fin 4) :
    (fig1Tree.edgeMeasure e).real (fig1Subtree : Set fig1Tree.Point) = fig1PieceLen e := by
  have hinter : fig1Tree.edgeMap e ⁻¹' (fig1Subtree : Set fig1Tree.Point) ∩
      Set.Ioo 0 (fig1Tree.edgeLen e) =
      fig1Tree.edgeMap e ⁻¹' (fig1Tree.edgeMap e '' Set.Icc 0 (fig1PieceLen e)) ∩
        Set.Ioo 0 (fig1Tree.edgeLen e) := by
    rw [fig1Subtree_eq_iUnion, preimage_iUnion, iUnion_inter]
    refine le_antisymm (iUnion_subset fun i ↦ ?_) (fun _ hx ↦ mem_iUnion.mpr ⟨e, hx⟩)
    by_cases hi : i = e
    · subst hi; exact Subset.rfl
    · rw [preimage_edgeMap_image_inter_Ioo_of_ne fig1Tree (Ne.symm hi)]
      exact empty_subset _
  rw [fig1Tree.edgeMeasure_real_apply e, hinter]
  have hnonneg : 0 ≤ fig1PieceLen e := by fin_cases e <;> norm_num [fig1PieceLen]
  have hle : fig1PieceLen e ≤ fig1Tree.edgeLen e := by
    fin_cases e <;> norm_num [fig1PieceLen, fig1Tree_def]
  exact volume_real_preimage_edgeMap_image_Icc fig1Tree e hnonneg hle

/-- Length witness for Figure 1: `fig1Subtree.len = 7`. -/
theorem fig1Subtree_len : fig1Subtree.len = 7 := by
  rw [Subtree.len_def, fig1Tree.lengthMeasure_real_eq_sum, Fin.sum_univ_four,
    fig1_edgeMeasure_real 0, fig1_edgeMeasure_real 1, fig1_edgeMeasure_real 2,
    fig1_edgeMeasure_real 3]
  norm_num [fig1PieceLen]

end Fig1Witness

end Papers.arxiv_2610_24448
