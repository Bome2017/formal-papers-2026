module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Crisóstomo Parejas and Richard Javier
   Cubas Becerra, "Invariant measures with full support and approximation by zero-entropy systems
   in the $C^0$-Gromov--Hausdorff topology", arXiv:2604.02810 (v1),
   https://arxiv.org/abs/2604.02810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import PaperLib.Probability.Ergodic.ErgodicDecomposition
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Preliminaries: $C^0$-Gromov--Hausdorff Distance, Entropy, and Ergodic Decomposition

This module formalizes the foundational metric, topological-dynamical, and ergodic-theoretic
preliminaries of Jorge Crisóstomo and Richard Cubas (`arXiv:2604.02810v1`, Section 2) in Lean with
standard axioms:

- **$\Delta$-isometries and the $C^0$-Gromov--Hausdorff distance**: pairwise distance distortion
  `mapDistortion`, $\Delta$-isometries `IsDeltaIsometry`, the Gromov--Hausdorff pair distance
  `ghPairDist` together with quantitative equivalence bounds against `GromovHausdorff.ghDist`, the
  uniform distance `uniformDist`, the $C^0$-Gromov--Hausdorff distance `c0GromovHausdorffDist` of
  Arbieto--Morales, and family approximation `CompactMetricMap` / `IsC0GHApproximatedBy`.
- **Topological entropy on finite phase spaces**: separated-set limit bridge
  `tendsto_separated_coverEntropy_univ`, finite cardinality bound
  `metricSepMaxcard_univ_le_natCard`, and vanishing of Bowen--Dinaburg topological entropy on
  nonempty finite pseudometric spaces `coverEntropy_univ_eq_zero_of_finite`.
- **Invariant measures, full support, ergodic decomposition, and dense positive orbits**:
  characterizations of full support (`support_eq_univ_iff_isOpenPosMeasure`) and ergodicity
  (`ergodic_prob_iff_forall_preimage_eq`), support invariance under measure-preserving continuous
  maps and homeomorphisms, the measurable partition form of the ergodic decomposition theorem
  (`ErgodicDecompositionPartition`, `ergodicDecompositionPartition`,
  `exists_ergodic_decomposition_partition`) together with positive-measure ergodic component
  extraction (`exists_ergodic_component_measure_pos`), and dense positive orbits and topological
  transitivity on the support of an invariant ergodic probability measure
  (`exists_dense_orbit_support_of_ergodic`, `exists_dense_orbit_restrict_support_of_ergodic`,
  `isTopologicallyTransitive_restrict_support_of_ergodic`).

## Main declarations

- `Papers.arxiv_2604_02810.mapDistortion`, `Papers.arxiv_2604_02810.IsDeltaIsometry`,
  `Papers.arxiv_2604_02810.ghPairDist`,
  `Papers.arxiv_2604_02810.ghDist_le_three_halves_ghPairDist`,
  `Papers.arxiv_2604_02810.ghPairDist_le_two_mul_ghDist`: metric distortion, $\Delta$-isometries,
  and Gromov--Hausdorff pair distance vs `GromovHausdorff.ghDist`.
- `Papers.arxiv_2604_02810.uniformDist`, `Papers.arxiv_2604_02810.c0GromovHausdorffDist`,
  `Papers.arxiv_2604_02810.CompactMetricMap`, `Papers.arxiv_2604_02810.IsC0GHApproximatedBy`:
  uniform distance, $C^0$-Gromov--Hausdorff distance, and $C^0$-Gromov--Hausdorff approximation.
- `Papers.arxiv_2604_02810.coverEntropy_univ_eq_zero_of_finite`: every self-map of a nonempty
  finite pseudometric space has zero topological entropy.
- `Papers.arxiv_2604_02810.ErgodicDecompositionPartition`,
  `Papers.arxiv_2604_02810.ergodicDecompositionPartition`,
  `Papers.arxiv_2604_02810.exists_ergodic_decomposition_partition`,
  `Papers.arxiv_2604_02810.exists_ergodic_component_measure_pos`: partition ergodic decomposition
  and positive-measure ergodic component selection.
- `Papers.arxiv_2604_02810.exists_dense_orbit_support_of_ergodic`,
  `Papers.arxiv_2604_02810.exists_dense_orbit_restrict_support_of_ergodic`,
  `Papers.arxiv_2604_02810.isTopologicallyTransitive_restrict_support_of_ergodic`: dense positive
  orbits and topological transitivity on $\mathrm{supp}(\mu)$ for ergodic probability measures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02810v1`, Section 2):

- Definitions 2.1 & 2.2 ($\Delta$-isometries and $d_{GH}$): `mapDistortion`, `IsDeltaIsometry`,
  `isDeltaIsometry_iff`, `ofReal_mapDistortion_eq_mapEDistortion`, `IsDeltaIsometry.exists_dist_lt`,
  `isDeltaIsometry_of_bounds`, `ghPairDist`, `ghPairDist_lt_iff`,
  `ghDist_le_three_halves_ghPairDist`, `ghPairDist_le_two_mul_ghDist`.
- Definitions 2.3 & 2.4 ($d_{C^0}$, $d_{GH^0}$, and family approximation): `uniformDist`,
  `uniformDist_coe_eq_dist`, `c0GromovHausdorffDist`, `c0GromovHausdorffDist_lt_iff`,
  `c0GromovHausdorffDist_eq_of_isometryEquiv`, `CompactMetricMap`, `IsC0GHApproximatedBy`,
  `isC0GHApproximatedBy_iff_forall_pos`.
- Definition 2.5 & Lemma 2.6:
  `tendsto_separated_coverEntropy_univ`, `metricSepMaxcard_univ_le_natCard`,
  `coverEntropy_univ_eq_zero_of_finite`.
- Definitions 2.7 & 2.8 (support, full support, and ergodicity):
  `support_eq_univ_iff_isOpenPosMeasure`, `ergodic_prob_iff_forall_preimage_eq`,
  `mapsTo_support_of_measurePreserving`, `measurePreserving_symm_of_homeomorph`,
  `image_support_eq_of_homeomorph`, `symm_mem_support_of_homeomorph`.
- Theorem 2.9: `ErgodicDecompositionPartition`,
  `ergodicFiberPartition`, `ergodicFiberProj`, `ergodicFiberComponent`,
  `ergodicDecompositionPartition`, `exists_ergodic_decomposition_partition`,
  `exists_ergodic_component_measure_pos`.
- Lemma 2.10: `exists_dense_orbit_support_of_ergodic`,
  `exists_dense_orbit_restrict_support_of_ergodic`, `isPointTransitive_restrict_support_of_ergodic`,
  `isTopologicallyTransitive_restrict_support_of_ergodic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02810

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

universe u v w

/-! ### Section 2.1: $\Delta$-isometries, Gromov--Hausdorff distance, and $d_{GH^0}$ -/

section C0GromovHausdorff

section MapDistortionAndDeltaIsometry

/-- Supremum metric distortion $\sup_{x, x' \in X} |d^Y(i(x), i(x')) - d^X(x, x')|$ of a map
$i : X \to Y$ between metric spaces. -/
noncomputable def mapDistortion {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (i : X → Y) : ℝ :=
  sSup (Set.range fun p : X × X ↦ |dist (i p.1) (i p.2) - dist p.1 p.2|)

/-- Definitional unfolding of `mapDistortion`. -/
theorem mapDistortion_def {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (i : X → Y) :
    mapDistortion i = sSup (Set.range fun p : X × X ↦ |dist (i p.1) (i p.2) - dist p.1 p.2|) :=
  rfl

/-- On compact metric spaces, pairwise distance discrepancies $|d^Y(i(x), i(x')) - d^X(x, x')|$
are bounded above by $\mathrm{diam}(Y) + \mathrm{diam}(X)$. -/
theorem bddAbove_range_abs_dist_sub {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (i : X → Y) :
    BddAbove (Set.range fun p : X × X ↦ |dist (i p.1) (i p.2) - dist p.1 p.2|) := by
  refine ⟨Metric.diam (Set.univ : Set Y) + Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨⟨x, x'⟩, rfl⟩
  have hy : dist (i x) (i x') ≤ Metric.diam (Set.univ : Set Y) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hx : dist x x' ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [dist_nonneg (x := i x) (y := i x'), Metric.diam_nonneg (s := (Set.univ : Set Y))]
  · linarith [dist_nonneg (x := x) (y := x'), Metric.diam_nonneg (s := (Set.univ : Set X))]

/-- Every pair $(x, x') \in X \times X$ has distance discrepancy at most `mapDistortion i`. -/
theorem abs_dist_sub_le_mapDistortion {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (i : X → Y) (x x' : X) :
    |dist (i x) (i x') - dist x x'| ≤ mapDistortion i :=
  le_csSup (bddAbove_range_abs_dist_sub i)
    (Set.mem_range_self (f := fun p : X × X ↦ |dist (i p.1) (i p.2) - dist p.1 p.2|) (x, x'))

/-- `mapDistortion i` is always nonnegative on a nonempty compact metric space. -/
theorem mapDistortion_nonneg {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] (i : X → Y) : 0 ≤ mapDistortion i := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (abs_nonneg _).trans (abs_dist_sub_le_mapDistortion i x₀ x₀)

/-- Least-upper-bound characterization of `mapDistortion i`. -/
theorem mapDistortion_le_iff {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] {i : X → Y} {c : ℝ} :
    mapDistortion i ≤ c ↔ ∀ x x' : X, |dist (i x) (i x') - dist x x'| ≤ c := by
  refine ⟨fun h x x' ↦ (abs_dist_sub_le_mapDistortion i x x').trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨x, x'⟩, rfl⟩
  exact h x x'

/-- Every isometry on a nonempty compact metric space has zero metric distortion. -/
theorem mapDistortion_of_isometry {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] {i : X → Y} (hi : Isometry i) :
    mapDistortion i = 0 :=
  le_antisymm (mapDistortion_le_iff.mpr fun x x' ↦ by simp [hi.dist_eq]) (mapDistortion_nonneg i)

/-- The identity map on $X$ has zero metric distortion. -/
@[simp]
theorem mapDistortion_id {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    mapDistortion (id : X → X) = 0 :=
  mapDistortion_of_isometry isometry_id

/-- Bridge between real `mapDistortion` and extended `Metric.mapEDistortion` on nonempty compact
metric spaces. -/
theorem ofReal_mapDistortion_eq_mapEDistortion {X : Type u} {Y : Type v} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] (i : X → Y) :
    ENNReal.ofReal (mapDistortion i) = Metric.mapEDistortion i := by
  have hle : Metric.mapEDistortion i ≤ ENNReal.ofReal (mapDistortion i) :=
    Metric.mapEDistortion_le_iff.mpr fun x x' ↦ by
      rw [edist_dist, Real.dist_eq, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (abs_dist_sub_le_mapDistortion i x x')
  have hfin : Metric.mapEDistortion i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_) hle
  refine mapDistortion_le_iff.mpr fun x x' ↦ ?_
  have hed := Metric.edist_dist_le_mapEDistortion i x x'
  rw [edist_dist, Real.dist_eq, abs_sub_comm] at hed
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hfin hed

/-- A map $i : X \to Y$ (not necessarily continuous) between metric spaces is a $\Delta$-isometry
if both the Hausdorff distance $d_H(i(X), Y)$ and the pairwise distance distortion
$\sup_{x, x'} |d^Y(i(x), i(x')) - d^X(x, x')|$ are strictly less than $\Delta$. -/
def IsDeltaIsometry {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (Δ : ℝ)
    (i : X → Y) : Prop :=
  max (Metric.hausdorffDist (Set.range i) Set.univ) (mapDistortion i) < Δ

/-- Definitional unfolding of `IsDeltaIsometry`. -/
theorem isDeltaIsometry_def {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (Δ : ℝ)
    (i : X → Y) :
    IsDeltaIsometry Δ i =
      (max (Metric.hausdorffDist (Set.range i) Set.univ) (mapDistortion i) < Δ) :=
  rfl

/-- Logical characterization of `IsDeltaIsometry` as simultaneous strict bounds on Hausdorff
codensity and metric distortion. -/
@[simp, grind =]
theorem isDeltaIsometry_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {Δ : ℝ}
    {i : X → Y} :
    IsDeltaIsometry Δ i ↔
      Metric.hausdorffDist (Set.range i) Set.univ < Δ ∧ mapDistortion i < Δ :=
  max_lt_iff

/-- A $\Delta$-isometry has range at Hausdorff distance strictly less than $\Delta$ from $Y$. -/
theorem IsDeltaIsometry.hausdorffDist_lt {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {Δ : ℝ} {i : X → Y} (h : IsDeltaIsometry Δ i) :
    Metric.hausdorffDist (Set.range i) Set.univ < Δ :=
  (isDeltaIsometry_iff.mp h).1

/-- A $\Delta$-isometry has metric distortion strictly less than $\Delta$. -/
theorem IsDeltaIsometry.mapDistortion_lt {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {Δ : ℝ} {i : X → Y} (h : IsDeltaIsometry Δ i) :
    mapDistortion i < Δ :=
  (isDeltaIsometry_iff.mp h).2

/-- Pointwise distance preservation up to error strictly less than $\Delta$ for a
$\Delta$-isometry between compact metric spaces. -/
theorem IsDeltaIsometry.abs_dist_sub_lt {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {Δ : ℝ} {i : X → Y} (h : IsDeltaIsometry Δ i) (x x' : X) :
    |dist (i x) (i x') - dist x x'| < Δ :=
  (abs_dist_sub_le_mapDistortion i x x').trans_lt h.mapDistortion_lt

/-- Every scale $\Delta$ admitting a $\Delta$-isometry is strictly positive. -/
theorem IsDeltaIsometry.pos {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {Δ : ℝ}
    {i : X → Y} (h : IsDeltaIsometry Δ i) : 0 < Δ :=
  Metric.hausdorffDist_nonneg.trans_lt h.hausdorffDist_lt

/-- Monotonicity of `IsDeltaIsometry` in the tolerance $\Delta$. -/
theorem IsDeltaIsometry.mono {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {Δ₁ Δ₂ : ℝ}
    {i : X → Y} (hΔ : Δ₁ ≤ Δ₂) (h : IsDeltaIsometry Δ₁ i) :
    IsDeltaIsometry Δ₂ i :=
  lt_of_lt_of_le h hΔ

/-- Dense-image property of a $\Delta$-isometry: every $y \in Y$ lies at distance strictly less
than $\Delta$ from $i(x)$ for some $x \in X$. -/
theorem IsDeltaIsometry.exists_dist_lt {X : Type u} {Y : Type v} [MetricSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] {Δ : ℝ} {i : X → Y} (h : IsDeltaIsometry Δ i) (y : Y) :
    ∃ x : X, dist y (i x) < Δ := by
  have hfin : Metric.hausdorffEDist (Set.range i) Set.univ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty i)
      ⟨y, Set.mem_univ y⟩ (isCompact_univ.isBounded.subset (Set.subset_univ _))
      isCompact_univ.isBounded
  obtain ⟨_, ⟨x, rfl⟩, hxy⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' (Set.mem_univ y) h.hausdorffDist_lt hfin
  rw [dist_comm] at hxy
  exact ⟨x, hxy⟩

/-- Every isometric equivalence $e : X \simeq_i Y$ between nonempty compact metric spaces is a
$\Delta$-isometry for all $\Delta > 0$. -/
theorem isDeltaIsometry_of_isometryEquiv {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] {Δ : ℝ} (hΔ : 0 < Δ) (e : X ≃ᵢ Y) :
    IsDeltaIsometry Δ (⇑e) := by
  rw [isDeltaIsometry_iff, e.surjective.range_eq, Metric.hausdorffDist_self_zero,
    mapDistortion_of_isometry e.isometry]
  exact ⟨hΔ, hΔ⟩

/-- The identity map on $X$ is a $\Delta$-isometry for every $\Delta > 0$. -/
theorem isDeltaIsometry_id {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] {Δ : ℝ}
    (hΔ : 0 < Δ) : IsDeltaIsometry Δ (id : X → X) :=
  isDeltaIsometry_of_isometryEquiv hΔ (IsometryEquiv.refl X)

/-- Sufficient criterion for `IsDeltaIsometry` from a Hausdorff bound and a uniform pairwise
distortion bound $C < \Delta$. -/
theorem isDeltaIsometry_of_bounds {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] {Δ C : ℝ} {i : X → Y}
    (hhd : Metric.hausdorffDist (Set.range i) Set.univ < Δ) (hC : C < Δ)
    (hdist : ∀ x x' : X, |dist (i x) (i x') - dist x x'| ≤ C) :
    IsDeltaIsometry Δ i :=
  isDeltaIsometry_iff.mpr ⟨hhd, (mapDistortion_le_iff.mpr hdist).trans_lt hC⟩

private lemma isDeltaIsometry_const {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] (y₀ : Y) :
    IsDeltaIsometry (max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) + 1)
      (fun _ : X ↦ y₀) := by
  let D : ℝ := max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y))
  have hhd_le : Metric.hausdorffDist (Set.range fun _ : X ↦ y₀) Set.univ ≤
      Metric.diam (Set.univ : Set Y) := by
    have hunion : (Set.range fun _ : X ↦ y₀) ∪ Set.univ = (Set.univ : Set Y) :=
      Set.union_univ _
    simpa only [hunion] using Metric.hausdorffDist_le_diam (Set.range_nonempty (fun _ : X ↦ y₀))
      (isCompact_univ.isBounded.subset (Set.subset_univ _)) ⟨y₀, Set.mem_univ y₀⟩
      isCompact_univ.isBounded
  have hhd_lt : Metric.hausdorffDist (Set.range fun _ : X ↦ y₀) Set.univ < D + 1 :=
    (hhd_le.trans (le_max_right _ _)).trans_lt (lt_add_one D)
  refine isDeltaIsometry_of_bounds hhd_lt ((le_max_left _ _).trans_lt (lt_add_one D))
    fun x x' ↦ ?_
  simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ x')

end MapDistortionAndDeltaIsometry

section GHPairDist

/-- Pair-based Gromov--Hausdorff distance between metric spaces $X$ and $Y$, defined as the infimum
of $\Delta > 0$ admitting $\Delta$-isometries $i : X \to Y$ and $j : Y \to X$ (with nonempty scale
set when $X$ and $Y$ are nonempty and compact). -/
noncomputable def ghPairDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ :=
  sInf {Δ : ℝ | 0 < Δ ∧ ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j}

/-- Definitional unfolding of `ghPairDist`. -/
theorem ghPairDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghPairDist X Y = sInf {Δ : ℝ | 0 < Δ ∧
      ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j} :=
  rfl

/-- Lower-boundedness of the defining scale set for `ghPairDist X Y`. -/
theorem bddBelow_ghPairDist_set (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    BddBelow {Δ : ℝ | 0 < Δ ∧
      ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonemptiness of the defining scale set for `ghPairDist X Y` on nonempty compact metric
spaces. -/
theorem nonempty_ghPairDist_set (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    {Δ : ℝ | 0 < Δ ∧
      ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let Δ : ℝ := max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) + 1
  have hi : IsDeltaIsometry Δ (fun _ : X ↦ y₀) := isDeltaIsometry_const y₀
  have hj : IsDeltaIsometry Δ (fun _ : Y ↦ x₀) := by
    simpa only [Δ, max_comm] using isDeltaIsometry_const (X := Y) x₀
  exact ⟨Δ, hi.pos, _, _, hi, hj⟩

/-- `ghPairDist X Y` is always nonnegative on nonempty compact metric spaces. -/
theorem ghPairDist_nonneg (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    0 ≤ ghPairDist X Y :=
  le_csInf (nonempty_ghPairDist_set X Y) fun _ h ↦ h.1.le

/-- Self-distance under `ghPairDist` vanishes. -/
@[simp]
theorem ghPairDist_self (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghPairDist X X = 0 :=
  le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      exact csInf_le (bddBelow_ghPairDist_set X X)
        ⟨hε, id, id, isDeltaIsometry_id hε, isDeltaIsometry_id hε⟩)
    (ghPairDist_nonneg X X)

/-- Symmetry of `ghPairDist`. -/
theorem ghPairDist_symm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghPairDist X Y = ghPairDist Y X := by
  rw [ghPairDist_def, ghPairDist_def]
  congr 1
  ext Δ
  exact and_congr_right' ⟨fun ⟨i, j, hi, hj⟩ ↦ ⟨j, i, hj, hi⟩,
    fun ⟨j, i, hj, hi⟩ ↦ ⟨i, j, hi, hj⟩⟩

/-- Strict upper-bound characterization of `ghPairDist`: $d_{GH}(X, Y) < \delta$ if and only if
there exist $\delta$-isometries $i : X \to Y$ and $j : Y \to X$. -/
theorem ghPairDist_lt_iff {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {δ : ℝ} :
    ghPairDist X Y < δ ↔ ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry δ i ∧ IsDeltaIsometry δ j := by
  rw [ghPairDist_def, csInf_lt_iff (bddBelow_ghPairDist_set X Y) (nonempty_ghPairDist_set X Y)]
  constructor
  · rintro ⟨Δ, ⟨_, i, j, hi, hj⟩, hΔδ⟩
    exact ⟨i, j, hi.mono hΔδ.le, hj.mono hΔδ.le⟩
  · rintro ⟨i, j, hi, hj⟩
    let a : ℝ := max (Metric.hausdorffDist (Set.range i) Set.univ) (mapDistortion i)
    let b : ℝ := max (Metric.hausdorffDist (Set.range j) Set.univ) (mapDistortion j)
    let M : ℝ := max a b
    have hM_nonneg : 0 ≤ M :=
      Metric.hausdorffDist_nonneg.trans ((le_max_left _ _).trans (le_max_left a b))
    have hM_lt : M < δ := max_lt hi hj
    have hmid : M < (M + δ) / 2 := by linarith
    exact ⟨(M + δ) / 2, ⟨by linarith, i, j,
      (le_max_left a b).trans_lt hmid, (le_max_right a b).trans_lt hmid⟩, by linarith⟩

/-- Quantitative lower comparison against `GromovHausdorff.ghDist`:
$\mathrm{ghDist}(X, Y) \le \frac{3}{2}\,d_{GH}(X, Y)$. -/
theorem ghDist_le_three_halves_ghPairDist (X : Type u) (Y : Type v) [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist X Y ≤ (3 / 2 : ℝ) * ghPairDist X Y := by
  have hle_set : ∀ Δ ∈ {Δ : ℝ | 0 < Δ ∧
      ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j},
      (2 / 3 : ℝ) * GromovHausdorff.ghDist X Y ≤ Δ := by
    rintro Δ ⟨_, i, -, hi, -⟩
    have hgh : GromovHausdorff.ghDist X Y ≤ 0 + Δ / 2 + Δ :=
      GromovHausdorff.ghDist_le_of_approx_subsets (s := Set.univ) (fun x ↦ i x.1)
        (fun x ↦ ⟨x, Set.mem_univ x, by simp⟩)
        (fun y ↦ let ⟨x, hx⟩ := hi.exists_dist_lt y; ⟨⟨x, Set.mem_univ x⟩, hx.le⟩)
        (fun x y ↦ by rw [Subtype.dist_eq, abs_sub_comm]; exact (hi.abs_dist_sub_lt x.1 y.1).le)
    linarith
  have hinf := le_csInf (nonempty_ghPairDist_set X Y) hle_set
  rw [← ghPairDist_def] at hinf
  linarith

/-- Quantitative upper comparison against `GromovHausdorff.ghDist`:
$d_{GH}(X, Y) \le 2\,\mathrm{ghDist}(X, Y)$. -/
theorem ghPairDist_le_two_mul_ghDist (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghPairDist X Y ≤ 2 * GromovHausdorff.ghDist X Y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ιX := GromovHausdorff.optimalGHInjl X Y
  let ιY := GromovHausdorff.optimalGHInjr X Y
  have hιX : Isometry ιX := GromovHausdorff.isometry_optimalGHInjl X Y
  have hιY : Isometry ιY := GromovHausdorff.isometry_optimalGHInjr X Y
  have hfinXY : Metric.hausdorffEDist (Set.range ιX) (Set.range ιY) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty ιX)
      (Set.range_nonempty ιY) (isCompact_range hιX.continuous).isBounded
      (isCompact_range hιY.continuous).isBounded
  have hex_i : ∀ x : X, ∃ y : Y, dist (ιX x) (ιY y) ≤ GromovHausdorff.ghDist X Y := fun x ↦ by
    obtain ⟨_, ⟨y, rfl⟩, hd⟩ := (isCompact_range hιY.continuous).exists_infDist_eq_dist
      (Set.range_nonempty ιY) (ιX x)
    refine ⟨y, ?_⟩
    rw [← hd, ← GromovHausdorff.hausdorffDist_optimal]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) hfinXY
  have hex_j : ∀ y : Y, ∃ x : X, dist (ιY y) (ιX x) ≤ GromovHausdorff.ghDist X Y := fun y ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hd⟩ := (isCompact_range hιX.continuous).exists_infDist_eq_dist
      (Set.range_nonempty ιX) (ιY y)
    refine ⟨x, ?_⟩
    rw [← hd, ← GromovHausdorff.hausdorffDist_optimal, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y)
      (by rwa [Metric.hausdorffEDist_comm])
  choose i hi using hex_i
  choose j hj using hex_j
  have h2gh_nonneg : 0 ≤ 2 * GromovHausdorff.ghDist X Y := mul_nonneg zero_le_two dist_nonneg
  have hlt : 2 * GromovHausdorff.ghDist X Y < 2 * GromovHausdorff.ghDist X Y + ε :=
    lt_add_of_pos_right _ hε
  refine (ghPairDist_lt_iff.mpr ⟨i, j, ?_, ?_⟩).le
  · refine isDeltaIsometry_of_bounds ?_ hlt fun x x' ↦ ?_
    · refine (Metric.hausdorffDist_le_of_mem_dist h2gh_nonneg
        (fun z _ ↦ ⟨z, Set.mem_univ z, by simpa only [dist_self] using h2gh_nonneg⟩)
        fun y _ ↦ ⟨i (j y), Set.mem_range_self _, ?_⟩).trans_lt hlt
      rw [← hιY.dist_eq y (i (j y))]
      exact (dist_triangle (ιY y) (ιX (j y)) (ιY (i (j y)))).trans
        ((add_le_add (hj y) (hi (j y))).trans_eq (two_mul _).symm)
    · rw [← hιY.dist_eq (i x) (i x'), ← hιX.dist_eq x x', abs_sub_le_iff]
      exact ⟨by linarith [dist_triangle4 (ιY (i x)) (ιX x) (ιX x') (ιY (i x')),
          dist_comm (ιY (i x)) (ιX x), hi x, hi x'],
        by linarith [dist_triangle4 (ιX x) (ιY (i x)) (ιY (i x')) (ιX x'),
          dist_comm (ιY (i x')) (ιX x'), hi x, hi x']⟩
  · refine isDeltaIsometry_of_bounds ?_ hlt fun y y' ↦ ?_
    · refine (Metric.hausdorffDist_le_of_mem_dist h2gh_nonneg
        (fun z _ ↦ ⟨z, Set.mem_univ z, by simpa only [dist_self] using h2gh_nonneg⟩)
        fun x _ ↦ ⟨j (i x), Set.mem_range_self _, ?_⟩).trans_lt hlt
      rw [← hιX.dist_eq x (j (i x))]
      exact (dist_triangle (ιX x) (ιY (i x)) (ιX (j (i x)))).trans
        ((add_le_add (hi x) (hj (i x))).trans_eq (two_mul _).symm)
    · rw [← hιX.dist_eq (j y) (j y'), ← hιY.dist_eq y y', abs_sub_le_iff]
      exact ⟨by linarith [dist_triangle4 (ιX (j y)) (ιY y) (ιY y') (ιX (j y')),
          dist_comm (ιX (j y)) (ιY y), hj y, hj y'],
        by linarith [dist_triangle4 (ιY y) (ιX (j y)) (ιX (j y')) (ιY y'),
          dist_comm (ιX (j y')) (ιY y'), hj y, hj y']⟩

end GHPairDist

section UniformDist

/-- Uniform supremum distance $d_{C^0}(u, v) = \sup_{z \in Z} d^W(u(z), v(z))$ between maps into a
metric space $W$. -/
noncomputable def uniformDist {Z : Type u} {W : Type v} [MetricSpace W] (u v : Z → W) : ℝ :=
  sSup (Set.range fun z : Z ↦ dist (u z) (v z))

/-- Definitional unfolding of `uniformDist`. -/
theorem uniformDist_def {Z : Type u} {W : Type v} [MetricSpace W] (u v : Z → W) :
    uniformDist u v = sSup (Set.range fun z : Z ↦ dist (u z) (v z)) :=
  rfl

/-- Pointwise distances $d^W(u(z), v(z))$ into a compact metric space $W$ are bounded above by
$\mathrm{diam}(W)$. -/
theorem bddAbove_range_dist {Z : Type u} {W : Type v} [MetricSpace W] [CompactSpace W]
    (u v : Z → W) :
    BddAbove (Set.range fun z : Z ↦ dist (u z) (v z)) := by
  refine ⟨Metric.diam (Set.univ : Set W), ?_⟩
  rintro _ ⟨z, rfl⟩
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (u z))
    (Set.mem_univ (v z))

/-- Pointwise evaluation bound $d^W(u(z), v(z)) \le d_{C^0}(u, v)$. -/
theorem dist_le_uniformDist {Z : Type u} {W : Type v} [MetricSpace W] [CompactSpace W]
    (u v : Z → W) (z : Z) :
    dist (u z) (v z) ≤ uniformDist u v :=
  le_csSup (bddAbove_range_dist u v) (Set.mem_range_self (f := fun z ↦ dist (u z) (v z)) z)

/-- `uniformDist u v` is always nonnegative on a nonempty domain. -/
theorem uniformDist_nonneg {Z : Type u} {W : Type v} [Nonempty Z] [MetricSpace W] [CompactSpace W]
    (u v : Z → W) : 0 ≤ uniformDist u v := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact dist_nonneg.trans (dist_le_uniformDist u v z₀)

/-- Least-upper-bound characterization of `uniformDist`. -/
theorem uniformDist_le_iff {Z : Type u} {W : Type v} [Nonempty Z] [MetricSpace W] [CompactSpace W]
    {u v : Z → W} {c : ℝ} :
    uniformDist u v ≤ c ↔ ∀ z : Z, dist (u z) (v z) ≤ c := by
  refine ⟨fun h z ↦ (dist_le_uniformDist u v z).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact h z

/-- Self-distance under `uniformDist` vanishes. -/
@[simp]
theorem uniformDist_self {Z : Type u} {W : Type v} [Nonempty Z] [MetricSpace W] [CompactSpace W]
    (u : Z → W) : uniformDist u u = 0 :=
  le_antisymm (uniformDist_le_iff.mpr fun _ ↦ by simp) (uniformDist_nonneg u u)

/-- Symmetry of `uniformDist`. -/
theorem uniformDist_comm {Z : Type u} {W : Type v} [MetricSpace W] (u v : Z → W) :
    uniformDist u v = uniformDist v u := by
  simp only [uniformDist_def, dist_comm]

/-- Triangle inequality for `uniformDist`. -/
theorem uniformDist_triangle {Z : Type u} {W : Type v} [Nonempty Z] [MetricSpace W]
    [CompactSpace W] (u v w : Z → W) :
    uniformDist u w ≤ uniformDist u v + uniformDist v w :=
  uniformDist_le_iff.mpr fun z ↦
    (dist_triangle (u z) (v z) (w z)).trans
      (add_le_add (dist_le_uniformDist u v z) (dist_le_uniformDist v w z))

/-- Strict upper bound on `uniformDist u v` from a uniform pointwise bound $C < \delta$. -/
theorem uniformDist_lt_of_forall_le_of_lt {Z : Type u} {W : Type v} [Nonempty Z] [MetricSpace W]
    [CompactSpace W] {u v : Z → W} {C δ : ℝ}
    (h : ∀ z : Z, dist (u z) (v z) ≤ C) (hlt : C < δ) :
    uniformDist u v < δ :=
  (uniformDist_le_iff.mpr h).trans_lt hlt

/-- For continuous maps $u, v \in C(Z, W)$ on a nonempty compact space $Z$, `uniformDist` coincides
with the $C^0$ metric `dist u v`. -/
theorem uniformDist_coe_eq_dist {Z : Type u} {W : Type v} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MetricSpace W] [CompactSpace W] (u v : C(Z, W)) :
    uniformDist (⇑u) (⇑v) = dist u v :=
  le_antisymm
    (uniformDist_le_iff.mpr fun z ↦ ContinuousMap.dist_apply_le_dist z)
    (ContinuousMap.dist_le_iff_of_nonempty.mpr (dist_le_uniformDist (⇑u) (⇑v)))

end UniformDist

section DynamicalGromovHausdorff

/-- The $C^0$-Gromov--Hausdorff distance $d_{GH^0}(f, g)$ between self-maps $f : X \to X$ and
$g : Y \to Y$ of metric spaces, defined as the infimum of $\Delta > 0$ admitting
$\Delta$-isometries $i : X \to Y$ and $j : Y \to X$ with $d_{C^0}(g \circ i, i \circ f) < \Delta$
and $d_{C^0}(j \circ g, f \circ j) < \Delta$ (with nonempty scale set when $X$ and $Y$ are nonempty
and compact). -/
noncomputable def c0GromovHausdorffDist {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → X) (g : Y → Y) : ℝ :=
  sInf {Δ : ℝ | 0 < Δ ∧ ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j ∧
    uniformDist (g ∘ i) (i ∘ f) < Δ ∧ uniformDist (j ∘ g) (f ∘ j) < Δ}

/-- Definitional unfolding of `c0GromovHausdorffDist`. -/
theorem c0GromovHausdorffDist_def {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → X) (g : Y → Y) :
    c0GromovHausdorffDist f g = sInf {Δ : ℝ | 0 < Δ ∧
      ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j ∧
        uniformDist (g ∘ i) (i ∘ f) < Δ ∧ uniformDist (j ∘ g) (f ∘ j) < Δ} :=
  rfl

/-- Lower-boundedness of the defining scale set for `c0GromovHausdorffDist f g`. -/
theorem bddBelow_c0GromovHausdorffDist_set {X : Type u} {Y : Type v} [MetricSpace X]
    [MetricSpace Y] (f : X → X) (g : Y → Y) :
    BddBelow {Δ : ℝ | 0 < Δ ∧ ∃ (i : X → Y) (j : Y → X),
      IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j ∧
        uniformDist (g ∘ i) (i ∘ f) < Δ ∧ uniformDist (j ∘ g) (f ∘ j) < Δ} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonemptiness of the defining scale set for `c0GromovHausdorffDist f g` on nonempty compact
metric spaces. -/
theorem nonempty_c0GromovHausdorffDist_set {X : Type u} {Y : Type v} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (f : X → X) (g : Y → Y) :
    {Δ : ℝ | 0 < Δ ∧ ∃ (i : X → Y) (j : Y → X),
      IsDeltaIsometry Δ i ∧ IsDeltaIsometry Δ j ∧
        uniformDist (g ∘ i) (i ∘ f) < Δ ∧ uniformDist (j ∘ g) (f ∘ j) < Δ}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let D : ℝ := max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y))
  have hi : IsDeltaIsometry (D + 1) (fun _ : X ↦ y₀) := isDeltaIsometry_const y₀
  have hj : IsDeltaIsometry (D + 1) (fun _ : Y ↦ x₀) := by
    simpa only [D, max_comm] using isDeltaIsometry_const (X := Y) x₀
  refine ⟨D + 1, hi.pos, fun _ ↦ y₀, fun _ ↦ x₀, hi, hj, ?_, ?_⟩
  · exact uniformDist_lt_of_forall_le_of_lt
      (fun _ ↦ Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ _) (Set.mem_univ _))
      ((le_max_right _ _).trans_lt (lt_add_one D))
  · exact uniformDist_lt_of_forall_le_of_lt
      (fun _ ↦ Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ _) (Set.mem_univ _))
      ((le_max_left _ _).trans_lt (lt_add_one D))

/-- `c0GromovHausdorffDist f g` is always nonnegative on nonempty compact metric spaces. -/
theorem c0GromovHausdorffDist_nonneg {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (f : X → X) (g : Y → Y) :
    0 ≤ c0GromovHausdorffDist f g :=
  le_csInf (nonempty_c0GromovHausdorffDist_set f g) fun _ h ↦ h.1.le

/-- Self-distance under `c0GromovHausdorffDist` vanishes. -/
@[simp]
theorem c0GromovHausdorffDist_self {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (f : X → X) : c0GromovHausdorffDist f f = 0 :=
  le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      refine csInf_le (bddBelow_c0GromovHausdorffDist_set f f)
        ⟨hε, id, id, isDeltaIsometry_id hε, isDeltaIsometry_id hε, ?_, ?_⟩ <;>
        simpa only [Function.comp_id, Function.id_comp, uniformDist_self] using hε)
    (c0GromovHausdorffDist_nonneg f f)

/-- Symmetry of `c0GromovHausdorffDist`. -/
theorem c0GromovHausdorffDist_symm {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → X) (g : Y → Y) :
    c0GromovHausdorffDist f g = c0GromovHausdorffDist g f := by
  rw [c0GromovHausdorffDist_def, c0GromovHausdorffDist_def]
  congr 1
  ext Δ
  exact and_congr_right'
    ⟨fun ⟨i, j, hi, hj, hgi, hjg⟩ ↦
      ⟨j, i, hj, hi, uniformDist_comm (j ∘ g) (f ∘ j) ▸ hjg,
        uniformDist_comm (g ∘ i) (i ∘ f) ▸ hgi⟩,
     fun ⟨j, i, hj, hi, hjg, hgi⟩ ↦
      ⟨i, j, hi, hj, uniformDist_comm (i ∘ f) (g ∘ i) ▸ hgi,
        uniformDist_comm (f ∘ j) (j ∘ g) ▸ hjg⟩⟩

/-- The ambient Gromov--Hausdorff pair distance `ghPairDist X Y` is bounded above by the dynamical
distance `c0GromovHausdorffDist f g`. -/
theorem ghPairDist_le_c0GromovHausdorffDist {X : Type u} {Y : Type v} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (f : X → X) (g : Y → Y) :
    ghPairDist X Y ≤ c0GromovHausdorffDist f g :=
  csInf_le_csInf (bddBelow_ghPairDist_set X Y) (nonempty_c0GromovHausdorffDist_set f g)
    fun _ ⟨hΔ, i, j, hi, hj, _, _⟩ ↦ ⟨hΔ, i, j, hi, hj⟩

/-- Strict upper-bound characterization of `c0GromovHausdorffDist`: $d_{GH^0}(f, g) < \delta$ if
and only if there exist $\delta$-isometries $i : X \to Y$ and $j : Y \to X$ satisfying
$d_{C^0}(g \circ i, i \circ f) < \delta$ and $d_{C^0}(j \circ g, f \circ j) < \delta$. -/
theorem c0GromovHausdorffDist_lt_iff {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {f : X → X} {g : Y → Y} {δ : ℝ} :
    c0GromovHausdorffDist f g < δ ↔
      ∃ (i : X → Y) (j : Y → X), IsDeltaIsometry δ i ∧ IsDeltaIsometry δ j ∧
        uniformDist (g ∘ i) (i ∘ f) < δ ∧ uniformDist (j ∘ g) (f ∘ j) < δ := by
  rw [c0GromovHausdorffDist_def,
    csInf_lt_iff (bddBelow_c0GromovHausdorffDist_set f g) (nonempty_c0GromovHausdorffDist_set f g)]
  constructor
  · rintro ⟨Δ, ⟨_, i, j, hi, hj, hgi, hjg⟩, hΔδ⟩
    exact ⟨i, j, hi.mono hΔδ.le, hj.mono hΔδ.le, hgi.trans hΔδ, hjg.trans hΔδ⟩
  · rintro ⟨i, j, hi, hj, hgi, hjg⟩
    let a : ℝ := max (Metric.hausdorffDist (Set.range i) Set.univ) (mapDistortion i)
    let b : ℝ := max (Metric.hausdorffDist (Set.range j) Set.univ) (mapDistortion j)
    let M₁ : ℝ := max a b
    let M₂ : ℝ := max (uniformDist (g ∘ i) (i ∘ f)) (uniformDist (j ∘ g) (f ∘ j))
    let M : ℝ := max M₁ M₂
    have hM_nonneg : 0 ≤ M :=
      Metric.hausdorffDist_nonneg.trans
        (((le_max_left _ _).trans (le_max_left a b)).trans (le_max_left M₁ M₂))
    have hM_lt : M < δ := max_lt (max_lt hi hj) (max_lt hgi hjg)
    have hmid : M < (M + δ) / 2 := by linarith
    refine ⟨(M + δ) / 2, ⟨by linarith, i, j, ?_, ?_, ?_, ?_⟩, by linarith⟩
    · exact ((le_max_left a b).trans (le_max_left M₁ M₂)).trans_lt hmid
    · exact ((le_max_right a b).trans (le_max_left M₁ M₂)).trans_lt hmid
    · exact ((le_max_left _ _).trans (le_max_right M₁ M₂)).trans_lt hmid
    · exact ((le_max_right _ _).trans (le_max_right M₁ M₂)).trans_lt hmid

private lemma c0GromovHausdorffDist_le_of_isometryEquiv {X : Type u} {Y : Type v} {Y' : Type w}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y']
    (f : X → X) {g : Y → Y} {g' : Y' → Y'} (e : Y ≃ᵢ Y') (hconj : ∀ y : Y, g' (e y) = e (g y)) :
    c0GromovHausdorffDist f g' ≤ c0GromovHausdorffDist f g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨i, j, hi, hj, hgi, hjg⟩ :=
    c0GromovHausdorffDist_lt_iff.mp (lt_add_of_pos_right (c0GromovHausdorffDist f g) hε)
  refine (c0GromovHausdorffDist_lt_iff.mpr ⟨⇑e ∘ i, j ∘ ⇑e.symm, ?_, ?_, ?_, ?_⟩).le
  · refine isDeltaIsometry_iff.mpr ⟨?_, ?_⟩
    · have huniv : (Set.univ : Set Y') = ⇑e '' Set.univ := by
        rw [Set.image_univ, e.surjective.range_eq]
      rw [Set.range_comp, huniv, Metric.hausdorffDist_image e.isometry]
      exact hi.hausdorffDist_lt
    · exact (mapDistortion_le_iff.mpr fun x x' ↦ by
        simp only [Function.comp_apply, e.dist_eq]
        exact abs_dist_sub_le_mapDistortion i x x').trans_lt hi.mapDistortion_lt
  · refine isDeltaIsometry_iff.mpr ⟨e.symm.surjective.range_comp j ▸ hj.hausdorffDist_lt, ?_⟩
    exact (mapDistortion_le_iff.mpr fun y₁ y₂ ↦ by
      simpa only [Function.comp_apply, e.symm.dist_eq] using
        abs_dist_sub_le_mapDistortion j (e.symm y₁) (e.symm y₂)).trans_lt hj.mapDistortion_lt
  · refine uniformDist_lt_of_forall_le_of_lt (fun x ↦ ?_) hgi
    simp only [Function.comp_apply, hconj (i x), e.dist_eq]
    exact dist_le_uniformDist (g ∘ i) (i ∘ f) x
  · refine uniformDist_lt_of_forall_le_of_lt (fun y' ↦ ?_) hjg
    have hsymm : e.symm (g' y') = g (e.symm y') :=
      e.injective (by rw [e.apply_symm_apply, ← hconj, e.apply_symm_apply])
    simpa only [Function.comp_apply, hsymm] using
      dist_le_uniformDist (j ∘ g) (f ∘ j) (e.symm y')

/-- Invariance of `c0GromovHausdorffDist` in the right factor under isometric topological
conjugacy $g' \circ e = e \circ g$. -/
theorem c0GromovHausdorffDist_eq_of_isometryEquiv {X : Type u} {Y : Type v} {Y' : Type w}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y']
    (f : X → X) {g : Y → Y} {g' : Y' → Y'} (e : Y ≃ᵢ Y') (hconj : ∀ y : Y, g' (e y) = e (g y)) :
    c0GromovHausdorffDist f g' = c0GromovHausdorffDist f g :=
  le_antisymm (c0GromovHausdorffDist_le_of_isometryEquiv f e hconj)
    (c0GromovHausdorffDist_le_of_isometryEquiv f e.symm fun y' ↦
      e.injective (by rw [e.apply_symm_apply, ← hconj, e.apply_symm_apply]))

/-- Bundled continuous dynamical system on a nonempty compact metric space in universe `u`. -/
structure CompactMetricMap : Type (u + 1) where
  /-- The underlying compact metric phase space. -/
  Carrier : Type u
  /-- The metric space structure on `Carrier`. -/
  [instMetricSpace : MetricSpace Carrier]
  /-- Compactness of `Carrier`. -/
  [instCompactSpace : CompactSpace Carrier]
  /-- Nonemptiness of `Carrier`. -/
  [instNonempty : Nonempty Carrier]
  /-- The continuous self-map on `Carrier`. -/
  toContinuousMap : C(Carrier, Carrier)

attribute [instance] CompactMetricMap.instMetricSpace CompactMetricMap.instCompactSpace
  CompactMetricMap.instNonempty

/-- A map $f : X \to X$ on a metric space is $C^0$-Gromov--Hausdorff approximated by a family
$\mathcal{C}$ of compact metric dynamical systems if there exists a sequence $(g_n)_{n \in
\mathbb{N}}$ in $\mathcal{C}$ with $\lim_{n \to \infty} d_{GH^0}(f, g_n) = 0$. -/
def IsC0GHApproximatedBy (𝒞 : Set CompactMetricMap.{u}) {X : Type u} [MetricSpace X]
    (f : X → X) : Prop :=
  ∃ g : ℕ → CompactMetricMap.{u}, (∀ n, g n ∈ 𝒞) ∧
    Filter.Tendsto (fun n ↦ c0GromovHausdorffDist f (g n).toContinuousMap) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsC0GHApproximatedBy`. -/
theorem isC0GHApproximatedBy_def (𝒞 : Set CompactMetricMap.{u}) {X : Type u} [MetricSpace X]
    (f : X → X) :
    IsC0GHApproximatedBy 𝒞 f =
      (∃ g : ℕ → CompactMetricMap.{u}, (∀ n, g n ∈ 𝒞) ∧
        Filter.Tendsto (fun n ↦ c0GromovHausdorffDist f (g n).toContinuousMap)
          Filter.atTop (nhds 0)) :=
  rfl

/-- Sequential characterization of `IsC0GHApproximatedBy`. -/
@[simp, grind =]
theorem isC0GHApproximatedBy_iff {𝒞 : Set CompactMetricMap.{u}} {X : Type u} [MetricSpace X]
    {f : X → X} :
    IsC0GHApproximatedBy 𝒞 f ↔
      ∃ g : ℕ → CompactMetricMap.{u}, (∀ n, g n ∈ 𝒞) ∧
        Filter.Tendsto (fun n ↦ c0GromovHausdorffDist f (g n).toContinuousMap)
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Scale-by-scale $\delta$-characterization of `IsC0GHApproximatedBy`: $f$ is approximated by
$\mathcal{C}$ in $d_{GH^0}$ if and only if every $\delta > 0$ admits $M \in \mathcal{C}$ with
$d_{GH^0}(f, M) < \delta$. -/
theorem isC0GHApproximatedBy_iff_forall_pos {𝒞 : Set CompactMetricMap.{u}} {X : Type u}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X → X} :
    IsC0GHApproximatedBy 𝒞 f ↔
      ∀ δ > 0, ∃ M ∈ 𝒞, c0GromovHausdorffDist f M.toContinuousMap < δ := by
  constructor
  · rintro ⟨g, hg_mem, hg_lim⟩ δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_lim δ hδ
    refine ⟨g N, hg_mem N, ?_⟩
    have hN0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (c0GromovHausdorffDist_nonneg f _)] at hN0
  · intro h
    have hex : ∀ n : ℕ, ∃ M ∈ 𝒞,
        c0GromovHausdorffDist f M.toContinuousMap < 1 / ((n : ℝ) + 1) :=
      fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    choose g hg_mem hg_lt using hex
    exact ⟨g, hg_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ c0GromovHausdorffDist_nonneg f (g n).toContinuousMap)
      (fun n ↦ (hg_lt n).le)⟩

end DynamicalGromovHausdorff

end C0GromovHausdorff

/-! ### Section 2.2: Topological entropy and vanishing on finite spaces -/

section TopologicalEntropy

/-- Separated-set limit realization of `Dynamics.coverEntropy f Set.univ`: as $\delta \to 0^+$, the
exponential growth rate $\limsup_{n \to \infty} \frac{1}{n}\log s_n(f, \delta)$ converges to
`Dynamics.coverEntropy f Set.univ`. -/
theorem tendsto_separated_coverEntropy_univ {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    Filter.Tendsto
      (fun δ : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦ (Dynamics.metricSepMaxcard f Set.univ n δ : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Dynamics.coverEntropy f Set.univ)) :=
  Dynamics.tendsto_metricSep_coverEntropy f Set.univ

/-- On a finite pseudometric space $Y$, the maximal cardinality $s_n(g, \delta)$ of an
$(n, \delta)$-separated subset is at most `#Y`. -/
theorem metricSepMaxcard_univ_le_natCard {Y : Type*} [PseudoMetricSpace Y] [Finite Y]
    (g : Y → Y) (n : ℕ) (δ : ℝ) :
    Dynamics.metricSepMaxcard g Set.univ n δ ≤ (Nat.card Y : ℕ∞) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [Dynamics.metricSepMaxcard_def, Nat.card_eq_fintype_card]
  exact iSup₂_le fun s _ ↦ Nat.cast_le.mpr (Finset.card_le_univ s)

/-- Every map $g : Y \to Y$ on a nonempty finite pseudometric space has zero topological
entropy. -/
theorem coverEntropy_univ_eq_zero_of_finite {Y : Type*} [PseudoMetricSpace Y] [Finite Y]
    [Nonempty Y] (g : Y → Y) :
    Dynamics.coverEntropy g Set.univ = 0 := by
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg g Set.univ_nonempty)
  rw [Dynamics.coverEntropy_eq_sSup_metricSep, sSup_image]
  refine iSup₂_le fun δ _ ↦ ?_
  have hle : ∀ n : ℕ,
      (Dynamics.metricSepMaxcard g Set.univ n δ : ℝ≥0∞) ≤ (Nat.card Y : ℝ≥0∞) * 1 := fun n ↦ by
    rw [mul_one]
    exact ENat.toENNReal_mono (metricSepMaxcard_univ_le_natCard g n δ)
  exact (ExpGrowth.expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top (Nat.card Y))
    (Eventually.of_forall hle)).trans_eq
    (ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top)

end TopologicalEntropy

/-! ### Section 2.3: Invariant measures, full support, ergodic decomposition, and dense orbits -/

section ErgodicPreliminaries

/-- A measure $\mu$ has full support $\mathrm{supp}(\mu) = X$ if and only if $\mu$ assigns strictly
positive measure to every nonempty open subset (`Measure.IsOpenPosMeasure`). -/
theorem support_eq_univ_iff_isOpenPosMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    μ.support = Set.univ ↔ μ.IsOpenPosMeasure := by
  refine ⟨fun h ↦ ⟨fun U hU hUne ↦ ?_⟩, fun _ ↦ μ.support_eq_univ⟩
  obtain ⟨x, hx⟩ := hUne
  have hx_supp : x ∈ μ.support := h ▸ Set.mem_univ x
  exact ((μ.mem_support_iff_forall x).mp hx_supp U (hU.mem_nhds hx)).ne'

/-- Characterization of `MeasureTheory.Ergodic` for probability measures via strict preimage
invariance $f^{-1}(A) = A \implies \mu(A) \in \{0, 1\}$. -/
theorem ergodic_prob_iff_forall_preimage_eq {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] :
    Ergodic f μ ↔
      MeasurePreserving f μ μ ∧
        ∀ A : Set X, MeasurableSet A → f ⁻¹' A = A → μ A = 0 ∨ μ A = 1 := by
  refine ⟨fun herg ↦ ⟨herg.toMeasurePreserving, fun A hA hinv ↦
    herg.prob_eq_zero_or_one hA.nullMeasurableSet (ae_eq_set.mpr ⟨by simp [hinv], by simp [hinv]⟩)⟩,
    ?_⟩
  rintro ⟨hmp, hinv⟩
  refine Ergodic.of_preimage_eq hmp fun A hA hA_inv ↦ ?_
  rcases hinv A hA hA_inv with h0 | h1
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · have hc : μ Aᶜ = 0 := by
      rw [measure_compl hA (measure_ne_top μ A), h1, measure_univ, tsub_self]
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hc))

/-- Forward invariance $f(\mathrm{supp}(\mu)) \subseteq \mathrm{supp}(\mu)$ of the support of a
measure preserved by a continuous map $f$. -/
theorem mapsTo_support_of_measurePreserving {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → X} {μ : Measure X} (hf : Continuous f)
    (hμ : MeasurePreserving f μ μ) :
    Set.MapsTo f μ.support μ.support := by
  intro x hx
  rw [(nhds_basis_opens (f x)).mem_measureSupport]
  rintro U ⟨hfxU, hU⟩
  rw [← hμ.measure_preimage hU.measurableSet.nullMeasurableSet]
  exact (μ.mem_support_iff_forall x).mp hx (f ⁻¹' U) ((hU.preimage hf).mem_nhds hfxU)

/-- If a homeomorphism $f : X \simeq_t X$ of a Borel space preserves $\mu$, then its inverse
$f^{-1}$ also preserves $\mu$. -/
theorem measurePreserving_symm_of_homeomorph {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} (hμ : MeasurePreserving (⇑f) μ μ) :
    MeasurePreserving (⇑f.symm) μ μ :=
  hμ.symm f.toMeasurableEquiv

/-- Backward invariance of $\mathrm{supp}(\mu)$ under a measure-preserving homeomorphism. -/
theorem symm_mem_support_of_homeomorph {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} (hμ : MeasurePreserving (⇑f) μ μ) {x : X}
    (hx : x ∈ μ.support) :
    f.symm x ∈ μ.support :=
  mapsTo_support_of_measurePreserving f.symm.continuous (measurePreserving_symm_of_homeomorph hμ) hx

/-- Exact invariance $f(\mathrm{supp}(\mu)) = \mathrm{supp}(\mu)$ of the support of a measure under
a measure-preserving homeomorphism. -/
theorem image_support_eq_of_homeomorph {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X ≃ₜ X) {μ : Measure X} (hμ : MeasurePreserving (⇑f) μ μ) :
    f '' μ.support = μ.support :=
  Subset.antisymm
    (mapsTo_support_of_measurePreserving f.continuous hμ).image_subset
    fun x hx ↦ ⟨f.symm x, symm_mem_support_of_homeomorph hμ hx, f.apply_symm_apply x⟩

section ErgodicDecomposition

private lemma ae_fiber_const_ergodicComponentKernel_real {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (T : Ω → Ω) {A : Set Ω}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(ProbabilityTheory.ergodicComponentKernel μ T ω),
      (ProbabilityTheory.ergodicComponentKernel μ T y).real A =
        (ProbabilityTheory.ergodicComponentKernel μ T ω).real A := by
  let κ : ProbabilityTheory.Kernel Ω Ω := ProbabilityTheory.ergodicComponentKernel μ T
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hm : MeasurableSpace.invariants T ≤ ‹MeasurableSpace Ω› := MeasurableSpace.invariants_le T
  have hg_inv : Measurable[MeasurableSpace.invariants T] g :=
    ENNReal.measurable_toReal.comp
      (ProbabilityTheory.measurable_invariants_ergodicComponentKernel_apply μ T hA)
  have hg_meas : Measurable g := hg_inv.mono hm le_rfl
  have hg_bound : ∀ ω : Ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_inv : Measurable[MeasurableSpace.invariants T] (fun ω ↦ (g ω) ^ 2) := hg_inv.pow_const 2
  have hg2_bound : ∀ ω : Ω, ‖(g ω) ^ 2‖ ≤ 1 := fun ω ↦ by
    rw [norm_pow, sq_le_one_iff_abs_le_one, abs_norm]; exact hg_bound ω
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hce1 : ∀ᵐ ω ∂μ, ∫ y, g y ∂(κ ω) = g ω := by
    have h1 := ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel T hg_int
    rw [condExp_of_stronglyMeasurable hm hg_inv.stronglyMeasurable hg_int] at h1; exact h1.symm
  have hce2 : ∀ᵐ ω ∂μ, ∫ y, (g y) ^ 2 ∂(κ ω) = (g ω) ^ 2 := by
    have h2 := ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel T hg2_int
    rw [condExp_of_stronglyMeasurable hm hg2_inv.stronglyMeasurable hg2_int] at h2; exact h2.symm
  filter_upwards [hce1, hce2] with ω hω1 hω2
  have hg_int_ω : Integrable g (κ ω) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_int_ω : Integrable (fun y ↦ (g y) ^ 2) (κ ω) :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hsub_int_ω : Integrable (fun y ↦ (g y) ^ 2 - 2 * g ω * g y) (κ ω) :=
    hg2_int_ω.sub (hg_int_ω.const_mul (2 * g ω))
  have hexp : ∀ y : Ω, (g y - g ω) ^ 2 = ((g y) ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 := fun _ ↦ by ring
  have hsq_int_ω : Integrable (fun y ↦ (g y - g ω) ^ 2) (κ ω) :=
    (hsub_int_ω.add (integrable_const ((g ω) ^ 2))).congr
      (Eventually.of_forall fun y ↦ (hexp y).symm)
  have hint_zero : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
    rw [integral_congr_ae (Eventually.of_forall hexp),
      integral_add hsub_int_ω (integrable_const ((g ω) ^ 2)),
      integral_sub hg2_int_ω (hg_int_ω.const_mul (2 * g ω)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hω1, hω2]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hsq_int_ω).mp hint_zero] with y hy using sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

private lemma prob_fiber_eq_iff_forall_code {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (x y : Ω) :
    ProbabilityTheory.ergodicComponentProbMeasure μ T y =
        ProbabilityTheory.ergodicComponentProbMeasure μ T x ↔
      ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω,
        ProbabilityTheory.ergodicComponentKernel μ T y s.1 =
          ProbabilityTheory.ergodicComponentKernel μ T x s.1 := by
  refine ⟨fun h s ↦ by
    simpa only [ProbabilityTheory.coe_ergodicComponentProbMeasure] using
      congrArg (fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω) s.1) h, fun h ↦ ?_⟩
  apply TauCeti.MeasureTheory.probabilityMeasureCode_injective
  ext s
  simpa only [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
    ProbabilityTheory.coe_ergodicComponentProbMeasure] using h s

private lemma measurableSet_fiber_eq_prod {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    MeasurableSet {p : Ω × Ω |
      ProbabilityTheory.ergodicComponentProbMeasure μ T p.2 =
        ProbabilityTheory.ergodicComponentProbMeasure μ T p.1} := by
  have hchar : {p : Ω × Ω |
      ProbabilityTheory.ergodicComponentProbMeasure μ T p.2 =
        ProbabilityTheory.ergodicComponentProbMeasure μ T p.1} =
      ⋂ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω,
        {p : Ω × Ω | ProbabilityTheory.ergodicComponentKernel μ T p.2 s.1 =
          ProbabilityTheory.ergodicComponentKernel μ T p.1 s.1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, prob_fiber_eq_iff_forall_code]
  rw [hchar]
  refine MeasurableSet.iInter fun s ↦ measurableSet_eq_fun ?_ ?_
  · exact ((ProbabilityTheory.ergodicComponentKernel μ T).measurable_coe
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp measurable_snd
  · exact ((ProbabilityTheory.ergodicComponentKernel μ T).measurable_coe
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp measurable_fst

private lemma measurableSet_preimage_singleton_ergodicComponentProbMeasure {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (x : Ω) :
    MeasurableSet (ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T x}) := by
  have heq : ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T x} =
      Prod.mk x ⁻¹' {p : Ω × Ω |
        ProbabilityTheory.ergodicComponentProbMeasure μ T p.2 =
          ProbabilityTheory.ergodicComponentProbMeasure μ T p.1} := rfl
  rw [heq]
  exact measurable_prodMk_left (measurableSet_fiber_eq_prod μ T)

private lemma ae_ergodicComponentKernel_preimage_eq_one {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ∀ᵐ ω ∂μ, ProbabilityTheory.ergodicComponentKernel μ T ω
      (ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
        {ProbabilityTheory.ergodicComponentProbMeasure μ T ω}) = 1 := by
  let κ := ProbabilityTheory.ergodicComponentKernel μ T
  have hall : ∀ᵐ ω ∂μ, ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω,
      ∀ᵐ y ∂(κ ω), (κ y).real s.1 = (κ ω).real s.1 :=
    ae_all_iff.mpr fun s ↦ ae_fiber_const_ergodicComponentKernel_real T
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
  filter_upwards [hall] with ω hω
  have hω' : ∀ᵐ y ∂(κ ω), y ∈ ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T ω} := by
    filter_upwards [ae_all_iff.mpr hω] with y hy
    rw [Set.mem_preimage, Set.mem_singleton_iff, prob_fiber_eq_iff_forall_code]
    intro s
    have hs := hy s
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top (κ y) s.1) (measure_ne_top (κ ω) s.1)] at hs
  have h0 : κ ω (ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T ω})ᶜ = 0 := ae_iff.mp hω'
  have hm := measurableSet_preimage_singleton_ergodicComponentProbMeasure μ T ω
  rw [← compl_compl (ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹' _),
    measure_compl hm.compl (measure_ne_top (κ ω) _), h0, tsub_zero, measure_univ]

/-- Bundled partition data for the ergodic decomposition of an $f$-invariant Borel probability
measure $\mu$ under a homeomorphism $f : X \simeq_t X$ of a compact metric space. -/
structure ErgodicDecompositionPartition {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) (μ : Measure X) : Type u where
  /-- Full-measure measurable subset $X_0 \subseteq X$ decomposed into ergodic classes. -/
  X₀ : Set X
  /-- Measurability of $X_0$. -/
  measurableSet_X₀ : MeasurableSet X₀
  /-- Full $\mu$-measure $\mu(X_0) = 1$. -/
  measure_X₀ : μ X₀ = 1
  /-- Partition $\mathcal{P}$ of $X_0$ into nonempty measurable classes. -/
  partition : Set (Set X)
  /-- Every class $P \in \mathcal{P}$ is a nonempty measurable subset of $X_0$. -/
  part_mem : ∀ P ∈ partition, P ⊆ X₀ ∧ P.Nonempty ∧ MeasurableSet P
  /-- Distinct classes in $\mathcal{P}$ are pairwise disjoint. -/
  pairwiseDisjoint : partition.PairwiseDisjoint id
  /-- The union of all classes in $\mathcal{P}$ equals $X_0$. -/
  sUnion_eq : ⋃₀ partition = X₀
  /-- Canonical projection sending each $x \in X_0$ to its partition class in $\mathcal{P}$. -/
  proj : ↥X₀ → ↥partition
  /-- Every $x \in X_0$ belongs to its assigned partition class `(proj x).1`. -/
  mem_proj : ∀ x : ↥X₀, x.1 ∈ (proj x).1
  /-- Quotient measurable space structure on $\mathcal{P}$ coinduced along `proj`. -/
  [instMeasurableSpaceQuot : MeasurableSpace ↥partition]
  /-- The measurable space on $\mathcal{P}$ is the quotient $\sigma$-algebra coinduced by `proj`. -/
  measurableSpaceQuot_eq :
    instMeasurableSpaceQuot = MeasurableSpace.map proj inferInstance
  /-- Quotient probability measure $\hat{\mu}$ on $\mathcal{P}$. -/
  μHat : Measure ↥partition
  /-- Probability-measure instance on $\hat{\mu}$. -/
  [instIsProbabilityMeasureQuot : IsProbabilityMeasure μHat]
  /-- $\hat{\mu}$ is the pushforward along `proj` of `μ.restrict X₀` pulled back to `↥X₀`. -/
  μHat_eq : μHat = Measure.map proj ((μ.restrict X₀).comap Subtype.val)
  /-- Family of probability measures $\{\mu_P\}_{P \in \mathcal{P}}$ on $X$. -/
  μP : ↥partition → Measure X
  /-- Every component measure $\mu_P$ is a probability measure on $X$. -/
  [instIsProbabilityMeasureComponent : ∀ P : ↥partition, IsProbabilityMeasure (μP P)]
  /-- (i) For $\hat{\mu}$-almost every class $P \in \mathcal{P}$, $\mu_P(P) = 1$. -/
  ae_class_full : ∀ᵐ P ∂μHat, μP P P.1 = 1
  /-- (ii) For every measurable $E \subseteq X$, $P \mapsto \mu_P(E)$ is measurable. -/
  measurable_apply : ∀ E : Set X, MeasurableSet E → Measurable fun P : ↥partition ↦ μP P E
  /-- (ii, real form) For every measurable $E \subseteq X$, $P \mapsto \mu_P(E)_{\mathbb{R}}$ is
  measurable. -/
  measurable_real_apply :
    ∀ E : Set X, MeasurableSet E → Measurable fun P : ↥partition ↦ (μP P).real E
  /-- (iii) For $\hat{\mu}$-almost every $P \in \mathcal{P}$, $\mu_P$ is $f$-invariant and
  ergodic. -/
  ae_invariant_and_ergodic :
    ∀ᵐ P ∂μHat, MeasurePreserving (⇑f) (μP P) (μP P) ∧ Ergodic (⇑f) (μP P)
  /-- (iv) Disintegration identity $\mu(E) = \int \mu_P(E)\,d\hat{\mu}(P)$ in `ℝ≥0∞`. -/
  measure_eq_lintegral : ∀ E : Set X, MeasurableSet E → μ E = ∫⁻ P, μP P E ∂μHat
  /-- (iv, real form) Disintegration identity $\mu_{\mathbb{R}}(E) = \int \mu_P(E)_{\mathbb{R}}\,
  d\hat{\mu}(P)$ in `ℝ`. -/
  measureReal_eq_integral : ∀ E : Set X, MeasurableSet E → μ.real E = ∫ P, (μP P).real E ∂μHat

attribute [instance] ErgodicDecompositionPartition.instMeasurableSpaceQuot
  ErgodicDecompositionPartition.instIsProbabilityMeasureQuot
  ErgodicDecompositionPartition.instIsProbabilityMeasureComponent

/-- Uniqueness of the partition class `D.proj x` containing $x \in X_0$. -/
theorem ErgodicDecompositionPartition.eq_proj_of_mem {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X}
    (D : ErgodicDecompositionPartition f μ) (x : ↥D.X₀) {Q : ↥D.partition} (hx : x.1 ∈ Q.1) :
    Q = D.proj x := by
  apply Subtype.ext
  by_contra hne
  exact Set.disjoint_left.mp (D.pairwiseDisjoint Q.2 (D.proj x).2 hne) hx (D.mem_proj x)

/-- Level-set partition of $X$ induced by the fibers of
`ProbabilityTheory.ergodicComponentProbMeasure μ T`. -/
noncomputable def ergodicFiberPartition {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) : Set (Set X) :=
  Set.range fun x : X ↦
    ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T x}

/-- Canonical class projection from `↥(Set.univ : Set X)` onto `↥(ergodicFiberPartition μ T)`. -/
noncomputable def ergodicFiberProj {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (x : ↥(Set.univ : Set X)) :
    ↥(ergodicFiberPartition μ T) :=
  ⟨ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
    {ProbabilityTheory.ergodicComponentProbMeasure μ T x.1}, ⟨x.1, rfl⟩⟩

private noncomputable def fiberQuotMap {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (x : X) : ↥(ergodicFiberPartition μ T) :=
  ergodicFiberProj μ T ⟨x, trivial⟩

/-- Component probability measure $\mu_P$ assigned to a fiber class
$P \in \mathrm{ergodicFiberPartition}(\mu, T)$. -/
noncomputable def ergodicFiberComponent {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (P : ↥(ergodicFiberPartition μ T)) :
    Measure X :=
  ProbabilityTheory.ergodicComponentKernel μ T (Classical.choose P.2)

private lemma ergodicFiberComponent_quotMap {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (x : X) :
    ergodicFiberComponent μ T (fiberQuotMap μ T x) =
      ProbabilityTheory.ergodicComponentKernel μ T x := by
  let z : X := Classical.choose (fiberQuotMap μ T x).2
  have hz : ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T z} =
      ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
        {ProbabilityTheory.ergodicComponentProbMeasure μ T x} :=
    Classical.choose_spec (fiberQuotMap μ T x).2
  have hx_mem : x ∈ ProbabilityTheory.ergodicComponentProbMeasure μ T ⁻¹'
      {ProbabilityTheory.ergodicComponentProbMeasure μ T z} := by
    rw [hz]; rfl
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx_mem
  simpa only [ergodicFiberComponent, z, ProbabilityTheory.coe_ergodicComponentProbMeasure] using
    (congrArg ProbabilityMeasure.toMeasure hx_mem).symm

private lemma measurable_fiberQuotMap {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    @Measurable X ↥(ergodicFiberPartition μ T) inferInstance
      (MeasurableSpace.map (ergodicFiberProj μ T) inferInstance) (fiberQuotMap μ T) := by
  intro S hS
  have hS' : MeasurableSet (ergodicFiberProj μ T ⁻¹' S) := hS
  have heq : fiberQuotMap μ T ⁻¹' S = Subtype.val '' (ergodicFiberProj μ T ⁻¹' S) := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩, by rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe MeasurableSet.univ).measurableSet_image.mpr hS'

private lemma map_ergodicFiberProj_comap_eq {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    @Measure.map ↥(Set.univ : Set X) ↥(ergodicFiberPartition μ T) inferInstance
      (MeasurableSpace.map (ergodicFiberProj μ T) inferInstance) (ergodicFiberProj μ T)
      ((μ.restrict Set.univ).comap Subtype.val) =
      @Measure.map X ↥(ergodicFiberPartition μ T) inferInstance
        (MeasurableSpace.map (ergodicFiberProj μ T) inferInstance) (fiberQuotMap μ T) μ := by
  let _ : MeasurableSpace ↥(ergodicFiberPartition μ T) :=
    MeasurableSpace.map (ergodicFiberProj μ T) inferInstance
  have hπ : Measurable (fiberQuotMap μ T) := measurable_fiberQuotMap μ T
  have hcomp : ergodicFiberProj μ T =
      fiberQuotMap μ T ∘ (Subtype.val : ↥(Set.univ : Set X) → X) := rfl
  rw [Measure.restrict_univ]
  calc
    Measure.map (ergodicFiberProj μ T) (μ.comap Subtype.val)
      = ((μ.comap (Subtype.val : ↥(Set.univ : Set X) → X)).map Subtype.val).map
          (fiberQuotMap μ T) := by
        rw [hcomp, ← Measure.map_map hπ measurable_subtype_coe]
    _ = (μ.restrict (Set.range (Subtype.val : ↥(Set.univ : Set X) → X))).map (fiberQuotMap μ T) :=
        by rw [(MeasurableEmbedding.subtype_coe MeasurableSet.univ).map_comap]
    _ = μ.map (fiberQuotMap μ T) := by rw [Subtype.range_coe, Measure.restrict_univ]

private lemma measurable_ergodicFiberComponent_apply {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) {E : Set X}
    (hE : MeasurableSet E) :
    @Measurable ↥(ergodicFiberPartition μ T) ℝ≥0∞
      (MeasurableSpace.map (ergodicFiberProj μ T) inferInstance) inferInstance
      (fun P ↦ ergodicFiberComponent μ T P E) := by
  intro B hB
  change MeasurableSet (ergodicFiberProj μ T ⁻¹' ((fun P ↦ ergodicFiberComponent μ T P E) ⁻¹' B))
  have hcomp : ergodicFiberProj μ T ⁻¹' ((fun P ↦ ergodicFiberComponent μ T P E) ⁻¹' B) =
      (fun x : ↥(Set.univ : Set X) ↦
        ProbabilityTheory.ergodicComponentKernel μ T x.1 E) ⁻¹' B := by
    ext x
    change ergodicFiberComponent μ T (fiberQuotMap μ T x.1) E ∈ B ↔
      ProbabilityTheory.ergodicComponentKernel μ T x.1 E ∈ B
    rw [ergodicFiberComponent_quotMap μ T x.1]
  rw [hcomp]
  exact (((ProbabilityTheory.ergodicComponentKernel μ T).measurable_coe hE).comp
    measurable_subtype_coe) hB

/-- Canonical realization of `ErgodicDecompositionPartition f μ` via level sets of
`ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f)`. -/
noncomputable def ergodicDecompositionPartition {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (⇑f) μ μ) : ErgodicDecompositionPartition f μ :=
  let mQ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) :=
    MeasurableSpace.map (ergodicFiberProj μ (⇑f)) inferInstance
  let μHat : @Measure ↥(ergodicFiberPartition μ (⇑f)) mQ :=
    @Measure.map ↥(Set.univ : Set X) ↥(ergodicFiberPartition μ (⇑f)) inferInstance mQ
      (ergodicFiberProj μ (⇑f)) ((μ.restrict Set.univ).comap Subtype.val)
  { X₀ := Set.univ
    measurableSet_X₀ := by exact MeasurableSet.univ
    measure_X₀ := by exact measure_univ
    partition := ergodicFiberPartition μ (⇑f)
    part_mem := by
      rintro P ⟨x, rfl⟩
      exact ⟨Set.subset_univ _, ⟨x, rfl⟩,
        measurableSet_preimage_singleton_ergodicComponentProbMeasure μ (⇑f) x⟩
    pairwiseDisjoint := by
      rintro P₁ ⟨x₁, rfl⟩ P₂ ⟨x₂, rfl⟩ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      dsimp only [id] at hz₁ hz₂ ⊢
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz₁ hz₂
      rw [← hz₁, hz₂]
    sUnion_eq := by exact Set.eq_univ_iff_forall.mpr fun x ↦ ⟨_, ⟨x, rfl⟩, rfl⟩
    proj := ergodicFiberProj μ (⇑f)
    mem_proj := by exact fun _ ↦ rfl
    instMeasurableSpaceQuot := mQ
    measurableSpaceQuot_eq := by rfl
    μHat := μHat
    instIsProbabilityMeasureQuot := by
      let _ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) := mQ
      have hπ : Measurable (fiberQuotMap μ (⇑f)) := measurable_fiberQuotMap μ (⇑f)
      change IsProbabilityMeasure
        (Measure.map (ergodicFiberProj μ (⇑f)) ((μ.restrict Set.univ).comap Subtype.val))
      rw [map_ergodicFiberProj_comap_eq μ (⇑f)]
      exact ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    μHat_eq := by rfl
    μP := ergodicFiberComponent μ (⇑f)
    instIsProbabilityMeasureComponent := by
      intro P; dsimp only [ergodicFiberComponent]; infer_instance
    ae_class_full := by
      let _ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) := mQ
      have hπ : Measurable (fiberQuotMap μ (⇑f)) := measurable_fiberQuotMap μ (⇑f)
      have hmeas_S : MeasurableSet
          {P : ↥(ergodicFiberPartition μ (⇑f)) | ergodicFiberComponent μ (⇑f) P P.1 = 1} := by
        rw [MeasurableSpace.map_def]
        have hpre : ergodicFiberProj μ (⇑f) ⁻¹'
            {P : ↥(ergodicFiberPartition μ (⇑f)) | ergodicFiberComponent μ (⇑f) P P.1 = 1} =
            Subtype.val ⁻¹' {x : X |
              ProbabilityTheory.ergodicComponentKernel μ (⇑f) x
                (Prod.mk x ⁻¹' {p : X × X |
                  ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f) p.2 =
                    ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f) p.1}) = 1} := by
          ext x
          change ergodicFiberComponent μ (⇑f) (fiberQuotMap μ (⇑f) x.1) _ = 1 ↔ _
          rw [ergodicFiberComponent_quotMap]; rfl
        rw [hpre]
        exact measurable_subtype_coe (measurableSet_eq_fun
          (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
            (measurableSet_fiber_eq_prod μ (⇑f)))
          measurable_const)
      change ∀ᵐ P ∂Measure.map (ergodicFiberProj μ (⇑f))
        ((μ.restrict Set.univ).comap Subtype.val), _
      rw [map_ergodicFiberProj_comap_eq μ (⇑f), ae_map_iff hπ.aemeasurable hmeas_S]
      filter_upwards [ae_ergodicComponentKernel_preimage_eq_one μ (⇑f)] with x hx
      change ergodicFiberComponent μ (⇑f) (fiberQuotMap μ (⇑f) x)
        (ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f) ⁻¹'
          {ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f) x}) = 1
      rw [ergodicFiberComponent_quotMap]; exact hx
    measurable_apply := by exact fun E hE ↦ measurable_ergodicFiberComponent_apply μ (⇑f) hE
    measurable_real_apply := by
      let _ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) := mQ
      exact fun E hE ↦
        ENNReal.measurable_toReal.comp (measurable_ergodicFiberComponent_apply μ (⇑f) hE)
    ae_invariant_and_ergodic := by
      let _ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) := mQ
      have hπ : Measurable (fiberQuotMap μ (⇑f)) := measurable_fiberQuotMap μ (⇑f)
      have hmeas_erg : MeasurableSet {P : ↥(ergodicFiberPartition μ (⇑f)) |
          MeasurePreserving (⇑f) (ergodicFiberComponent μ (⇑f) P)
              (ergodicFiberComponent μ (⇑f) P) ∧
            Ergodic (⇑f) (ergodicFiberComponent μ (⇑f) P)} := by
        rw [MeasurableSpace.map_def]
        have hpre : ergodicFiberProj μ (⇑f) ⁻¹' {P : ↥(ergodicFiberPartition μ (⇑f)) |
            MeasurePreserving (⇑f) (ergodicFiberComponent μ (⇑f) P)
                (ergodicFiberComponent μ (⇑f) P) ∧
              Ergodic (⇑f) (ergodicFiberComponent μ (⇑f) P)} =
            Subtype.val ⁻¹' (ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f) ⁻¹'
              {Q : ProbabilityMeasure X | Ergodic (⇑f) (Q : Measure X)}) := by
          ext x
          change (MeasurePreserving (⇑f)
              (ergodicFiberComponent μ (⇑f) (fiberQuotMap μ (⇑f) x.1))
              (ergodicFiberComponent μ (⇑f) (fiberQuotMap μ (⇑f) x.1)) ∧
            Ergodic (⇑f) (ergodicFiberComponent μ (⇑f) (fiberQuotMap μ (⇑f) x.1))) ↔
            Ergodic (⇑f) ((ProbabilityTheory.ergodicComponentProbMeasure μ (⇑f) x.1 : Measure X))
          rw [ergodicFiberComponent_quotMap, ProbabilityTheory.coe_ergodicComponentProbMeasure]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.toMeasurePreserving, h⟩⟩
        rw [hpre]
        exact measurable_subtype_coe ((ProbabilityTheory.measurable_ergodicComponentProbMeasure μ
          (⇑f)) (ProbabilityTheory.measurableSet_ergodic_probabilityMeasure hμ.measurable))
      change ∀ᵐ P ∂Measure.map (ergodicFiberProj μ (⇑f))
        ((μ.restrict Set.univ).comap Subtype.val), _
      rw [map_ergodicFiberProj_comap_eq μ (⇑f), ae_map_iff hπ.aemeasurable hmeas_erg]
      filter_upwards [ProbabilityTheory.ae_ergodic_ergodicComponentKernel hμ] with x hx
      rw [ergodicFiberComponent_quotMap]; exact ⟨hx.toMeasurePreserving, hx⟩
    measure_eq_lintegral := by
      let _ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) := mQ
      intro E hE
      have hπ : Measurable (fiberQuotMap μ (⇑f)) := measurable_fiberQuotMap μ (⇑f)
      have hfn := measurable_ergodicFiberComponent_apply μ (⇑f) hE
      change μ E = ∫⁻ P, ergodicFiberComponent μ (⇑f) P E
        ∂Measure.map (ergodicFiberProj μ (⇑f)) ((μ.restrict Set.univ).comap Subtype.val)
      rw [map_ergodicFiberProj_comap_eq μ (⇑f), lintegral_map hfn hπ]
      simp_rw [ergodicFiberComponent_quotMap]
      exact (ProbabilityTheory.lintegral_ergodicComponentKernel_apply μ (⇑f) hE).symm
    measureReal_eq_integral := by
      let _ : MeasurableSpace ↥(ergodicFiberPartition μ (⇑f)) := mQ
      intro E hE
      have hπ : Measurable (fiberQuotMap μ (⇑f)) := measurable_fiberQuotMap μ (⇑f)
      have hfn : Measurable fun P : ↥(ergodicFiberPartition μ (⇑f)) ↦
          (ergodicFiberComponent μ (⇑f) P).real E :=
        ENNReal.measurable_toReal.comp (measurable_ergodicFiberComponent_apply μ (⇑f) hE)
      change μ.real E = ∫ P, (ergodicFiberComponent μ (⇑f) P).real E
        ∂Measure.map (ergodicFiberProj μ (⇑f)) ((μ.restrict Set.univ).comap Subtype.val)
      rw [map_ergodicFiberProj_comap_eq μ (⇑f),
        integral_map hπ.aemeasurable hfn.aestronglyMeasurable]
      simp_rw [ergodicFiberComponent_quotMap, measureReal_def]
      rw [integral_toReal
        ((ProbabilityTheory.ergodicComponentKernel μ (⇑f)).measurable_coe hE).aemeasurable
        (Eventually.of_forall fun x ↦
          measure_lt_top (ProbabilityTheory.ergodicComponentKernel μ (⇑f) x) E),
        ProbabilityTheory.lintegral_ergodicComponentKernel_apply μ (⇑f) hE] }

/-- **Ergodic Decomposition Theorem (Partition Form)**: for any homeomorphism $f : X \simeq_t X$ of
a compact metric space and any $f$-invariant Borel probability measure $\mu$, there exist a
full-measure measurable subset $X_0 \subseteq X$, a measurable partition $\mathcal{P}$ of $X_0$
with quotient measure $\hat{\mu}$, and a family of probability measures $\{\mu_P\}_{P \in
\mathcal{P}}$ satisfying concentration $\mu_P(P) = 1$ $\hat{\mu}$-a.e., measurability of
$P \mapsto \mu_P(E)$, $\hat{\mu}$-a.e. invariance and ergodicity, and disintegration
$\mu(E) = \int \mu_P(E)\,d\hat{\mu}(P)$ for all measurable $E \subseteq X$. -/
theorem exists_ergodic_decomposition_partition {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (⇑f) μ μ) :
    ∃ (X₀ : Set X) (_ : MeasurableSet X₀) (_ : μ X₀ = 1)
      (PSet : Set (Set X))
      (_ : (∀ P ∈ PSet, P ⊆ X₀ ∧ P.Nonempty ∧ MeasurableSet P) ∧
        PSet.PairwiseDisjoint id ∧ ⋃₀ PSet = X₀)
      (proj : ↥X₀ → ↥PSet) (_ : ∀ x : ↥X₀, x.1 ∈ (proj x).1)
      (mQ : MeasurableSpace ↥PSet) (_ : mQ = MeasurableSpace.map proj inferInstance)
      (μHat : @Measure ↥PSet mQ) (_ : @IsProbabilityMeasure ↥PSet mQ μHat)
      (_ : μHat = @Measure.map ↥X₀ ↥PSet inferInstance mQ proj
        ((μ.restrict X₀).comap Subtype.val))
      (μP : ↥PSet → Measure X) (_ : ∀ P : ↥PSet, IsProbabilityMeasure (μP P)),
      (∀ᵐ P ∂μHat, μP P P.1 = 1) ∧
      (∀ E : Set X, MeasurableSet E → @Measurable ↥PSet ℝ≥0∞ mQ inferInstance (fun P ↦ μP P E) ∧
        @Measurable ↥PSet ℝ mQ inferInstance (fun P ↦ (μP P).real E)) ∧
      (∀ᵐ P ∂μHat, MeasurePreserving (⇑f) (μP P) (μP P) ∧ Ergodic (⇑f) (μP P)) ∧
      (∀ E : Set X, MeasurableSet E →
        μ E = ∫⁻ P, μP P E ∂μHat ∧ μ.real E = ∫ P, (μP P).real E ∂μHat) := by
  let D := ergodicDecompositionPartition f μ hμ
  exact ⟨D.X₀, D.measurableSet_X₀, D.measure_X₀, D.partition,
    ⟨D.part_mem, D.pairwiseDisjoint, D.sUnion_eq⟩, D.proj, D.mem_proj,
    D.instMeasurableSpaceQuot, D.measurableSpaceQuot_eq, D.μHat, D.instIsProbabilityMeasureQuot,
    D.μHat_eq, D.μP, D.instIsProbabilityMeasureComponent, D.ae_class_full,
    fun E hE ↦ ⟨D.measurable_apply E hE, D.measurable_real_apply E hE⟩,
    D.ae_invariant_and_ergodic,
    fun E hE ↦ ⟨D.measure_eq_lintegral E hE, D.measureReal_eq_integral E hE⟩⟩

/-- Positive-measure ergodic component extraction: if $\mu$ is an $f$-invariant Borel probability
measure for a homeomorphism $f : X \simeq_t X$ of a compact metric space and $E \subseteq X$ is a
measurable set with $\mu(E) > 0$, then there exists an $f$-ergodic Borel probability measure $\nu$
on $X$ with $\nu(E) > 0$. -/
theorem exists_ergodic_component_measure_pos {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (⇑f) μ μ) {E : Set X} (hE : MeasurableSet E) (hE_pos : 0 < μ E) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ Ergodic (⇑f) ν ∧ 0 < ν E := by
  let κ := ProbabilityTheory.ergodicComponentKernel μ (⇑f)
  by_contra! hnone
  have hae_zero : ∀ᵐ ω ∂μ, κ ω E = 0 := by
    filter_upwards [ProbabilityTheory.ae_ergodic_ergodicComponentKernel hμ] with ω hω
    exact nonpos_iff_eq_zero.mp (hnone (κ ω) inferInstance hω)
  have hzero : μ E = 0 := by
    rw [← ProbabilityTheory.lintegral_ergodicComponentKernel_apply μ (⇑f) hE]
    exact lintegral_eq_zero_iff (κ.measurable_coe hE) |>.mpr hae_zero
  exact hE_pos.ne' hzero

end ErgodicDecomposition

section DenseOrbitOnSupport

private lemma eventually_exists_iterate_mem_of_ergodic_pos {X : Type u} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (herg : Ergodic f μ) {U : Set X}
    (hU : MeasurableSet U) (hU_pos : 0 < μ U) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, f^[k] x ∈ U := by
  have hU_real : 0 < μ.real U :=
    ENNReal.toReal_pos hU_pos.ne' (measure_ne_top μ U)
  filter_upwards [herg.ae_tendsto_birkhoffAverage_indicator_prob hU] with x hx
  by_contra! hmiss
  have hzero : ∀ N : ℕ, birkhoffAverage ℝ f (U.indicator (1 : X → ℝ)) N x = 0 := fun N ↦ by
    simp only [birkhoffAverage, birkhoffSum, Set.indicator_of_notMem (hmiss _),
      Finset.sum_const_zero, smul_zero]
  simp only [hzero] at hx
  exact hU_real.ne' (tendsto_nhds_unique hx tendsto_const_nhds)

private lemma coe_iterate_restrict {X : Type*} {f : X → X} {S : Set X} (hS : Set.MapsTo f S S)
    (n : ℕ) (x : ↥S) : ((hS.restrict f S S)^[n] x : X) = f^[n] x.1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg f ih

/-- Every invariant ergodic Borel probability measure $\mu$ for a continuous self-map $f : X \to X$
of a compact metric space admits a point $\omega \in \mathrm{supp}(\mu)$ whose forward orbit
$\{f^n(\omega) : n \in \mathbb{N}\}$ has closure equal to $\mathrm{supp}(\mu)$. -/
theorem exists_dense_orbit_support_of_ergodic {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic f μ) :
    ∃ ω ∈ μ.support, closure (Set.range fun n : ℕ ↦ f^[n] ω) = μ.support := by
  let ℬ : Set (Set X) := TopologicalSpace.countableBasis X
  have hℬ_count : ℬ.Countable := TopologicalSpace.countable_countableBasis X
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ :=
    TopologicalSpace.isBasis_countableBasis X
  let ℬ' : Set (Set X) := {B ∈ ℬ | (B ∩ μ.support).Nonempty}
  have hℬ'_count : ℬ'.Countable := hℬ_count.mono fun _ h ↦ h.1
  have hae_hit : ∀ᵐ x ∂μ, ∀ B ∈ ℬ', ∃ k : ℕ, f^[k] x ∈ B := by
    refine (ae_ball_iff hℬ'_count).mpr ?_
    rintro B ⟨hB_mem, z, hzB, hz_supp⟩
    have hB_open : IsOpen B := hℬ_basis.isOpen hB_mem
    have hB_pos : 0 < μ B :=
      (μ.mem_support_iff_forall z).mp hz_supp B (hB_open.mem_nhds hzB)
    exact eventually_exists_iterate_mem_of_ergodic_pos herg hB_open.measurableSet hB_pos
  have hae_supp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  obtain ⟨ω, hω_supp, hω_hit⟩ := (hae_supp.and hae_hit).exists
  refine ⟨ω, hω_supp, Subset.antisymm ?_ ?_⟩
  · refine closure_minimal ?_ μ.isClosed_support
    rintro _ ⟨n, rfl⟩
    exact (mapsTo_support_of_measurePreserving hf herg.toMeasurePreserving).iterate n hω_supp
  · intro z hz
    rw [mem_closure_iff]
    intro U hU hzU
    obtain ⟨B, hB_mem, hzB, hBU⟩ := hℬ_basis.exists_subset_of_mem_open hzU hU
    obtain ⟨k, hk⟩ := hω_hit B ⟨hB_mem, z, hzB, hz⟩
    exact ⟨f^[k] ω, hBU hk, k, rfl⟩

/-- Existence of a point in $\mathrm{supp}(\mu)$ with dense forward orbit under the restricted map
$f|_{\mathrm{supp}(\mu)}$ for an invariant ergodic Borel probability measure $\mu$. -/
theorem exists_dense_orbit_restrict_support_of_ergodic {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (herg : Ergodic f μ) :
    ∃ ω : ↥μ.support, Dense (Set.range fun n : ℕ ↦
      ((mapsTo_support_of_measurePreserving hf herg.toMeasurePreserving).restrict f
        μ.support μ.support)^[n] ω) := by
  obtain ⟨ω, hω, hcl⟩ := exists_dense_orbit_support_of_ergodic hf herg
  let hmaps := mapsTo_support_of_measurePreserving hf herg.toMeasurePreserving
  refine ⟨⟨ω, hω⟩, dense_iff_inter_open.mpr ?_⟩
  rintro U hU ⟨y, hyU⟩
  obtain ⟨U₀, hU₀_open, rfl⟩ := isOpen_induced_iff.mp hU
  have hy_cl : y.1 ∈ closure (Set.range fun n : ℕ ↦ f^[n] ω) := hcl.symm ▸ y.2
  obtain ⟨_, ⟨hnU₀, n, rfl⟩⟩ := mem_closure_iff.mp hy_cl U₀ hU₀_open hyU
  refine ⟨(hmaps.restrict f μ.support μ.support)^[n] ⟨ω, hω⟩, ?_, n, rfl⟩
  simpa only [Set.mem_preimage, coe_iterate_restrict] using hnU₀

/-- Point-transitivity (`Dynamics.IsPointTransitive`) of the restriction $f|_{\mathrm{supp}(\mu)}$
for an invariant ergodic Borel probability measure $\mu$. -/
theorem isPointTransitive_restrict_support_of_ergodic {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (herg : Ergodic f μ) :
    Dynamics.IsPointTransitive
      ((mapsTo_support_of_measurePreserving hf herg.toMeasurePreserving).restrict f
        μ.support μ.support) :=
  exists_dense_orbit_restrict_support_of_ergodic hf herg

/-- Topological transitivity (`Dynamics.IsTopologicallyTransitive`) of the restriction
$f|_{\mathrm{supp}(\mu)}$ for an invariant ergodic Borel probability measure $\mu$. -/
theorem isTopologicallyTransitive_restrict_support_of_ergodic {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (herg : Ergodic f μ) :
    Dynamics.IsTopologicallyTransitive
      ((mapsTo_support_of_measurePreserving hf herg.toMeasurePreserving).restrict f
        μ.support μ.support) := by
  let hmaps := mapsTo_support_of_measurePreserving hf herg.toMeasurePreserving
  intro U V hU ⟨u, huU⟩ hV ⟨v, hvV⟩
  obtain ⟨U₀, hU₀_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨V₀, hV₀_open, rfl⟩ := isOpen_induced_iff.mp hV
  have hU₀_pos : 0 < μ U₀ := (μ.mem_support_iff_forall u.1).mp u.2 U₀ (hU₀_open.mem_nhds huU)
  have hV₀_pos : 0 < μ V₀ := (μ.mem_support_iff_forall v.1).mp v.2 V₀ (hV₀_open.mem_nhds hvV)
  have hae_supp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hae_hit : ∀ᵐ x ∂μ, x ∈ μ.support ∧ ∃ n : ℕ, f^[n] x ∈ V₀ :=
    hae_supp.and (eventually_exists_iterate_mem_of_ergodic_pos herg
      hV₀_open.measurableSet hV₀_pos)
  have hex : ∃ x ∈ U₀, x ∈ μ.support ∧ ∃ n : ℕ, f^[n] x ∈ V₀ := by
    by_contra! hdisj
    refine hU₀_pos.ne' (measure_mono_null (fun x hxU₀ ↦ ?_) (ae_iff.mp hae_hit))
    exact fun h ↦ let ⟨n, hnV⟩ := h.2; hdisj x hxU₀ h.1 n hnV
  obtain ⟨x, hxU₀, hx_supp, n, hxnV₀⟩ := hex
  refine ⟨n, (hmaps.restrict f μ.support μ.support)^[n] ⟨x, hx_supp⟩,
    ⟨⟨x, hx_supp⟩, hxU₀, rfl⟩, ?_⟩
  simpa only [Set.mem_preimage, coe_iterate_restrict] using hxnV₀

end DenseOrbitOnSupport

end ErgodicPreliminaries

end Papers.arxiv_2604_02810
