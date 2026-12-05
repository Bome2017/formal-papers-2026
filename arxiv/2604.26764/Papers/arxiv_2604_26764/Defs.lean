module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Definitions for Nowhere $C^1$-Regular Parallel Sets of $C^1$-Hypersurfaces

This module defines the metric, multivalued-continuity, differential-geometric, and convex-geometric
notions underlying Mario Santilli, *When all parallel sets of a $C^1$-hypersurface are nowhere
$C^1$-regular* (`arXiv:2604.26764v1`):

- **Exterior unique-nearest-point locus and multivalued weak continuity** (`exteriorUnpSet`,
  `IsWeaklyContinuousAt`), built on `Metric.infDist`, `Metric.metricProjSet`,
  `Metric.unpSet`, and `Metric.nearestPointProj` from `PaperLib.Geometry.Euclidean.MedialAxis`,
  together with the compact-target bridge to `UpperHemicontinuousAt`.
- **Embedded $C^1$-hypersurfaces, nowhere $C^1$-regular sets, and $C^1$-boundaries**
  (`IsLocalC1Hypersurface`, `IsC1Hypersurface`,
  `IsNowhereC1Regular`, `HasC1Boundary`).
- **Inner uniform ball condition and interior parallel sets**
  (`HasInnerUniformBallCondition`, `interiorParallelSet`).
- **Euclidean coordinate splitting and hypersurface graphs**
  (`hypersurfaceGraphPoint`, `euclideanInit`,
  `euclideanLast`, `euclideanSplitEquiv`,
  `hypersurfaceGraph`, `strictEpigraph`,
  `strictHypograph`).
- **$C^1$-regular convex bodies** (`IsC1Regular`).

## Main declarations

- `exteriorUnpSet`: exterior unique-nearest-point locus
  $\mathrm{Unp}(K) = \{x \in X \setminus K \mid \exists! a \in \Pi_K(x)\}$.
- `IsWeaklyContinuousAt`,
  `isWeaklyContinuousAt_iff_nonempty_and_upperHemicontinuousAt_of_isCompact`: weak
  continuity of a multivalued map between real normed spaces and its equivalence with nonempty
  compact-valued upper hemicontinuity.
- `IsLocalC1Hypersurface`, `IsC1Hypersurface`,
  `IsNowhereC1Regular`: local and nonempty embedded $C^1$-hypersurfaces in
  $\mathbb{R}^n$ and nowhere $C^1$-regular subsets.
- `HasC1Boundary`,
  `HasC1Boundary.isLocalC1Hypersurface_frontier`,
  `HasC1Boundary.isC1Hypersurface_frontier`: open domains with $C^1$-boundary and
  induced $C^1$-hypersurface structure on $\partial \Omega$.
- `HasInnerUniformBallCondition`,
  `hasInnerUniformBallCondition_iff_sphere`: inner uniform ball condition of an
  open set $\Omega \subseteq \mathbb{R}^n$ along a subset $S$.
- `interiorParallelSet`: interior parallel level sets
  $S_r = \Omega \cap \{x \mid d(x, \partial \Omega) = r\}$.
- `hypersurfaceGraphPoint`, `euclideanInit`,
  `euclideanLast`, `euclideanSplitEquiv`,
  `hypersurfaceGraph`, `strictEpigraph`,
  `strictHypograph`: isometric splitting $\mathbb{R}^{n-1} \times \mathbb{R}
  \simeq \mathbb{R}^n$, hypersurface graphs, and open strict epigraphs and hypographs.
- `IsC1Regular`: convex bodies in $\mathbb{R}^n$ with nonempty interior and
  $C^1$-hypersurface boundary.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 1 (nowhere $C^1$-regularity, graphs, and $C^1$-regular convex bodies):
    `IsNowhereC1Regular`, `hypersurfaceGraph`,
    `IsC1Regular`.
  - Section 2, Definition 2.1 (`\label{submanifolds}`): `IsLocalC1Hypersurface`,
    `IsC1Hypersurface`, `HasC1Boundary`.
  - Section 2, Definition 2.2: `Metric.infDist`, `Metric.metricProjSet`, `exteriorUnpSet`.
  - Section 2, Definition 2.3 (`\label{def:multi-cont}`): `IsWeaklyContinuousAt`,
    `isWeaklyContinuousAt_iff_nonempty_and_upperHemicontinuousAt_of_isCompact`.
  - Section 2, Definition 2.5 (`\label{inner ball}`):
    `HasInnerUniformBallCondition`.
  - Section 2, Theorem 2.6 (`\label{main th}`): `interiorParallelSet`.
  - Section 2, Corollary 2.7 (`\label{cor 1}`): `hypersurfaceGraphPoint`,
    `euclideanInit`, `euclideanLast`,
    `euclideanSplitEquiv`, `strictEpigraph`,
    `strictHypograph`.
  - Section 2, Corollary 2.8 (`\label{cor 2}`): `IsC1Regular`.

## Formalization notes

Notes on tacit conventions in `arXiv:2604.26764v1`:
- In Definition 2.1 (`\label{submanifolds}`), `IsLocalC1Hypersurface` makes
  explicit that the open chart domain $U$ contains the point $a \in M$, models the chart $\sigma$
  as an `OpenPartialHomeomorph` onto its open image $\sigma(U) \subseteq \mathbb{R}^n$, and writes
  $\dim_{\mathbb{R}} Z + 1 = n$ rather than truncated natural-number subtraction $n - 1$.
- `IsC1Hypersurface` pairs `IsLocalC1Hypersurface` with
  nonemptiness `M.Nonempty`, matching the explicit nonemptiness proviso in the proof of Theorem 2.6
  (`\label{main th}`, line 156) and ensuring that $U = \emptyset$ does not make $U \cap S =
  \emptyset$ a $C^1$-hypersurface in Section 1 and Corollaries 2.7–2.8 (`\label{cor 1}`,
  `\label{cor 2}`).
-/

public section

namespace Papers.arxiv_2604_26764

open Filter Metric Set
open scoped Pointwise RealInnerProductSpace Topology

/-! ### Exterior unique-nearest-point locus -/

section ExteriorUnpSet

variable {X : Type*} [PseudoMetricSpace X]

/-- The exterior unique-nearest-point locus
$\mathrm{Unp}(K) = \{x \in X \setminus K \mid \exists! a,\; a \in \Pi_K(x)\}$
consisting of points outside $K$ that admit a unique nearest point in $K$. -/
def exteriorUnpSet (K : Set X) : Set X :=
  {x ∈ Kᶜ | ∃! a, a ∈ metricProjSet K x}

/-- Explicit set-builder formula for `exteriorUnpSet`. -/
lemma exteriorUnpSet_def (K : Set X) :
    exteriorUnpSet K = {x ∈ Kᶜ | ∃! a, a ∈ metricProjSet K x} := by rfl

/-- Membership characterization of `exteriorUnpSet`. -/
@[simp, grind =]
lemma mem_exteriorUnpSet_iff {K : Set X} {x : X} :
    x ∈ exteriorUnpSet K ↔ x ∉ K ∧ ∃! a, a ∈ metricProjSet K x := by rfl

/-- Identification of `exteriorUnpSet` with `Metric.unpSet K \ K`. -/
lemma exteriorUnpSet_eq_unpSet_diff (K : Set X) :
    exteriorUnpSet K = unpSet K \ K := by
  ext x
  simp [and_comm]

/-- No point of `exteriorUnpSet K` belongs to `K`. -/
lemma notMem_of_mem_exteriorUnpSet {K : Set X} {x : X} (hx : x ∈ exteriorUnpSet K) :
    x ∉ K :=
  (mem_exteriorUnpSet_iff.mp hx).1

/-- Every point of `exteriorUnpSet K` belongs to `Metric.unpSet K`. -/
lemma mem_unpSet_of_mem_exteriorUnpSet {K : Set X} {x : X} (hx : x ∈ exteriorUnpSet K) :
    x ∈ unpSet K :=
  mem_unpSet_iff.mpr (hasUniqueNearestPoint_iff.mpr (mem_exteriorUnpSet_iff.mp hx).2)

/-- `exteriorUnpSet K` and `K` are disjoint. -/
lemma disjoint_exteriorUnpSet_self (K : Set X) :
    Disjoint (exteriorUnpSet K) K :=
  Set.disjoint_left.mpr fun _ hx ↦ notMem_of_mem_exteriorUnpSet hx

/-- Removing `K` from `exteriorUnpSet K` leaves `exteriorUnpSet K` unchanged. -/
@[simp]
lemma exteriorUnpSet_sdiff_self (K : Set X) :
    exteriorUnpSet K \ K = exteriorUnpSet K :=
  sdiff_eq_left.mpr (disjoint_exteriorUnpSet_self K)

/-- The exterior unique-nearest-point locus of the empty set is empty. -/
@[simp]
lemma exteriorUnpSet_empty : exteriorUnpSet (∅ : Set X) = ∅ := by
  ext x
  simp

/-- At any point of `exteriorUnpSet K`, the metric projection set is the singleton
`{nearestPointProj K x}`. -/
theorem metricProjSet_eq_singleton_nearestPointProj_of_mem_exteriorUnpSet
    {K : Set X} {x : X} (hx : x ∈ exteriorUnpSet K) :
    metricProjSet K x = {nearestPointProj K x} :=
  metricProjSet_eq_singleton_of_mem_unpSet (mem_unpSet_of_mem_exteriorUnpSet hx)

/-- For $x \in \mathrm{exteriorUnpSet}(K)$, `nearestPointProj K x` belongs to
`metricProjSet K x`. -/
lemma nearestPointProj_mem_metricProjSet_of_mem_exteriorUnpSet
    {K : Set X} {x : X} (hx : x ∈ exteriorUnpSet K) :
    nearestPointProj K x ∈ metricProjSet K x :=
  nearestPointProj_mem_metricProjSet_of_mem_unpSet (mem_unpSet_of_mem_exteriorUnpSet hx)

/-- For $x \in \mathrm{exteriorUnpSet}(K)$, `nearestPointProj K x` lies in `K`. -/
lemma nearestPointProj_mem_of_mem_exteriorUnpSet
    {K : Set X} {x : X} (hx : x ∈ exteriorUnpSet K) :
    nearestPointProj K x ∈ K :=
  nearestPointProj_mem_of_mem_unpSet (mem_unpSet_of_mem_exteriorUnpSet hx)

/-- For $x \in \mathrm{exteriorUnpSet}(K)$, the distance to `nearestPointProj K x` equals
`infDist x K`. -/
lemma dist_nearestPointProj_of_mem_exteriorUnpSet
    {K : Set X} {x : X} (hx : x ∈ exteriorUnpSet K) :
    dist x (nearestPointProj K x) = infDist x K :=
  dist_nearestPointProj_of_mem_unpSet (mem_unpSet_of_mem_exteriorUnpSet hx)

/-- For $x \in \mathrm{exteriorUnpSet}(K)$, any point of `metricProjSet K x` equals
`nearestPointProj K x`. -/
lemma eq_nearestPointProj_of_mem_exteriorUnpSet
    {K : Set X} {x p : X} (hx : x ∈ exteriorUnpSet K) (hp : p ∈ metricProjSet K x) :
    p = nearestPointProj K x :=
  eq_nearestPointProj_of_mem_unpSet (mem_unpSet_of_mem_exteriorUnpSet hx) hp

end ExteriorUnpSet

section ExteriorUnpSetMetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the union of `K` and `exteriorUnpSet K` equals `Metric.unpSet K`. -/
lemma union_exteriorUnpSet_eq_unpSet (K : Set X) :
    K ∪ exteriorUnpSet K = unpSet K := by
  rw [exteriorUnpSet_eq_unpSet_diff, union_comm, sdiff_union_of_subset (subset_unpSet K)]

end ExteriorUnpSetMetricSpace

/-! ### Weak continuity of multivalued maps -/

section WeakContinuity

/-- A multivalued map $T \colon X \to \mathcal{P}(Y)$ between real normed vector spaces is weakly
continuous at $a \in X$ if $T(a) \neq \emptyset$ and for every $\varepsilon > 0$ there exists
$\delta > 0$ such that $T(x) \subseteq T(a) + B(0, \varepsilon)$ whenever $\|x - a\| < \delta$. -/
@[nolint unusedArguments]
def IsWeaklyContinuousAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X → Set Y) (a : X) : Prop :=
  (T a).Nonempty ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : X, ‖x - a‖ < δ → T x ⊆ T a + Metric.ball (0 : Y) ε

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Explicit definition of `IsWeaklyContinuousAt`. -/
lemma isWeaklyContinuousAt_def (T : X → Set Y) (a : X) :
    IsWeaklyContinuousAt T a =
      ((T a).Nonempty ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x : X, ‖x - a‖ < δ → T x ⊆ T a + Metric.ball (0 : Y) ε) := by rfl

/-- Unfolding equivalence for `IsWeaklyContinuousAt`. -/
@[simp, grind =]
lemma isWeaklyContinuousAt_iff {T : X → Set Y} {a : X} :
    IsWeaklyContinuousAt T a ↔
      (T a).Nonempty ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x : X, ‖x - a‖ < δ → T x ⊆ T a + Metric.ball (0 : Y) ε := by rfl

/-- Weak continuity of $T$ at $a$ implies that $T(a)$ is nonempty. -/
lemma IsWeaklyContinuousAt.nonempty {T : X → Set Y} {a : X}
    (h : IsWeaklyContinuousAt T a) : (T a).Nonempty :=
  (isWeaklyContinuousAt_iff.mp h).1

/-- Quantitative $\varepsilon$-$\delta$ inclusion extracted from `IsWeaklyContinuousAt`. -/
lemma IsWeaklyContinuousAt.exists_delta_subset_add_ball {T : X → Set Y} {a : X}
    (h : IsWeaklyContinuousAt T a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : X, ‖x - a‖ < δ → T x ⊆ T a + Metric.ball (0 : Y) ε :=
  (isWeaklyContinuousAt_iff.mp h).2 ε hε

/-- Filter-eventual neighborhood form of `IsWeaklyContinuousAt`. -/
lemma IsWeaklyContinuousAt.eventually_subset_add_ball {T : X → Set Y} {a : X}
    (h : IsWeaklyContinuousAt T a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, T x ⊆ T a + Metric.ball (0 : Y) ε := by
  obtain ⟨δ, hδ, hsub⟩ := h.exists_delta_subset_add_ball hε
  filter_upwards [Metric.ball_mem_nhds a hδ] with x hx
  exact hsub x (by simpa [dist_eq_norm] using hx)

/-- When $T(a)$ is compact, weak continuity of $T$ at $a$ is equivalent to nonemptiness of $T(a)$
together with upper hemicontinuity of $T$ at $a$. -/
theorem isWeaklyContinuousAt_iff_nonempty_and_upperHemicontinuousAt_of_isCompact
    {T : X → Set Y} {a : X} (hK : IsCompact (T a)) :
    IsWeaklyContinuousAt T a ↔ (T a).Nonempty ∧ UpperHemicontinuousAt T a := by
  constructor
  · intro h
    refine ⟨h.nonempty, UpperHemicontinuousAt.of_forall_isOpen fun u hu hsub ↦ ?_⟩
    obtain ⟨ε, hε, hthick⟩ := hK.exists_thickening_subset_open hu hsub
    refine (h.eventually_subset_add_ball hε).mono fun x hx y hy ↦ hthick ?_
    obtain ⟨p, hp, z, hz, rfl⟩ := Set.mem_add.mp (hx hy)
    rw [Metric.mem_thickening_iff]
    refine ⟨p, hp, ?_⟩
    simpa [dist_eq_norm] using hz
  · rintro ⟨hne, huhc⟩
    rw [isWeaklyContinuousAt_iff]
    refine ⟨hne, fun ε hε ↦ ?_⟩
    have hopen : IsOpen (T a + Metric.ball (0 : Y) ε) := IsOpen.add_left isOpen_ball
    have hsub : T a ⊆ T a + Metric.ball (0 : Y) ε := by
      intro p hp
      exact ⟨p, hp, 0, Metric.mem_ball_self hε, add_zero p⟩
    have hev : ∀ᶠ x in 𝓝 a, T x ⊆ T a + Metric.ball (0 : Y) ε :=
      huhc.forall_isOpen _ hopen hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ, hδ, fun x hx ↦ hball (by simpa [dist_eq_norm] using hx)⟩

end WeakContinuity


/-! ### Embedded $C^1$-hypersurfaces and nowhere $C^1$-regular sets -/

section Hypersurface

/-- A subset $M \subseteq \mathbb{R}^n$ is locally a $C^1$-hypersurface if around every $a \in M$
there exist an open neighborhood $U \subseteq \mathbb{R}^n$ of $a$, a linear subspace
$Z \le \mathbb{R}^n$ with $\dim_{\mathbb{R}} Z + 1 = n$, and an open partial homeomorphism
$\sigma \colon \mathbb{R}^n \to \mathbb{R}^n$ with source $U$ such that $\sigma$ is $C^1$ on $U$,
$\sigma^{-1}$ is $C^1$ on $\sigma(U)$, and $\sigma(U \cap M) = Z \cap \sigma(U)$. -/
def IsLocalC1Hypersurface {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ a ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
    (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
    IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ Module.finrank ℝ Z + 1 = n ∧
      ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
      σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin n))) ∩ (σ '' U)

/-- Explicit definition of `IsLocalC1Hypersurface`. -/
lemma isLocalC1Hypersurface_def {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsLocalC1Hypersurface M =
      (∀ a ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ Module.finrank ℝ Z + 1 = n ∧
          ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
          σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin n))) ∩ (σ '' U)) := by rfl

/-- Unfolding equivalence for `IsLocalC1Hypersurface`. -/
lemma isLocalC1Hypersurface_iff {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsLocalC1Hypersurface M ↔
      ∀ a ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ Module.finrank ℝ Z + 1 = n ∧
          ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
          σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin n))) ∩ (σ '' U) := by rfl

/-- The empty subset of $\mathbb{R}^n$ is vacuously locally a $C^1$-hypersurface. -/
@[simp]
lemma isLocalC1Hypersurface_empty {n : ℕ} :
    IsLocalC1Hypersurface (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ ha ↦ False.elim ha

/-- Intersecting a local $C^1$-hypersurface on the left with an open set preserves local
$C^1$-hypersurface regularity. -/
theorem IsLocalC1Hypersurface.inter_isOpen {n : ℕ}
    {V M : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hM : IsLocalC1Hypersurface M) :
    IsLocalC1Hypersurface (V ∩ M) := by
  rintro a ⟨haV, haM⟩
  obtain ⟨U, Z, σ, hU, haU, hsrc, hdim, hσ, hσsymm, himg⟩ :=
    isLocalC1Hypersurface_iff.mp hM a haM
  refine ⟨U ∩ V, Z, σ.restrOpen V hV, hU.inter hV, ⟨haU, haV⟩, ?_, hdim, ?_, ?_, ?_⟩
  · simp [hsrc]
  · simpa using hσ.mono inter_subset_left
  · simpa using hσsymm.mono (image_mono inter_subset_left)
  · simp only [OpenPartialHomeomorph.coe_restrOpen]
    have hinj : Set.InjOn σ U := hsrc ▸ σ.injOn
    have hinter : (U ∩ V) ∩ (V ∩ M) = (U ∩ V) ∩ (U ∩ M) := by
      ext x
      simp [and_left_comm, and_assoc]
    rw [hinter, hinj.image_inter inter_subset_left inter_subset_left, himg]
    have hsub : σ '' (U ∩ V) ⊆ σ '' U := image_mono inter_subset_left
    ext y
    exact ⟨fun ⟨hyUV, hyZ, _⟩ ↦ ⟨hyZ, hyUV⟩, fun ⟨hyZ, hyUV⟩ ↦ ⟨hyUV, hyZ, hsub hyUV⟩⟩

/-- Intersecting a local $C^1$-hypersurface on the right with an open set preserves local
$C^1$-hypersurface regularity. -/
theorem IsLocalC1Hypersurface.inter_isOpen_right {n : ℕ}
    {M V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hM : IsLocalC1Hypersurface M) :
    IsLocalC1Hypersurface (M ∩ V) :=
  inter_comm M V ▸ hM.inter_isOpen hV

/-- Any nonempty local $C^1$-hypersurface in $\mathbb{R}^n$ requires ambient dimension $1 \le n$. -/
lemma IsLocalC1Hypersurface.one_le_of_nonempty {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsLocalC1Hypersurface M) (hne : M.Nonempty) :
    1 ≤ n := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨_, Z, _, _, _, _, hdim, _⟩ := isLocalC1Hypersurface_iff.mp hM a ha
  omega

/-- A subset $M \subseteq \mathbb{R}^n$ is a $C^1$-hypersurface if it is nonempty and locally a
$C^1$-hypersurface around each of its points. -/
def IsC1Hypersurface {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  M.Nonempty ∧ IsLocalC1Hypersurface M

/-- Explicit definition of `IsC1Hypersurface`. -/
lemma isC1Hypersurface_def {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1Hypersurface M = (M.Nonempty ∧ IsLocalC1Hypersurface M) := by rfl

/-- Unfolding equivalence for `IsC1Hypersurface`. -/
@[grind =]
lemma isC1Hypersurface_iff {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1Hypersurface M ↔ M.Nonempty ∧ IsLocalC1Hypersurface M := by rfl

/-- Every $C^1$-hypersurface is nonempty. -/
lemma IsC1Hypersurface.nonempty {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1Hypersurface M) : M.Nonempty :=
  (isC1Hypersurface_iff.mp hM).1

/-- Every $C^1$-hypersurface is locally a $C^1$-hypersurface. -/
lemma IsC1Hypersurface.isLocalC1Hypersurface {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1Hypersurface M) : IsLocalC1Hypersurface M :=
  (isC1Hypersurface_iff.mp hM).2

/-- Every $C^1$-hypersurface in $\mathbb{R}^n$ requires ambient dimension $1 \le n$. -/
lemma IsC1Hypersurface.one_le {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1Hypersurface M) : 1 ≤ n :=
  hM.isLocalC1Hypersurface.one_le_of_nonempty hM.nonempty

/-- The empty set is never a $C^1$-hypersurface. -/
@[simp]
lemma not_isC1Hypersurface_empty {n : ℕ} :
    ¬ IsC1Hypersurface (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- No subset of $\mathbb{R}^0$ is a $C^1$-hypersurface. -/
@[simp]
lemma not_isC1Hypersurface_zero (M : Set (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsC1Hypersurface M :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- A nonempty open slice $V \cap M$ of a $C^1$-hypersurface $M$ is a $C^1$-hypersurface. -/
theorem IsC1Hypersurface.inter_isOpen {n : ℕ}
    {V M : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hne : (V ∩ M).Nonempty)
    (hM : IsC1Hypersurface M) : IsC1Hypersurface (V ∩ M) :=
  isC1Hypersurface_iff.mpr ⟨hne, hM.isLocalC1Hypersurface.inter_isOpen hV⟩

/-- Symmetric right-intersection form: a nonempty open slice $M \cap V$ of a $C^1$-hypersurface $M$
is a $C^1$-hypersurface. -/
theorem IsC1Hypersurface.inter_isOpen_right {n : ℕ}
    {M V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hne : (M ∩ V).Nonempty)
    (hM : IsC1Hypersurface M) : IsC1Hypersurface (M ∩ V) :=
  isC1Hypersurface_iff.mpr ⟨hne, hM.isLocalC1Hypersurface.inter_isOpen_right hV⟩

/-- A subset $S \subseteq \mathbb{R}^n$ is nowhere $C^1$-regular if for every open set
$U \subseteq \mathbb{R}^n$ the intersection $U \cap S$ fails to be a $C^1$-hypersurface. -/
def IsNowhereC1Regular {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ¬ IsC1Hypersurface (U ∩ S)

/-- Explicit definition of `IsNowhereC1Regular`. -/
lemma isNowhereC1Regular_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsNowhereC1Regular S =
      (∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ¬ IsC1Hypersurface (U ∩ S)) := by rfl

/-- Unfolding equivalence for `IsNowhereC1Regular`. -/
@[grind =]
lemma isNowhereC1Regular_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsNowhereC1Regular S ↔
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ¬ IsC1Hypersurface (U ∩ S) := by rfl

/-- The empty set in $\mathbb{R}^n$ is nowhere $C^1$-regular. -/
@[simp]
lemma isNowhereC1Regular_empty {n : ℕ} :
    IsNowhereC1Regular (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  isNowhereC1Regular_iff.mpr fun _ _ h ↦ by simp at h

/-- Negation characterization: $S$ is not nowhere $C^1$-regular if and only if some open slice
$U \cap S$ is a $C^1$-hypersurface. -/
lemma not_isNowhereC1Regular_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    ¬ IsNowhereC1Regular S ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ IsC1Hypersurface (U ∩ S) := by
  rw [isNowhereC1Regular_def]
  push Not
  rfl

end Hypersurface

/-! ### Domains with $C^1$-boundary -/

section C1Boundary

/-- An open or general subset $\Omega \subseteq \mathbb{R}^n$ has $C^1$-boundary if around every
boundary point $a \in \partial \Omega$ there exist an open neighborhood $U \subseteq \mathbb{R}^n$
of $a$, a unit vector $e \in \mathbb{R}^n$, and a $C^1$-diffeomorphic open partial homeomorphism
$\sigma$ with source $U$ straightening $U \cap \Omega$ to $\{y \in \sigma(U) \mid 0 <
\langle e, y\rangle\}$ and $U \cap \partial \Omega$ to $\{y \in \sigma(U) \mid \langle e, y\rangle
= 0\}$. -/
def HasC1Boundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ a ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n))
    (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
    IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ ‖e‖ = 1 ∧
      ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
      σ '' (U ∩ Ω) = {y ∈ σ '' U | 0 < inner ℝ e y} ∧
      σ '' (U ∩ frontier Ω) = {y ∈ σ '' U | inner ℝ e y = 0}

/-- Explicit definition of `HasC1Boundary`. -/
lemma hasC1Boundary_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HasC1Boundary Ω =
      (∀ a ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (e : EuclideanSpace ℝ (Fin n))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ ‖e‖ = 1 ∧
          ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
          σ '' (U ∩ Ω) = {y ∈ σ '' U | 0 < inner ℝ e y} ∧
          σ '' (U ∩ frontier Ω) = {y ∈ σ '' U | inner ℝ e y = 0}) := by rfl

/-- Unfolding equivalence for `HasC1Boundary`. -/
lemma hasC1Boundary_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    HasC1Boundary Ω ↔
      ∀ a ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (e : EuclideanSpace ℝ (Fin n))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ ‖e‖ = 1 ∧
          ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
          σ '' (U ∩ Ω) = {y ∈ σ '' U | 0 < inner ℝ e y} ∧
          σ '' (U ∩ frontier Ω) = {y ∈ σ '' U | inner ℝ e y = 0} := by rfl

/-- The empty subset of $\mathbb{R}^n$ vacuously has $C^1$-boundary. -/
@[simp]
lemma hasC1Boundary_empty {n : ℕ} :
    HasC1Boundary (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [hasC1Boundary_iff]
  intro a ha
  simp at ha

/-- The whole space $\mathbb{R}^n$ vacuously has $C^1$-boundary. -/
@[simp]
lemma hasC1Boundary_univ {n : ℕ} :
    HasC1Boundary (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [hasC1Boundary_iff]
  intro a ha
  simp at ha

/-- If $\Omega \subseteq \mathbb{R}^n$ satisfies `HasC1Boundary`, then $\partial \Omega$ is locally
a $C^1$-hypersurface. -/
theorem HasC1Boundary.isLocalC1Hypersurface_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasC1Boundary Ω) :
    IsLocalC1Hypersurface (frontier Ω) := by
  rw [isLocalC1Hypersurface_iff]
  intro a ha
  obtain ⟨U, e, σ, hU, haU, hsrc, he, hσ, hσsymm, _, hfr⟩ := hasC1Boundary_iff.mp hΩ a ha
  refine ⟨U, (ℝ ∙ e)ᗮ, σ, hU, haU, hsrc, ?_, hσ, hσsymm, ?_⟩
  · have he_ne : e ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at he
      exact zero_ne_one he
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hsum
    omega
  · rw [hfr]
    ext y
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, and_comm]

/-- If $\Omega \subseteq \mathbb{R}^n$ satisfies `HasC1Boundary` and has nonempty boundary, then
$\partial \Omega$ is a $C^1$-hypersurface. -/
theorem HasC1Boundary.isC1Hypersurface_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasC1Boundary Ω)
    (hne : (frontier Ω).Nonempty) : IsC1Hypersurface (frontier Ω) :=
  isC1Hypersurface_iff.mpr ⟨hne, hΩ.isLocalC1Hypersurface_frontier⟩

end C1Boundary

/-! ### Inner uniform ball condition and interior parallel sets -/

section InnerBallAndParallelSet

/-- A subset $\Omega \subseteq \mathbb{R}^n$ satisfies an inner uniform ball condition on $S$ if
there exists $\rho > 0$ such that every $a \in S$ belongs to the boundary of an open ball of radius
$\rho$ contained in $\Omega$. -/
def HasInnerUniformBallCondition {n : ℕ}
    (Ω S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ρ > 0, ∀ a ∈ S, ∃ c : EuclideanSpace ℝ (Fin n),
    Metric.ball c ρ ⊆ Ω ∧ a ∈ frontier (Metric.ball c ρ)

/-- Explicit definition of `HasInnerUniformBallCondition`. -/
lemma hasInnerUniformBallCondition_def {n : ℕ} (Ω S : Set (EuclideanSpace ℝ (Fin n))) :
    HasInnerUniformBallCondition Ω S =
      (∃ ρ > 0, ∀ a ∈ S, ∃ c : EuclideanSpace ℝ (Fin n),
        Metric.ball c ρ ⊆ Ω ∧ a ∈ frontier (Metric.ball c ρ)) := by rfl

/-- Unfolding equivalence for `HasInnerUniformBallCondition`. -/
@[grind =]
lemma hasInnerUniformBallCondition_iff {n : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin n))} :
    HasInnerUniformBallCondition Ω S ↔
      ∃ ρ > 0, ∀ a ∈ S, ∃ c : EuclideanSpace ℝ (Fin n),
        Metric.ball c ρ ⊆ Ω ∧ a ∈ frontier (Metric.ball c ρ) := by rfl

/-- Antitonicity of `HasInnerUniformBallCondition` in the boundary subset $S$. -/
lemma HasInnerUniformBallCondition.mono_right {n : ℕ}
    {Ω S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (h : HasInnerUniformBallCondition Ω S₂)
    (hS : S₁ ⊆ S₂) : HasInnerUniformBallCondition Ω S₁ := by
  obtain ⟨ρ, hρ, hball⟩ := hasInnerUniformBallCondition_iff.mp h
  exact hasInnerUniformBallCondition_iff.mpr ⟨ρ, hρ, fun a ha ↦ hball a (hS ha)⟩

/-- Monotonicity of `HasInnerUniformBallCondition` in the ambient set $\Omega$. -/
lemma HasInnerUniformBallCondition.mono_left {n : ℕ}
    {Ω₁ Ω₂ S : Set (EuclideanSpace ℝ (Fin n))} (h : HasInnerUniformBallCondition Ω₁ S)
    (hΩ : Ω₁ ⊆ Ω₂) : HasInnerUniformBallCondition Ω₂ S := by
  obtain ⟨ρ, hρ, hball⟩ := hasInnerUniformBallCondition_iff.mp h
  refine hasInnerUniformBallCondition_iff.mpr ⟨ρ, hρ, fun a ha ↦ ?_⟩
  obtain ⟨c, hcΩ, hafr⟩ := hball a ha
  exact ⟨c, hcΩ.trans hΩ, hafr⟩

/-- Every subset $\Omega \subseteq \mathbb{R}^n$ satisfies an inner uniform ball condition on the
empty set. -/
@[simp]
lemma hasInnerUniformBallCondition_empty_right {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : HasInnerUniformBallCondition Ω ∅ :=
  hasInnerUniformBallCondition_iff.mpr ⟨1, zero_lt_one, fun _ ha ↦ False.elim ha⟩

/-- For $1 \le n$, `HasInnerUniformBallCondition Ω S` is equivalent to the existence of $\rho > 0$
such that every $a \in S$ lies at Euclidean distance $\|a - c\| = \rho$ from the center $c$ of an
open ball $B(c, \rho) \subseteq \Omega$. -/
theorem hasInnerUniformBallCondition_iff_sphere {n : ℕ} (hn : 1 ≤ n)
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} :
    HasInnerUniformBallCondition Ω S ↔
      ∃ ρ > 0, ∀ a ∈ S, ∃ c : EuclideanSpace ℝ (Fin n),
        Metric.ball c ρ ⊆ Ω ∧ ‖a - c‖ = ρ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  rw [hasInnerUniformBallCondition_def]
  refine exists_congr fun ρ ↦ and_congr_right fun hρ ↦ ?_
  refine forall₂_congr fun a _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [frontier_ball c hρ.ne', Metric.mem_sphere, dist_eq_norm]

/-- The interior parallel level set $S_r = \Omega \cap \{x \in \mathbb{R}^n \mid
d(x, \partial \Omega) = r\}$ of $\Omega$ at distance $r$. -/
def interiorParallelSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Ω ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x (frontier Ω) = r}

/-- Explicit set-builder formula for `interiorParallelSet`. -/
lemma interiorParallelSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    interiorParallelSet Ω r =
      Ω ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x (frontier Ω) = r} := by rfl

/-- Membership characterization of `interiorParallelSet`. -/
@[simp, grind =]
lemma mem_interiorParallelSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interiorParallelSet Ω r ↔ x ∈ Ω ∧ Metric.infDist x (frontier Ω) = r := by rfl

/-- Every interior parallel set of $\Omega$ is contained in $\Omega$. -/
lemma interiorParallelSet_subset_self {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    interiorParallelSet Ω r ⊆ Ω := by
  rw [interiorParallelSet_def]
  exact inter_subset_left

/-- Every interior parallel set of the empty set is empty. -/
@[simp]
lemma interiorParallelSet_empty {n : ℕ} (r : ℝ) :
    interiorParallelSet (∅ : Set (EuclideanSpace ℝ (Fin n))) r = ∅ := by
  ext x
  simp

/-- For $0 < r$, the interior parallel set of $\mathbb{R}^n$ at distance $r$ is empty. -/
@[simp]
lemma interiorParallelSet_univ_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    interiorParallelSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) r = ∅ := by
  ext x
  simp only [mem_interiorParallelSet_iff, mem_univ, frontier_univ, Metric.infDist_empty,
    true_and, mem_empty_iff_false, iff_false]
  exact hr.ne

end InnerBallAndParallelSet

/-! ### Coordinate splitting and hypersurface graphs in $\mathbb{R}^n$ -/

section HypersurfaceGraph

/-- Embeds a horizontal vector $y \in \mathbb{R}^{n-1}$ and vertical coordinate $t \in \mathbb{R}$
into $\mathbb{R}^n$ as $(y_0, \dots, y_{n-2}, t)$ when $1 \le n$ (and $0 \in \mathbb{R}^0$ when
$n = 0$). -/
def hypersurfaceGraphPoint {n : ℕ} (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if h : i.1 < n - 1 then y ⟨i.1, h⟩ else t

/-- Explicit definition of `hypersurfaceGraphPoint`. -/
lemma hypersurfaceGraphPoint_def {n : ℕ} (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    hypersurfaceGraphPoint y t =
      WithLp.toLp 2 fun i : Fin n ↦ if h : i.1 < n - 1 then y ⟨i.1, h⟩ else t := by rfl

/-- Coordinate evaluation of `hypersurfaceGraphPoint`. -/
lemma hypersurfaceGraphPoint_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ)
    (i : Fin n) :
    hypersurfaceGraphPoint y t i = if h : i.1 < n - 1 then y ⟨i.1, h⟩ else t := by rfl

/-- Evaluation of `hypersurfaceGraphPoint` on the first $n - 1$ coordinates. -/
@[simp, grind =]
lemma hypersurfaceGraphPoint_apply_lt {n : ℕ} (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ)
    (i : Fin n) (h : i.1 < n - 1) :
    hypersurfaceGraphPoint y t i = y ⟨i.1, h⟩ := by
  rw [hypersurfaceGraphPoint_apply, dite_eq_left h]

/-- Evaluation of `hypersurfaceGraphPoint` at the last coordinate when
$1 \le n$. -/
@[simp, grind =]
lemma hypersurfaceGraphPoint_apply_last {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    hypersurfaceGraphPoint y t ⟨n - 1, by omega⟩ = t := by
  rw [hypersurfaceGraphPoint_apply, dite_eq_right (Nat.lt_irrefl _)]

/-- Projects $x \in \mathbb{R}^n$ onto its first $n - 1$ coordinates in $\mathbb{R}^{n-1}$. -/
def euclideanInit {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩

/-- Explicit definition of `euclideanInit`. -/
lemma euclideanInit_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclideanInit x = WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩ := by rfl

/-- Coordinate evaluation of `euclideanInit`. -/
@[simp, grind =]
lemma euclideanInit_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    euclideanInit x i = x ⟨i.1, by omega⟩ := by rfl

/-- Extracting the first $n - 1$ coordinates of `hypersurfaceGraphPoint y t` recovers `y`. -/
@[simp, grind =]
lemma euclideanInit_hypersurfaceGraphPoint {n : ℕ}
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    euclideanInit (hypersurfaceGraphPoint y t) = y := by
  ext i
  simp [i.2]

/-- Extracts the last coordinate $x_{n-1} \in \mathbb{R}$ of $x \in \mathbb{R}^n$ when $1 \le n$. -/
def euclideanLast {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x ⟨n - 1, by omega⟩

/-- Explicit definition of `euclideanLast`. -/
lemma euclideanLast_def {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanLast hn x = x ⟨n - 1, by omega⟩ := by rfl

/-- Extracting the last coordinate of `hypersurfaceGraphPoint y t` recovers `t` when $1 \le n$. -/
@[simp, grind =]
lemma euclideanLast_hypersurfaceGraphPoint {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    euclideanLast hn (hypersurfaceGraphPoint y t) = t := by
  rw [euclideanLast_def, hypersurfaceGraphPoint_apply_last hn]

/-- Reassembling `euclideanInit x` and `euclideanLast hn x` recovers `x` when $1 \le n$. -/
@[simp, grind =]
lemma hypersurfaceGraphPoint_euclideanInit_euclideanLast {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    hypersurfaceGraphPoint (euclideanInit x) (euclideanLast hn x) = x := by
  ext i
  by_cases hi : i.1 < n - 1
  · simp [hi]
  · have hlast : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hlast, hypersurfaceGraphPoint_apply_last hn, euclideanLast_def]

/-- Linear isometry equivalence $\mathbb{R}^{n-1} \times \mathbb{R} \simeq \mathbb{R}^n$ (equipped
with the $\ell^2$ product norm) mapping $(y, t)$ to `hypersurfaceGraphPoint y t` with inverse
$x \mapsto (\mathrm{euclideanInit}(x), \mathrm{euclideanLast}(x))$ for $1 \le n$. -/
noncomputable def euclideanSplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := hypersurfaceGraphPoint p.fst p.snd
  invFun x := WithLp.toLp 2 (euclideanInit x, euclideanLast hn x)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext1
    · exact euclideanInit_hypersurfaceGraphPoint p.fst p.snd
    · exact euclideanLast_hypersurfaceGraphPoint hn p.fst p.snd
  right_inv x := hypersurfaceGraphPoint_euclideanInit_euclideanLast hn x
  map_add' p q := by
    ext i
    by_cases hi : i.1 < n - 1 <;> simp [hypersurfaceGraphPoint_apply, hi]
  map_smul' c p := by
    ext i
    by_cases hi : i.1 < n - 1 <;> simp [hypersurfaceGraphPoint_apply, hi]
  norm_map' p := by
    change ‖hypersurfaceGraphPoint p.fst p.snd‖ = ‖p‖
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum :
        (∑ i : Fin m, ‖hypersurfaceGraphPoint p.fst p.snd i.castSucc‖ ^ 2) =
          ∑ i : Fin m, ‖p.fst i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i.castSucc : Fin (m + 1)).1 < m := i.2
      rw [hypersurfaceGraphPoint_apply_lt p.fst p.snd i.castSucc hi]
      rfl
    have hlast :
        hypersurfaceGraphPoint p.fst p.snd (Fin.last m) = p.snd :=
      hypersurfaceGraphPoint_apply_last (by omega) p.fst p.snd
    rw [hsum, hlast]
    rfl

/-- Forward evaluation formula for `euclideanSplitEquiv`. -/
lemma euclideanSplitEquiv_def {n : ℕ} (hn : 1 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    euclideanSplitEquiv hn p = hypersurfaceGraphPoint p.fst p.snd := by rfl

/-- Forward application of `euclideanSplitEquiv`. -/
@[simp, grind =]
lemma euclideanSplitEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    euclideanSplitEquiv hn p = hypersurfaceGraphPoint p.fst p.snd := by rfl

/-- Inverse application of `euclideanSplitEquiv`. -/
@[simp, grind =]
lemma euclideanSplitEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanSplitEquiv hn).symm x = WithLp.toLp 2 (euclideanInit x, euclideanLast hn x) := by rfl

/-- Continuity of `euclideanInit`. -/
@[fun_prop]
lemma continuous_euclideanInit {n : ℕ} :
    Continuous (@euclideanInit n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n - 1) ↦ ℝ)).comp
    (continuous_pi fun i : Fin (n - 1) ↦
      (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin n)).continuous)

/-- Continuity of `euclideanLast` for $1 \le n$. -/
@[fun_prop]
lemma continuous_euclideanLast {n : ℕ} (hn : 1 ≤ n) :
    Continuous (euclideanLast hn) :=
  (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous

/-- Continuity of `hypersurfaceGraphPoint` in $(y, t)$. -/
lemma continuous_hypersurfaceGraphPoint {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ hypersurfaceGraphPoint p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i : Fin n ↦ ?_)
  by_cases hi : i.1 < n - 1
  · have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ p.1 ⟨i.1, hi⟩) :=
      (EuclideanSpace.proj (⟨i.1, hi⟩ : Fin (n - 1))).continuous.comp continuous_fst
    simpa [hypersurfaceGraphPoint_apply, hi] using hproj
  · simpa [hypersurfaceGraphPoint_apply, hi] using continuous_snd

/-- The hypersurface graph $\Sigma_f = \{(y, f(y)) \mid y \in \mathbb{R}^{n-1}\} \subseteq
\mathbb{R}^n$ of a function $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$. -/
def hypersurfaceGraph {n : ℕ} (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun y ↦ hypersurfaceGraphPoint y (f y)

/-- Explicit `Set.range` formula for `hypersurfaceGraph`. -/
lemma hypersurfaceGraph_def {n : ℕ} (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    hypersurfaceGraph f = Set.range fun y ↦ hypersurfaceGraphPoint y (f y) := by rfl

/-- Range membership characterization of `hypersurfaceGraph`. -/
lemma mem_hypersurfaceGraph_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hypersurfaceGraph f ↔ ∃ y, hypersurfaceGraphPoint y (f y) = x := by rfl

/-- Every point `hypersurfaceGraphPoint y (f y)` belongs to `hypersurfaceGraph f`. -/
@[simp]
lemma hypersurfaceGraphPoint_mem_hypersurfaceGraph {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    hypersurfaceGraphPoint y (f y) ∈ hypersurfaceGraph f :=
  mem_hypersurfaceGraph_iff.mpr ⟨y, rfl⟩

/-- The hypersurface graph of any $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$ is nonempty. -/
lemma hypersurfaceGraph_nonempty {n : ℕ} (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    (hypersurfaceGraph f).Nonempty :=
  ⟨hypersurfaceGraphPoint 0 (f 0), hypersurfaceGraphPoint_mem_hypersurfaceGraph f 0⟩

/-- Coordinate equation characterization of `hypersurfaceGraph f` when $1 \le n$:
$x \in \Sigma_f \iff x_{n-1} = f(x_0, \dots, x_{n-2})$. -/
@[simp, grind =]
lemma mem_hypersurfaceGraph_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hypersurfaceGraph f ↔ euclideanLast hn x = f (euclideanInit x) := by
  rw [mem_hypersurfaceGraph_iff]
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hx
    refine ⟨euclideanInit x, ?_⟩
    rw [← hx, hypersurfaceGraphPoint_euclideanInit_euclideanLast hn]

/-- The strict epigraph $\{x \in \mathbb{R}^n \mid f(x') < x_{n-1}\}$ above a function
$f \colon \mathbb{R}^{n-1} \to \mathbb{R}$ when $1 \le n$. -/
def strictEpigraph {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f (euclideanInit x) < euclideanLast hn x}

/-- Explicit set-builder formula for `strictEpigraph`. -/
lemma strictEpigraph_def {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    strictEpigraph hn f = {x | f (euclideanInit x) < euclideanLast hn x} := by rfl

/-- Membership characterization of `strictEpigraph`. -/
@[simp, grind =]
lemma mem_strictEpigraph_iff {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ strictEpigraph hn f ↔ f (euclideanInit x) < euclideanLast hn x := by rfl

/-- The strict hypograph $\{x \in \mathbb{R}^n \mid x_{n-1} < f(x')\}$ below a function
$f \colon \mathbb{R}^{n-1} \to \mathbb{R}$ when $1 \le n$. -/
def strictHypograph {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | euclideanLast hn x < f (euclideanInit x)}

/-- Explicit set-builder formula for `strictHypograph`. -/
lemma strictHypograph_def {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    strictHypograph hn f = {x | euclideanLast hn x < f (euclideanInit x)} := by rfl

/-- Membership characterization of `strictHypograph`. -/
@[simp, grind =]
lemma mem_strictHypograph_iff {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ strictHypograph hn f ↔ euclideanLast hn x < f (euclideanInit x) := by rfl

/-- For continuous $f$ and $1 \le n$, `strictEpigraph hn f` is open in $\mathbb{R}^n$. -/
lemma isOpen_strictEpigraph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : Continuous f) :
    IsOpen (strictEpigraph hn f) := by
  rw [strictEpigraph_def]
  exact isOpen_lt (hf.comp continuous_euclideanInit) (continuous_euclideanLast hn)

/-- For continuous $f$ and $1 \le n$, `strictHypograph hn f` is open in $\mathbb{R}^n$. -/
lemma isOpen_strictHypograph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : Continuous f) :
    IsOpen (strictHypograph hn f) := by
  rw [strictHypograph_def]
  exact isOpen_lt (continuous_euclideanLast hn) (hf.comp continuous_euclideanInit)

/-- For continuous $f$ and $1 \le n$, `hypersurfaceGraph f` is closed in $\mathbb{R}^n$. -/
lemma isClosed_hypersurfaceGraph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : Continuous f) :
    IsClosed (hypersurfaceGraph f) := by
  have heq : hypersurfaceGraph f = {x | euclideanLast hn x = f (euclideanInit x)} := by
    ext x
    exact mem_hypersurfaceGraph_iff_of_one_le hn
  rw [heq]
  exact isClosed_eq (continuous_euclideanLast hn) (hf.comp continuous_euclideanInit)

/-- For $1 \le n$, the complement of `hypersurfaceGraph f` decomposes as the union of
`strictEpigraph hn f` and `strictHypograph hn f`. -/
lemma compl_hypersurfaceGraph_eq_union {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    (hypersurfaceGraph f)ᶜ = strictEpigraph hn f ∪ strictHypograph hn f := by
  ext x
  simp only [mem_compl_iff, mem_hypersurfaceGraph_iff_of_one_le hn, mem_union,
    mem_strictEpigraph_iff, mem_strictHypograph_iff, ne_iff_lt_or_gt, or_comm]

end HypersurfaceGraph


/-! ### $C^1$-regular convex bodies -/

/-- A convex body $K \subseteq \mathbb{R}^n$ is $C^1$-regular if its interior is nonempty and its
boundary $\partial K$ is a $C^1$-hypersurface. -/
def IsC1Regular {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : Prop :=
  (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
    IsC1Hypersurface (frontier (K : Set (EuclideanSpace ℝ (Fin n))))

/-- Explicit definition of `IsC1Regular`. -/
lemma isC1Regular_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    IsC1Regular K =
      ((interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
        IsC1Hypersurface (frontier (K : Set (EuclideanSpace ℝ (Fin n))))) := by
  rfl

/-- Unfolding equivalence for `IsC1Regular`. -/
@[simp, grind =]
lemma isC1Regular_iff {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))} :
    IsC1Regular K ↔
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
        IsC1Hypersurface (frontier (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- Every $C^1$-regular convex body in $\mathbb{R}^n$ has nonempty interior. -/
lemma IsC1Regular.nonempty_interior {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : IsC1Regular K) :
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
  (isC1Regular_iff.mp hK).1

/-- The boundary of any $C^1$-regular convex body in $\mathbb{R}^n$ is a $C^1$-hypersurface. -/
lemma IsC1Regular.isC1Hypersurface_frontier {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : IsC1Regular K) :
    IsC1Hypersurface (frontier (K : Set (EuclideanSpace ℝ (Fin n)))) :=
  (isC1Regular_iff.mp hK).2

/-- Every $C^1$-regular convex body in $\mathbb{R}^n$ requires ambient dimension $1 \le n$. -/
lemma IsC1Regular.one_le {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : IsC1Regular K) : 1 ≤ n :=
  hK.isC1Hypersurface_frontier.one_le

end Papers.arxiv_2604_26764

end
