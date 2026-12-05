module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10002.BanachPrelims
public import Papers.arxiv_2604_10002.PropertyAScales
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Non-Smooth Local Homeomorphisms, Segmental Density, and Almost Diffeomorphisms

This module formalizes under standard Lean axioms the non-smooth local homeomorphism and local
almost diffeomorphism corollaries, differentiability loci, segmental density predicates, and
infinite-dimensional nowhere-differentiable and non-strictly-convex counterexamples from Section
1.2 and Section 3 of `arXiv:2604.10002v1`.

## Main declarations

- **Local injectivity and quantitative openness from locally uniform Property $\mathsf{A}$**:
  - `IsLocallyInjectiveOn`, `isLocallyInjectiveOn_def`, `isLocallyInjectiveOn_iff`.
  - `HasLinALocallyUniformly`, `hasLinALocallyUniformly_def`, `hasLinALocallyUniformly_iff`,
    `HasLinALocallyUniformly.hasWeaklyContPropALocallyUniformly`.
  - `HasWeakPropALocallyUniformly.hasQNEPropALocallyUniformly_of_finiteDimensional`.
  - Openness and local homeomorphism theorems:
    `HasStrongPropALocallyUniformly.isOpen_image`,
    `HasStrongPropALocallyUniformly.isLocallyInjectiveOn`,
    `HasStrongPropALocallyUniformly.isLocalHomeomorphOn`,
    `HasWeaklyContPropALocallyUniformly.isLocalHomeomorphOn`,
    `HasLinALocallyUniformly.isLocalHomeomorphOn`,
    `HasPropALocallyUniformly.isLocalHomeomorphOn`,
    `HasQNEPropALocallyUniformly.isLocalHomeomorphOn`,
    `HasWeakPropALocallyUniformly.isLocalHomeomorphOn_of_finiteDimensional`.
- **Differentiability loci, segmental density, and almost diffeomorphisms**:
  - `diffSet`, `invDiffSet`, `invDiffSet_subset_diffSet`.
  - `IsPaperEndpointSegmentallyDense`, `IsSegmentallyDenseOn`,
    `IsSegmentallyDenseOn.subset_closure`.
  - `HasWeaklyNondegenLineDerivOn`, `IsSegmentallyNondegenOn`.
  - `IsAlmostDiffeomorphOn`, `IsLocalAlmostDiffeomorphOn`,
    `IsLocalAlmostDiffeomorphOn.isLocalHomeomorphOn`.
- **Local homeomorphism and local almost diffeomorphism criteria**:
  - Weakly non-degenerate line derivatives:
    `isLocalHomeomorphOn_of_weaklyNondegenLineDeriv`,
    `HasWeaklyContPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv`,
    `HasPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv`,
    `HasQNEPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv`,
    `HasWeakPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv_finiteDim`.
  - Segmentally non-degenerate maps:
    `HasStrongPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen`,
    `HasWeaklyContPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen`,
    `HasPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen`,
    `HasQNEPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen`,
    `HasWeakPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen_finiteDim`.
- **Infinite-dimensional nowhere-differentiable witness and counterexamples**:
  - `kinkMap`, `kinkMapInv`, `kinkMapHomeomorph`: nowhere-differentiable bi-Lipschitz homeomorphism
    of $\ell^2(\mathbb{N}, \mathbb{R})$ satisfying `HasStrongLinALocallyUniformly univ univ kinkMap`
    and `IsLocalHomeomorphOn kinkMap univ`, with `diffSet univ kinkMap = ∅` and
    `invDiffSet univ kinkMap = ∅`, refuting the literal endpoint-gated segmental density definition.
  - `parabolicSelfMap`: nonexpansive self-map of the closed unit ball in $\mathbb{R}^2_\infty$
    (`Fin 2 → ℝ`, locally weakly compact with normal structure and $\mathsf{FPP}$) whose fixed-point
    locus is nontrivial (`0` and `![1 / 2, 1]`) yet contains no non-degenerate line segment.

## Source correspondence

- Corollary 3 (`\label{corol:main-3}`, lines 668–676 and 898–902):
  `HasStrongPropALocallyUniformly.isLocalHomeomorphOn`,
  `HasWeaklyContPropALocallyUniformly.isLocalHomeomorphOn`,
  `HasPropALocallyUniformly.isLocalHomeomorphOn`,
  `HasQNEPropALocallyUniformly.isLocalHomeomorphOn`, and
  `HasWeakPropALocallyUniformly.isLocalHomeomorphOn_of_finiteDimensional`.
- Segmental density, $\mathsf{FD}$, $\mathsf{FD}^\pm$, weakly non-degenerate directional
  derivatives, and almost diffeomorphisms (lines 681–698):
  `IsPaperEndpointSegmentallyDense`, `IsSegmentallyDenseOn`, `diffSet`, `invDiffSet`,
  `HasWeaklyNondegenLineDerivOn`, `IsSegmentallyNondegenOn`, `IsAlmostDiffeomorphOn`,
  `IsLocalAlmostDiffeomorphOn`.
- Corollary 4 (`\label{corol:main-4}`, lines 700–707 and 903–905):
  `*.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv` and
  `*.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen`.

## Statement adjustments

- **Endpoint-gated segmental density (`IsPaperEndpointSegmentallyDense`, lines 681–683 & 705)**:
  requiring an endpoint of $L$ to lie in $S$ makes $S = \emptyset$ vacuously segmentally dense. On
  $H = \ell^2(\mathbb{N}, \mathbb{R})$, `kinkMap` satisfies strong linear Property $\mathsf{A}$
  locally uniformly on all scales and is a global bi-Lipschitz homeomorphism, yet has
  $\mathsf{FD} = \mathsf{FD}^\pm = \emptyset$ (`diffSet_kinkMap_eq_empty`), so
  `IsPaperEndpointSegmentallyDense (invDiffSet univ kinkMap)` holds vacuously while
  `¬ IsLocalAlmostDiffeomorphOn univ kinkMap` (`not_isLocalAlmostDiffeomorphOn_kinkMap`).
  Repairing segmental density to `IsSegmentallyDenseOn` restores Corollary 4(2).
- **Strict convexity in Corollary 4 items (2)–(3) (lines 700–707 & 904)**:
  the proof of Corollary 4 asserts that in all items (1)–(4) of Corollary 3 a non-singleton fixed
  point set of $\tilde{f}_{a, y}$ is convex and hence contains a line segment. Without strict
  convexity of the domain norm (omitted in items (2) and (3) of Corollary 3), even a nonexpansive
  self-map of the closed unit ball in $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) can have a nontrivial
  fixed-point parabola containing no non-degenerate line segment (`parabolicSelfMap`,
  `not_segment_subset_fixedPointsOn_parabolicSelfMap`). Adding `[StrictConvexSpace ℝ E]` repairs
  items (2) and (3) of Corollary 4 via Dotson's theorem.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology

namespace Papers.arxiv_2604_10002

/-! ### Local injectivity, quantitative openness, and local homeomorphisms -/

section NonSmoothLocalHomeomorph

/-- A map $f : E \to F$ is locally injective on $U \subseteq E$ if every point $x \in U$ admits an
open neighborhood $V \subseteq U$ on which $f$ is injective. -/
def IsLocallyInjectiveOn {E F : Type*} [TopologicalSpace E] (U : Set E) (f : E → F) : Prop :=
  ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn f V

/-- Definitional equality for `IsLocallyInjectiveOn`. -/
theorem isLocallyInjectiveOn_def {E F : Type*} [TopologicalSpace E] (U : Set E) (f : E → F) :
    IsLocallyInjectiveOn U f =
      (∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn f V) := rfl

/-- Unfolding equivalence for `IsLocallyInjectiveOn`. -/
@[simp, grind =]
theorem isLocallyInjectiveOn_iff {E F : Type*} [TopologicalSpace E] {U : Set E} {f : E → F} :
    IsLocallyInjectiveOn U f ↔
      ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn f V := Iff.rfl

/-- Linear Property $\mathsf{A}$ locally uniformly on all scales on $\mathcal{R} \subseteq U$. -/
def HasLinALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C, ∃ A : F →L[ℝ] E,
        HasLinAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Definitional equality for `HasLinALocallyUniformly`. -/
theorem hasLinALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) :
    HasLinALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C, ∃ A : F →L[ℝ] E,
            HasLinAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasLinALocallyUniformly`. -/
@[simp, grind =]
theorem hasLinALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F} :
    HasLinALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C, ∃ A : F →L[ℝ] E,
            HasLinAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Since every continuous linear map $A : F \to_L E$ is weak-weak continuous, linear Property
$\mathsf{A}$ locally uniformly on all scales implies weakly-continuous Property $\mathsf{A}$
locally uniformly on all scales. -/
theorem HasLinALocallyUniformly.hasWeaklyContPropALocallyUniformly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U R : Set E} {f : E → F} (h : HasLinALocallyUniformly U R f) :
    HasWeaklyContPropALocallyUniformly U R f := by
  rw [hasLinALocallyUniformly_iff] at h
  rw [hasWeaklyContPropALocallyUniformly_iff]
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases h.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  exact ⟨s, C, A, hW.hasWeaklyContPropAWitness, hball, hs, hηr, hγr⟩

/-- In a finite-dimensional real normed space $E$, Brouwer's fixed-point theorem upgrades
`HasWeakPropALocallyUniformly U R f` for any map $f$ continuous on $U$ to
`HasQNEPropALocallyUniformly U R f`. -/
theorem HasWeakPropALocallyUniformly.hasQNEPropALocallyUniformly_of_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} (hf : ContinuousOn f U)
    (h : HasWeakPropALocallyUniformly U R f) : HasQNEPropALocallyUniformly U R f := by
  rw [hasWeakPropALocallyUniformly_iff] at h
  rw [hasQNEPropALocallyUniformly_iff]
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases h.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  rw [hasWeakPropAWitness_iff] at hW
  refine ⟨s, C, A, hasQNEPropAWitness_iff.mpr ⟨hW.1, fun y hy ↦ ?_⟩, hball, hs, hηr, hγr⟩
  rcases hW.2 y hy with ⟨hmaps, hemp | hQNE⟩
  · have hbase := isPropAWitnessBase_iff.mp hW.1
    have hCcpt : IsCompact C := isCompact_of_isClosed_isBounded hbase.2.2.1 hbase.2.2.2.1
    have hTcont : ContinuousOn (newtonStep f A y) C :=
      continuousOn_id.sub
        (hbase.2.2.2.2.2.2.1.comp_continuousOn ((hf.mono hbase.2.1).sub continuousOn_const))
    obtain ⟨p, hpC, hpfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn hCcpt
      hbase.2.2.2.2.1 hW.1.nonempty_C hTcont hmaps
    have hp_mem : p ∈ fixedPointsOn C (newtonStep f A y) := mem_fixedPointsOn_iff.mpr ⟨hpC, hpfix⟩
    rw [hemp] at hp_mem
    exact False.elim hp_mem
  · exact ⟨hmaps, hQNE⟩

private lemma isLocalHomeomorphOn_of_continuousOn_open_locallyInjective {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {U : Set E} {f : E → F} (hf : ContinuousOn f U)
    (hopen : ∀ W ⊆ U, IsOpen W → IsOpen (f '' W)) (hinj : IsLocallyInjectiveOn U f) :
    IsLocalHomeomorphOn f U := by
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict U).mpr fun x hx ↦ ?_
  obtain ⟨V, hVopen, hxV, hVU, hinjV⟩ := hinj x hx
  refine ⟨V, hVopen.mem_nhds hxV, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuousOn_iff_continuous_domRestrict.mp (hf.mono hVU),
      Set.injOn_iff_injective.mp hinjV, ?_⟩⟩
  intro u hu
  have hu_open : IsOpen (Subtype.val '' u) :=
    hVopen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp hu
  have hu_sub : (Subtype.val '' u) ⊆ U := (Subtype.coe_image_subset V u).trans hVU
  have himg : (V.domRestrict f) '' u = f '' (Subtype.val '' u) := by
    ext y
    constructor
    · rintro ⟨⟨z, hzV⟩, hzu, rfl⟩; exact ⟨z, ⟨⟨z, hzV⟩, hzu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, hzV⟩, hzu, rfl⟩, rfl⟩; exact ⟨⟨z, hzV⟩, hzu, rfl⟩
  rw [himg]
  exact hopen _ hu_sub hu_open

private lemma isOpen_image_of_locallyUniform_fixedPoints {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (hloc : ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
      ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
        ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
          IsPropAWitnessBase U a s C A ∧
          (∀ y ∈ ball (f a) s, (fixedPointsOn C (newtonStep f A y)).Nonempty) ∧
          closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r) :
    ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  intro W hWU hWopen
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨x, hxW, rfl⟩
  have hxU : x ∈ U := hWU hxW
  obtain ⟨Ux, hUx, hxUx, -, α, hα, _β, -, η, hη, γ, hγ, r₀, hr₀, -, hall⟩ := hloc x hxU
  obtain ⟨δ, hδ, hball_WUx⟩ := Metric.isOpen_iff.mp (hWopen.inter hUx) x ⟨hxW, hxUx⟩
  let r : ℝ := min r₀ (δ / (4 * γ))
  have hr_pos : 0 < r := lt_min hr₀ (div_pos hδ (by positivity))
  have hr_mem : r ∈ Ioc 0 r₀ := ⟨hr_pos, min_le_left _ _⟩
  have h2γr_lt : 2 * γ * r < δ := by
    have hle : 2 * γ * r ≤ δ / 2 := calc
      2 * γ * r ≤ 2 * γ * (δ / (4 * γ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ / 2 := by
          have := hγ.ne'
          field_simp
          ring
    exact hle.trans_lt (half_lt_self hδ)
  let ε : ℝ := (1 / 2) * α * η * r
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hcont_x : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
  rw [Metric.continuousAt_iff] at hcont_x
  obtain ⟨δf, hδf, hfx_near⟩ := hcont_x ε hε_pos
  let ρ : ℝ := min (δ / 2) (min δf (γ * r))
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ) (lt_min hδf (mul_pos hγ hr_pos))
  obtain ⟨a, ha_ball, haR⟩ :=
    mem_closure_iff.mp (hdense hxU) (ball x ρ) isOpen_ball (mem_ball_self hρ_pos)
  have hax_lt_δ : dist a x < δ :=
    (mem_ball.mp ha_ball).trans ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have haUx : a ∈ Ux := (hball_WUx hax_lt_δ).2
  have hfa_fx : dist (f a) (f x) < ε :=
    hfx_near ((mem_ball.mp ha_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hax_γr : dist a x < γ * r :=
    (mem_ball.mp ha_ball).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, C, A, hbase, hfix, -, hs, hηr, hγr⟩ := hall a ⟨haUx, haR⟩ r hr_mem
  have hbase' := isPropAWitnessBase_iff.mp hbase
  refine ⟨ε, hε_pos, fun y hy ↦ ?_⟩
  have hs_ge : 2 * ε ≤ s := calc
    2 * ε = α * (η * r) := by dsimp [ε]; ring
    _ ≤ α * diam C := mul_le_mul_of_nonneg_left hηr hα.le
    _ ≤ s := hs
  have hy_fa : y ∈ ball (f a) s := by
    rw [mem_ball] at hy ⊢
    have htri := dist_triangle y (f x) (f a)
    rw [dist_comm (f x) (f a)] at htri
    linarith
  obtain ⟨p, hp⟩ := hfix y hy_fa
  rw [fixedPointsOn_newtonStep_eq hbase'.2.2.2.2.2.2.2.1 hbase'.2.2.2.2.2.2.2.2 y] at hp
  have hpW : p ∈ W := by
    have hpa : dist p a ≤ γ * r :=
      (dist_le_diam_of_mem hbase'.2.2.2.1 hp.2 hbase.mem_C).trans hγr
    have hpx : dist p x < δ := (dist_triangle p a x).trans_lt (by linarith)
    exact (hball_WUx hpx).1
  exact ⟨p, hpW, hp.1⟩

private lemma exists_distinct_fixedPoints_of_not_locallyInjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E}
    {P : E → ℝ → Set E → (F → E) → Prop}
    (hbase_of : ∀ {a s C A}, P a s C A → IsPropAWitnessBase U a s C A)
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (hloc : ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
      ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
        ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
          P a s C A ∧
          closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r)
    (hnot_inj : ¬ IsLocallyInjectiveOn U f) :
    ∃ a ∈ R, ∃ s C A, P a s C A ∧ ∃ y ∈ ball (f a) s, ∃ z₁ z₂ : E,
      z₁ ≠ z₂ ∧ z₁ ∈ fixedPointsOn C (newtonStep f A y) ∧
      z₂ ∈ fixedPointsOn C (newtonStep f A y) := by
  rw [isLocallyInjectiveOn_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨x, hxU, hnoV⟩ := hnot_inj
  obtain ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, _γ, -, r₀, hr₀, -, hall⟩ := hloc x hxU
  let d₁ : ℝ := β * (η * r₀)
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; positivity
  let ε₁ : ℝ := (1 / 2) * α * (η * r₀)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hcont_x : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
  rw [Metric.continuousAt_iff] at hcont_x
  obtain ⟨δf, hδf, hfx_near⟩ := hcont_x ε₁ hε₁_pos
  let ρ : ℝ := min (d₁ / 2) δf
  have hρ_pos : 0 < ρ := lt_min (half_pos hd₁_pos) hδf
  let V : Set E := Ux ∩ ball x ρ
  have hVopen : IsOpen V := hUx.inter isOpen_ball
  have hxV : x ∈ V := ⟨hxUx, mem_ball_self hρ_pos⟩
  have hVU : V ⊆ U := inter_subset_left.trans hUxU
  obtain ⟨a, ⟨haUx, ha_ball⟩, haR⟩ := mem_closure_iff.mp (hdense hxU) V hVopen hxV
  obtain ⟨s, C, A, hP, hballC, hs, hηr₀, -⟩ := hall a ⟨haUx, haR⟩ r₀ ⟨hr₀, le_rfl⟩
  have hbase := isPropAWitnessBase_iff.mp (hbase_of hP)
  have hVC : V ⊆ C := fun z ⟨_, hz_ball⟩ ↦ by
    refine hballC (mem_closedBall.mpr ?_)
    have hzx : dist z x < d₁ / 2 := (mem_ball.mp hz_ball).trans_le (min_le_left _ _)
    have hxa : dist x a < d₁ / 2 := by
      rw [dist_comm]
      exact (mem_ball.mp ha_ball).trans_le (min_le_left _ _)
    have hβ_le : d₁ ≤ β * diam C := mul_le_mul_of_nonneg_left hηr₀ hβ.le
    linarith [dist_triangle z x a]
  have hV_target : ∀ z ∈ V, f z ∈ ball (f a) s := fun z ⟨_, hz_ball⟩ ↦ by
    have hfz : dist (f z) (f x) < ε₁ :=
      hfx_near ((mem_ball.mp hz_ball).trans_le (min_le_right _ _))
    have hfa : dist (f a) (f x) < ε₁ :=
      hfx_near ((mem_ball.mp ha_ball).trans_le (min_le_right _ _))
    have hs_ge : 2 * ε₁ ≤ s := calc
      2 * ε₁ = α * (η * r₀) := by dsimp [ε₁]; ring
      _ ≤ α * diam C := mul_le_mul_of_nonneg_left hηr₀ hα.le
      _ ≤ s := hs
    rw [mem_ball]
    have htri := dist_triangle (f z) (f x) (f a)
    rw [dist_comm (f x) (f a)] at htri
    linarith
  have hnot_injV : ¬ InjOn f V := hnoV V hVopen hxV hVU
  rw [InjOn] at hnot_injV
  push Not at hnot_injV
  obtain ⟨z₁, hz₁V, z₂, hz₂V, hfeq, hne⟩ := hnot_injV
  refine ⟨a, haR, s, C, A, hP, f z₁, hV_target z₁ hz₁V, z₁, z₂, hne, ?_, ?_⟩
  · rw [fixedPointsOn_newtonStep_eq hbase.2.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.2 (f z₁)]
    exact ⟨rfl, hVC hz₁V⟩
  · rw [fixedPointsOn_newtonStep_eq hbase.2.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.2 (f z₁)]
    exact ⟨hfeq.symm, hVC hz₂V⟩

/-- If $U$ is open, $f$ is continuous on $U$, $R$ is dense in $U$, and $f$ satisfies strong
Property $\mathsf{A}$ locally uniformly on all scales on $R \subseteq U$, then $f$ is automatically
locally injective on $U$ (by contraction uniqueness of fixed points). -/
theorem HasStrongPropALocallyUniformly.isLocallyInjectiveOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasStrongPropALocallyUniformly U R f) : IsLocallyInjectiveOn U f := by
  by_contra hnot
  obtain ⟨a, -, s, C, A, hW, y, hy, z₁, z₂, hne, hz₁, hz₂⟩ :=
    exists_distinct_fixedPoints_of_not_locallyInjective
      (fun hW : HasStrongPropAWitness U f _ _ _ _ ↦ (hasStrongPropAWitness_iff.mp hW).1)
      hU hf hdense (hasStrongPropALocallyUniformly_iff.mp h).2 hnot
  rcases (hasStrongPropAWitness_iff.mp hW).2 y hy with ⟨-, K, hKlt, hLip⟩
  rcases mem_fixedPointsOn_iff.mp hz₁ with ⟨hz₁C, hfix₁⟩
  rcases mem_fixedPointsOn_iff.mp hz₂ with ⟨hz₂C, hfix₂⟩
  have hdist := hLip.dist_le_mul z₁ hz₁C z₂ hz₂C
  rw [hfix₁, hfix₂] at hdist
  have hpos : 0 < dist z₁ z₂ := dist_pos.mpr hne
  have hKlt' : (K : ℝ) < 1 := hKlt
  nlinarith

/-- Quantitative openness under strong Property $\mathsf{A}$ locally uniformly on all scales on a
dense subset $R \subseteq U$ of a complete space $E$. -/
theorem HasStrongPropALocallyUniformly.isOpen_image {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] {U R : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasStrongPropALocallyUniformly U R f) {W : Set E} (hWU : W ⊆ U) (hW : IsOpen W) :
    IsOpen (f '' W) := by
  have hqne := hasQNEPropALocallyUniformly_iff.mp h.hasQNEPropALocallyUniformly
  refine isOpen_image_of_locallyUniform_fixedPoints hU hf hdense (fun x hx ↦ ?_) W hWU hW
  rcases hqne.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW', hball, hs, hηr, hγr⟩
  rw [hasQNEPropAWitness_iff] at hW'
  exact ⟨s, C, A, hW'.1, fun y hy ↦ (hW'.2 y hy).2.1, hball, hs, hηr, hγr⟩

/-- In a complete real normed space $E$, any continuous map $f$ on an open set $U$ satisfying
strong Property $\mathsf{A}$ locally uniformly on all scales on a dense subset $R \subseteq U$ is a
local homeomorphism on $U$ (without assuming local injectivity separately). -/
theorem HasStrongPropALocallyUniformly.isLocalHomeomorphOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] {U R : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasStrongPropALocallyUniformly U R f) : IsLocalHomeomorphOn f U :=
  isLocalHomeomorphOn_of_continuousOn_open_locallyInjective hf
    (fun _ hWU hW ↦ h.isOpen_image hU hf hdense hWU hW) (h.isLocallyInjectiveOn hU hf hdense)

private lemma hasWeaklyContPropAWitness_nonempty_fixedPoints {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hLWC : IsLocallyWeaklyCompact E)
    {U : Set E} {f : E → F} (hf_ww : IsWeakWeakContinuousOn U f) {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (hW : HasWeaklyContPropAWitness U f a s C A) {y : F} (hy : y ∈ ball (f a) s) :
    (fixedPointsOn C (newtonStep f A y)).Nonempty := by
  rcases hasWeaklyContPropAWitness_iff.mp hW with ⟨hP, hA_ww⟩
  rcases hasPropAWitness_iff.mp hP with ⟨hbase, hstep⟩
  have hbase' := isPropAWitnessBase_iff.mp hbase
  rcases hstep y hy with ⟨hmaps, _⟩
  have hT_ww : IsWeakWeakContinuousOn C (newtonStep f A y) :=
    (isWeakWeakContinuousOn_id C).sub
      (hA_ww.comp ((hf_ww.mono hbase'.2.1).sub_const y) (mapsTo_univ _ _))
  exact hLWC.exists_fixedPoint_of_weakContinuousOn hbase.nonempty_C hbase'.2.2.1 hbase'.2.2.2.1
    hbase'.2.2.2.2.1 hmaps (isWeakWeakContinuousOn_iff.mp hT_ww)

private lemma isLocalHomeomorphOn_of_locallyUniform_witness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    {P : E → ℝ → Set E → (F → E) → Prop}
    (hbase_of : ∀ {a s C A}, P a s C A → IsPropAWitnessBase U a s C A)
    (hne_fix : ∀ {a s C A y}, P a s C A → y ∈ ball (f a) s →
      (fixedPointsOn C (newtonStep f A y)).Nonempty)
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : IsLocallyInjectiveOn U f)
    (hdense : U ⊆ closure R)
    (hloc : ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
      ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
        ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
          P a s C A ∧
          closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r) :
    IsLocalHomeomorphOn f U := by
  refine isLocalHomeomorphOn_of_continuousOn_open_locallyInjective hf
    (isOpen_image_of_locallyUniform_fixedPoints hU hf hdense fun x hx ↦ ?_) hinj
  rcases hloc x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  exact ⟨s, C, A, hbase_of hW, fun _ hy ↦ hne_fix hW hy, hball, hs, hηr, hγr⟩

/-- Non-smooth local homeomorphism theorem under local weak compactness and weak-weak continuity:
if $E$ is locally weakly compact, $U \subseteq E$ is open, $f$ is norm-continuous, weak-weak
continuous, and locally injective on $U$, $R$ is dense in $U$, and $f$ satisfies weakly-continuous
Property $\mathsf{A}$ locally uniformly on all scales on $R \subseteq U$, then $f$ is a local
homeomorphism on $U$. -/
theorem HasWeaklyContPropALocallyUniformly.isLocalHomeomorphOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hLWC : IsLocallyWeaklyCompact E) {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hf_ww : IsWeakWeakContinuousOn U f) (hinj : IsLocallyInjectiveOn U f)
    (hdense : U ⊆ closure R) (h : HasWeaklyContPropALocallyUniformly U R f) :
    IsLocalHomeomorphOn f U :=
  isLocalHomeomorphOn_of_locallyUniform_witness
    (fun hW ↦ (hasPropAWitness_iff.mp (hasWeaklyContPropAWitness_iff.mp hW).1).1)
    (fun hW hy ↦ hasWeaklyContPropAWitness_nonempty_fixedPoints hLWC hf_ww hW hy)
    hU hf hinj hdense (hasWeaklyContPropALocallyUniformly_iff.mp h).2

/-- Linear specialization under local weak compactness and weak-weak continuity: every continuous
linear auxiliary map $A : F \to_L E$ is automatically weak-weak continuous. -/
theorem HasLinALocallyUniformly.isLocalHomeomorphOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hLWC : IsLocallyWeaklyCompact E)
    {U R : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    (hf_ww : IsWeakWeakContinuousOn U f) (hinj : IsLocallyInjectiveOn U f)
    (hdense : U ⊆ closure R) (h : HasLinALocallyUniformly U R f) :
    IsLocalHomeomorphOn f U :=
  h.hasWeaklyContPropALocallyUniformly.isLocalHomeomorphOn hLWC hU hf hf_ww hinj hdense

/-- Non-smooth local homeomorphism theorem under `HasFixedPointProperty E` (without requiring local
weak compactness): if $U \subseteq E$ is open, $f$ is continuous and locally injective on $U$, $R$
is dense in $U$, and $f$ satisfies nonexpansive Property $\mathsf{A}$ locally uniformly on all
scales on $R \subseteq U$, then $f$ is a local homeomorphism on $U$. -/
theorem HasPropALocallyUniformly.isLocalHomeomorphOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] (hFPP : HasFixedPointProperty E) {U R : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hinj : IsLocallyInjectiveOn U f)
    (hdense : U ⊆ closure R) (h : HasPropALocallyUniformly U R f) :
    IsLocalHomeomorphOn f U :=
  isLocalHomeomorphOn_of_locallyUniform_witness
    (fun hW ↦ (hasPropAWitness_iff.mp hW).1)
    (fun hW hy ↦ by
      rcases hasPropAWitness_iff.mp hW with ⟨hbase, hstep⟩
      have hbase' := isPropAWitnessBase_iff.mp hbase
      exact (hasFixedPointProperty_iff.mp hFPP) hbase.nonempty_C hbase'.2.2.2.1 hbase'.2.2.1
        hbase'.2.2.2.2.1 (hstep _ hy).1 (hstep _ hy).2)
    hU hf hinj hdense (hasPropALocallyUniformly_iff.mp h).2

/-- Non-smooth local homeomorphism theorem under quasi-nonexpansive Property $\mathsf{A}$ locally
uniformly on all scales on a dense subset $R \subseteq U$. -/
theorem HasQNEPropALocallyUniformly.isLocalHomeomorphOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hinj : IsLocallyInjectiveOn U f) (hdense : U ⊆ closure R)
    (h : HasQNEPropALocallyUniformly U R f) : IsLocalHomeomorphOn f U :=
  isLocalHomeomorphOn_of_locallyUniform_witness
    (fun hW ↦ (hasQNEPropAWitness_iff.mp hW).1)
    (fun hW hy ↦ ((hasQNEPropAWitness_iff.mp hW).2 _ hy).2.1)
    hU hf hinj hdense (hasQNEPropALocallyUniformly_iff.mp h).2

/-- Finite-dimensional specialization from literal `HasWeakPropALocallyUniformly U R f` via
Brouwer's fixed-point theorem. -/
theorem HasWeakPropALocallyUniformly.isLocalHomeomorphOn_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    {U R : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    (hinj : IsLocallyInjectiveOn U f) (hdense : U ⊆ closure R)
    (h : HasWeakPropALocallyUniformly U R f) : IsLocalHomeomorphOn f U :=
  (h.hasQNEPropALocallyUniformly_of_finiteDimensional hf).isLocalHomeomorphOn hU hf hinj hdense

end NonSmoothLocalHomeomorph

/-! ### Differentiability loci, segmental density, and almost diffeomorphisms -/

section SegmentalDensityAndAlmostDiffeomorph

/-- The set $\mathsf{FD}$ of points $x \in U$ at which $f : E \to F$ is Fréchet differentiable. -/
def diffSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : Set E) (f : E → F) : Set E :=
  {x ∈ U | DifferentiableAt ℝ f x}

/-- Definitional equality for `diffSet`. -/
theorem diffSet_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    diffSet U f = {x ∈ U | DifferentiableAt ℝ f x} := rfl

/-- Membership equivalence for `diffSet`. -/
@[simp, grind =]
theorem mem_diffSet_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {x : E} :
    x ∈ diffSet U f ↔ x ∈ U ∧ DifferentiableAt ℝ f x := Iff.rfl

/-- The set $\mathsf{FD}^\pm$ of points $x \in U$ at which $f : E \to F$ has a continuous linear
equivalence $f' : E \simeq_L F$ as Fréchet derivative. -/
def invDiffSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : Set E) (f : E → F) : Set E :=
  {x ∈ U | ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x}

/-- Definitional equality for `invDiffSet`. -/
theorem invDiffSet_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    invDiffSet U f = {x ∈ U | ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x} := rfl

/-- Membership equivalence for `invDiffSet`. -/
@[simp, grind =]
theorem mem_invDiffSet_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {x : E} :
    x ∈ invDiffSet U f ↔ x ∈ U ∧ ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x := Iff.rfl

/-- Every point of invertible differentiability is a point of differentiability. -/
theorem invDiffSet_subset_diffSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    invDiffSet U f ⊆ diffSet U f := fun _ ⟨hxU, _, hf'⟩ ↦ ⟨hxU, hf'.differentiableAt⟩

/-- Literal endpoint-gated segmental density predicate: for every nontrivial segment $[x, y]$ with
at least one endpoint in $S$, $S \cap [x, y]$ is dense in $[x, y]$. -/
def IsPaperEndpointSegmentallyDense {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (S : Set E) : Prop :=
  ∀ x y : E, x ≠ y → (x ∈ S ∨ y ∈ S) → segment ℝ x y ⊆ closure (S ∩ segment ℝ x y)

/-- Definitional equality for `IsPaperEndpointSegmentallyDense`. -/
theorem isPaperEndpointSegmentallyDense_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (S : Set E) :
    IsPaperEndpointSegmentallyDense S =
      (∀ x y : E, x ≠ y → (x ∈ S ∨ y ∈ S) → segment ℝ x y ⊆ closure (S ∩ segment ℝ x y)) := rfl

/-- Unfolding equivalence for `IsPaperEndpointSegmentallyDense`. -/
@[simp, grind =]
theorem isPaperEndpointSegmentallyDense_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} :
    IsPaperEndpointSegmentallyDense S ↔
      ∀ x y : E, x ≠ y → (x ∈ S ∨ y ∈ S) → segment ℝ x y ⊆ closure (S ∩ segment ℝ x y) := Iff.rfl

/-- Repaired segmental density on a domain $U \subseteq E$: $S \subseteq U$ and for every
nontrivial line segment $[x, y] \subseteq U$ ($x \neq y$), $S \cap [x, y]$ is dense in $[x, y]$. -/
def IsSegmentallyDenseOn {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U S : Set E) : Prop :=
  S ⊆ U ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → segment ℝ x y ⊆ U →
    segment ℝ x y ⊆ closure (S ∩ segment ℝ x y)

/-- Definitional equality for `IsSegmentallyDenseOn`. -/
theorem isSegmentallyDenseOn_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U S : Set E) :
    IsSegmentallyDenseOn U S =
      (S ⊆ U ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → segment ℝ x y ⊆ U →
        segment ℝ x y ⊆ closure (S ∩ segment ℝ x y)) := rfl

/-- Unfolding equivalence for `IsSegmentallyDenseOn`. -/
@[simp, grind =]
theorem isSegmentallyDenseOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {U S : Set E} :
    IsSegmentallyDenseOn U S ↔
      S ⊆ U ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → segment ℝ x y ⊆ U →
        segment ℝ x y ⊆ closure (S ∩ segment ℝ x y) := Iff.rfl

/-- In a nontrivial real normed space, any set segmentally dense on an open subset $U$ is norm-dense
in $U$. -/
theorem IsSegmentallyDenseOn.subset_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {U S : Set E} (hU : IsOpen U) (hS : IsSegmentallyDenseOn U S) :
    U ⊆ closure S := by
  intro x hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let t : ℝ := ε / (2 * ‖u‖)
  have ht_pos : 0 < t := div_pos hε (by positivity)
  let y : E := x + t • u
  have hxy : x ≠ y := fun h ↦ by
    have h0 : t • u = 0 := by simpa [y] using sub_eq_zero.mpr h.symm
    exact smul_ne_zero ht_pos.ne' hu h0
  have hy_ball : y ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht_pos.le]
    have heq : t * ‖u‖ = ε / 2 := by
      dsimp [t]
      have := hu_pos.ne'
      field_simp
    rw [heq]
    exact half_lt_self hε
  have hseg : segment ℝ x y ⊆ U :=
    ((convex_ball x ε).segment_subset (mem_ball_self hε) hy_ball).trans hball
  exact closure_mono inter_subset_left
    (hS.2 x hxU y (hball hy_ball) hxy hseg (left_mem_segment ℝ x y))

/-- A map $f : E \to F$ has weakly non-degenerate directional derivatives on $U \subseteq E$ if
along every line $t \mapsto x + t \cdot v$ ($x \in U$, $v \neq 0$), the set of parameters $t$ in
the domain where the directional derivative exists and is nonzero is dense in
$\{t \in \mathbb{R} \mid x + t \cdot v \in U\}$. -/
def HasWeaklyNondegenLineDerivOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  ∀ x ∈ U, ∀ v : E, v ≠ 0 →
    {t : ℝ | x + t • v ∈ U} ⊆
      closure {t : ℝ | x + t • v ∈ U ∧ ∃ w : F, w ≠ 0 ∧ HasDerivAt (fun s ↦ f (x + s • v)) w t}

/-- Definitional equality for `HasWeaklyNondegenLineDerivOn`. -/
theorem hasWeaklyNondegenLineDerivOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    HasWeaklyNondegenLineDerivOn U f =
      (∀ x ∈ U, ∀ v : E, v ≠ 0 →
        {t : ℝ | x + t • v ∈ U} ⊆ closure
          {t : ℝ | x + t • v ∈ U ∧ ∃ w : F, w ≠ 0 ∧ HasDerivAt (fun s ↦ f (x + s • v)) w t}) := rfl

/-- Unfolding equivalence for `HasWeaklyNondegenLineDerivOn`. -/
@[simp, grind =]
theorem hasWeaklyNondegenLineDerivOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} :
    HasWeaklyNondegenLineDerivOn U f ↔
      ∀ x ∈ U, ∀ v : E, v ≠ 0 →
        {t : ℝ | x + t • v ∈ U} ⊆ closure
          {t : ℝ | x + t • v ∈ U ∧ ∃ w : F, w ≠ 0 ∧
            HasDerivAt (fun s ↦ f (x + s • v)) w t} := Iff.rfl

/-- A map $f : E \to F$ is segmentally non-degenerate on $U \subseteq E$ if its invertible
differentiability locus $\mathsf{FD}^\pm$ (`invDiffSet U f`) is segmentally dense on $U$. -/
def IsSegmentallyNondegenOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  IsSegmentallyDenseOn U (invDiffSet U f)

/-- Definitional equality for `IsSegmentallyNondegenOn`. -/
theorem isSegmentallyNondegenOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    IsSegmentallyNondegenOn U f = IsSegmentallyDenseOn U (invDiffSet U f) := rfl

/-- Unfolding equivalence for `IsSegmentallyNondegenOn`. -/
@[simp, grind =]
theorem isSegmentallyNondegenOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} :
    IsSegmentallyNondegenOn U f ↔ IsSegmentallyDenseOn U (invDiffSet U f) := Iff.rfl

/-- A map $f : E \to F$ is an almost diffeomorphism on an open set $U \subseteq E$ if it restricts
to an open partial homeomorphism $e$ with source $U$ such that both $f$ on $U$ and $e^{-1}$ on
$e.\mathrm{target}$ are differentiable on dense subsets. -/
def IsAlmostDiffeomorphOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  ∃ e : OpenPartialHomeomorph E F,
    e.source = U ∧ EqOn f e U ∧ U ⊆ closure (diffSet U f) ∧
      e.target ⊆ closure (diffSet e.target e.symm)

/-- Definitional equality for `IsAlmostDiffeomorphOn`. -/
theorem isAlmostDiffeomorphOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    IsAlmostDiffeomorphOn U f =
      (∃ e : OpenPartialHomeomorph E F,
        e.source = U ∧ EqOn f e U ∧ U ⊆ closure (diffSet U f) ∧
          e.target ⊆ closure (diffSet e.target e.symm)) := rfl

/-- Unfolding equivalence for `IsAlmostDiffeomorphOn`. -/
@[simp, grind =]
theorem isAlmostDiffeomorphOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} :
    IsAlmostDiffeomorphOn U f ↔
      ∃ e : OpenPartialHomeomorph E F,
        e.source = U ∧ EqOn f e U ∧ U ⊆ closure (diffSet U f) ∧
          e.target ⊆ closure (diffSet e.target e.symm) := Iff.rfl

/-- A map $f : E \to F$ is a local almost diffeomorphism on an open set $U \subseteq E$ if every
point $x \in U$ admits an open partial homeomorphism $e$ with $x \in e.\mathrm{source} \subseteq U$
agreeing with $f$ on $e.\mathrm{source}$ such that $f$ on $e.\mathrm{source}$ and $e^{-1}$ on
$e.\mathrm{target}$ are differentiable on dense subsets. -/
def IsLocalAlmostDiffeomorphOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E F,
    x ∈ e.source ∧ e.source ⊆ U ∧ EqOn f e e.source ∧
      e.source ⊆ closure (diffSet e.source f) ∧
      e.target ⊆ closure (diffSet e.target e.symm)

/-- Definitional equality for `IsLocalAlmostDiffeomorphOn`. -/
theorem isLocalAlmostDiffeomorphOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    IsLocalAlmostDiffeomorphOn U f =
      (IsOpen U ∧ ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E F,
        x ∈ e.source ∧ e.source ⊆ U ∧ EqOn f e e.source ∧
          e.source ⊆ closure (diffSet e.source f) ∧
          e.target ⊆ closure (diffSet e.target e.symm)) := rfl

/-- Unfolding equivalence for `IsLocalAlmostDiffeomorphOn`. -/
@[simp, grind =]
theorem isLocalAlmostDiffeomorphOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} :
    IsLocalAlmostDiffeomorphOn U f ↔
      IsOpen U ∧ ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E F,
        x ∈ e.source ∧ e.source ⊆ U ∧ EqOn f e e.source ∧
          e.source ⊆ closure (diffSet e.source f) ∧
          e.target ⊆ closure (diffSet e.target e.symm) := Iff.rfl

/-- Every local almost diffeomorphism on $U$ is a local homeomorphism on $U$. -/
theorem IsLocalAlmostDiffeomorphOn.isLocalHomeomorphOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (h : IsLocalAlmostDiffeomorphOn U f) : IsLocalHomeomorphOn f U :=
  IsLocalHomeomorphOn.mk f U fun x hx ↦
    let ⟨e, hxe, _, heq, _, _⟩ := h.2 x hx
    ⟨e, hxe, heq⟩

end SegmentalDensityAndAlmostDiffeomorph

/-! ### Local homeomorphism and local almost diffeomorphism criteria -/

section NonSmoothCorollariesFour

private lemma not_constant_on_segment_of_weaklyNondegenLineDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hnd : HasWeaklyNondegenLineDerivOn U f) {z₁ z₂ : E} (hne : z₁ ≠ z₂)
    (hsegU : segment ℝ z₁ z₂ ⊆ U) {y : F} (hconst : ∀ z ∈ segment ℝ z₁ z₂, f z = y) : False := by
  let v : E := z₂ - z₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hz₁U : z₁ ∈ U := hsegU (left_mem_segment ℝ z₁ z₂)
  have hmem_seg : ∀ s ∈ Icc (0 : ℝ) 1, z₁ + s • v ∈ segment ℝ z₁ z₂ := fun s hs ↦
    ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by dsimp [v]; module⟩
  have hhalf_U : (1 / 2 : ℝ) ∈ {t : ℝ | z₁ + t • v ∈ U} :=
    hsegU (hmem_seg (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hcl := hnd z₁ hz₁U v hv_ne hhalf_U
  obtain ⟨t, ht_Ioo, -, w, hw_ne, hderiv⟩ :=
    mem_closure_iff.mp hcl (Ioo 0 1) isOpen_Ioo ⟨by norm_num, by norm_num⟩
  have hev : (fun s : ℝ ↦ f (z₁ + s • v)) =ᶠ[𝓝 t] fun _ ↦ y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦
      hconst _ (hmem_seg s ⟨hs.1.le, hs.2.le⟩)
  have hderiv0 : HasDerivAt (fun s : ℝ ↦ f (z₁ + s • v)) 0 t :=
    (hasDerivAt_const t y).congr_of_eventuallyEq hev
  exact hw_ne (hderiv.unique hderiv0)

private lemma not_constant_on_segment_of_segmentallyNondegen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hnd : IsSegmentallyNondegenOn U f) {z₁ z₂ : E} (hne : z₁ ≠ z₂)
    (hsegU : segment ℝ z₁ z₂ ⊆ U) {y : F} (hconst : ∀ z ∈ segment ℝ z₁ z₂, f z = y) : False := by
  have hz₁U : z₁ ∈ U := hsegU (left_mem_segment ℝ z₁ z₂)
  have hz₂U : z₂ ∈ U := hsegU (right_mem_segment ℝ z₁ z₂)
  have hcl := hnd.2 z₁ hz₁U z₂ hz₂U hne hsegU (left_mem_segment ℝ z₁ z₂)
  obtain ⟨p, -, hp_inv, hp_seg⟩ := mem_closure_iff.mp hcl univ isOpen_univ trivial
  rcases mem_invDiffSet_iff.mp hp_inv with ⟨_, f', hf'⟩
  have hq_ex : ∃ q ∈ segment ℝ z₁ z₂, q ≠ p := by
    by_cases hpz₁ : z₁ = p
    · exact ⟨z₂, right_mem_segment ℝ z₁ z₂, fun h ↦ hne (hpz₁.trans h.symm)⟩
    · exact ⟨z₁, left_mem_segment ℝ z₁ z₂, hpz₁⟩
  obtain ⟨q, hq_seg, hqp⟩ := hq_ex
  let w : E := q - p
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hqp
  have hline_deriv : HasDerivAt (fun s : ℝ ↦ f (p + s • w)) (f' w) 0 := by
    have hinner : HasDerivAt (fun s : ℝ ↦ p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hf'0 : HasFDerivAt f (f' : E →L[ℝ] F) (p + (0 : ℝ) • w) := by simpa using hf'
    exact hf'0.comp_hasDerivAt (0 : ℝ) hinner
  have hmem_pq : ∀ s ∈ Ioo (0 : ℝ) 1, p + s • w ∈ segment ℝ z₁ z₂ := fun s hs ↦ by
    have hconv := convex_segment z₁ z₂ hp_seg hq_seg (sub_nonneg.mpr hs.2.le) hs.1.le
      (sub_add_cancel 1 s)
    have heq : (1 - s) • p + s • q = p + s • w := by dsimp [w]; module
    rwa [heq] at hconv
  have hev_Ioi : (fun s : ℝ ↦ f (p + s • w)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ y :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ hconst _ (hmem_pq s hs)
  have h0_within : HasDerivWithinAt (fun s : ℝ ↦ f (p + s • w)) 0 (Ioi 0) 0 :=
    ((hasDerivWithinAt_const (0 : ℝ) (Ioi 0) y).congr_of_eventuallyEq hev_Ioi)
      (by simp [hconst p hp_seg])
  have hfw_eq : f' w = 0 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi (0 : ℝ))
      hline_deriv.hasDerivWithinAt h0_within
  exact hw_ne (f'.injective (hfw_eq.trans f'.map_zero.symm))

private lemma isLocalAlmostDiffeomorphOn_of_isLocalHomeomorphOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hlh : IsLocalHomeomorphOn f U) (hnd : IsSegmentallyNondegenOn U f) :
    IsLocalAlmostDiffeomorphOn U f := by
  have hdense_inv : U ⊆ closure (invDiffSet U f) := hnd.subset_closure hU
  refine ⟨hU, fun x hxU ↦ ?_⟩
  obtain ⟨e₀, hxe₀, he₀_eq⟩ := hlh x hxU
  let e : OpenPartialHomeomorph E F := e₀.restrOpen U hU
  have he_coe : (e : E → F) = f := he₀_eq.symm
  have hxe : x ∈ e.source := ⟨hxe₀, hxU⟩
  have he_sub : e.source ⊆ U := inter_subset_right
  refine ⟨e, hxe, he_sub, fun z _ ↦ he_coe.symm ▸ rfl, ?_, ?_⟩
  · intro z hz
    have hz_cl : z ∈ e.source ∩ closure (invDiffSet U f) := ⟨hz, hdense_inv (he_sub hz)⟩
    have hz_inter := e.open_source.inter_closure hz_cl
    have hsub_diff : e.source ∩ invDiffSet U f ⊆ diffSet e.source f :=
      fun p hp ↦ mem_diffSet_iff.mpr ⟨hp.1, (invDiffSet_subset_diffSet U f hp.2).2⟩
    exact closure_mono hsub_diff hz_inter
  · intro y hy
    refine mem_closure_iff.mpr fun W hW hyW ↦ ?_
    let W' : Set E := e.source ∩ e ⁻¹' (e.target ∩ W)
    have hW'_open : IsOpen W' := e.isOpen_inter_preimage (e.open_target.inter hW)
    have hsymm_mem : e.symm y ∈ W' :=
      ⟨e.map_target hy, by simpa [mem_preimage, e.right_inv hy] using And.intro hy hyW⟩
    obtain ⟨p, hpW', hp_inv⟩ :=
      mem_closure_iff.mp (hdense_inv (he_sub (e.map_target hy))) W' hW'_open hsymm_mem
    rcases mem_invDiffSet_iff.mp hp_inv with ⟨_, f', hf'⟩
    have hep_tgt : e p ∈ e.target := hpW'.2.1
    have hep_W : e p ∈ W := hpW'.2.2
    have hf'_e : HasFDerivAt e (f' : E →L[ℝ] F) (e.symm (e p)) := by
      rw [e.left_inv hpW'.1, he_coe]
      exact hf'
    have hsymm_deriv : HasFDerivAt e.symm (f'.symm : F →L[ℝ] E) (e p) :=
      e.hasFDerivAt_symm hep_tgt hf'_e
    exact ⟨e p, hep_W, hep_tgt, hsymm_deriv.differentiableAt⟩

private lemma isLocallyInjectiveOn_of_convex_fixedPoints {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (hno_const_seg : ∀ {z₁ z₂ : E} {y : F}, z₁ ≠ z₂ → segment ℝ z₁ z₂ ⊆ U →
      (∀ z ∈ segment ℝ z₁ z₂, f z = y) → False)
    {P : E → ℝ → Set E → (F → E) → Prop}
    (hbase_of : ∀ {a s C A}, P a s C A → IsPropAWitnessBase U a s C A)
    (hconv_fix : ∀ {a s C A y}, P a s C A → y ∈ ball (f a) s →
      Convex ℝ (fixedPointsOn C (newtonStep f A y)))
    (hloc : ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
      ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
        ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
          P a s C A ∧
          closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r) :
    IsLocallyInjectiveOn U f := by
  by_contra hnot
  obtain ⟨a, -, s, C, A, hP, y, hy, z₁, z₂, hne, hz₁, hz₂⟩ :=
    exists_distinct_fixedPoints_of_not_locallyInjective hbase_of hU hf hdense hloc hnot
  have hbase := isPropAWitnessBase_iff.mp (hbase_of hP)
  have hseg_fix : segment ℝ z₁ z₂ ⊆ fixedPointsOn C (newtonStep f A y) :=
    (hconv_fix hP hy).segment_subset hz₁ hz₂
  have hseg_U : segment ℝ z₁ z₂ ⊆ U :=
    (hseg_fix.trans (fixedPointsOn_subset C _)).trans hbase.2.1
  refine hno_const_seg (y := y) hne hseg_U fun z hz ↦ ?_
  have hz_fix := hseg_fix hz
  rw [fixedPointsOn_newtonStep_eq hbase.2.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.2 y] at hz_fix
  exact hz_fix.1

private lemma convex_fixedPointsOn_of_weaklyContWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hLWC : IsLocallyWeaklyCompact E) {U : Set E} {f : E → F} (hf_ww : IsWeakWeakContinuousOn U f)
    {a : E} {s : ℝ} {C : Set E} {A : F → E} (hW : HasWeaklyContPropAWitness U f a s C A)
    {y : F} (hy : y ∈ ball (f a) s) : Convex ℝ (fixedPointsOn C (newtonStep f A y)) := by
  have hP := hasPropAWitness_iff.mp (hasWeaklyContPropAWitness_iff.mp hW).1
  have hbase := isPropAWitnessBase_iff.mp hP.1
  have hne := hasWeaklyContPropAWitness_nonempty_fixedPoints hLWC hf_ww hW hy
  exact (dotson_fixedPointsOn_of_isQuasiNonexpansiveOn hbase.2.2.1 hbase.2.2.2.2.1
    ((hP.2 _ hy).2.isQuasiNonexpansiveOn hne)).2.2.1

private lemma convex_fixedPointsOn_of_propAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [NormedAddCommGroup F]
    (hFPP : HasFixedPointProperty E) {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (hW : HasPropAWitness U f a s C A) {y : F} (hy : y ∈ ball (f a) s) :
    Convex ℝ (fixedPointsOn C (newtonStep f A y)) := by
  rcases hasPropAWitness_iff.mp hW with ⟨hbase, hstep⟩
  have hbase' := isPropAWitnessBase_iff.mp hbase
  have hne := (hasFixedPointProperty_iff.mp hFPP) hbase.nonempty_C hbase'.2.2.2.1 hbase'.2.2.1
    hbase'.2.2.2.2.1 (hstep _ hy).1 (hstep _ hy).2
  exact (dotson_fixedPointsOn_of_isQuasiNonexpansiveOn hbase'.2.2.1 hbase'.2.2.2.2.1
    ((hstep _ hy).2.isQuasiNonexpansiveOn hne)).2.2.1

private lemma convex_fixedPointsOn_of_qneWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F}
    {a : E} {s : ℝ} {C : Set E} {A : F → E} (hW : HasQNEPropAWitness U f a s C A) {y : F}
    (hy : y ∈ ball (f a) s) : Convex ℝ (fixedPointsOn C (newtonStep f A y)) := by
  rcases hasQNEPropAWitness_iff.mp hW with ⟨hbase, hstep⟩
  have hbase' := isPropAWitnessBase_iff.mp hbase
  exact (dotson_fixedPointsOn_of_isQuasiNonexpansiveOn hbase'.2.2.1 hbase'.2.2.2.2.1
    (hstep _ hy).2.2).2.2.1

/-- Weakly-continuous Property $\mathsf{A}$ locally uniformly on a dense set in a locally weakly
compact strictly convex space with weakly non-degenerate directional derivatives implies
`IsLocalHomeomorphOn f U`. -/
theorem HasWeaklyContPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hLWC : IsLocallyWeaklyCompact E) {U R : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hf_ww : IsWeakWeakContinuousOn U f)
    (hdense : U ⊆ closure R) (h : HasWeaklyContPropALocallyUniformly U R f)
    (hnd : HasWeaklyNondegenLineDerivOn U f) : IsLocalHomeomorphOn f U :=
  h.isLocalHomeomorphOn hLWC hU hf hf_ww (isLocallyInjectiveOn_of_convex_fixedPoints hU hf hdense
    (fun hne hseg hc ↦ not_constant_on_segment_of_weaklyNondegenLineDeriv hnd hne hseg hc)
    (fun hW ↦ (hasPropAWitness_iff.mp (hasWeaklyContPropAWitness_iff.mp hW).1).1)
    (fun hW hy ↦ convex_fixedPointsOn_of_weaklyContWitness hLWC hf_ww hW hy)
    (hasWeaklyContPropALocallyUniformly_iff.mp h).2) hdense

/-- Nonexpansive Property $\mathsf{A}$ locally uniformly on a dense set in a strictly convex space
with `HasFixedPointProperty` and weakly non-degenerate directional derivatives implies
`IsLocalHomeomorphOn f U`. -/
theorem HasPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hFPP : HasFixedPointProperty E) {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hdense : U ⊆ closure R) (h : HasPropALocallyUniformly U R f)
    (hnd : HasWeaklyNondegenLineDerivOn U f) : IsLocalHomeomorphOn f U :=
  h.isLocalHomeomorphOn hFPP hU hf (isLocallyInjectiveOn_of_convex_fixedPoints hU hf hdense
    (fun hne hseg hc ↦ not_constant_on_segment_of_weaklyNondegenLineDeriv hnd hne hseg hc)
    (fun hW ↦ (hasPropAWitness_iff.mp hW).1) (fun hW hy ↦ convex_fixedPointsOn_of_propAWitness hFPP
      hW hy) (hasPropALocallyUniformly_iff.mp h).2) hdense

/-- Quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on a dense set in a strictly convex
space with weakly non-degenerate directional derivatives implies `IsLocalHomeomorphOn f U`. -/
theorem HasQNEPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U R : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    (hdense : U ⊆ closure R) (h : HasQNEPropALocallyUniformly U R f)
    (hnd : HasWeaklyNondegenLineDerivOn U f) : IsLocalHomeomorphOn f U :=
  h.isLocalHomeomorphOn hU hf (isLocallyInjectiveOn_of_convex_fixedPoints hU hf hdense
    (fun hne hseg hc ↦ not_constant_on_segment_of_weaklyNondegenLineDeriv hnd hne hseg hc)
    (fun hW ↦ (hasQNEPropAWitness_iff.mp hW).1) (fun hW hy ↦ convex_fixedPointsOn_of_qneWitness hW
      hy) (hasQNEPropALocallyUniformly_iff.mp h).2) hdense

/-- Finite-dimensional specialization from literal `HasWeakPropALocallyUniformly U R f` with weakly
non-degenerate directional derivatives. -/
theorem HasWeakPropALocallyUniformly.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv_finiteDim
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [StrictConvexSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasWeakPropALocallyUniformly U R f) (hnd : HasWeaklyNondegenLineDerivOn U f) :
    IsLocalHomeomorphOn f U :=
  (h.hasQNEPropALocallyUniformly_of_finiteDimensional
    hf).isLocalHomeomorphOn_of_weaklyNondegenLineDeriv hU hf hdense hnd

/-- Unified four-case local homeomorphism criterion under weakly non-degenerate directional
derivatives. -/
theorem isLocalHomeomorphOn_of_weaklyNondegenLineDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (hnd : HasWeaklyNondegenLineDerivOn U f)
    (hcases : (CompleteSpace E ∧ HasStrongPropALocallyUniformly U R f) ∨
      (StrictConvexSpace ℝ E ∧ IsLocallyWeaklyCompact E ∧ IsWeakWeakContinuousOn U f ∧
        HasWeaklyContPropALocallyUniformly U R f) ∨
      (StrictConvexSpace ℝ E ∧ HasFixedPointProperty E ∧ HasPropALocallyUniformly U R f) ∨
      (StrictConvexSpace ℝ E ∧ HasQNEPropALocallyUniformly U R f)) :
    IsLocalHomeomorphOn f U := by
  rcases hcases with ⟨hc, h1⟩ | ⟨hs, hE, hfw, h2⟩ | ⟨hs, hFPP, h3⟩ | ⟨hs, h4⟩
  · have := hc; exact h1.isLocalHomeomorphOn hU hf hdense
  · have := hs; exact h2.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv hE hU hf hfw hdense hnd
  · have := hs; exact h3.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv hFPP hU hf hdense hnd
  · have := hs; exact h4.isLocalHomeomorphOn_of_weaklyNondegenLineDeriv hU hf hdense hnd

/-- Strong Property $\mathsf{A}$ locally uniformly on a dense set in a complete nontrivial space
together with segmental non-degeneracy implies `IsLocalAlmostDiffeomorphOn U f`. -/
theorem HasStrongPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasStrongPropALocallyUniformly U R f) (hnd : IsSegmentallyNondegenOn U f) :
    IsLocalAlmostDiffeomorphOn U f :=
  isLocalAlmostDiffeomorphOn_of_isLocalHomeomorphOn hU (h.isLocalHomeomorphOn hU hf hdense) hnd

/-- Weakly-continuous Property $\mathsf{A}$ locally uniformly on a dense set in a locally weakly
compact strictly convex nontrivial space together with segmental non-degeneracy implies
`IsLocalAlmostDiffeomorphOn U f`. -/
theorem HasWeaklyContPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hLWC : IsLocallyWeaklyCompact E) {U R : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hf_ww : IsWeakWeakContinuousOn U f)
    (hdense : U ⊆ closure R) (h : HasWeaklyContPropALocallyUniformly U R f)
    (hnd : IsSegmentallyNondegenOn U f) : IsLocalAlmostDiffeomorphOn U f :=
  isLocalAlmostDiffeomorphOn_of_isLocalHomeomorphOn hU
    (h.isLocalHomeomorphOn hLWC hU hf hf_ww
      (isLocallyInjectiveOn_of_convex_fixedPoints hU hf hdense
        (fun hne hseg hconst ↦ not_constant_on_segment_of_segmentallyNondegen hnd hne hseg hconst)
        (fun hW ↦ (hasPropAWitness_iff.mp (hasWeaklyContPropAWitness_iff.mp hW).1).1)
        (fun hW hy ↦ convex_fixedPointsOn_of_weaklyContWitness hLWC hf_ww hW hy)
        (hasWeaklyContPropALocallyUniformly_iff.mp h).2) hdense) hnd

/-- Nonexpansive Property $\mathsf{A}$ locally uniformly on a dense set in a strictly convex
nontrivial space with `HasFixedPointProperty` together with segmental non-degeneracy implies
`IsLocalAlmostDiffeomorphOn U f`. -/
theorem HasPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hFPP : HasFixedPointProperty E) {U R : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasPropALocallyUniformly U R f) (hnd : IsSegmentallyNondegenOn U f) :
    IsLocalAlmostDiffeomorphOn U f :=
  isLocalAlmostDiffeomorphOn_of_isLocalHomeomorphOn hU
    (h.isLocalHomeomorphOn hFPP hU hf
      (isLocallyInjectiveOn_of_convex_fixedPoints hU hf hdense
        (fun hne hseg hconst ↦ not_constant_on_segment_of_segmentallyNondegen hnd hne hseg hconst)
        (fun hW ↦ (hasPropAWitness_iff.mp hW).1)
        (fun hW hy ↦ convex_fixedPointsOn_of_propAWitness hFPP hW hy)
        (hasPropALocallyUniformly_iff.mp h).2) hdense) hnd

/-- Quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on a dense set in a strictly convex
nontrivial space together with segmental non-degeneracy implies
`IsLocalAlmostDiffeomorphOn U f`. -/
theorem HasQNEPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hdense : U ⊆ closure R) (h : HasQNEPropALocallyUniformly U R f)
    (hnd : IsSegmentallyNondegenOn U f) : IsLocalAlmostDiffeomorphOn U f :=
  isLocalAlmostDiffeomorphOn_of_isLocalHomeomorphOn hU
    (h.isLocalHomeomorphOn hU hf
      (isLocallyInjectiveOn_of_convex_fixedPoints hU hf hdense
        (fun hne hseg hconst ↦ not_constant_on_segment_of_segmentallyNondegen hnd hne hseg hconst)
        (fun hW ↦ (hasQNEPropAWitness_iff.mp hW).1)
        (fun hW hy ↦ convex_fixedPointsOn_of_qneWitness hW hy)
        (hasQNEPropALocallyUniformly_iff.mp h).2) hdense) hnd

/-- Finite-dimensional specialization from literal `HasWeakPropALocallyUniformly U R f` together
with segmental non-degeneracy. -/
theorem HasWeakPropALocallyUniformly.isLocalAlmostDiffeomorphOn_of_segmentallyNondegen_finiteDim
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    [StrictConvexSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hdense : U ⊆ closure R)
    (h : HasWeakPropALocallyUniformly U R f) (hnd : IsSegmentallyNondegenOn U f) :
    IsLocalAlmostDiffeomorphOn U f :=
  (h.hasQNEPropALocallyUniformly_of_finiteDimensional
    hf).isLocalAlmostDiffeomorphOn_of_segmentallyNondegen hU hf hdense hnd

end NonSmoothCorollariesFour

/-! ### Nowhere-differentiable Hilbert-space witness and non-strictly-convex counterexamples -/

section KinkMapAndParabolicCounterexamples

private noncomputable def coordCLM (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      change ‖x n‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x n)

@[simp]
private lemma coordCLM_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : coordCLM n x = x n := rfl

private lemma lp_ext_coord {u v : lp (fun _ : ℕ ↦ ℝ) 2} (h : ∀ n : ℕ, u n = v n) : u = v :=
  lp.ext (funext h)

private lemma lp_add_apply (u v : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : (u + v) n = u n + v n :=
  (coordCLM n).map_add u v

private lemma lp_sub_apply (u v : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : (u - v) n = u n - v n :=
  (coordCLM n).map_sub u v

private lemma lp_smul_apply (c : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : (c • u) n = c * u n :=
  (coordCLM n).map_smul c u

/-- Coordinatewise absolute-value operator $x \mapsto (|x_n|)_{n \in \mathbb{N}}$ on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def absLp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ |x n|, by
    apply memℓp_gen
    simpa using (lp.memℓp x).summable (by norm_num)⟩

/-- Coordinatewise evaluation formula for `absLp`. -/
@[simp, grind =]
theorem absLp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : absLp x n = |x n| := rfl

private lemma norm_absLp_sub_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) : ‖absLp x - absLp y‖ ≤ ‖x - y‖ := by
  refine lp.norm_mono (by norm_num) fun n ↦ ?_
  rw [lp_sub_apply, lp_sub_apply, absLp_apply, absLp_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub (x n) (y n)

/-- Coordinatewise piecewise-linear map $x \mapsto (x_n + \frac{1}{2}|x_n|)_{n \in \mathbb{N}}$ on
the infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def kinkMap (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  x + (1 / 2 : ℝ) • absLp x

/-- Definitional equality for `kinkMap`. -/
theorem kinkMap_def :
    kinkMap = fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x + (1 / 2 : ℝ) • absLp x := rfl

/-- Coordinatewise evaluation formula for `kinkMap`. -/
@[simp, grind =]
theorem kinkMap_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    kinkMap x n = x n + (1 / 2 : ℝ) * |x n| := by
  rw [kinkMap, lp_add_apply, lp_smul_apply, absLp_apply]

/-- Explicit global inverse $y \mapsto (\frac{4}{3} y_n - \frac{2}{3}|y_n|)_{n \in \mathbb{N}}$ of
`kinkMap` on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def kinkMapInv (y : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (4 / 3 : ℝ) • y - (2 / 3 : ℝ) • absLp y

/-- Definitional equality for `kinkMapInv`. -/
theorem kinkMapInv_def :
    kinkMapInv = fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (4 / 3 : ℝ) • y - (2 / 3 : ℝ) • absLp y := rfl

/-- Coordinatewise evaluation formula for `kinkMapInv`. -/
@[simp, grind =]
theorem kinkMapInv_apply (y : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    kinkMapInv y n = (4 / 3 : ℝ) * y n - (2 / 3 : ℝ) * |y n| := by
  rw [kinkMapInv, lp_sub_apply, lp_smul_apply, lp_smul_apply, absLp_apply]

/-- `kinkMap` is globally $(3 / 2)$-Lipschitz on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem lipschitzWith_kinkMap : LipschitzWith (3 / 2 : NNReal) kinkMap := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : kinkMap x - kinkMap y = (x - y) + (1 / 2 : ℝ) • (absLp x - absLp y) :=
    lp_ext_coord fun n ↦ by
      rw [lp_sub_apply, kinkMap_apply, kinkMap_apply, lp_add_apply, lp_sub_apply, lp_smul_apply,
        lp_sub_apply, absLp_apply, absLp_apply]
      ring
  rw [hsub]
  calc
    ‖(x - y) + (1 / 2 : ℝ) • (absLp x - absLp y)‖
        ≤ ‖x - y‖ + ‖(1 / 2 : ℝ) • (absLp x - absLp y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + (1 / 2 : ℝ) * ‖absLp x - absLp y‖ := by
        rw [norm_smul_of_nonneg (by positivity)]
    _ ≤ ‖x - y‖ + (1 / 2 : ℝ) * ‖x - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_absLp_sub_le x y) (by positivity))
    _ = (3 / 2 : NNReal) * ‖x - y‖ := by push_cast; ring

/-- `kinkMapInv` is globally $2$-Lipschitz on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem lipschitzWith_kinkMapInv : LipschitzWith 2 kinkMapInv := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : kinkMapInv x - kinkMapInv y =
      (4 / 3 : ℝ) • (x - y) - (2 / 3 : ℝ) • (absLp x - absLp y) :=
    lp_ext_coord fun n ↦ by
      rw [lp_sub_apply, kinkMapInv_apply, kinkMapInv_apply, lp_sub_apply, lp_smul_apply,
        lp_sub_apply, lp_smul_apply, lp_sub_apply, absLp_apply, absLp_apply]
      ring
  rw [hsub]
  calc
    ‖(4 / 3 : ℝ) • (x - y) - (2 / 3 : ℝ) • (absLp x - absLp y)‖
        ≤ ‖(4 / 3 : ℝ) • (x - y)‖ + ‖(2 / 3 : ℝ) • (absLp x - absLp y)‖ := norm_sub_le _ _
    _ = (4 / 3 : ℝ) * ‖x - y‖ + (2 / 3 : ℝ) * ‖absLp x - absLp y‖ := by
        rw [norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity)]
    _ ≤ (4 / 3 : ℝ) * ‖x - y‖ + (2 / 3 : ℝ) * ‖x - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_absLp_sub_le x y) (by positivity))
    _ = (2 : NNReal) * ‖x - y‖ := by push_cast; ring

/-- Left-inverse identity `kinkMapInv (kinkMap x) = x`. -/
@[simp]
theorem kinkMapInv_kinkMap (x : lp (fun _ : ℕ ↦ ℝ) 2) : kinkMapInv (kinkMap x) = x :=
  lp_ext_coord fun n ↦ by
    rw [kinkMapInv_apply, kinkMap_apply]
    rcases le_or_gt 0 (x n) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith : 0 ≤ x n + 1 / 2 * x n)]; ring
    · rw [abs_of_neg hneg, abs_of_neg (by linarith : x n + 1 / 2 * -x n < 0)]; ring

/-- Right-inverse identity `kinkMap (kinkMapInv y) = y`. -/
@[simp]
theorem kinkMap_kinkMapInv (y : lp (fun _ : ℕ ↦ ℝ) 2) : kinkMap (kinkMapInv y) = y :=
  lp_ext_coord fun n ↦ by
    rw [kinkMap_apply, kinkMapInv_apply]
    rcases le_or_gt 0 (y n) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith : 0 ≤ 4 / 3 * y n - 2 / 3 * y n)]; ring
    · rw [abs_of_neg hneg, abs_of_neg (by linarith : 4 / 3 * y n - 2 / 3 * -y n < 0)]; ring

/-- Global bi-Lipschitz homeomorphism packaged by `kinkMap` and `kinkMapInv`. -/
noncomputable def kinkMapHomeomorph : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₜ lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun := kinkMap
  invFun := kinkMapInv
  left_inv := kinkMapInv_kinkMap
  right_inv := kinkMap_kinkMapInv
  continuous_toFun := lipschitzWith_kinkMap.continuous
  continuous_invFun := lipschitzWith_kinkMapInv.continuous

/-- `kinkMap` satisfies strong linear Property $\mathsf{A}$ locally uniformly on all scales on
`univ` in $\ell^2(\mathbb{N}, \mathbb{R})$ (witnessed by $A = \mathrm{id}$,
$C = \overline{B}_{r/2}(a)$, and $s = r / 8$). -/
theorem hasStrongLinALocallyUniformly_kinkMap :
    HasStrongLinALocallyUniformly univ univ kinkMap := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨0, lp.single 2 0 1, fun h ↦ by
      have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h
      simp at h0⟩
  rw [hasStrongLinALocallyUniformly_iff]
  refine ⟨Subset.rfl, fun x _ ↦ ⟨univ, isOpen_univ, trivial, Subset.rfl,
    1 / 8, by norm_num, 1 / 2, by norm_num, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
    le_rfl, fun a _ r hr ↦ ?_⟩⟩
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := ContinuousLinearMap.id ℝ _
  let C : Set (lp (fun _ : ℕ ↦ ℝ) 2) := closedBall a (r / 2)
  have hC_diam : diam C = r := by
    dsimp [C]; rw [Metric.diam_closedBall_eq a (half_pos hr.1).le]; ring
  have hstep_eq : ∀ y z : lp (fun _ : ℕ ↦ ℝ) 2,
      newtonStep kinkMap A y z = y - (1 / 2 : ℝ) • absLp z := fun y z ↦
    lp_ext_coord fun n ↦ by
      rw [newtonStep_apply, ContinuousLinearMap.id_apply, lp_sub_apply, lp_sub_apply,
        kinkMap_apply, lp_sub_apply, lp_smul_apply, absLp_apply]
      ring
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hKlt : K < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hLip : ∀ y, LipschitzOnWith K (newtonStep kinkMap A y) C := fun y ↦ by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun z₁ _ z₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hstep_eq, hstep_eq]
    have hdiff : (y - (1 / 2 : ℝ) • absLp z₁) - (y - (1 / 2 : ℝ) • absLp z₂) =
        ((-1 / 2 : ℝ)) • (absLp z₁ - absLp z₂) :=
      lp_ext_coord fun n ↦ by
        rw [lp_sub_apply, lp_sub_apply, lp_sub_apply, lp_smul_apply, lp_smul_apply,
          lp_smul_apply, lp_sub_apply]
        ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_absLp_sub_le z₁ z₂) (by positivity)
  refine ⟨r / 8, C, A, hasStrongLinAWitness_iff.mpr (hasStrongPropAWitness_iff.mpr
    ⟨isPropAWitnessBase_iff.mpr ⟨by linarith [hr.1], subset_univ _, isClosed_closedBall,
      isBounded_closedBall, convex_closedBall a (r / 2),
      ball_subset_interior_closedBall (mem_ball_self (half_pos hr.1)),
      A.continuous, injective_id, rfl⟩, fun y hy ↦ ⟨fun z hz ↦ ?_, K, hKlt, hLip y⟩⟩),
    ?_, ?_, ?_, ?_⟩
  · have ha_fix : newtonStep kinkMap A (kinkMap a) a = a := by
      rw [newtonStep_apply, sub_self, map_zero, sub_zero]
    have hd1 : dist (newtonStep kinkMap A (kinkMap a) z) a ≤ r / 4 := by
      have hL := (hLip (kinkMap a)).dist_le_mul z hz a (mem_closedBall_self (half_pos hr.1).le)
      rw [ha_fix] at hL
      have hza : dist z a ≤ r / 2 := mem_closedBall.mp hz
      have hK_eq : (K : ℝ) = 1 / 2 := rfl
      rw [hK_eq] at hL
      linarith
    have hd2 : dist (newtonStep kinkMap A y z) (newtonStep kinkMap A (kinkMap a) z) < r / 8 := by
      rw [dist_eq_norm, hstep_eq, hstep_eq]
      have heq : (y - (1 / 2 : ℝ) • absLp z) - (kinkMap a - (1 / 2 : ℝ) • absLp z) =
          y - kinkMap a := by abel
      rw [heq, ← dist_eq_norm]
      exact mem_ball.mp hy
    rw [mem_closedBall]
    linarith [hr.1, dist_triangle (newtonStep kinkMap A y z) (newtonStep kinkMap A (kinkMap a) z) a]
  · rw [hC_diam]; exact closedBall_subset_closedBall (by linarith [hr.1])
  · rw [hC_diam]; linarith [hr.1]
  · rw [hC_diam, one_mul]
  · rw [hC_diam, one_mul]

/-- `kinkMap` is a local homeomorphism on `univ` (witnessing the non-smooth local homeomorphism
corollary on an infinite-dimensional Hilbert space). -/
theorem isLocalHomeomorphOn_kinkMap : IsLocalHomeomorphOn kinkMap univ :=
  hasStrongLinALocallyUniformly_kinkMap.hasStrongPropALocallyUniformly.isLocalHomeomorphOn
    isOpen_univ lipschitzWith_kinkMap.continuous.continuousOn (by simp)

/-- `kinkMap` is nowhere Fréchet differentiable on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem not_differentiableAt_kinkMap (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ DifferentiableAt ℝ kinkMap x := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  intro hdiff
  let L := fderiv ℝ kinkMap x
  have hfderiv : HasFDerivAt kinkMap L x := hdiff.hasFDerivAt
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
  have hcoord_deriv : ∀ n : ℕ,
      HasDerivAt (fun t : ℝ ↦ (x n + t) + (1 / 2 : ℝ) * |x n + t|) (L (e n) n) 0 := fun n ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • e n) (e n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e n)).const_add x
    have hfd0 : HasFDerivAt kinkMap L (x + (0 : ℝ) • e n) := by simpa using hfderiv
    have hcomp := (coordCLM n).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hfd0.comp_hasDerivAt (0 : ℝ) hline)
    have hfun : (coordCLM n ∘ kinkMap ∘ fun t : ℝ ↦ x + t • e n) =
        fun t : ℝ ↦ (x n + t) + (1 / 2 : ℝ) * |x n + t| := by
      ext t
      change coordCLM n (kinkMap (x + t • e n)) = (x n + t) + (1 / 2 : ℝ) * |x n + t|
      rw [coordCLM_apply, kinkMap_apply, lp_add_apply, lp_smul_apply]
      simp [e]
    rw [hfun] at hcomp
    simpa using hcomp
  by_cases hzero : ∃ n : ℕ, x n = 0
  · obtain ⟨n, hxn⟩ := hzero
    have hd := hcoord_deriv n
    rw [hxn] at hd
    simp only [zero_add] at hd
    have hright : HasDerivWithinAt (fun t : ℝ ↦ t + (1 / 2 : ℝ) * |t|) (3 / 2) (Ioi 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t) (3 / 2) (Ioi 0) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_mul (3 / 2 : ℝ)
      refine hlin.congr (fun t ht ↦ ?_) (by simp)
      rw [abs_of_pos ht]; ring
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ t + (1 / 2 : ℝ) * |t|) (1 / 2) (Iio 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) (Iio 0) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Iio 0)).const_mul (1 / 2 : ℝ)
      refine hlin.congr (fun t ht ↦ ?_) (by simp)
      rw [abs_of_neg ht]; ring
    have h1 : L (e n) n = 3 / 2 :=
      UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi 0) hd.hasDerivWithinAt hright
    have h2 : L (e n) n = 1 / 2 :=
      UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iio 0) hd.hasDerivWithinAt hleft
    linarith
  · push Not at hzero
    have hLen : ∀ n : ℕ, L (e n) n = if 0 < x n then 3 / 2 else 1 / 2 := fun n ↦ by
      split_ifs with hpos
      · have hev : (fun t : ℝ ↦ (x n + t) + (1 / 2 : ℝ) * |x n + t|) =ᶠ[𝓝 0]
            fun t : ℝ ↦ (3 / 2 : ℝ) * x n + (3 / 2 : ℝ) * t := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hpos)] with t ht
          rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [abs_of_pos (by linarith [abs_lt.mp ht] : 0 < x n + t)]; ring
        have hlin : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * x n + (3 / 2 : ℝ) * t) (3 / 2) 0 := by
          simpa using (hasDerivAt_const_mul (3 / 2 : ℝ)).const_add ((3 / 2 : ℝ) * x n)
        exact (hcoord_deriv n).unique (hlin.congr_of_eventuallyEq hev)
      · have hneg : x n < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hzero n)
        have hev : (fun t : ℝ ↦ (x n + t) + (1 / 2 : ℝ) * |x n + t|) =ᶠ[𝓝 0]
            fun t : ℝ ↦ (1 / 2 : ℝ) * x n + (1 / 2 : ℝ) * t := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos (neg_pos.mpr hneg))] with t ht
          rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [abs_of_neg (by linarith [abs_lt.mp ht] : x n + t < 0)]; ring
        have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * x n + (1 / 2 : ℝ) * t) (1 / 2) 0 := by
          simpa using (hasDerivAt_const_mul (1 / 2 : ℝ)).const_add ((1 / 2 : ℝ) * x n)
        exact (hcoord_deriv n).unique (hlin.congr_of_eventuallyEq hev)
    have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfderiv).bound
      (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp ho
    have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ) := (lp.memℓp x).summable (by norm_num)
    have hsmall : ∃ n : ℕ, |x n| < δ / 3 := by
      by_contra! hall
      have hge : ∀ n : ℕ, (δ / 3) ^ 2 ≤ ‖x n‖ ^ (2 : ℝ) := fun n ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (x n)]) (hall n)
      obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp hsum.tendsto_atTop_zero)
        (Iio ((δ / 3) ^ 2)) (mem_Iio.mpr (by positivity)) isOpen_Iio
      have hlt : ‖x N‖ ^ (2 : ℝ) < (δ / 3) ^ 2 := hN N le_rfl
      linarith [hge N]
    obtain ⟨n, hxn_lt⟩ := hsmall
    let v : lp (fun _ : ℕ ↦ ℝ) 2 := (-2 * x n) • e n
    have hv_norm : ‖v‖ = 2 * |x n| := by
      dsimp [v, e]
      rw [norm_smul, lp.norm_single (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs]
      simp [abs_mul]
    have hv_pos : 0 < ‖v‖ := by
      rw [hv_norm]; exact mul_pos zero_lt_two (abs_pos.mpr (hzero n))
    have hv_ball : v ∈ ball 0 δ := by rw [mem_ball, dist_zero_right, hv_norm]; linarith
    have hle_quarter : ‖kinkMap (x + v) - kinkMap x - L v‖ ≤ (1 / 4) * ‖v‖ := hbound v hv_ball
    have hcoord_err : |(kinkMap (x + v) - kinkMap x - L v) n| = |x n| := by
      have hvn : v n = -2 * x n := by
        change ((-2 * x n) • e n) n = -2 * x n
        rw [lp_smul_apply]; simp [e]
      have hLvn : (L v) n = (-2 * x n) * (L (e n) n) := by
        change coordCLM n (L ((-2 * x n) • e n)) = (-2 * x n) * coordCLM n (L (e n))
        rw [L.map_smul, map_smul, smul_eq_mul]
      rw [lp_sub_apply, lp_sub_apply, kinkMap_apply, kinkMap_apply, lp_add_apply, hvn, hLvn,
        hLen n]
      split_ifs with hpos
      · have h1 : x n + -2 * x n = -x n := by ring
        rw [h1, abs_neg, abs_of_pos hpos]
        have h2 : -x n + 1 / 2 * x n - (x n + 1 / 2 * x n) - -2 * x n * (3 / 2) = x n := by ring
        rw [h2, abs_of_pos hpos]
      · have hneg : x n < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hzero n)
        have h1 : x n + -2 * x n = -x n := by ring
        rw [h1, abs_neg, abs_of_neg hneg]
        have h2 : -x n + 1 / 2 * -x n - (x n + 1 / 2 * -x n) - -2 * x n * (1 / 2) = -x n := by
          ring
        rw [h2, abs_neg, abs_of_neg hneg]
    have hcoord_le : |x n| ≤ ‖kinkMap (x + v) - kinkMap x - L v‖ := by
      rw [← hcoord_err, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by norm_num) _ n
    linarith

/-- The Fréchet differentiability locus of `kinkMap` on $\ell^2(\mathbb{N}, \mathbb{R})$ is
empty. -/
@[simp]
theorem diffSet_kinkMap_eq_empty : diffSet univ kinkMap = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x ⟨_, hx⟩ ↦ not_differentiableAt_kinkMap x hx

/-- The invertible Fréchet differentiability locus of `kinkMap` on
$\ell^2(\mathbb{N}, \mathbb{R})$ is empty. -/
@[simp]
theorem invDiffSet_kinkMap_eq_empty : invDiffSet univ kinkMap = ∅ :=
  eq_empty_of_subset (invDiffSet_subset_diffSet univ kinkMap) diffSet_kinkMap_eq_empty

/-- `kinkMap` cannot be a local almost diffeomorphism on `univ` because its differentiability locus
is empty while `univ` is nonempty. -/
theorem not_isLocalAlmostDiffeomorphOn_kinkMap : ¬ IsLocalAlmostDiffeomorphOn univ kinkMap := by
  intro h
  obtain ⟨e, hxe, -, -, hcl, -⟩ := h.2 0 trivial
  have hsub : diffSet e.source kinkMap = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨_, hx⟩ ↦ not_differentiableAt_kinkMap x hx
  rw [hsub, closure_empty] at hcl
  exact hcl hxe

/-- Counterexample to the literal endpoint-gated segmental density definition: on the infinite-
dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$, `kinkMap` satisfies strong linear
Property $\mathsf{A}$ locally uniformly on all scales and `IsPaperEndpointSegmentallyDense
(invDiffSet univ kinkMap)` holds vacuously, yet `¬ IsLocalAlmostDiffeomorphOn univ kinkMap`. -/
theorem exists_counterexample_endpoint_segmental_density :
    HasStrongLinALocallyUniformly univ univ kinkMap ∧
      IsLocalHomeomorphOn kinkMap univ ∧
      IsPaperEndpointSegmentallyDense (invDiffSet univ kinkMap) ∧
      ¬ IsLocalAlmostDiffeomorphOn univ kinkMap := by
  refine ⟨hasStrongLinALocallyUniformly_kinkMap, isLocalHomeomorphOn_kinkMap, ?_,
    not_isLocalAlmostDiffeomorphOn_kinkMap⟩
  rw [invDiffSet_kinkMap_eq_empty, isPaperEndpointSegmentallyDense_iff]
  rintro x y _ (hx | hy)
  · exact False.elim hx
  · exact False.elim hy

/-- Parabolic self-map $g(x_0, x_1) = (x_1^2 / 2, x_1)$ on $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`). -/
noncomputable def parabolicSelfMap (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 ^ 2 / 2, x 1]

/-- Definitional equality for `parabolicSelfMap`. -/
theorem parabolicSelfMap_def :
    parabolicSelfMap = fun x : Fin 2 → ℝ ↦ ![x 1 ^ 2 / 2, x 1] := rfl

/-- Zeroth coordinate of `parabolicSelfMap`. -/
@[simp, grind =]
theorem parabolicSelfMap_apply_zero (x : Fin 2 → ℝ) :
    parabolicSelfMap x 0 = x 1 ^ 2 / 2 := rfl

/-- First coordinate of `parabolicSelfMap`. -/
@[simp, grind =]
theorem parabolicSelfMap_apply_one (x : Fin 2 → ℝ) :
    parabolicSelfMap x 1 = x 1 := rfl

/-- `parabolicSelfMap` maps the closed unit ball $\overline{B}_1(0) \subseteq \mathbb{R}^2_\infty$
into itself and is nonexpansive on $\overline{B}_1(0)$. -/
theorem mapsTo_and_isNonexpansiveOn_parabolicSelfMap :
    MapsTo parabolicSelfMap (closedBall (0 : Fin 2 → ℝ) 1) (closedBall 0 1) ∧
      IsNonexpansiveOn (closedBall (0 : Fin 2 → ℝ) 1) parabolicSelfMap := by
  refine ⟨fun x hx ↦ ?_, isNonexpansiveOn_iff.mpr fun x hx y hy ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
    have hx1 : |x 1| ≤ 1 := by simpa [Real.norm_eq_abs] using hx 1
    have hsq : x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
    refine Fin.forall_fin_two.mpr ⟨?_, hx 1⟩
    rw [parabolicSelfMap_apply_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hx hy
    have hx1 : |x 1| ≤ 1 := by simpa [Real.norm_eq_abs] using hx 1
    have hy1 : |y 1| ≤ 1 := by simpa [Real.norm_eq_abs] using hy 1
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))]
    refine Fin.forall_fin_two.mpr ⟨?_, norm_le_pi_norm (x - y) 1⟩
    have hdiff : parabolicSelfMap x 0 - parabolicSelfMap y 0 =
        ((x 1 + y 1) / 2) * (x 1 - y 1) := by simp only [parabolicSelfMap_apply_zero]; ring
    have hsum_le : |(x 1 + y 1) / 2| ≤ 1 := by
      rw [abs_div, abs_two]; linarith [abs_add_le (x 1) (y 1)]
    calc
      ‖(parabolicSelfMap x - parabolicSelfMap y) 0‖
          = |((x 1 + y 1) / 2) * (x 1 - y 1)| := by rw [Pi.sub_apply, hdiff, Real.norm_eq_abs]
      _ = |(x 1 + y 1) / 2| * |x 1 - y 1| := abs_mul _ _
      _ ≤ 1 * |x 1 - y 1| := mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      _ = ‖(x - y) 1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) 1

/-- Although $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) is locally weakly compact and enjoys both
`HasNormalStructure` and `HasFixedPointProperty`, the fixed-point locus of `parabolicSelfMap` on
$\overline{B}_1(0)$ is nontrivial (`0` and `![1 / 2, 1]`) yet contains no non-degenerate line
segment $[z_1, z_2]$ ($z_1 \neq z_2$). -/
theorem not_segment_subset_fixedPointsOn_parabolicSelfMap :
    IsLocallyWeaklyCompact (Fin 2 → ℝ) ∧ HasNormalStructure (Fin 2 → ℝ) ∧
      HasFixedPointProperty (Fin 2 → ℝ) ∧
      (fixedPointsOn (closedBall (0 : Fin 2 → ℝ) 1) parabolicSelfMap).Nontrivial ∧
      ∀ z₁ z₂ : Fin 2 → ℝ, z₁ ≠ z₂ →
        ¬ segment ℝ z₁ z₂ ⊆ fixedPointsOn (closedBall 0 1) parabolicSelfMap := by
  refine ⟨FiniteDimensional.isLocallyWeaklyCompact (Fin 2 → ℝ),
    FiniteDimensional.hasNormalStructure (Fin 2 → ℝ),
    FiniteDimensional.hasFixedPointProperty (Fin 2 → ℝ), ?_, fun z₁ z₂ hne hseg ↦ ?_⟩
  · refine ⟨0, mem_fixedPointsOn_iff.mpr ⟨mem_closedBall_self zero_le_one, ?_⟩,
      ![1 / 2, 1], mem_fixedPointsOn_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [parabolicSelfMap]
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
    · ext i; fin_cases i <;> norm_num [parabolicSelfMap]
    · intro h0; have h1 := congrFun h0 1; norm_num at h1
  · have hz₁ := (mem_fixedPointsOn_iff.mp (hseg (left_mem_segment ℝ z₁ z₂))).2
    have hz₂ := (mem_fixedPointsOn_iff.mp (hseg (right_mem_segment ℝ z₁ z₂))).2
    let m : Fin 2 → ℝ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
    have hm_seg : m ∈ segment ℝ z₁ z₂ :=
      ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, rfl⟩
    have hm := (mem_fixedPointsOn_iff.mp (hseg hm_seg)).2
    have eq₁ : z₁ 1 ^ 2 / 2 = z₁ 0 := congrFun hz₁ 0
    have eq₂ : z₂ 1 ^ 2 / 2 = z₂ 0 := congrFun hz₂ 0
    have eqm : (2⁻¹ * z₁ 1 + 2⁻¹ * z₂ 1) ^ 2 / 2 = 2⁻¹ * z₁ 0 + 2⁻¹ * z₂ 0 := by
      simpa [m, parabolicSelfMap_apply_zero] using congrFun hm 0
    have hsq_zero : (z₁ 1 - z₂ 1) ^ 2 = 0 := by nlinarith
    have hz1_eq : z₁ 1 = z₂ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hz0_eq : z₁ 0 = z₂ 0 := by rw [← eq₁, ← eq₂, hz1_eq]
    refine hne ?_
    ext i; fin_cases i
    · exact hz0_eq
    · exact hz1_eq

end KinkMapAndParabolicCounterexamples

end Papers.arxiv_2604_10002
