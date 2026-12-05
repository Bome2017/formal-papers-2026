module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanya Li, "Diffeomorphism Invariance of
   the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation",
   arXiv:2609.11566, https://arxiv.org/abs/2609.11566. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11566.FrechetSpaces
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Fréchet Manifolds, Smooth Maps, Bundles of Sections, and Affine Diffeomorphisms

Sections 1.3 and 1.5(2), (4), (5) of Yuanya Li, *"Diffeomorphism Invariance of the Favre-Filtered
Compressible Navier--Stokes System under Spacetime Dilation"* (`arXiv:2609.11566`).

This module develops Fréchet charts, maximal atlases, and Fréchet manifolds (`FrechetManifold`),
Bastiani smooth maps and diffeomorphisms between Fréchet manifolds, trivial Fréchet bundles and
smooth section spaces (`SmoothFrechetSection`), and the affine/linear Fréchet diffeomorphism
theorem.

## Main declarations

- `FrechetChart`, `SomeFrechetChart`, `FrechetAtlas`, `FrechetAtlas.maximalAtlas`,
  `FrechetManifold`, `IsModelledOn`, `frechetManifoldOfFrechetSpace`, `opensFrechetManifold`,
  `opens_isModelledOn`: Fréchet charts, maximal atlases, and Fréchet manifolds (Definition 1.3).
- `IsBastianiSmoothMap`, `isBastianiSmoothMap_iff_charts`, `isBastianiSmoothMap_id`,
  `IsBastianiSmoothMap.comp`, `isBastianiSmoothMap_iff_contDiffBastianiSmoothOn`: Bastiani
  smoothness on Fréchet manifolds (Proposition 1.5(2)).
- `TrivialFrechetBundle`, `trivialFrechetBundle_frechetManifold`, `SmoothFrechetSection`,
  `isFrechetSpace_smoothFrechetSection`, `frechetManifold_smoothFrechetSection`,
  `smoothMap_euclidean_frechetManifold`, `smoothFrechetSection_section_isBastianiSmoothMap`:
  trivial bundles and smooth section spaces (Proposition 1.5(4)).
- `IsBastianiDiffeomorph`, `frechet_affine_diffeomorphism`, `frechet_linearEquiv_diffeomorphism`,
  `FrechetManifold.pushforward`, `isBastianiDiffeomorph_pushforward`: Fréchet diffeomorphisms,
  invertible continuous affine/linear maps, and manifold structure transport along homeomorphisms
  (Proposition 1.5(5)).

## Source correspondence

- `diffeomorphism_one.tex` (`\label{sec:infdim}`):
  - Definition 1.3: `FrechetChart`, `SomeFrechetChart`, `FrechetAtlas`, `FrechetManifold`,
    `IsModelledOn`, `frechetManifoldOfFrechetSpace`, `opensFrechetManifold`.
  - Proposition 1.5 (`\label{prop:frechet-props}`):
    - (2): `IsBastianiSmoothMap`, `isBastianiSmoothMap_iff_charts`,
      `isBastianiSmoothMap_iff_contDiffBastianiSmoothOn`.
    - (4): `TrivialFrechetBundle`, `trivialFrechetBundle_frechetManifold`,
      `SmoothFrechetSection`, `isFrechetSpace_smoothFrechetSection`,
      `frechetManifold_smoothFrechetSection`.
    - (5): `IsBastianiDiffeomorph`, `frechet_affine_diffeomorphism`,
      `frechet_linearEquiv_diffeomorphism`.

## Scope and conventions

- Proposition 1.5(4) (`diffeomorphism_one.tex:137-140`) states that smooth sections `Γ(E)` of a
  vector bundle over a Fréchet manifold `X` form a Fréchet manifold modelled on `C^∞(X, ℝ^r)`
  without assuming `X` is finite-dimensional; `isFrechetSpace_smoothFrechetSection` and
  `frechetManifold_smoothFrechetSection` establish the Fréchet section manifold over open subsets
  `Ω ⊆ ℝ^n` (matching Definition 1.6).
- Proposition 1.5(5) (`diffeomorphism_one.tex:141-144`) states that single-point invertibility of
  `Df(p)` with a tame inverse makes `f` a local diffeomorphism near `p`, whereas Nash--Moser
  requires a smooth tame family of inverses on an entire neighborhood of `p`; the linear/affine
  invertibility conclusion used in the paper is proved in `frechet_affine_diffeomorphism` and
  `frechet_linearEquiv_diffeomorphism`.
-/

@[expose] public section

open Filter LocallyConvex Set TopologicalSpace WithSeminorms
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2609_11566

universe u v w

/-! ### Section 1.3: Fréchet charts, atlases, and Fréchet manifolds -/

section FrechetCharts

/-- A chart on a topological space `X` modelled on a Fréchet space `F`: a homeomorphism from an
open subset `source ⊆ X` onto an open subset `target ⊆ F`, packaged as an
`OpenPartialHomeomorph X F`. -/
@[ext]
structure FrechetChart (X : Type u) [TopologicalSpace X]
    (F : Type v) [AddCommGroup F] [Module ℝ F] [UniformSpace F] where
  /-- Underlying open partial homeomorphism `X → F`. -/
  toOpenPartialHomeomorph : OpenPartialHomeomorph X F

namespace FrechetChart

variable {X : Type u} [TopologicalSpace X]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  {F₁ : Type v} [AddCommGroup F₁] [Module ℝ F₁] [UniformSpace F₁]
  {F₂ : Type w} [AddCommGroup F₂] [Module ℝ F₂] [UniformSpace F₂]

/-- Coercion from a `FrechetChart X F` to the underlying map `X → F`. -/
instance : CoeFun (FrechetChart X F) fun _ ↦ X → F :=
  ⟨fun c ↦ c.toOpenPartialHomeomorph⟩

/-- The open domain of definition of a `FrechetChart`. -/
def source (c : FrechetChart X F) : Set X := c.toOpenPartialHomeomorph.source

/-- The open image of a `FrechetChart` in the model Fréchet space `F`. -/
def target (c : FrechetChart X F) : Set F := c.toOpenPartialHomeomorph.target

/-- The local inverse `F → X` of a `FrechetChart`. -/
def symm (c : FrechetChart X F) : F → X := c.toOpenPartialHomeomorph.symm

theorem source_def (c : FrechetChart X F) : c.source = c.toOpenPartialHomeomorph.source := rfl
theorem target_def (c : FrechetChart X F) : c.target = c.toOpenPartialHomeomorph.target := rfl
theorem symm_def (c : FrechetChart X F) : c.symm = c.toOpenPartialHomeomorph.symm := rfl

@[simp] theorem coe_symm_toOpenPartialHomeomorph (c : FrechetChart X F) :
    (c.toOpenPartialHomeomorph.symm : F → X) = c.symm := rfl

theorem isOpen_source (c : FrechetChart X F) : IsOpen c.source :=
  c.toOpenPartialHomeomorph.open_source

theorem isOpen_target (c : FrechetChart X F) : IsOpen c.target :=
  c.toOpenPartialHomeomorph.open_target

@[simp] theorem map_source (c : FrechetChart X F) {x : X} (hx : x ∈ c.source) :
    c x ∈ c.target :=
  c.toOpenPartialHomeomorph.map_source hx

@[simp] theorem map_target (c : FrechetChart X F) {y : F} (hy : y ∈ c.target) :
    c.symm y ∈ c.source :=
  c.toOpenPartialHomeomorph.map_target hy

@[simp] theorem left_inv (c : FrechetChart X F) {x : X} (hx : x ∈ c.source) :
    c.symm (c x) = x :=
  c.toOpenPartialHomeomorph.left_inv hx

@[simp] theorem right_inv (c : FrechetChart X F) {y : F} (hy : y ∈ c.target) :
    c (c.symm y) = y :=
  c.toOpenPartialHomeomorph.right_inv hy

theorem continuousOn (c : FrechetChart X F) : ContinuousOn c c.source :=
  c.toOpenPartialHomeomorph.continuousOn

theorem continuousOn_symm (c : FrechetChart X F) : ContinuousOn c.symm c.target :=
  c.toOpenPartialHomeomorph.continuousOn_symm

/-- Homeomorphism between `c.source` and `c.target` induced by a Fréchet chart `c`. -/
def toHomeomorphSourceTarget (c : FrechetChart X F) : c.source ≃ₜ c.target :=
  c.toOpenPartialHomeomorph.toHomeomorphSourceTarget

/-- The overlap domain `c₁(U₁ ∩ U₂)` in `F₁` of the chart transition `c₂ ∘ c₁⁻¹`. -/
def transitionDomain (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂) : Set F₁ :=
  (c₁.toOpenPartialHomeomorph.symm.trans c₂.toOpenPartialHomeomorph).source

theorem transitionDomain_def (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂) :
    transitionDomain c₁ c₂ = c₁.target ∩ c₁.symm ⁻¹' c₂.source :=
  OpenPartialHomeomorph.trans_source _ _

theorem isOpen_transitionDomain (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂) :
    IsOpen (transitionDomain c₁ c₂) :=
  (c₁.toOpenPartialHomeomorph.symm.trans c₂.toOpenPartialHomeomorph).open_source

theorem mem_transitionDomain_of_mem {c₁ : FrechetChart X F₁} {c₂ : FrechetChart X F₂}
    {x : X} (h₁ : x ∈ c₁.source) (h₂ : x ∈ c₂.source) :
    c₁ x ∈ transitionDomain c₁ c₂ := by
  rw [transitionDomain_def]
  exact ⟨c₁.map_source h₁, by simpa [c₁.left_inv h₁] using h₂⟩

/-- The chart transition map `c₂ ∘ c₁⁻¹ : F₁ → F₂`. -/
def transitionMap (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂) : F₁ → F₂ :=
  c₂ ∘ c₁.symm

theorem transitionMap_def (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂) :
    transitionMap c₁ c₂ = c₂ ∘ c₁.symm := rfl

@[simp] theorem transitionMap_apply (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂)
    (y : F₁) : transitionMap c₁ c₂ y = c₂ (c₁.symm y) := rfl

theorem mapsTo_transitionMap (c₁ : FrechetChart X F₁) (c₂ : FrechetChart X F₂) :
    MapsTo (transitionMap c₁ c₂) (transitionDomain c₁ c₂) (transitionDomain c₂ c₁) := by
  intro y hy
  rw [transitionDomain_def] at hy ⊢
  exact ⟨c₂.map_source hy.2, by simpa [c₂.left_inv hy.2] using c₁.map_target hy.1⟩

theorem transitionMap_left_inv {c₁ : FrechetChart X F₁} {c₂ : FrechetChart X F₂}
    {y : F₁} (hy : y ∈ transitionDomain c₁ c₂) :
    transitionMap c₂ c₁ (transitionMap c₁ c₂ y) = y := by
  rw [transitionDomain_def] at hy
  simp [transitionMap_apply, c₂.left_inv hy.2, c₁.right_inv hy.1]

end FrechetChart

/-- A Fréchet chart on `X` bundled together with its local model Fréchet space `Model`. -/
structure SomeFrechetChart (X : Type u) [TopologicalSpace X] where
  /-- The local model Fréchet space `F_α`. -/
  Model : Type u
  [addCommGroup : AddCommGroup Model]
  [module : Module ℝ Model]
  [uniformSpace : UniformSpace Model]
  [isFrechetSpace : IsFrechetSpace ℝ Model]
  /-- The chart into `Model`. -/
  chart : FrechetChart X Model

attribute [local instance] SomeFrechetChart.addCommGroup SomeFrechetChart.module
  SomeFrechetChart.uniformSpace SomeFrechetChart.isFrechetSpace

/-- Embed a typed `FrechetChart X F` as a `SomeFrechetChart X`. -/
def FrechetChart.toSomeChart {X : Type u} [TopologicalSpace X] {F : Type u}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (c : FrechetChart X F) : SomeFrechetChart X :=
  ⟨F, c⟩

@[simp] theorem FrechetChart.toSomeChart_model {X : Type u} [TopologicalSpace X] {F : Type u}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (c : FrechetChart X F) : c.toSomeChart.Model = F := rfl

/-- A smooth Fréchet atlas on a topological space `X`: a covering collection of Fréchet charts
into Fréchet spaces `F_α` whose transition maps are Bastiani $C^\infty$ on chart overlaps. -/
@[ext]
structure FrechetAtlas (X : Type u) [TopologicalSpace X] where
  /-- The set of charts in the atlas. -/
  charts : Set (SomeFrechetChart X)
  /-- The chart domains cover `X`. -/
  covers : ∀ x : X, ∃ c ∈ charts, x ∈ c.chart.source
  /-- All transition maps between charts in the atlas are Bastiani smooth. -/
  smooth_transition : ∀ c₁ ∈ charts, ∀ c₂ ∈ charts,
    ContDiffBastianiSmoothOn (FrechetChart.transitionMap c₁.chart c₂.chart)
      (FrechetChart.transitionDomain c₁.chart c₂.chart)

namespace FrechetAtlas

variable {X : Type u} [TopologicalSpace X]

/-- Compatibility of a `SomeFrechetChart X` with an existing `FrechetAtlas X`: all transition maps
in both directions with charts in `𝒜` are Bastiani smooth on overlaps. -/
def IsCompatible (𝒜 : FrechetAtlas X) (c : SomeFrechetChart X) : Prop :=
  ∀ a ∈ 𝒜.charts,
    ContDiffBastianiSmoothOn (FrechetChart.transitionMap a.chart c.chart)
      (FrechetChart.transitionDomain a.chart c.chart) ∧
    ContDiffBastianiSmoothOn (FrechetChart.transitionMap c.chart a.chart)
      (FrechetChart.transitionDomain c.chart a.chart)

theorem isCompatible_def (𝒜 : FrechetAtlas X) (c : SomeFrechetChart X) :
    𝒜.IsCompatible c = ∀ a ∈ 𝒜.charts,
      ContDiffBastianiSmoothOn (FrechetChart.transitionMap a.chart c.chart)
        (FrechetChart.transitionDomain a.chart c.chart) ∧
      ContDiffBastianiSmoothOn (FrechetChart.transitionMap c.chart a.chart)
        (FrechetChart.transitionDomain c.chart a.chart) :=
  rfl

/-- Maximality of a Fréchet atlas: every chart compatible with `𝒜` already belongs to `𝒜`. -/
def IsMaximal (𝒜 : FrechetAtlas X) : Prop :=
  ∀ c : SomeFrechetChart X, 𝒜.IsCompatible c → c ∈ 𝒜.charts

theorem isMaximal_def (𝒜 : FrechetAtlas X) :
    𝒜.IsMaximal = ∀ c : SomeFrechetChart X, 𝒜.IsCompatible c → c ∈ 𝒜.charts :=
  rfl

theorem mem_isCompatible {𝒜 : FrechetAtlas X} {c : SomeFrechetChart X} (hc : c ∈ 𝒜.charts) :
    𝒜.IsCompatible c := fun a ha ↦
  ⟨𝒜.smooth_transition a ha c hc, 𝒜.smooth_transition c hc a ha⟩

/-- Any two charts compatible with the same Fréchet atlas have a smooth transition map on their
overlap. -/
theorem smooth_transition_of_isCompatible (𝒜 : FrechetAtlas X)
    {c₁ c₂ : SomeFrechetChart X} (h₁ : 𝒜.IsCompatible c₁) (h₂ : 𝒜.IsCompatible c₂) :
    ContDiffBastianiSmoothOn (FrechetChart.transitionMap c₁.chart c₂.chart)
      (FrechetChart.transitionDomain c₁.chart c₂.chart) := by
  refine ContDiffBastianiSmoothOn.of_local fun y hy ↦ ?_
  have hy' := hy
  rw [FrechetChart.transitionDomain_def] at hy'
  obtain ⟨a, ha, hxa⟩ := 𝒜.covers (c₁.chart.symm y)
  let U : Set c₁.Model := c₁.chart.target ∩ c₁.chart.symm ⁻¹' (a.chart.source ∩ c₂.chart.source)
  have hU_open : IsOpen U :=
    c₁.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (a.chart.isOpen_source.inter c₂.chart.isOpen_source)
  refine ⟨U, hU_open, ⟨hy'.1, hxa, hy'.2⟩, ?_⟩
  let D : Set c₁.Model := FrechetChart.transitionDomain c₁.chart c₂.chart ∩ U
  have hD_open : IsOpen D := (FrechetChart.isOpen_transitionDomain c₁.chart c₂.chart).inter hU_open
  have hsub₁ : D ⊆ FrechetChart.transitionDomain c₁.chart a.chart := by
    intro z hz
    rw [FrechetChart.transitionDomain_def]
    exact ⟨hz.2.1, hz.2.2.1⟩
  have hmaps : MapsTo (FrechetChart.transitionMap c₁.chart a.chart) D
      (FrechetChart.transitionDomain a.chart c₂.chart) := by
    intro z hz
    rw [FrechetChart.transitionDomain_def]
    exact ⟨a.chart.map_source hz.2.2.1,
      by simpa [FrechetChart.transitionMap_apply, a.chart.left_inv hz.2.2.1] using hz.2.2.2⟩
  have hcomp : ContDiffBastianiSmoothOn
      (FrechetChart.transitionMap a.chart c₂.chart ∘
        FrechetChart.transitionMap c₁.chart a.chart) D :=
    frechet_contDiffBastianiSmoothOn_comp (h₂ a ha).1 ((h₁ a ha).2.mono hsub₁)
      (FrechetChart.isOpen_transitionDomain a.chart c₂.chart) hD_open hmaps
  have := c₁.isFrechetSpace.isUniformAddGroup
  refine hcomp.congr hD_open fun z hz ↦ ?_
  simp [FrechetChart.transitionMap_apply, a.chart.left_inv hz.2.2.1]

/-- The unique maximal Fréchet atlas containing a given Fréchet atlas `𝒜`. -/
def maximalAtlas (𝒜 : FrechetAtlas X) : FrechetAtlas X where
  charts := {c : SomeFrechetChart X | 𝒜.IsCompatible c}
  covers x :=
    let ⟨c, hc, hx⟩ := 𝒜.covers x
    ⟨c, 𝒜.mem_isCompatible hc, hx⟩
  smooth_transition _ h₁ _ h₂ := smooth_transition_of_isCompatible 𝒜 h₁ h₂

theorem subset_maximalAtlas (𝒜 : FrechetAtlas X) :
    𝒜.charts ⊆ 𝒜.maximalAtlas.charts := fun _ hc ↦ 𝒜.mem_isCompatible hc

theorem isMaximal_maximalAtlas (𝒜 : FrechetAtlas X) : 𝒜.maximalAtlas.IsMaximal :=
  fun _ hc a ha ↦ hc a (𝒜.subset_maximalAtlas ha)

end FrechetAtlas

/-- A **Fréchet manifold** is a Hausdorff paracompact topological space `X` equipped with a maximal
atlas of compatible Fréchet charts. -/
class FrechetManifold (X : Type u) [TopologicalSpace X] where
  /-- The maximal Fréchet atlas on `X`. -/
  atlas : FrechetAtlas X
  /-- Maximality of `atlas`. -/
  isMaximal : atlas.IsMaximal
  /-- `X` is Hausdorff. -/
  t2Space : T2Space X
  /-- `X` is paracompact. -/
  paracompactSpace : ParacompactSpace X

namespace FrechetManifold

/-- Construct a `FrechetManifold` on a Hausdorff paracompact space from any generating smooth
Fréchet atlas by passing to its maximal atlas. -/
@[instance_reducible]
def ofAtlas {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (𝒜 : FrechetAtlas X) : FrechetManifold X where
  atlas := 𝒜.maximalAtlas
  isMaximal := 𝒜.isMaximal_maximalAtlas
  t2Space := inferInstance
  paracompactSpace := inferInstance

/-- Predicate asserting that a typed `FrechetChart X F` belongs to the maximal atlas of `X`. -/
def IsChartInAtlas {X : Type u} [TopologicalSpace X] [FrechetManifold X] {F : Type u}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (c : FrechetChart X F) : Prop :=
  c.toSomeChart ∈ (FrechetManifold.atlas (X := X)).charts

theorem isChartInAtlas_def {X : Type u} [TopologicalSpace X] [FrechetManifold X] {F : Type u}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (c : FrechetChart X F) :
    IsChartInAtlas c = (c.toSomeChart ∈ (FrechetManifold.atlas (X := X)).charts) := rfl

theorem covers {X : Type u} [TopologicalSpace X] [FrechetManifold X] (x : X) :
    ∃ c ∈ (FrechetManifold.atlas (X := X)).charts, x ∈ c.chart.source :=
  (FrechetManifold.atlas (X := X)).covers x

theorem smooth_transition {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {c₁ c₂ : SomeFrechetChart X}
    (h₁ : c₁ ∈ (FrechetManifold.atlas (X := X)).charts)
    (h₂ : c₂ ∈ (FrechetManifold.atlas (X := X)).charts) :
    ContDiffBastianiSmoothOn (FrechetChart.transitionMap c₁.chart c₂.chart)
      (FrechetChart.transitionDomain c₁.chart c₂.chart) :=
  (FrechetManifold.atlas (X := X)).smooth_transition c₁ h₁ c₂ h₂

end FrechetManifold

/-- A Fréchet manifold `X` is **modelled on** a fixed Fréchet space `F` if every point of `X` is
covered by a chart in the maximal atlas with target space `F`. -/
class IsModelledOn (X : Type u) [TopologicalSpace X] [FrechetManifold X]
    (F : Type u) [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F] : Prop where
  /-- Every point admits a chart in the maximal atlas into `F`. -/
  exists_chart : ∀ x : X, ∃ c : FrechetChart X F, x ∈ c.source ∧ FrechetManifold.IsChartInAtlas c

/-- The global identity chart on a Fréchet space `F`. -/
def frechetChartSelf (F : Type u) [AddCommGroup F] [Module ℝ F] [UniformSpace F] :
    FrechetChart F F where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl F

@[simp] theorem frechetChartSelf_apply {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (x : F) : frechetChartSelf F x = x := rfl

@[simp] theorem frechetChartSelf_symm_apply {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (x : F) : (frechetChartSelf F).symm x = x := rfl

@[simp] theorem frechetChartSelf_source {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] : (frechetChartSelf F).source = Set.univ := rfl

@[simp] theorem frechetChartSelf_target {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] : (frechetChartSelf F).target = Set.univ := rfl

/-- Generating Fréchet atlas on a Fréchet space `F` given by the global identity chart. -/
def frechetAtlasSelf (F : Type u) [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [hF : IsFrechetSpace ℝ F] : FrechetAtlas F where
  charts := {(frechetChartSelf F).toSomeChart}
  covers x := ⟨(frechetChartSelf F).toSomeChart, mem_singleton _, mem_univ x⟩
  smooth_transition c₁ h₁ c₂ h₂ := by
    rw [mem_singleton_iff] at h₁ h₂
    subst h₁; subst h₂
    dsimp only [FrechetChart.toSomeChart]
    have : IsUniformAddGroup F := hF.isUniformAddGroup
    have : T2Space F := hF.t2Space
    exact (contDiffBastianiSmoothOn_id (F := F) _).congr
      (FrechetChart.isOpen_transitionDomain (frechetChartSelf F) (frechetChartSelf F))
      (fun _ _ ↦ rfl)

/-- Canonical `FrechetManifold` structure on any real Fréchet space `F`. -/
instance frechetManifoldOfFrechetSpace (F : Type u) [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] : FrechetManifold F :=
  have : T2Space F := hF.t2Space
  have : ParacompactSpace F := paracompactSpace_of_isFrechetSpace F
  FrechetManifold.ofAtlas (frechetAtlasSelf F)

/-- Every real Fréchet space `F` is modelled on itself. -/
instance isModelledOn_self (F : Type u) [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] : IsModelledOn F F where
  exists_chart x := ⟨frechetChartSelf F, mem_univ x,
    FrechetAtlas.subset_maximalAtlas _ (mem_singleton _)⟩

/-- The canonical chart on a nonempty open subset `Ω : Opens F` induced by subtype inclusion. -/
noncomputable def opensFrechetChart {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (Ω : Opens F) (hΩ : Nonempty Ω) : FrechetChart Ω F where
  toOpenPartialHomeomorph := Ω.openPartialHomeomorphSubtypeCoe hΩ

@[simp] theorem opensFrechetChart_apply {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (Ω : Opens F) (hΩ : Nonempty Ω) (x : Ω) :
    opensFrechetChart Ω hΩ x = x.1 := rfl

@[simp] theorem opensFrechetChart_source {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (Ω : Opens F) (hΩ : Nonempty Ω) :
    (opensFrechetChart Ω hΩ).source = Set.univ := rfl

@[simp] theorem opensFrechetChart_target {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (Ω : Opens F) (hΩ : Nonempty Ω) :
    (opensFrechetChart Ω hΩ).target = Ω :=
  Ω.openPartialHomeomorphSubtypeCoe_target hΩ

@[simp] theorem opensFrechetChart_symm_apply {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (Ω : Opens F) (hΩ : Nonempty Ω) {y : F} (hy : y ∈ Ω) :
    (opensFrechetChart Ω hΩ).symm y = ⟨y, hy⟩ := by
  have hy' : y ∈ (opensFrechetChart Ω hΩ).target := by simpa using hy
  apply Subtype.ext
  exact (opensFrechetChart Ω hΩ).right_inv hy'

/-- Generating Fréchet atlas on any open subset `Ω : Opens F` of a Fréchet space `F`. -/
noncomputable def opensFrechetAtlas {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [hF : IsFrechetSpace ℝ F] (Ω : Opens F) : FrechetAtlas Ω where
  charts := { c : SomeFrechetChart Ω | ∃ h : Nonempty Ω, c = (opensFrechetChart Ω h).toSomeChart }
  covers x := ⟨(opensFrechetChart Ω ⟨x⟩).toSomeChart, ⟨⟨x⟩, rfl⟩, mem_univ x⟩
  smooth_transition c₁ h₁ c₂ h₂ := by
    rcases h₁ with ⟨h, rfl⟩
    rcases h₂ with ⟨_, rfl⟩
    dsimp only [FrechetChart.toSomeChart]
    have heq : Set.EqOn
        (FrechetChart.transitionMap (opensFrechetChart Ω h) (opensFrechetChart Ω h))
        id (FrechetChart.transitionDomain (opensFrechetChart Ω h) (opensFrechetChart Ω h)) := by
      intro y hy
      rw [FrechetChart.transitionDomain_def, opensFrechetChart_target] at hy
      simp [FrechetChart.transitionMap_apply, opensFrechetChart_symm_apply Ω h hy.1]
    have : IsUniformAddGroup F := hF.isUniformAddGroup
    have : T2Space F := hF.t2Space
    exact (contDiffBastianiSmoothOn_id (F := F)
      (FrechetChart.transitionDomain (opensFrechetChart Ω h) (opensFrechetChart Ω h))).congr
      (FrechetChart.isOpen_transitionDomain (opensFrechetChart Ω h) (opensFrechetChart Ω h)) heq

/-- Every open subset `Ω : Opens F` of a real Fréchet space `F` inherits a `FrechetManifold`
structure. -/
@[instance_reducible]
noncomputable def opensFrechetManifold {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] (Ω : Opens F) : FrechetManifold Ω :=
  have : T2Space F := hF.t2Space
  have : ParacompactSpace Ω := paracompactSpace_opens_of_isFrechetSpace Ω
  FrechetManifold.ofAtlas (opensFrechetAtlas Ω)

/-- Every open subset `Ω : Opens F` is modelled on `F` under `opensFrechetManifold Ω`. -/
theorem opens_isModelledOn {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsFrechetSpace ℝ F] (Ω : Opens F) :
    @IsModelledOn Ω _ (opensFrechetManifold Ω) F _ _ _ _ := by
  let _ : FrechetManifold Ω := opensFrechetManifold Ω
  refine ⟨fun x ↦ ?_⟩
  have h : Nonempty Ω := ⟨x⟩
  exact ⟨opensFrechetChart Ω h, mem_univ x, FrechetAtlas.subset_maximalAtlas _ ⟨h, rfl⟩⟩

end FrechetCharts

/-! ### Section 1.5(2), (4), (5): Smooth maps, section spaces, and affine diffeomorphisms -/

section SmoothMapsBundlesDiffeos

attribute [local instance] SomeFrechetChart.addCommGroup SomeFrechetChart.module
  SomeFrechetChart.uniformSpace SomeFrechetChart.isFrechetSpace

/-- A map `f : X → Y` between Fréchet manifolds is **Bastiani smooth** (`IsBastianiSmoothMap`)
if around every `x : X` there exist atlas charts covering `x` and `f x` in which `f` has a
`ContDiffBastianiSmoothOn` local representative on an open neighborhood. -/
def IsBastianiSmoothMap {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] (f : X → Y) : Prop :=
  ∀ x : X, ∃ cX ∈ (FrechetManifold.atlas (X := X)).charts,
    ∃ cY ∈ (FrechetManifold.atlas (X := Y)).charts,
      x ∈ cX.chart.source ∧ f x ∈ cY.chart.source ∧
        ∃ U : Set cX.Model, IsOpen U ∧ cX.chart x ∈ U ∧ U ⊆ cX.chart.target ∧
          MapsTo (f ∘ cX.chart.symm) U cY.chart.source ∧
          ContDiffBastianiSmoothOn (cY.chart ∘ f ∘ cX.chart.symm) U

theorem isBastianiSmoothMap_def {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] (f : X → Y) :
    IsBastianiSmoothMap f = (∀ x : X, ∃ cX ∈ (FrechetManifold.atlas (X := X)).charts,
      ∃ cY ∈ (FrechetManifold.atlas (X := Y)).charts,
        x ∈ cX.chart.source ∧ f x ∈ cY.chart.source ∧
          ∃ U : Set cX.Model, IsOpen U ∧ cX.chart x ∈ U ∧ U ⊆ cX.chart.target ∧
            MapsTo (f ∘ cX.chart.symm) U cY.chart.source ∧
            ContDiffBastianiSmoothOn (cY.chart ∘ f ∘ cX.chart.symm) U) := rfl

/-- Every Bastiani smooth map between Fréchet manifolds is continuous. -/
theorem IsBastianiSmoothMap.continuous {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] {f : X → Y}
    (hf : IsBastianiSmoothMap f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨cX, _, cY, _, hx, _, U, hUo, hcxU, hUtgt, hmaps, hsm⟩ := hf x
  have hcont_rep : ContinuousOn (cY.chart ∘ f ∘ cX.chart.symm) U := by
    have := cX.isFrechetSpace.isUniformAddGroup
    have := cY.isFrechetSpace.isUniformAddGroup
    have := cY.isFrechetSpace.t2Space
    exact hsm.continuousOn hUo
  let V : Set X := cX.chart.source ∩ cX.chart ⁻¹' U
  have hVo : IsOpen V := cX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage hUo
  have hxV : x ∈ V := ⟨hx, hcxU⟩
  have hcomp : ContinuousOn (cY.chart.symm ∘ (cY.chart ∘ f ∘ cX.chart.symm) ∘ cX.chart) V :=
    cY.chart.continuousOn_symm.comp
      (hcont_rep.comp (cX.chart.continuousOn.mono inter_subset_left) fun _ hz ↦ hz.2)
      fun _ hz ↦ cY.chart.map_source (hmaps hz.2)
  have hfV : ContinuousOn f V := hcomp.congr fun z hz ↦ by
    have hz1 : z ∈ cX.chart.source := hz.1
    have hfz : f z ∈ cY.chart.source := by
      have hm := hmaps hz.2
      dsimp only [Function.comp_def] at hm
      rwa [cX.chart.left_inv hz1] at hm
    dsimp only [Function.comp_def]
    rw [cX.chart.left_inv hz1, cY.chart.left_inv hfz]
  exact hfV.continuousAt (hVo.mem_nhds hxV)

/-- A map `f : X → Y` between Fréchet manifolds is Bastiani smooth iff `f` is continuous and all
of its chart representatives `cY ∘ f ∘ cX⁻¹` are `ContDiffBastianiSmoothOn` on chart overlaps. -/
theorem isBastianiSmoothMap_iff_charts {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] (f : X → Y) :
    IsBastianiSmoothMap f ↔
      Continuous f ∧
        ∀ cX ∈ (FrechetManifold.atlas (X := X)).charts,
          ∀ cY ∈ (FrechetManifold.atlas (X := Y)).charts,
            ContDiffBastianiSmoothOn (cY.chart ∘ f ∘ cX.chart.symm)
              (cX.chart.target ∩ cX.chart.symm ⁻¹' (f ⁻¹' cY.chart.source)) := by
  constructor
  · intro hf
    refine ⟨hf.continuous, fun cX hcX cY hcY ↦ ?_⟩
    have hD_open : IsOpen (cX.chart.target ∩ cX.chart.symm ⁻¹' (f ⁻¹' cY.chart.source)) :=
      cX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
        (cY.chart.isOpen_source.preimage hf.continuous)
    refine ContDiffBastianiSmoothOn.of_local fun y hy ↦ ?_
    obtain ⟨aX, haX, aY, haY, hxaX, hfxaY, U, hUo, haxU, hUtgt, hmaps, hsm⟩ := hf (cX.chart.symm y)
    let W₁ : Set cX.Model :=
      cX.chart.target ∩ cX.chart.symm ⁻¹' (aX.chart.source ∩ aX.chart ⁻¹' U)
    have hW₁_open : IsOpen W₁ :=
      cX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
        (aX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage hUo)
    have hyW₁ : y ∈ W₁ := ⟨hy.1, hxaX, by simpa [cX.chart.right_inv hy.1] using haxU⟩
    let D : Set cX.Model :=
      (cX.chart.target ∩ cX.chart.symm ⁻¹' (f ⁻¹' cY.chart.source)) ∩ W₁
    have hD : IsOpen D := hD_open.inter hW₁_open
    have hD_aX : D ⊆ FrechetChart.transitionDomain cX.chart aX.chart := fun z hz ↦ by
      rw [FrechetChart.transitionDomain_def]; exact ⟨hz.2.1, hz.2.2.1⟩
    have hmaps_U : MapsTo (FrechetChart.transitionMap cX.chart aX.chart) D U := fun z hz ↦
      hz.2.2.2
    have hmaps_aY : MapsTo (aY.chart ∘ f ∘ aX.chart.symm)
        (FrechetChart.transitionMap cX.chart aX.chart '' D)
        (FrechetChart.transitionDomain aY.chart cY.chart) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [FrechetChart.transitionDomain_def]
      have hfz : f (cX.chart.symm z) ∈ cY.chart.source := hz.1.2
      have hfz_aY : f (aX.chart.symm (aX.chart (cX.chart.symm z))) ∈ aY.chart.source := by
        have hm := hmaps hz.2.2.2
        dsimp only [Function.comp_def] at hm ⊢
        simpa [aX.chart.left_inv hz.2.2.1] using hm
      have hfz_aY' : f (cX.chart.symm z) ∈ aY.chart.source := by
        rwa [aX.chart.left_inv hz.2.2.1] at hfz_aY
      refine ⟨?_, ?_⟩
      · dsimp only [Function.comp_def]
        rw [FrechetChart.transitionMap_apply, aX.chart.left_inv hz.2.2.1]
        exact aY.chart.map_source hfz_aY'
      · dsimp only [Function.comp_def]
        rw [FrechetChart.transitionMap_apply, mem_preimage]
        simp only [aX.chart.left_inv hz.2.2.1, aY.chart.left_inv hfz_aY']
        exact hfz
    have h1 : ContDiffBastianiSmoothOn
        ((aY.chart ∘ f ∘ aX.chart.symm) ∘ FrechetChart.transitionMap cX.chart aX.chart) D :=
      frechet_contDiffBastianiSmoothOn_comp hsm
        ((FrechetManifold.smooth_transition hcX haX).mono hD_aX) hUo hD hmaps_U
    have hmaps_aY' : MapsTo ((aY.chart ∘ f ∘ aX.chart.symm) ∘
        FrechetChart.transitionMap cX.chart aX.chart) D
        (FrechetChart.transitionDomain aY.chart cY.chart) := fun z hz ↦
      hmaps_aY (mem_image_of_mem _ hz)
    have h2 : ContDiffBastianiSmoothOn
        (FrechetChart.transitionMap aY.chart cY.chart ∘
          ((aY.chart ∘ f ∘ aX.chart.symm) ∘ FrechetChart.transitionMap cX.chart aX.chart)) D :=
      frechet_contDiffBastianiSmoothOn_comp (FrechetManifold.smooth_transition haY hcY) h1
        (FrechetChart.isOpen_transitionDomain _ _) hD hmaps_aY'
    have := cX.isFrechetSpace.isUniformAddGroup
    refine ⟨W₁, hW₁_open, hyW₁, h2.congr hD fun z hz ↦ ?_⟩
    have hfaY : f (cX.chart.symm z) ∈ aY.chart.source := by
      have hm := hmaps hz.2.2.2
      dsimp only [Function.comp_def] at hm
      simpa [aX.chart.left_inv hz.2.2.1] using hm
    simp [FrechetChart.transitionMap_apply, aX.chart.left_inv hz.2.2.1, aY.chart.left_inv hfaY]
  · rintro ⟨hfcont, hall⟩ x
    obtain ⟨cX, hcX, hx⟩ := FrechetManifold.covers x
    obtain ⟨cY, hcY, hfx⟩ := FrechetManifold.covers (f x)
    let U : Set cX.Model := cX.chart.target ∩ cX.chart.symm ⁻¹' (f ⁻¹' cY.chart.source)
    have hUo : IsOpen U :=
      cX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
        (cY.chart.isOpen_source.preimage hfcont)
    refine ⟨cX, hcX, cY, hcY, hx, hfx, U, hUo, ⟨cX.chart.map_source hx, by
      simpa [cX.chart.left_inv hx] using hfx⟩, inter_subset_left,
      fun _ hy ↦ hy.2, hall cX hcX cY hcY⟩

/-- The identity map on any Fréchet manifold is Bastiani smooth. -/
theorem isBastianiSmoothMap_id {X : Type u} [TopologicalSpace X] [FrechetManifold X] :
    IsBastianiSmoothMap (id : X → X) := by
  rw [isBastianiSmoothMap_iff_charts]
  refine ⟨continuous_id, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  exact FrechetManifold.smooth_transition hc₁ hc₂

/-- Composition of Bastiani smooth maps between Fréchet manifolds is Bastiani smooth. -/
theorem IsBastianiSmoothMap.comp {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y]
    {Z : Type w} [TopologicalSpace Z] [FrechetManifold Z]
    {g : Y → Z} {f : X → Y} (hg : IsBastianiSmoothMap g) (hf : IsBastianiSmoothMap f) :
    IsBastianiSmoothMap (g ∘ f) := by
  rw [isBastianiSmoothMap_iff_charts]
  refine ⟨hg.continuous.comp hf.continuous, fun cX hcX cZ hcZ ↦ ?_⟩
  have hD_open : IsOpen (cX.chart.target ∩ cX.chart.symm ⁻¹' ((g ∘ f) ⁻¹' cZ.chart.source)) :=
    cX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (cZ.chart.isOpen_source.preimage (hg.continuous.comp hf.continuous))
  refine ContDiffBastianiSmoothOn.of_local fun y hy ↦ ?_
  obtain ⟨cY, hcY, hfcY⟩ := FrechetManifold.covers (f (cX.chart.symm y))
  let W : Set cX.Model := cX.chart.target ∩ cX.chart.symm ⁻¹' (f ⁻¹' cY.chart.source)
  have hWo : IsOpen W :=
    cX.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (cY.chart.isOpen_source.preimage hf.continuous)
  have hyW : y ∈ W := ⟨hy.1, hfcY⟩
  let D : Set cX.Model :=
    (cX.chart.target ∩ cX.chart.symm ⁻¹' ((g ∘ f) ⁻¹' cZ.chart.source)) ∩ W
  have hD : IsOpen D := hD_open.inter hWo
  have hf_sm := ((isBastianiSmoothMap_iff_charts f).1 hf).2 cX hcX cY hcY
  have hg_sm := ((isBastianiSmoothMap_iff_charts g).1 hg).2 cY hcY cZ hcZ
  have hmaps : MapsTo (cY.chart ∘ f ∘ cX.chart.symm) D
      (cY.chart.target ∩ cY.chart.symm ⁻¹' (g ⁻¹' cZ.chart.source)) := fun z hz ↦ by
    have hfz : f (cX.chart.symm z) ∈ cY.chart.source := hz.2.2
    exact ⟨cY.chart.map_source hfz, by simpa [cY.chart.left_inv hfz] using hz.1.2⟩
  have hV_open : IsOpen (cY.chart.target ∩ cY.chart.symm ⁻¹' (g ⁻¹' cZ.chart.source)) :=
    cY.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (cZ.chart.isOpen_source.preimage hg.continuous)
  have hcomp := frechet_contDiffBastianiSmoothOn_comp hg_sm (hf_sm.mono inter_subset_right)
    hV_open hD hmaps
  have := cX.isFrechetSpace.isUniformAddGroup
  refine ⟨W, hWo, hyW, hcomp.congr hD fun z hz ↦ ?_⟩
  simp [Function.comp_def, cY.chart.left_inv hz.2.2]

/-- A map `f : F → G` between Fréchet spaces is Bastiani smooth as a manifold map iff it is
`ContDiffBastianiSmoothOn f Set.univ`. -/
theorem isBastianiSmoothMap_iff_contDiffBastianiSmoothOn {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] {G : Type v} [AddCommGroup G] [Module ℝ G]
    [UniformSpace G] [hG : IsFrechetSpace ℝ G] (f : F → G) :
    IsBastianiSmoothMap f ↔ ContDiffBastianiSmoothOn f Set.univ := by
  constructor
  · intro hf
    have hcF : (frechetChartSelf F).toSomeChart ∈ (FrechetManifold.atlas (X := F)).charts :=
      FrechetAtlas.subset_maximalAtlas _ (mem_singleton _)
    have hcG : (frechetChartSelf G).toSomeChart ∈ (FrechetManifold.atlas (X := G)).charts :=
      FrechetAtlas.subset_maximalAtlas _ (mem_singleton _)
    have hrep := ((isBastianiSmoothMap_iff_charts f).1 hf).2 _ hcF _ hcG
    have hdom : (frechetChartSelf F).toSomeChart.chart.target ∩
        (frechetChartSelf F).toSomeChart.chart.symm ⁻¹'
          (f ⁻¹' (frechetChartSelf G).toSomeChart.chart.source) = Set.univ := by
      change (frechetChartSelf F).target ∩ (frechetChartSelf F).symm ⁻¹'
          (f ⁻¹' (frechetChartSelf G).source) = Set.univ
      ext y
      simp
    have hfun : (frechetChartSelf G).toSomeChart.chart ∘ f ∘
        (frechetChartSelf F).toSomeChart.chart.symm = f := by
      ext y; rfl
    rwa [hdom, hfun] at hrep
  · intro hf x
    have hcF : (frechetChartSelf F).toSomeChart ∈ (FrechetManifold.atlas (X := F)).charts :=
      FrechetAtlas.subset_maximalAtlas _ (mem_singleton _)
    have hcG : (frechetChartSelf G).toSomeChart ∈ (FrechetManifold.atlas (X := G)).charts :=
      FrechetAtlas.subset_maximalAtlas _ (mem_singleton _)
    have hfun : (frechetChartSelf G).toSomeChart.chart ∘ f ∘
        (frechetChartSelf F).toSomeChart.chart.symm = f := by
      ext y; rfl
    refine ⟨_, hcF, _, hcG, mem_univ x, mem_univ (f x), Set.univ, isOpen_univ, mem_univ _,
      subset_rfl, mapsTo_univ _ _, ?_⟩
    rwa [hfun]

/-- Trivial vector bundle `X × F` with Fréchet fiber `F` over a base `X`. -/
abbrev TrivialFrechetBundle (X : Type u) (F : Type v) : Type (max u v) := X × F

/-- Bundle projection `TrivialFrechetBundle X F → X`. -/
def TrivialFrechetBundle.proj {X : Type u} {F : Type v} :
    TrivialFrechetBundle X F → X := Prod.fst

/-- Product chart on `TrivialFrechetBundle Ω F` induced by `opensFrechetChart Ω h` and
`frechetChartSelf F`. -/
noncomputable def trivialFrechetBundleChart {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (Ω : Opens E) (h : Nonempty Ω) :
    FrechetChart (TrivialFrechetBundle Ω F) (E × F) where
  toOpenPartialHomeomorph :=
    (opensFrechetChart Ω h).toOpenPartialHomeomorph.prod
      (frechetChartSelf F).toOpenPartialHomeomorph

/-- Generating atlas on `TrivialFrechetBundle Ω F = Ω × F` for an open subset `Ω : Opens E` of
a Fréchet space `E` and a Fréchet space `F`. -/
noncomputable def trivialFrechetBundleOpensAtlas {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    (Ω : Opens E) : FrechetAtlas (TrivialFrechetBundle Ω F) where
  charts := { c : SomeFrechetChart (TrivialFrechetBundle Ω F) |
    ∃ h : Nonempty Ω,
      let _ : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
      c = (trivialFrechetBundleChart (F := F) Ω h).toSomeChart }
  covers z :=
    have _ : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
    ⟨(trivialFrechetBundleChart (F := F) Ω ⟨z.1⟩).toSomeChart, ⟨⟨z.1⟩, rfl⟩,
      ⟨mem_univ z.1, mem_univ z.2⟩⟩
  smooth_transition c₁ h₁ c₂ h₂ := by
    rcases h₁ with ⟨h, rfl⟩
    rcases h₂ with ⟨_, rfl⟩
    dsimp only [FrechetChart.toSomeChart]
    have : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
    have heq : Set.EqOn
        (FrechetChart.transitionMap
          (trivialFrechetBundleChart (F := F) Ω h) (trivialFrechetBundleChart (F := F) Ω h))
        id (FrechetChart.transitionDomain
          (trivialFrechetBundleChart (F := F) Ω h) (trivialFrechetBundleChart (F := F) Ω h)) := by
      intro q hq
      rw [FrechetChart.transitionDomain_def] at hq
      have hq1 : q.1 ∈ (Ω : Set E) := by
        have hq' : q ∈ (trivialFrechetBundleChart (F := F) Ω h).target := hq.1
        simp only [trivialFrechetBundleChart, FrechetChart.target_def,
          OpenPartialHomeomorph.prod_target, mem_prod] at hq'
        rw [← FrechetChart.target_def, opensFrechetChart_target] at hq'
        exact hq'.1
      ext
      · simp [FrechetChart.transitionMap_apply, trivialFrechetBundleChart,
          FrechetChart.symm_def, opensFrechetChart_symm_apply Ω h hq1]
      · rfl
    have := ‹IsFrechetSpace ℝ (E × F)›.isUniformAddGroup
    have := ‹IsFrechetSpace ℝ (E × F)›.t2Space
    exact (contDiffBastianiSmoothOn_id (F := E × F)
      (FrechetChart.transitionDomain (trivialFrechetBundleChart (F := F) Ω h)
        (trivialFrechetBundleChart (F := F) Ω h))).congr
      (FrechetChart.isOpen_transitionDomain (trivialFrechetBundleChart (F := F) Ω h)
        (trivialFrechetBundleChart (F := F) Ω h)) heq

/-- Canonical `FrechetManifold` structure on `TrivialFrechetBundle Ω F = Ω × F` for any open
subset `Ω : Opens E` of a Fréchet space `E` and any Fréchet space `F`. -/
@[instance_reducible]
noncomputable def trivialFrechetBundle_frechetManifold {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    (Ω : Opens E) : FrechetManifold (TrivialFrechetBundle Ω F) :=
  have := hE.isCompletelyMetrizableSpace
  have := hF.isCompletelyMetrizableSpace
  have : PseudoMetrizableSpace E :=
    (inferInstance : TopologicalSpace.MetrizableSpace E).toPseudoMetrizableSpace
  have : PseudoMetrizableSpace F :=
    (inferInstance : TopologicalSpace.MetrizableSpace F).toPseudoMetrizableSpace
  have : PseudoMetrizableSpace (↥Ω) := PseudoMetrizableSpace.subtype (Ω : Set E)
  have : PseudoMetrizableSpace (TrivialFrechetBundle Ω F) := pseudoMetrizableSpace_prod
  have := hE.t2Space
  have := hF.t2Space
  have : ParacompactSpace (TrivialFrechetBundle Ω F) := by
    let _ : PseudoMetricSpace (TrivialFrechetBundle Ω F) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (TrivialFrechetBundle Ω F)
    exact Metric.instParacompactSpace
  FrechetManifold.ofAtlas (trivialFrechetBundleOpensAtlas Ω)

/-- Space of smooth sections of the trivial bundle `Ω × F` over an open subset `Ω ⊆ ℝⁿ`,
identified with `SmoothMap Ω F`. -/
abbrev SmoothFrechetSection {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (F : Type u)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type u :=
  SmoothMap Ω F

/-- `SmoothFrechetSection Ω F = SmoothMap Ω F` is a real Fréchet space whenever `F` is a real
Banach space (in particular `F = EuclideanSpace ℝ (Fin r)`). -/
theorem isFrechetSpace_smoothFrechetSection {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    IsFrechetSpace ℝ (SmoothFrechetSection Ω F) :=
  inferInstance

/-- `SmoothFrechetSection Ω F = SmoothMap Ω F` carries a canonical `FrechetManifold` structure. -/
@[instance_reducible]
noncomputable def frechetManifold_smoothFrechetSection {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (F : Type u)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    FrechetManifold (SmoothFrechetSection Ω F) :=
  frechetManifoldOfFrechetSpace (SmoothFrechetSection Ω F)

/-- Canonical `FrechetManifold` structure on `SmoothMap Ω (EuclideanSpace ℝ (Fin r))`. -/
@[instance_reducible]
noncomputable def smoothMap_euclidean_frechetManifold (n r : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    FrechetManifold (SmoothMap Ω (EuclideanSpace ℝ (Fin r))) :=
  frechetManifoldOfFrechetSpace _

/-- Every smooth section `f : SmoothFrechetSection Ω F` defines a Bastiani smooth map
`x ↦ (x, f x)` from `Ω` into `TrivialFrechetBundle Ω F`. -/
theorem smoothFrechetSection_section_isBastianiSmoothMap {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (F : Type u)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : SmoothFrechetSection Ω F) :
    @IsBastianiSmoothMap (↥Ω) _
      (@opensFrechetManifold (EuclideanSpace ℝ (Fin n)) _ _ _ IsFrechetSpace.of_normed Ω)
      (TrivialFrechetBundle (↥Ω) F) _
      (@trivialFrechetBundle_frechetManifold (EuclideanSpace ℝ (Fin n)) F _ _ _
        IsFrechetSpace.of_normed _ _ _ IsFrechetSpace.of_normed Ω)
      (fun x : Ω ↦ (x, f x)) := by
  have : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin n)) := IsFrechetSpace.of_normed
  have : IsFrechetSpace ℝ F := IsFrechetSpace.of_normed
  have : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin n) × F) := IsFrechetSpace.prod
  let _ : FrechetManifold Ω := opensFrechetManifold Ω
  let _ : FrechetManifold (TrivialFrechetBundle Ω F) := trivialFrechetBundle_frechetManifold Ω
  intro x
  have hne : Nonempty Ω := ⟨x⟩
  let cX := opensFrechetChart Ω hne
  let cY := trivialFrechetBundleChart (F := F) Ω hne
  have hcX : cX.toSomeChart ∈ (FrechetManifold.atlas (X := Ω)).charts :=
    FrechetAtlas.subset_maximalAtlas _ ⟨hne, rfl⟩
  have hcY : cY.toSomeChart ∈ (FrechetManifold.atlas (X := TrivialFrechetBundle Ω F)).charts :=
    FrechetAtlas.subset_maximalAtlas _ ⟨hne, rfl⟩
  refine ⟨cX.toSomeChart, hcX, cY.toSomeChart, hcY, mem_univ x,
    ⟨mem_univ x, mem_univ (f x)⟩, (Ω : Set (EuclideanSpace ℝ (Fin n))), Ω.isOpen, x.2,
    by change (Ω : Set _) ⊆ cX.target; rw [opensFrechetChart_target],
    fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩, ?_⟩
  have hrep : Set.EqOn
      (cY.toSomeChart.chart ∘ (fun y : Ω ↦ (y, f y)) ∘ cX.toSomeChart.chart.symm)
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, f.extend z))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro z hz
    dsimp only [Function.comp_def, FrechetChart.toSomeChart, cY, trivialFrechetBundleChart, cX]
    change ((opensFrechetChart Ω hne ((opensFrechetChart Ω hne).symm z)),
      (frechetChartSelf F (f ((opensFrechetChart Ω hne).symm z)))) =
      (z, f.extend z)
    rw [opensFrechetChart_symm_apply Ω hne hz]
    simp [f.extend_apply_of_mem hz]
  have hf_bast : ContDiffBastianiSmoothOn f.extend Ω :=
    f.contDiffOn_extend.contDiffBastianiSmoothOn Ω.isOpen
  have hid : ContDiffBastianiSmoothOn (id : EuclideanSpace ℝ (Fin n) → _) Ω :=
    contDiffBastianiSmoothOn_id _
  exact (hid.prodMk hf_bast Ω.isOpen).congr Ω.isOpen hrep

/-- A map `f : X → Y` between Fréchet manifolds is a **Bastiani diffeomorphism**
(`IsBastianiDiffeomorph`) if it has a two-sided inverse `g : Y → X` such that both `f` and `g`
are Bastiani smooth. -/
def IsBastianiDiffeomorph {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] (f : X → Y) : Prop :=
  ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    IsBastianiSmoothMap f ∧ IsBastianiSmoothMap g

theorem isBastianiDiffeomorph_def {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] (f : X → Y) :
    IsBastianiDiffeomorph f = (∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      IsBastianiSmoothMap f ∧ IsBastianiSmoothMap g) := rfl

theorem isBastianiDiffeomorph_iff {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {Y : Type v} [TopologicalSpace Y] [FrechetManifold Y] (f : X → Y) :
    IsBastianiDiffeomorph f ↔
      ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        IsBastianiSmoothMap f ∧ IsBastianiSmoothMap g := Iff.rfl

/-- An affine map `v ↦ A v + b` induced by a continuous linear isomorphism `A : F ≃L[ℝ] G`
between Fréchet spaces has directional derivative `A w` everywhere. -/
theorem frechet_affine_hasDirectionalDerivAt {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] {G : Type v} [AddCommGroup G] [Module ℝ G] [UniformSpace G]
    [hG : IsFrechetSpace ℝ G] (A : F ≃L[ℝ] G) (b : G) (v w : F) :
    HasDirectionalDerivAt (fun x ↦ A x + b) (A w) v w := by
  have := hG.isUniformAddGroup
  simpa using (A.toContinuousLinearMap.hasDirectionalDerivAt v w).add
    (hasDirectionalDerivAt_const b v w)

/-- Directional derivative of `v ↦ A v + b` is `A w` everywhere. -/
@[simp]
theorem frechet_affine_directionalDeriv {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] {G : Type v} [AddCommGroup G] [Module ℝ G] [UniformSpace G]
    [hG : IsFrechetSpace ℝ G] (A : F ≃L[ℝ] G) (b : G) (v w : F) :
    directionalDeriv (fun x ↦ A x + b) v w = A w :=
  have := hG.t2Space
  (frechet_affine_hasDirectionalDerivAt A b v w).directionalDeriv_eq

/-- Every continuous affine isomorphism `v ↦ A v + b` between Fréchet spaces is Bastiani $C^\infty$
on `Set.univ`. -/
theorem frechet_affine_contDiffBastianiSmoothOn {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] {G : Type v} [AddCommGroup G] [Module ℝ G]
    [UniformSpace G] [hG : IsFrechetSpace ℝ G] (A : F ≃L[ℝ] G) (b : G) :
    ContDiffBastianiSmoothOn (fun v ↦ A v + b) Set.univ :=
  have := hF.isUniformAddGroup
  have := hG.isUniformAddGroup
  have := hG.t2Space
  (A.toContinuousLinearMap.contDiffBastianiSmoothOn Set.univ).add
    (contDiffBastianiSmoothOn_const b Set.univ) isOpen_univ

/-- **Affine diffeomorphism property on Fréchet spaces**: for any continuous linear isomorphism
`A : F ≃L[ℝ] G` between real Fréchet spaces and shift `b : G`, the affine map `Φ(v) := A v + b`
is a Bastiani `C^∞` diffeomorphism (`IsBastianiDiffeomorph Φ`) with Bastiani `C^∞` inverse
`Ψ(w) := A.symm (w - b)` and directional derivative `A` everywhere. -/
theorem frechet_affine_diffeomorphism {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] {G : Type v} [AddCommGroup G] [Module ℝ G]
    [UniformSpace G] [hG : IsFrechetSpace ℝ G] (A : F ≃L[ℝ] G) (b : G) :
    IsBastianiDiffeomorph (fun v ↦ A v + b) ∧
      ContDiffBastianiSmoothOn (fun v ↦ A v + b) Set.univ ∧
      ContDiffBastianiSmoothOn (fun w ↦ A.symm (w - b)) Set.univ ∧
      (∀ v w : F, directionalDeriv (fun x ↦ A x + b) v w = A w) := by
  let Φ : F → G := fun v ↦ A v + b
  let Ψ : G → F := fun w ↦ A.symm (w - b)
  have hΦ : ContDiffBastianiSmoothOn Φ Set.univ := frechet_affine_contDiffBastianiSmoothOn A b
  have hΨ_eq : Ψ = fun w ↦ A.symm w + (-A.symm b) := funext fun w ↦ by
    simp [Ψ, sub_eq_add_neg]
  have hΨ : ContDiffBastianiSmoothOn Ψ Set.univ := by
    rw [hΨ_eq]; exact frechet_affine_contDiffBastianiSmoothOn A.symm (-A.symm b)
  refine ⟨⟨Ψ, fun v ↦ ?_, fun w ↦ ?_, ?_, ?_⟩, hΦ, hΨ,
    fun v w ↦ frechet_affine_directionalDeriv A b v w⟩
  · simp [Ψ]
  · simp [Ψ]
  · exact (isBastianiSmoothMap_iff_contDiffBastianiSmoothOn Φ).2 hΦ
  · exact (isBastianiSmoothMap_iff_contDiffBastianiSmoothOn Ψ).2 hΨ

/-- Specialization to continuous linear isomorphisms (`b = 0`): every `A : F ≃L[ℝ] G` between
real Fréchet spaces is a Bastiani `C^∞` diffeomorphism with inverse `A.symm`. -/
theorem frechet_linearEquiv_diffeomorphism {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] {G : Type v} [AddCommGroup G] [Module ℝ G]
    [UniformSpace G] [IsFrechetSpace ℝ G] (A : F ≃L[ℝ] G) :
    IsBastianiDiffeomorph (A : F → G) ∧
      IsBastianiSmoothMap (A.symm : G → F) ∧
      (∀ v w : F, directionalDeriv A v w = A w) := by
  have h := frechet_affine_diffeomorphism A 0
  have hΦ : (fun v ↦ A v + (0 : G)) = (A : F → G) := funext fun v ↦ add_zero (A v)
  have hΨ : (fun w ↦ A.symm (w - (0 : G))) = (A.symm : G → F) := funext fun w ↦ by simp
  rw [hΦ] at h
  refine ⟨h.1, ?_, h.2.2.2⟩
  exact (isBastianiSmoothMap_iff_contDiffBastianiSmoothOn (A.symm : G → F)).2 (hΨ ▸ h.2.2.1)

/-- Push a `FrechetChart X F` forward along a homeomorphism `e : X ≃ₜ Y`. -/
def FrechetChart.pushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (c : FrechetChart X F) (e : X ≃ₜ Y) : FrechetChart Y F where
  toOpenPartialHomeomorph := e.symm.toOpenPartialHomeomorph.trans c.toOpenPartialHomeomorph

@[simp]
theorem FrechetChart.pushforward_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (c : FrechetChart X F) (e : X ≃ₜ Y) (y : Y) :
    c.pushforward e y = c (e.symm y) := rfl

@[simp]
theorem FrechetChart.pushforward_symm_apply {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (c : FrechetChart X F) (e : X ≃ₜ Y) (v : F) :
    (c.pushforward e).symm v = e (c.symm v) := rfl

@[simp]
theorem FrechetChart.pushforward_source {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (c : FrechetChart X F) (e : X ≃ₜ Y) :
    (c.pushforward e).source = e.symm ⁻¹' c.source := by
  simp [FrechetChart.pushforward, FrechetChart.source_def]

@[simp]
theorem FrechetChart.pushforward_target {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (c : FrechetChart X F) (e : X ≃ₜ Y) :
    (c.pushforward e).target = c.target := by
  ext v
  simp only [FrechetChart.pushforward, FrechetChart.target_def,
    OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

/-- Push a `SomeFrechetChart X` forward along a homeomorphism `e : X ≃ₜ Y`. -/
def SomeFrechetChart.pushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (c : SomeFrechetChart X) (e : X ≃ₜ Y) : SomeFrechetChart Y :=
  @SomeFrechetChart.mk Y _ c.Model c.addCommGroup c.module c.uniformSpace c.isFrechetSpace
    (c.chart.pushforward e)

/-- Push a `FrechetAtlas X` forward along a homeomorphism `e : X ≃ₜ Y`. -/
def FrechetAtlas.pushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (𝒜 : FrechetAtlas X) (e : X ≃ₜ Y) : FrechetAtlas Y where
  charts := (fun c ↦ c.pushforward e) '' 𝒜.charts
  covers y := by
    obtain ⟨c, hc, hx⟩ := 𝒜.covers (e.symm y)
    refine ⟨c.pushforward e, mem_image_of_mem _ hc, ?_⟩
    change y ∈ (c.chart.pushforward e).source
    rw [FrechetChart.pushforward_source]
    exact hx
  smooth_transition := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩
    have hsm := 𝒜.smooth_transition c₁ hc₁ c₂ hc₂
    cases c₁ with | @mk M₁ i1 i2 i3 i4 ch₁ =>
    cases c₂ with | @mk M₂ j1 j2 j3 j4 ch₂ =>
    have hdom : FrechetChart.transitionDomain (ch₁.pushforward e) (ch₂.pushforward e) =
        FrechetChart.transitionDomain ch₁ ch₂ := by
      ext v
      simp [FrechetChart.transitionDomain_def]
    have hfun : FrechetChart.transitionMap (ch₁.pushforward e) (ch₂.pushforward e) =
        FrechetChart.transitionMap ch₁ ch₂ := by
      funext v
      simp [FrechetChart.transitionMap_apply]
    change @ContDiffBastianiSmoothOn M₁ M₂ i1 i2 i3.toTopologicalSpace j1 j2 j3.toTopologicalSpace
      ((ch₁.pushforward e).transitionMap (ch₂.pushforward e))
      ((ch₁.pushforward e).transitionDomain (ch₂.pushforward e))
    rwa [hdom, hfun]

/-- Transport a `FrechetManifold` structure along a homeomorphism `e : X ≃ₜ Y`. -/
@[instance_reducible]
def FrechetManifold.pushforward {X Y : Type u} [TopologicalSpace X] [hX : FrechetManifold X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : FrechetManifold Y :=
  have : T2Space X := hX.t2Space
  have : ParacompactSpace X := hX.paracompactSpace
  have : T2Space Y := e.symm.isEmbedding.t2Space
  have : ParacompactSpace Y := e.paracompactSpace_iff.mp ‹ParacompactSpace X›
  FrechetManifold.ofAtlas (hX.atlas.pushforward e)

/-- Equipping `Y` with `FrechetManifold.pushforward e` makes `e : X → Y` a Bastiani `C^∞`
diffeomorphism (`IsBastianiDiffeomorph e`) with smooth inverse `e.symm`. -/
theorem isBastianiDiffeomorph_pushforward {X Y : Type u} [TopologicalSpace X]
    [hX : FrechetManifold X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    let _ : FrechetManifold Y := FrechetManifold.pushforward e
    IsBastianiDiffeomorph (e : X → Y) := by
  let _ : FrechetManifold Y := FrechetManifold.pushforward e
  refine ⟨e.symm, e.left_inv, e.right_inv, ?_, ?_⟩
  · intro x
    obtain ⟨c, hc, hx⟩ := hX.atlas.covers x
    have hcX : c ∈ (FrechetManifold.atlas (X := X)).charts := hc
    have hcY : c.pushforward e ∈ (FrechetManifold.atlas (X := Y)).charts :=
      FrechetAtlas.subset_maximalAtlas (hX.atlas.pushforward e) (mem_image_of_mem _ hc)
    cases c with | @mk M i1 i2 i3 i4 ch =>
    dsimp only [SomeFrechetChart.pushforward] at hcX hcY hx ⊢
    have hex : e x ∈ (ch.pushforward e).source := by
      rw [FrechetChart.pushforward_source]
      simpa using hx
    have hmaps : MapsTo (e ∘ ch.symm) ch.target (ch.pushforward e).source := by
      intro v hv
      rw [FrechetChart.pushforward_source, Function.comp_apply, mem_preimage, e.symm_apply_apply]
      exact ch.map_target hv
    have := i4.isUniformAddGroup
    have := i4.t2Space
    refine ⟨_, hcX, _, hcY, hx, hex, ch.target, ch.isOpen_target, ch.map_source hx,
      subset_rfl, hmaps, ?_⟩
    exact (contDiffBastianiSmoothOn_id ch.target).congr ch.isOpen_target fun v hv ↦ by
      simp [ch.right_inv hv]
  · intro y
    obtain ⟨c, hc, hx⟩ := hX.atlas.covers (e.symm y)
    have hcX : c ∈ (FrechetManifold.atlas (X := X)).charts := hc
    have hcY : c.pushforward e ∈ (FrechetManifold.atlas (X := Y)).charts :=
      FrechetAtlas.subset_maximalAtlas (hX.atlas.pushforward e) (mem_image_of_mem _ hc)
    cases c with | @mk M i1 i2 i3 i4 ch =>
    dsimp only [SomeFrechetChart.pushforward] at hcX hcY hx ⊢
    have hy : y ∈ (ch.pushforward e).source := by
      rw [FrechetChart.pushforward_source]
      exact hx
    have hmaps : MapsTo (e.symm ∘ (ch.pushforward e).symm)
        (ch.pushforward e).target ch.source := by
      intro v hv
      rw [FrechetChart.pushforward_target] at hv
      rw [Function.comp_apply, FrechetChart.pushforward_symm_apply, e.symm_apply_apply]
      exact ch.map_target hv
    have := i4.isUniformAddGroup
    have := i4.t2Space
    refine ⟨_, hcY, _, hcX, hy, hx, (ch.pushforward e).target,
      (ch.pushforward e).isOpen_target, (ch.pushforward e).map_source hy,
      subset_rfl, hmaps, ?_⟩
    exact (contDiffBastianiSmoothOn_id (ch.pushforward e).target).congr
      (ch.pushforward e).isOpen_target fun v hv ↦ by
      rw [FrechetChart.pushforward_target] at hv
      simp [ch.right_inv hv]

end SmoothMapsBundlesDiffeos

end Papers.arxiv_2609_11566
