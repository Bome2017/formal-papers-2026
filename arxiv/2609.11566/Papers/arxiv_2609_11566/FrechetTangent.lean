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

public import Papers.arxiv_2609_11566.FrechetManifold

import PaperLib.Topology.Compactness.Michael
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Tangent Spaces, Tangent Bundles, and Cotangent Spaces of Fréchet Manifolds

Section 1 (Definition 1.4 and Proposition 1.5(1), (3)) of Yuanya Li, *"Diffeomorphism Invariance
of the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation"*
(`arXiv:2609.11566`).

This module constructs the tangent space `FrechetTangentSpace X p` at `p : X` as equivalence
classes of smooth curves `SmoothCurveAt X p` under chart velocity tangency, establishes its
canonical topological `ℝ`-linear isomorphism with the model Fréchet space `F` via any chart,
constructs the Fréchet manifold structure on the tangent bundle `FrechetTangentBundle X`, and
identifies the cotangent space `FrechetCotangentSpace X p = StrongDual ℝ (FrechetTangentSpace X p)`
for manifolds modelled on `SmoothMap Ω (EuclideanSpace ℝ (Fin d))` with compactly supported
distributions.

## Main declarations

- `SmoothCurveAt`, `chartVelocity`, `chartVelocity_change_chart`, `CurveTangency`,
  `curveTangencySetoid`, `FrechetTangentSpace`: tangent spaces via curve tangency (Definition 1.4).
- `isFrechetSpace_tangentSpace`, `tangentSpaceLinearEquiv`, `tangentSpaceContinuousLinearEquiv`,
  `tangentSpaceLinearEquiv_change_chart`, `tangentSpaceEquivModel`: canonical chart isomorphisms
  `T_p X ≃L[ℝ] F` (Proposition 1.5(1)).
- `FrechetTangentBundle`, `tangentBundleAtlas`, `instParacompactSpaceFrechetTangentBundle`,
  `instFrechetManifoldTangentBundle`, `tangentBundleHomeomorphProd`: unconditional tangent bundle
  paracompactness and Fréchet manifold structure (Definition 1.4).
- `FrechetCotangentSpace`, `cotangentSpaceLinearEquiv`, `smoothMapCotangentDistribEquiv`,
  `smoothMapRealCotangentDistribEquiv`, `cotangentSpaceSmoothMapDistribEquiv`: cotangent dual and
  compactly supported distribution isomorphism (Proposition 1.5(3)).

## Source correspondence

- `diffeomorphism_one.tex` (`\label{sec:infdim}`):
  - Definition 1.4: `SmoothCurveAt`, `CurveTangency`, `FrechetTangentSpace`,
    `FrechetTangentBundle`, `tangentBundleAtlas`, `instParacompactSpaceFrechetTangentBundle`,
    `instFrechetManifoldTangentBundle`.
  - Proposition 1.5 (`\label{prop:frechet-props}`):
    - (1): `tangentSpaceLinearEquiv`, `tangentSpaceContinuousLinearEquiv`,
      `tangentSpaceEquivModel`.
    - (3): `FrechetCotangentSpace`, `cotangentSpaceLinearEquiv`,
      `smoothMapCotangentDistribEquiv`, `smoothMapRealCotangentDistribEquiv`,
      `cotangentSpaceSmoothMapDistribEquiv`.
-/

@[expose] public section

open Filter LocallyConvex Set TopologicalSpace WithSeminorms
open scoped ContDiff Distributions NNReal Topology

namespace Papers.arxiv_2609_11566

attribute [local instance] SomeFrechetChart.addCommGroup SomeFrechetChart.module
  SomeFrechetChart.uniformSpace SomeFrechetChart.isFrechetSpace

universe u v

/-! ### Section 1.4: Tangent spaces via equivalence classes of smooth curves -/

section Curves

/-- Smooth curve `γ : ℝ → X` defined on an open neighborhood of `0` with `γ 0 = p`. -/
@[ext]
structure SmoothCurveAt (X : Type u) [TopologicalSpace X] [FrechetManifold X] (p : X) where
  /-- Underlying curve `ℝ → X`. -/
  toFun : ℝ → X
  /-- Basepoint condition `γ 0 = p`. -/
  at_zero' : toFun 0 = p
  /-- Smoothness near `0` in some chart covering `p`. -/
  smooth_near_zero' :
    ∃ c ∈ (FrechetManifold.atlas (X := X)).charts,
      ∃ I : Set ℝ, IsOpen I ∧ (0 : ℝ) ∈ I ∧ MapsTo toFun I c.chart.source ∧
        ContDiffBastianiSmoothOn (c.chart ∘ toFun) I

variable {X : Type u} [TopologicalSpace X] [FrechetManifold X]

instance (p : X) : CoeFun (SmoothCurveAt X p) fun _ ↦ ℝ → X :=
  ⟨fun γ ↦ γ.toFun⟩

@[simp] theorem SmoothCurveAt.at_zero {p : X} (γ : SmoothCurveAt X p) : γ 0 = p :=
  γ.at_zero'

/-- A curve `γ : SmoothCurveAt X p` is smooth near `0` in any chart covering `p`. -/
theorem SmoothCurveAt.smooth_in_chart {p : X} (γ : SmoothCurveAt X p)
    {c : SomeFrechetChart X} (hc : c ∈ (FrechetManifold.atlas (X := X)).charts)
    (hp : p ∈ c.chart.source) :
    ∃ I : Set ℝ, IsOpen I ∧ (0 : ℝ) ∈ I ∧ MapsTo γ I c.chart.source ∧
      ContDiffBastianiSmoothOn (c.chart ∘ γ) I := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_withSeminorms (norm_withSeminorms ℝ ℝ)
  obtain ⟨a, ha, I₀, hI₀, h0I₀, hmaps₀, hsm₀⟩ := γ.smooth_near_zero'
  have := a.isFrechetSpace.isUniformAddGroup
  have := a.isFrechetSpace.t2Space
  have hcont₀ : ContinuousOn (a.chart ∘ γ) I₀ := hsm₀.continuousOn hI₀
  have hγ_cont : ContinuousOn γ I₀ := by
    have h1 : ContinuousOn (a.chart.symm ∘ (a.chart ∘ γ)) I₀ :=
      a.chart.continuousOn_symm.comp hcont₀ fun t ht ↦ a.chart.map_source (hmaps₀ ht)
    exact h1.congr fun t ht ↦ (a.chart.left_inv (hmaps₀ ht)).symm
  have : IsFrechetSpace ℝ ℝ := inferInstance
  let I : Set ℝ := I₀ ∩ γ ⁻¹' c.chart.source
  have hI : IsOpen I := hγ_cont.isOpen_inter_preimage hI₀ c.chart.isOpen_source
  have h0I : (0 : ℝ) ∈ I := ⟨h0I₀, by simpa [γ.at_zero] using hp⟩
  have hmapsI : MapsTo γ I c.chart.source := fun _ ht ↦ ht.2
  have hmaps_dom : MapsTo (a.chart ∘ γ) I (FrechetChart.transitionDomain a.chart c.chart) :=
    fun t ht ↦ FrechetChart.mem_transitionDomain_of_mem (hmaps₀ ht.1) ht.2
  have hcomp : ContDiffBastianiSmoothOn
      (FrechetChart.transitionMap a.chart c.chart ∘ (a.chart ∘ γ)) I :=
    frechet_contDiffBastianiSmoothOn_comp (FrechetManifold.smooth_transition ha hc)
      (hsm₀.mono inter_subset_left) (FrechetChart.isOpen_transitionDomain _ _) hI hmaps_dom
  have := c.isFrechetSpace.isUniformAddGroup
  refine ⟨I, hI, h0I, hmapsI, hcomp.congr hI fun t ht ↦ ?_⟩
  simp [FrechetChart.transitionMap_apply, a.chart.left_inv (hmaps₀ ht.1)]

/-- Chart velocity `(c ∘ γ)'(0)` of a smooth curve `γ : SmoothCurveAt X p`. -/
noncomputable def chartVelocity {p : X} {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (c : FrechetChart X F) (γ : SmoothCurveAt X p) : F :=
  directionalDeriv (c ∘ γ) 0 1

theorem chartVelocity_def {p : X} {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] (c : FrechetChart X F) (γ : SmoothCurveAt X p) :
    chartVelocity c γ = directionalDeriv (c ∘ γ) 0 1 := rfl

/-- Chart-change transformation of `chartVelocity` via the Bastiani chain rule. -/
theorem chartVelocity_change_chart {p : X} (γ : SmoothCurveAt X p)
    {c₁ c₂ : SomeFrechetChart X} (hc₁ : c₁ ∈ (FrechetManifold.atlas (X := X)).charts)
    (hc₂ : c₂ ∈ (FrechetManifold.atlas (X := X)).charts)
    (hp₁ : p ∈ c₁.chart.source) (hp₂ : p ∈ c₂.chart.source) :
    chartVelocity c₂.chart γ =
      directionalDeriv (FrechetChart.transitionMap c₁.chart c₂.chart)
        (c₁.chart p) (chartVelocity c₁.chart γ) := by
  obtain ⟨I₁, hI₁, h0I₁, hmaps₁, hsm₁⟩ := γ.smooth_in_chart hc₁ hp₁
  obtain ⟨I₂, hI₂, h0I₂, hmaps₂, _⟩ := γ.smooth_in_chart hc₂ hp₂
  let I : Set ℝ := I₁ ∩ I₂
  have hI : IsOpen I := hI₁.inter hI₂
  have h0I : (0 : ℝ) ∈ I := ⟨h0I₁, h0I₂⟩
  have h1 : HasDirectionalDerivAt (c₁.chart ∘ γ) (chartVelocity c₁.chart γ) 0 1 :=
    (hsm₁ 1).hasDirectionalDerivAt h0I₁ 1
  have hdom : c₁.chart (γ 0) ∈ FrechetChart.transitionDomain c₁.chart c₂.chart := by
    rw [γ.at_zero]; exact FrechetChart.mem_transitionDomain_of_mem hp₁ hp₂
  have hchain := frechet_hasDirectionalDerivAt_comp
    (FrechetManifold.smooth_transition hc₁ hc₂ 1)
    (FrechetChart.isOpen_transitionDomain c₁.chart c₂.chart) h1 hdom
  have hev : (c₂.chart ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      (FrechetChart.transitionMap c₁.chart c₂.chart ∘ (c₁.chart ∘ γ)) := by
    filter_upwards [hI.mem_nhds h0I] with t ht
    simp [FrechetChart.transitionMap_apply, c₁.chart.left_inv (hmaps₁ ht.1)]
  have := c₂.isFrechetSpace.t2Space
  have hγ0 : γ.toFun 0 = p := γ.at_zero
  simp only [Function.comp_apply, hγ0] at hchain
  exact (hchain.congr_of_eventuallyEq hev).directionalDeriv_eq

/-- Two smooth curves at `p` are tangent (`CurveTangency`) if they have the same velocity at `0`
in every chart covering `p` (equivalently, in any single chart covering `p`). -/
def CurveTangency {p : X} (γ₁ γ₂ : SmoothCurveAt X p) : Prop :=
  ∀ c ∈ (FrechetManifold.atlas (X := X)).charts, p ∈ c.chart.source →
    chartVelocity c.chart γ₁ = chartVelocity c.chart γ₂

theorem curveTangency_def {p : X} (γ₁ γ₂ : SmoothCurveAt X p) :
    CurveTangency γ₁ γ₂ =
      (∀ c ∈ (FrechetManifold.atlas (X := X)).charts, p ∈ c.chart.source →
        chartVelocity c.chart γ₁ = chartVelocity c.chart γ₂) := rfl

theorem curveTangency_iff_chart {p : X} {γ₁ γ₂ : SmoothCurveAt X p}
    {c : SomeFrechetChart X} (hc : c ∈ (FrechetManifold.atlas (X := X)).charts)
    (hp : p ∈ c.chart.source) :
    CurveTangency γ₁ γ₂ ↔ chartVelocity c.chart γ₁ = chartVelocity c.chart γ₂ := by
  refine ⟨fun h ↦ h c hc hp, fun h c' hc' hp' ↦ ?_⟩
  rw [chartVelocity_change_chart γ₁ hc hc' hp hp',
    chartVelocity_change_chart γ₂ hc hc' hp hp', h]

theorem curveTangency_equivalence (p : X) :
    Equivalence (CurveTangency (X := X) (p := p)) where
  refl _ _ _ _ := rfl
  symm h c hc hp := (h c hc hp).symm
  trans h₁ h₂ c hc hp := (h₁ c hc hp).trans (h₂ c hc hp)

end Curves

/-- Setoid of tangent smooth curves at `p : X`. -/
def curveTangencySetoid (X : Type u) [TopologicalSpace X] [FrechetManifold X] (p : X) :
    Setoid (SmoothCurveAt X p) where
  r := CurveTangency
  iseqv := curveTangency_equivalence p

/-- The **tangent space** `T_p X` to a Fréchet manifold `X` at `p : X`, defined as the quotient
of smooth curves at `p` by first-order tangency. -/
def FrechetTangentSpace (X : Type u) [TopologicalSpace X] [FrechetManifold X] (p : X) : Type u :=
  Quotient (curveTangencySetoid X p)

section TangentChartHelpers

variable {X : Type u} [TopologicalSpace X] [FrechetManifold X]

/-- Continuous `ℝ`-linear isomorphism between the model spaces of two overlapping charts at `p`,
induced by differentiating the chart transition map at `c₁ p`. -/
noncomputable def transitionDeriv {p : X}
    {c₁ c₂ : SomeFrechetChart X} (hc₁ : c₁ ∈ (FrechetManifold.atlas (X := X)).charts)
    (hc₂ : c₂ ∈ (FrechetManifold.atlas (X := X)).charts)
    (hp₁ : p ∈ c₁.chart.source) (hp₂ : p ∈ c₂.chart.source) :
    c₁.Model ≃L[ℝ] c₂.Model :=
  let φ := FrechetChart.transitionMap c₁.chart c₂.chart
  let ψ := FrechetChart.transitionMap c₂.chart c₁.chart
  let D₁ := frechet_bastianiDerivCLM (FrechetManifold.smooth_transition hc₁ hc₂)
    (FrechetChart.isOpen_transitionDomain c₁.chart c₂.chart)
    (FrechetChart.mem_transitionDomain_of_mem hp₁ hp₂)
  let D₂ := frechet_bastianiDerivCLM (FrechetManifold.smooth_transition hc₂ hc₁)
    (FrechetChart.isOpen_transitionDomain c₂.chart c₁.chart)
    (FrechetChart.mem_transitionDomain_of_mem hp₂ hp₁)
  have hleft : ∀ w : c₁.Model, D₂ (D₁ w) = w := fun w ↦ by
    have := c₁.isFrechetSpace.isUniformAddGroup
    have := c₁.isFrechetSpace.t2Space
    have h₁ : HasDirectionalDerivAt φ (D₁ w) (c₁.chart p) w :=
      ((FrechetManifold.smooth_transition hc₁ hc₂ 1).hasDirectionalDerivAt
        (FrechetChart.mem_transitionDomain_of_mem hp₁ hp₂) w)
    have hcomp := frechet_hasDirectionalDerivAt_comp
      (FrechetManifold.smooth_transition hc₂ hc₁ 1)
      (FrechetChart.isOpen_transitionDomain c₂.chart c₁.chart) h₁
      (by simpa [φ, FrechetChart.transitionMap_apply, c₁.chart.left_inv hp₁] using
        FrechetChart.mem_transitionDomain_of_mem hp₂ hp₁)
    have hev : (ψ ∘ φ) =ᶠ[𝓝 (c₁.chart p)] id := by
      filter_upwards [(FrechetChart.isOpen_transitionDomain c₁.chart c₂.chart).mem_nhds
        (FrechetChart.mem_transitionDomain_of_mem hp₁ hp₂)] with y hy
      exact FrechetChart.transitionMap_left_inv hy
    have hid := (hasDirectionalDerivAt_id (c₁.chart p) w).congr_of_eventuallyEq hev
    simpa [D₁, D₂, φ, ψ, c₁.chart.left_inv hp₁] using (hid.unique hcomp).symm
  have hright : ∀ u : c₂.Model, D₁ (D₂ u) = u := fun u ↦ by
    have := c₂.isFrechetSpace.isUniformAddGroup
    have := c₂.isFrechetSpace.t2Space
    have h₂ : HasDirectionalDerivAt ψ (D₂ u) (c₂.chart p) u :=
      ((FrechetManifold.smooth_transition hc₂ hc₁ 1).hasDirectionalDerivAt
        (FrechetChart.mem_transitionDomain_of_mem hp₂ hp₁) u)
    have hcomp := frechet_hasDirectionalDerivAt_comp
      (FrechetManifold.smooth_transition hc₁ hc₂ 1)
      (FrechetChart.isOpen_transitionDomain c₁.chart c₂.chart) h₂
      (by simpa [ψ, FrechetChart.transitionMap_apply, c₂.chart.left_inv hp₂] using
        FrechetChart.mem_transitionDomain_of_mem hp₁ hp₂)
    have hev : (φ ∘ ψ) =ᶠ[𝓝 (c₂.chart p)] id := by
      filter_upwards [(FrechetChart.isOpen_transitionDomain c₂.chart c₁.chart).mem_nhds
        (FrechetChart.mem_transitionDomain_of_mem hp₂ hp₁)] with y hy
      exact FrechetChart.transitionMap_left_inv hy
    have hid := (hasDirectionalDerivAt_id (c₂.chart p) u).congr_of_eventuallyEq hev
    simpa [D₁, D₂, φ, ψ, c₂.chart.left_inv hp₂] using (hid.unique hcomp).symm
  { toLinearMap := D₁.toLinearMap
    invFun := D₂
    left_inv := hleft
    right_inv := hright
    continuous_toFun := D₁.continuous
    continuous_invFun := D₂.continuous }

/-- Straight-line smooth curve at `p` with velocity `v` in a chart `c`. -/
noncomputable def lineCurve {p : X} {c : SomeFrechetChart X}
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) (hp : p ∈ c.chart.source)
    (v : c.Model) : SmoothCurveAt X p where
  toFun t := by
    classical
    exact if c.chart p + t • v ∈ c.chart.target then c.chart.symm (c.chart p + t • v) else p
  at_zero' := by
    classical
    have := c.isFrechetSpace.isUniformAddGroup
    have ht : c.chart p + (0 : ℝ) • v ∈ c.chart.target := by
      simpa using c.chart.map_source hp
    simp [c.chart.left_inv hp]
  smooth_near_zero' := by
    classical
    let g : ℝ → c.Model := fun t ↦ c.chart p + t • v
    have := c.isFrechetSpace.isUniformAddGroup
    have := c.isFrechetSpace.t2Space
    have hg_cont : Continuous g :=
      continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)
    let I : Set ℝ := g ⁻¹' c.chart.target
    have hI : IsOpen I := c.chart.isOpen_target.preimage hg_cont
    have h0I : (0 : ℝ) ∈ I := by simpa [I, g] using c.chart.map_source hp
    have hg_sm : ContDiffBastianiSmoothOn g Set.univ :=
      (contDiffBastianiSmoothOn_const (c.chart p) Set.univ).add
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v).contDiffBastianiSmoothOn Set.univ) isOpen_univ
    refine ⟨c, hc, I, hI, h0I, fun t ht ↦ ?_, ?_⟩
    · have hgt : g t ∈ c.chart.target := ht
      change (if g t ∈ c.chart.target then c.chart.symm (g t) else p) ∈ c.chart.source
      simp [hgt, c.chart.map_target hgt]
    · refine (hg_sm.mono (subset_univ I)).congr hI fun t ht ↦ ?_
      have hgt : g t ∈ c.chart.target := ht
      change c.chart (if g t ∈ c.chart.target then c.chart.symm (g t) else p) = g t
      simp [hgt, c.chart.right_inv hgt]

theorem chartVelocity_lineCurve {p : X} {c : SomeFrechetChart X}
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) (hp : p ∈ c.chart.source)
    (v : c.Model) : chartVelocity c.chart (lineCurve hc hp v) = v := by
  classical
  let g : ℝ → c.Model := fun t ↦ c.chart p + t • v
  have := c.isFrechetSpace.isUniformAddGroup
  have := c.isFrechetSpace.t2Space
  have hg_cont : Continuous g :=
    continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)
  have hnhds : g ⁻¹' c.chart.target ∈ 𝓝 (0 : ℝ) :=
    (c.chart.isOpen_target.preimage hg_cont).mem_nhds (by simpa [g] using c.chart.map_source hp)
  have hev : (c.chart ∘ lineCurve hc hp v) =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [hnhds] with t ht
    have hgt : g t ∈ c.chart.target := ht
    change c.chart (if g t ∈ c.chart.target then c.chart.symm (g t) else p) = g t
    simp [hgt, c.chart.right_inv hgt]
  have h1 := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasDirectionalDerivAt 0 1
  have hg_deriv : HasDirectionalDerivAt g v 0 1 := by
    have hconst := (hasDirectionalDerivAt_const (c.chart p) (0 : ℝ) (1 : ℝ)).add h1
    simpa [g] using hconst
  exact (hg_deriv.congr_of_eventuallyEq hev).directionalDeriv_eq

/-- Bijection between `FrechetTangentSpace X p` and `c.Model` for any chart `c` covering `p`. -/
noncomputable def tangentChartEquiv {p : X} {c : SomeFrechetChart X}
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) (hp : p ∈ c.chart.source) :
    FrechetTangentSpace X p ≃ c.Model where
  toFun := Quotient.lift (chartVelocity c.chart) fun _ _ h ↦ h c hc hp
  invFun v := Quotient.mk _ (lineCurve hc hp v)
  left_inv u := by
    induction u using Quotient.ind with
    | _ γ =>
      refine Quotient.sound ((curveTangency_iff_chart hc hp).2 ?_)
      exact chartVelocity_lineCurve hc hp _
  right_inv v := chartVelocity_lineCurve hc hp v

end TangentChartHelpers

/-- Chosen atlas chart covering `p : X`, used to transport the vector-space and Fréchet topology
to `FrechetTangentSpace X p`. -/
noncomputable def baseChart (X : Type u) [TopologicalSpace X] [FrechetManifold X]
    (p : X) : SomeFrechetChart X :=
  Classical.choose (FrechetManifold.covers p)

section BaseChartSpecs

variable {X : Type u} [TopologicalSpace X] [FrechetManifold X]

theorem baseChart_mem (p : X) :
    baseChart X p ∈ (FrechetManifold.atlas (X := X)).charts :=
  (Classical.choose_spec (FrechetManifold.covers p)).1

theorem mem_baseChart (p : X) :
    p ∈ (baseChart X p).chart.source :=
  (Classical.choose_spec (FrechetManifold.covers p)).2

end BaseChartSpecs

/-- Bijection between `FrechetTangentSpace X p` and the model space of `baseChart X p`. -/
noncomputable def baseEquiv (X : Type u) [TopologicalSpace X] [FrechetManifold X]
    (p : X) : FrechetTangentSpace X p ≃ (baseChart X p).Model :=
  tangentChartEquiv (baseChart_mem p) (mem_baseChart p)

/-! ### Proposition 1.5(1): Vector space and Fréchet structure on `T_p X` -/

section TangentInstances

variable {X : Type u} [TopologicalSpace X] [FrechetManifold X] (p : X)

noncomputable instance instAddCommGroupFrechetTangentSpace :
    AddCommGroup (FrechetTangentSpace X p) :=
  Equiv.addCommGroup (baseEquiv X p)

/-- Additive equivalence between `FrechetTangentSpace X p` and `(baseChart X p).Model`. -/
noncomputable def baseAddEquiv : FrechetTangentSpace X p ≃+ (baseChart X p).Model :=
  { baseEquiv X p with
    map_add' := fun x y ↦ by
      change baseEquiv X p ((baseEquiv X p).symm (baseEquiv X p x + baseEquiv X p y)) = _
      exact (baseEquiv X p).apply_symm_apply _ }

noncomputable instance instModuleFrechetTangentSpace : Module ℝ (FrechetTangentSpace X p) :=
  (baseAddEquiv p).module ℝ

noncomputable instance instUniformSpaceFrechetTangentSpace :
    UniformSpace (FrechetTangentSpace X p) :=
  UniformSpace.comap (baseEquiv X p) inferInstance

/-- `FrechetTangentSpace X p` is a real Fréchet space. -/
theorem isFrechetSpace_tangentSpace : IsFrechetSpace ℝ (FrechetTangentSpace X p) := by
  let eLin : FrechetTangentSpace X p ≃ₗ[ℝ] (baseChart X p).Model :=
    (baseAddEquiv p).linearEquiv ℝ
  have he_unif : IsUniformInducing (baseEquiv X p) :=
    isUniformInducing_iff_uniformSpace.2 rfl
  have hF := (baseChart X p).isFrechetSpace
  have := hF.isUniformAddGroup
  have := hF.t2Space
  have := hF.completeSpace
  have : IsUniformAddGroup (FrechetTangentSpace X p) :=
    IsUniformAddGroup.comap eLin.toAddMonoidHom
  have : T2Space (FrechetTangentSpace X p) :=
    ⟨fun {x y} hxy ↦ by
      have hne : baseEquiv X p x ≠ baseEquiv X p y := fun h ↦ hxy ((baseEquiv X p).injective h)
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
      exact ⟨_, _, hUo.preimage he_unif.isInducing.continuous,
        hVo.preimage he_unif.isInducing.continuous, hxU, hyV,
        hUV.preimage (baseEquiv X p)⟩⟩
  have : CompleteSpace (FrechetTangentSpace X p) := ⟨fun {ℱ} hℱ ↦ by
    obtain ⟨y, hy⟩ := CompleteSpace.complete (hℱ.map he_unif.uniformContinuous)
    obtain ⟨x, rfl⟩ := (baseEquiv X p).surjective y
    exact ⟨x, he_unif.isInducing.tendsto_nhds_iff.mpr hy⟩⟩
  obtain ⟨q, -, hq⟩ := hF.exists_monotone_nat
  have hws : WithSeminorms (SeminormFamily.comp q eLin.toLinearMap) := by
    have hq' := LinearMap.withSeminorms_induced hq eLin.toLinearMap
    convert hq' using 1
    exact UniformSpace.toTopologicalSpace_comap.symm
  exact IsFrechetSpace.of_withSeminorms hws

/-- Canonical `ℝ`-linear isomorphism `FrechetTangentSpace X p ≃ₗ[ℝ] F` induced by any chart `c`
in the maximal atlas covering `p`. -/
noncomputable def tangentSpaceLinearEquiv {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] {p : X} (c : FrechetChart X F)
    (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source) :
    FrechetTangentSpace X p ≃ₗ[ℝ] F :=
  let e₀ := (baseAddEquiv p).linearEquiv ℝ
  let D := transitionDeriv (baseChart_mem p) hc (mem_baseChart p) hp
  e₀.trans D.toLinearEquiv

@[simp]
theorem tangentSpaceLinearEquiv_apply_mk {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] {p : X} (c : FrechetChart X F)
    (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source) (γ : SmoothCurveAt X p) :
    tangentSpaceLinearEquiv c hc hp (Quotient.mk _ γ) = chartVelocity c γ := by
  change transitionDeriv (baseChart_mem p) hc (mem_baseChart p) hp
      (chartVelocity (baseChart X p).chart γ) = chartVelocity c γ
  exact (chartVelocity_change_chart γ (baseChart_mem p) hc (mem_baseChart p) hp).symm

/-- Canonical continuous `ℝ`-linear isomorphism `FrechetTangentSpace X p ≃L[ℝ] F` via any chart
`c` in the maximal atlas covering `p`, witnessing topological transfer of the Fréchet structure. -/
noncomputable def tangentSpaceContinuousLinearEquiv {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] {p : X} (c : FrechetChart X F)
    (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source) :
    FrechetTangentSpace X p ≃L[ℝ] F :=
  let e₀ := (baseAddEquiv p).linearEquiv ℝ
  let he₀_unif : IsUniformInducing (baseEquiv X p) :=
    isUniformInducing_iff_uniformSpace.2 rfl
  let e₀CLM : FrechetTangentSpace X p ≃L[ℝ] (baseChart X p).Model :=
    { e₀ with
      continuous_toFun := he₀_unif.isInducing.continuous
      continuous_invFun := by
        refine continuous_iff_continuousAt.2 fun y ↦ ?_
        rw [ContinuousAt, he₀_unif.isInducing.tendsto_nhds_iff]
        have hid : Filter.Tendsto (fun x : (baseChart X p).Model ↦ x) (𝓝 y) (𝓝 y) :=
          continuousAt_id
        convert hid using 2
        · exact (baseEquiv X p).apply_symm_apply _
        · exact (baseEquiv X p).apply_symm_apply y }
  let D := transitionDeriv (baseChart_mem p) hc (mem_baseChart p) hp
  e₀CLM.trans D

@[simp]
theorem tangentSpaceContinuousLinearEquiv_toLinearEquiv {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] {p : X} (c : FrechetChart X F)
    (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source) :
    (tangentSpaceContinuousLinearEquiv c hc hp).toLinearEquiv =
      tangentSpaceLinearEquiv c hc hp :=
  rfl

@[simp]
theorem tangentSpaceContinuousLinearEquiv_apply {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] {p : X} (c : FrechetChart X F)
    (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source)
    (v : FrechetTangentSpace X p) :
    tangentSpaceContinuousLinearEquiv c hc hp v = tangentSpaceLinearEquiv c hc hp v :=
  rfl

/-- Change-of-charts formula for `tangentSpaceLinearEquiv`: the transition between two charts
covering `p` is the differential of the coordinate change at `c₁ p`. -/
theorem tangentSpaceLinearEquiv_change_chart {F₁ F₂ : Type u}
    [AddCommGroup F₁] [Module ℝ F₁] [UniformSpace F₁] [IsFrechetSpace ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [UniformSpace F₂] [IsFrechetSpace ℝ F₂]
    {p : X} (c₁ : FrechetChart X F₁) (hc₁ : FrechetManifold.IsChartInAtlas c₁) (hp₁ : p ∈ c₁.source)
    (c₂ : FrechetChart X F₂) (hc₂ : FrechetManifold.IsChartInAtlas c₂) (hp₂ : p ∈ c₂.source)
    (v : FrechetTangentSpace X p) :
    tangentSpaceLinearEquiv c₂ hc₂ hp₂ v =
      directionalDeriv (FrechetChart.transitionMap c₁ c₂) (c₁ p)
        (tangentSpaceLinearEquiv c₁ hc₁ hp₁ v) := by
  induction v using Quotient.ind with
  | _ γ =>
    simp only [tangentSpaceLinearEquiv_apply_mk]
    exact chartVelocity_change_chart γ hc₁ hc₂ hp₁ hp₂

/-- When `X` is modelled on `F`, every tangent space `FrechetTangentSpace X p` is canonically
`ℝ`-linearly isomorphic to `F` (via any chosen atlas chart covering `p`). -/
noncomputable def tangentSpaceEquivModel {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsFrechetSpace ℝ F] [hM : IsModelledOn X F] (p : X) :
    FrechetTangentSpace X p ≃ₗ[ℝ] F :=
  let c := Classical.choose (hM.exists_chart p)
  let h := Classical.choose_spec (hM.exists_chart p)
  tangentSpaceLinearEquiv c h.2 h.1

/-- Scalar multiplication on `FrechetTangentSpace X p` matches time rescaling `t ↦ γ (r * t)` on
smooth curves. -/
theorem smul_mk_smoothCurveAt {p : X} (r : ℝ) (γ : SmoothCurveAt X p) :
    let v : FrechetTangentSpace X p := Quotient.mk (curveTangencySetoid X p) γ
    let γr : SmoothCurveAt X p :=
      { toFun := fun t ↦ γ (r * t)
        at_zero' := by simp
        smooth_near_zero' := by
          obtain ⟨c, hc, I, hI, h0I, hmaps, hsm⟩ := γ.smooth_near_zero'
          let m : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
          have hI' : IsOpen (m ⁻¹' I) := hI.preimage m.continuous
          have h0I' : (0 : ℝ) ∈ m ⁻¹' I := by simpa [m] using h0I
          have hmaps' : MapsTo (fun t ↦ γ (r * t)) (m ⁻¹' I) c.chart.source := fun t ht ↦ by
            apply hmaps
            simpa [m, smul_eq_mul] using ht
          have := c.isFrechetSpace.isUniformAddGroup
          have := c.isFrechetSpace.t2Space
          have hcomp : ContDiffBastianiSmoothOn ((c.chart ∘ γ) ∘ m) (m ⁻¹' I) :=
            hsm.comp_clm_right hI m
          refine ⟨c, hc, m ⁻¹' I, hI', h0I', hmaps', hcomp.congr hI' fun t _ ↦ ?_⟩
          simp [m, smul_eq_mul] }
    r • v = (Quotient.mk (curveTangencySetoid X p) γr : FrechetTangentSpace X p) := by
  intro v γr
  have hc : FrechetManifold.IsChartInAtlas (baseChart X p).chart := baseChart_mem p
  have hp := mem_baseChart p
  apply (tangentSpaceLinearEquiv (baseChart X p).chart hc hp).injective
  rw [map_smul]
  dsimp only [v]
  rw [tangentSpaceLinearEquiv_apply_mk, tangentSpaceLinearEquiv_apply_mk]
  obtain ⟨I, hI, h0I, _, hsm⟩ := γ.smooth_in_chart hc hp
  have hderiv : HasDirectionalDerivAt ((baseChart X p).chart ∘ γ)
      (chartVelocity (baseChart X p).chart γ) 0 1 :=
    (hsm 1).hasDirectionalDerivAt h0I 1
  have := (baseChart X p).isFrechetSpace.isUniformAddGroup
  have := (baseChart X p).isFrechetSpace.t2Space
  have hcomp : HasDirectionalDerivAt (fun t ↦ (baseChart X p).chart (γ (r * t)))
      (r • chartVelocity (baseChart X p).chart γ) 0 1 := by
    refine (hderiv.smul_dir r).congr' (Eventually.of_forall fun s ↦ ?_)
    simp [smul_eq_mul, mul_comm r s]
  change r • chartVelocity (baseChart X p).chart γ =
    directionalDeriv (fun t ↦ (baseChart X p).chart (γ (r * t))) 0 1
  exact hcomp.directionalDeriv_eq.symm

end TangentInstances

/-! ### Definition 1.4: Tangent bundle `TX` as a Fréchet manifold -/

/-- The **tangent bundle** `TX = ⨆ p, T_p X` of a Fréchet manifold `X`. -/
def FrechetTangentBundle (X : Type u) [TopologicalSpace X] [FrechetManifold X] : Type u :=
  Σ p : X, FrechetTangentSpace X p

section TangentBundleDef

variable {X : Type u} [TopologicalSpace X] [FrechetManifold X]

/-- Bundle projection `π : TX → X`. -/
def FrechetTangentBundle.proj : FrechetTangentBundle X → X := Sigma.fst

/-- Forward local trivialization map `TX → c.Model × c.Model` associated to an atlas chart `c`. -/
noncomputable def tangentBundleToFun (c : SomeFrechetChart X)
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) :
    FrechetTangentBundle X → c.Model × c.Model := fun z ↦ by
  classical
  exact if h : z.1 ∈ c.chart.source then
    (c.chart z.1, tangentSpaceLinearEquiv c.chart hc h z.2)
  else (0, 0)

/-- Inverse local trivialization map `c.Model × c.Model → TX` associated to a nonempty atlas chart
`c`. -/
noncomputable def tangentBundleInvFun (c : SomeFrechetChart X)
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) (hne : c.chart.source.Nonempty) :
    c.Model × c.Model → FrechetTangentBundle X := fun q ↦ by
  classical
  exact if hy : q.1 ∈ c.chart.target then
    ⟨c.chart.symm q.1,
      (tangentSpaceLinearEquiv c.chart hc (c.chart.map_target hy)).symm q.2⟩
  else ⟨hne.some, 0⟩

/-- Natural topology on `FrechetTangentBundle X` making all chart trivializations open partial
homeomorphisms. -/
instance instTopologicalSpaceFrechetTangentBundle : TopologicalSpace (FrechetTangentBundle X) where
  IsOpen W := ∀ (c : SomeFrechetChart X) (hc : c ∈ (FrechetManifold.atlas (X := X)).charts)
    (hne : c.chart.source.Nonempty),
    IsOpen (tangentBundleInvFun c hc hne ⁻¹' W ∩ (c.chart.target ×ˢ Set.univ))
  isOpen_univ c _ _ := by
    rw [Set.preimage_univ, Set.univ_inter]
    exact c.chart.isOpen_target.prod isOpen_univ
  isOpen_inter s t hs ht c hc hne := by
    rw [Set.preimage_inter, Set.inter_inter_distrib_right]
    exact (hs c hc hne).inter (ht c hc hne)
  isOpen_sUnion S hS c hc hne := by
    rw [Set.preimage_sUnion, Set.iUnion₂_inter]
    exact isOpen_biUnion fun W hW ↦ hS W hW c hc hne

/-- The tangent bundle projection `π : TX → X` is continuous. -/
theorem continuous_tangentBundleProj : Continuous (FrechetTangentBundle.proj (X := X)) := by
  rw [continuous_def]
  intro U hU (c : SomeFrechetChart X) (hc : c ∈ (FrechetManifold.atlas (X := X)).charts)
    (hne : c.chart.source.Nonempty)
  have heq : tangentBundleInvFun c hc hne ⁻¹' (FrechetTangentBundle.proj ⁻¹' U) ∩
      (c.chart.target ×ˢ Set.univ) = (c.chart.target ∩ c.chart.symm ⁻¹' U) ×ˢ Set.univ := by
    ext ⟨y, w⟩
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true,
      FrechetTangentBundle.proj, tangentBundleInvFun]
    constructor
    · rintro ⟨hyU, hy⟩
      simp only [hy, ↓reduceDIte] at hyU
      exact ⟨hy, hyU⟩
    · rintro ⟨hy, hyU⟩
      refine ⟨?_, hy⟩
      simp only [hy, ↓reduceDIte]
      exact hyU
  rw [heq]
  exact (c.chart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU).prod isOpen_univ

theorem tangentBundleToFun_comp_invFun {c c' : SomeFrechetChart X}
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts)
    (hc' : c' ∈ (FrechetManifold.atlas (X := X)).charts) (hne' : c'.chart.source.Nonempty)
    {q : c'.Model × c'.Model} (hq : q.1 ∈ FrechetChart.transitionDomain c'.chart c.chart) :
    tangentBundleToFun c hc (tangentBundleInvFun c' hc' hne' q) =
      (FrechetChart.transitionMap c'.chart c.chart q.1,
        directionalDeriv (FrechetChart.transitionMap c'.chart c.chart) q.1 q.2) := by
  classical
  have hq' := hq
  rw [FrechetChart.transitionDomain_def] at hq'
  have h1 : q.1 ∈ c'.chart.target := hq'.1
  have h2 : c'.chart.symm q.1 ∈ c.chart.source := hq'.2
  have h3 : c'.chart.symm q.1 ∈ c'.chart.source := c'.chart.map_target h1
  have heq_inv : tangentBundleInvFun c' hc' hne' q =
      ⟨c'.chart.symm q.1, (tangentSpaceLinearEquiv c'.chart hc' h3).symm q.2⟩ :=
    dite_eq_left_of_eq_true (eq_true h1)
  rw [heq_inv]
  have heq_to : tangentBundleToFun c hc
      ⟨c'.chart.symm q.1, (tangentSpaceLinearEquiv c'.chart hc' h3).symm q.2⟩ =
      (c.chart (c'.chart.symm q.1),
        tangentSpaceLinearEquiv c.chart hc h2
          ((tangentSpaceLinearEquiv c'.chart hc' h3).symm q.2)) := by
    simp [tangentBundleToFun, h2]
  rw [heq_to]
  refine Prod.ext rfl ?_
  rw [tangentSpaceLinearEquiv_change_chart c'.chart hc' h3 c.chart hc h2]
  simp [c'.chart.right_inv h1]

/-- Local Fréchet chart on `FrechetTangentBundle X` over a nonempty chart `c` of `X`. -/
noncomputable def tangentBundleChart (c : SomeFrechetChart X)
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) (hne : c.chart.source.Nonempty) :
    FrechetChart (FrechetTangentBundle X) (c.Model × c.Model) where
  toOpenPartialHomeomorph :=
    { toFun := tangentBundleToFun c hc
      invFun := tangentBundleInvFun c hc hne
      source := FrechetTangentBundle.proj ⁻¹' c.chart.source
      target := c.chart.target ×ˢ Set.univ
      map_source' := fun z hz ↦ by
        classical
        have hz' : z.1 ∈ c.chart.source := hz
        simp [tangentBundleToFun, hz', c.chart.map_source hz']
      map_target' := fun q hq ↦ by
        classical
        have hq' : q.1 ∈ c.chart.target := hq.1
        change (tangentBundleInvFun c hc hne q).1 ∈ c.chart.source
        simp [tangentBundleInvFun, hq', c.chart.map_target hq']
      left_inv' := fun z hz ↦ by
        classical
        rcases z with ⟨p, v⟩
        have hz' : p ∈ c.chart.source := hz
        have hto : tangentBundleToFun c hc ⟨p, v⟩ =
            (c.chart p, tangentSpaceLinearEquiv c.chart hc hz' v) := by
          simp [tangentBundleToFun, hz']
        rw [hto]
        have htgt : c.chart p ∈ c.chart.target := c.chart.map_source hz'
        have hinv : tangentBundleInvFun c hc hne
            (c.chart p, tangentSpaceLinearEquiv c.chart hc hz' v) =
            ⟨c.chart.symm (c.chart p),
              (tangentSpaceLinearEquiv c.chart hc (c.chart.map_target htgt)).symm
                (tangentSpaceLinearEquiv c.chart hc hz' v)⟩ :=
          dite_eq_left_of_eq_true (eq_true htgt)
        rw [hinv]
        have hp' : c.chart.symm (c.chart p) = p := c.chart.left_inv hz'
        have hgen : ∀ (q : X) (hq : q = p) (hq_src : q ∈ c.chart.source),
            (⟨q, (tangentSpaceLinearEquiv c.chart hc hq_src).symm
              (tangentSpaceLinearEquiv c.chart hc hz' v)⟩ : FrechetTangentBundle X) =
              ⟨p, v⟩ := by
          rintro q rfl hq_src
          simp
        exact hgen (c.chart.symm (c.chart p)) hp' (c.chart.map_target htgt)
      right_inv' := fun q hq ↦ by
        classical
        have hq' : q.1 ∈ c.chart.target := hq.1
        have hinv : tangentBundleInvFun c hc hne q =
            ⟨c.chart.symm q.1,
              (tangentSpaceLinearEquiv c.chart hc (c.chart.map_target hq')).symm q.2⟩ :=
          dite_eq_left_of_eq_true (eq_true hq')
        rw [hinv]
        have hsrc : c.chart.symm q.1 ∈ c.chart.source := c.chart.map_target hq'
        have hto : tangentBundleToFun c hc
            ⟨c.chart.symm q.1, (tangentSpaceLinearEquiv c.chart hc hsrc).symm q.2⟩ =
            (c.chart (c.chart.symm q.1),
              tangentSpaceLinearEquiv c.chart hc hsrc
                ((tangentSpaceLinearEquiv c.chart hc hsrc).symm q.2)) := by
          simp [tangentBundleToFun, hsrc]
        rw [hto]
        exact Prod.ext (c.chart.right_inv hq') (by simp)
      open_source := c.chart.isOpen_source.preimage continuous_tangentBundleProj
      open_target := c.chart.isOpen_target.prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_open_iff (c.chart.isOpen_source.preimage continuous_tangentBundleProj)]
        intro V hV (c' : SomeFrechetChart X) (hc' : c' ∈ (FrechetManifold.atlas (X := X)).charts)
          (hne' : c'.chart.source.Nonempty)
        have heq : tangentBundleInvFun c' hc' hne' ⁻¹'
              (FrechetTangentBundle.proj ⁻¹' c.chart.source ∩ tangentBundleToFun c hc ⁻¹' V) ∩
              (c'.chart.target ×ˢ Set.univ) =
            (FrechetChart.transitionDomain c'.chart c.chart ×ˢ Set.univ) ∩
              (fun q : c'.Model × c'.Model ↦
                (FrechetChart.transitionMap c'.chart c.chart q.1,
                  directionalDeriv (FrechetChart.transitionMap c'.chart c.chart) q.1 q.2)) ⁻¹'
                V := by
          ext ⟨y, w⟩
          simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
          constructor
          · rintro ⟨⟨hy_src, hy_V⟩, hy_tgt⟩
            have hy_src' : c'.chart.symm y ∈ c.chart.source := by
              simpa [FrechetTangentBundle.proj, tangentBundleInvFun, hy_tgt] using hy_src
            have hdom : y ∈ FrechetChart.transitionDomain c'.chart c.chart := by
              rw [FrechetChart.transitionDomain_def]; exact ⟨hy_tgt, hy_src'⟩
            refine ⟨hdom, ?_⟩
            have hcomp := tangentBundleToFun_comp_invFun hc hc' hne' (q := (y, w)) hdom
            rwa [← hcomp]
          · rintro ⟨hdom, hV'⟩
            have hdom' := hdom
            rw [FrechetChart.transitionDomain_def] at hdom'
            refine ⟨⟨?_, ?_⟩, hdom'.1⟩
            · simpa [FrechetTangentBundle.proj, tangentBundleInvFun, hdom'.1] using hdom'.2
            · have hcomp := tangentBundleToFun_comp_invFun hc hc' hne' (q := (y, w)) hdom
              rwa [hcomp]
        rw [heq]
        have hsm := FrechetManifold.smooth_transition hc' hc
        have := c'.isFrechetSpace.isUniformAddGroup
        have := c.isFrechetSpace.isUniformAddGroup
        have := c.isFrechetSpace.t2Space
        have hcont1 : ContinuousOn (fun q : c'.Model × c'.Model ↦
              FrechetChart.transitionMap c'.chart c.chart q.1)
            (FrechetChart.transitionDomain c'.chart c.chart ×ˢ Set.univ) :=
          (hsm.continuousOn (FrechetChart.isOpen_transitionDomain _ _)).comp
            continuous_fst.continuousOn fun _ hp ↦ hp.1
        have hcont2 : ContinuousOn (fun q : c'.Model × c'.Model ↦
              directionalDeriv (FrechetChart.transitionMap c'.chart c.chart) q.1 q.2)
            (FrechetChart.transitionDomain c'.chart c.chart ×ˢ Set.univ) :=
          hsm.deriv.continuousOn ((FrechetChart.isOpen_transitionDomain _ _).prod isOpen_univ)
        exact (hcont1.prodMk hcont2).isOpen_inter_preimage
          ((FrechetChart.isOpen_transitionDomain _ _).prod isOpen_univ) hV
      continuousOn_invFun := by
        rw [continuousOn_open_iff (c.chart.isOpen_target.prod isOpen_univ)]
        intro W hW
        rw [Set.inter_comm]
        exact hW c hc hne }

/-- `FrechetTangentBundle X` is Hausdorff (`T2Space`). -/
instance instT2SpaceFrechetTangentBundle : T2Space (FrechetTangentBundle X) := by
  refine ⟨fun {z₁ z₂} hne ↦ ?_⟩
  by_cases hp : z₁.1 = z₂.1
  · obtain ⟨c, hc, hpc⟩ := FrechetManifold.covers z₁.1
    have hne_c : c.chart.source.Nonempty := ⟨z₁.1, hpc⟩
    let Φ := tangentBundleChart c hc hne_c
    have hz₁ : z₁ ∈ Φ.source := hpc
    have hz₂ : z₂ ∈ Φ.source := by
      change z₂.1 ∈ c.chart.source
      rwa [← hp]
    have hneq : Φ z₁ ≠ Φ z₂ := fun heq ↦ hne (Φ.toOpenPartialHomeomorph.injOn hz₁ hz₂ heq)
    have := c.isFrechetSpace.t2Space
    obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdisj⟩ := t2_separation hneq
    refine ⟨Φ.source ∩ Φ ⁻¹' V₁, Φ.source ∩ Φ ⁻¹' V₂,
      Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hV₁,
      Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hV₂,
      ⟨hz₁, h1⟩, ⟨hz₂, h2⟩, ?_⟩
    exact Set.disjoint_iff.2 fun z ⟨⟨_, hz1⟩, ⟨_, hz2⟩⟩ ↦ hdisj.le_bot ⟨hz1, hz2⟩
  · have := FrechetManifold.t2Space (X := X)
    obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hdisj⟩ := t2_separation hp
    exact ⟨FrechetTangentBundle.proj ⁻¹' U₁, FrechetTangentBundle.proj ⁻¹' U₂,
      hU₁.preimage continuous_tangentBundleProj, hU₂.preimage continuous_tangentBundleProj,
      hz₁, hz₂, hdisj.preimage FrechetTangentBundle.proj⟩

end TangentBundleDef

/-- Smooth Fréchet atlas on `FrechetTangentBundle X` whose transition maps are `(T, DT)`. -/
noncomputable def tangentBundleAtlas (X : Type u) [TopologicalSpace X] [FrechetManifold X] :
    FrechetAtlas (FrechetTangentBundle X) where
  charts := Set.range fun d : { c : SomeFrechetChart X //
      c ∈ (FrechetManifold.atlas (X := X)).charts ∧ c.chart.source.Nonempty } ↦
    let _ : IsFrechetSpace ℝ (d.1.Model × d.1.Model) := IsFrechetSpace.prod
    (tangentBundleChart d.1 d.2.1 d.2.2).toSomeChart
  covers z := by
    obtain ⟨c, hc, hzc⟩ := FrechetManifold.covers z.1
    have hne : c.chart.source.Nonempty := ⟨z.1, hzc⟩
    refine ⟨_, ⟨⟨c, hc, hne⟩, rfl⟩, ?_⟩
    exact hzc
  smooth_transition a₁ ha₁ a₂ ha₂ := by
    rcases ha₁ with ⟨⟨c₁, hc₁, hne₁⟩, rfl⟩
    rcases ha₂ with ⟨⟨c₂, hc₂, hne₂⟩, rfl⟩
    have := c₁.isFrechetSpace.isUniformAddGroup
    have := c₂.isFrechetSpace.isUniformAddGroup
    have := c₂.isFrechetSpace.t2Space
    have hdom_open : IsOpen (FrechetChart.transitionDomain
        (tangentBundleChart c₁ hc₁ hne₁) (tangentBundleChart c₂ hc₂ hne₂)) :=
      FrechetChart.isOpen_transitionDomain _ _
    have hdom_sub : FrechetChart.transitionDomain
        (tangentBundleChart c₁ hc₁ hne₁) (tangentBundleChart c₂ hc₂ hne₂) ⊆
        FrechetChart.transitionDomain c₁.chart c₂.chart ×ˢ Set.univ := by
      rintro ⟨y, w⟩ hy
      rw [FrechetChart.transitionDomain_def] at hy ⊢
      refine ⟨⟨hy.1.1, ?_⟩, mem_univ w⟩
      have hy2 : (tangentBundleInvFun c₁ hc₁ hne₁ (y, w)).1 ∈ c₂.chart.source := hy.2
      simpa [tangentBundleInvFun, hy.1.1] using hy2
    have hsm := FrechetManifold.smooth_transition hc₁ hc₂
    have hfst : ContDiffBastianiSmoothOn
        (fun q : c₁.Model × c₁.Model ↦ FrechetChart.transitionMap c₁.chart c₂.chart q.1)
        (FrechetChart.transitionDomain c₁.chart c₂.chart ×ˢ Set.univ) := by
      have hpre : (ContinuousLinearMap.fst ℝ c₁.Model c₁.Model) ⁻¹'
          FrechetChart.transitionDomain c₁.chart c₂.chart =
          FrechetChart.transitionDomain c₁.chart c₂.chart ×ˢ Set.univ := by ext p; simp
      rw [← hpre]
      exact hsm.comp_clm_right (FrechetChart.isOpen_transitionDomain _ _)
        (ContinuousLinearMap.fst ℝ c₁.Model c₁.Model)
    have hpair := hfst.prodMk hsm.deriv
      ((FrechetChart.isOpen_transitionDomain _ _).prod isOpen_univ)
    refine (hpair.mono hdom_sub).congr hdom_open fun ⟨y, w⟩ hy ↦ ?_
    have hy' := hdom_sub hy
    exact tangentBundleToFun_comp_invFun hc₂ hc₁ hne₁ (q := (y, w)) hy'.1

section TangentBundleManifold

/-- Helper: any closed subset of a closed chart domain `F ⊆ O` inside a topological space `Z`
(where `O` is open in `Z`) is closed in `Z`. -/
private theorem isClosed_image_val_of_subset_closed {Z : Type u} [TopologicalSpace Z]
    {O F C : Set Z} (hO : IsOpen O) (hF : IsClosed F) (hFO : F ⊆ O)
    (hC_sub : C ⊆ F) (hC_rel : IsClosed ((Subtype.val : O → Z) ⁻¹' C)) : IsClosed C := by
  rw [← isOpen_compl_iff]
  have hcomp : Cᶜ = Fᶜ ∪ (Subtype.val : O → Z) '' (((Subtype.val : O → Z) ⁻¹' C)ᶜ) := by
    ext z
    simp only [mem_compl_iff, mem_union, mem_image, Subtype.exists, mem_preimage]
    constructor
    · intro hzC
      by_cases hzF : z ∈ F
      · right; exact ⟨z, hFO hzF, hzC, rfl⟩
      · left; exact hzF
    · rintro (hzF | ⟨w, _, hwC, rfl⟩)
      · exact fun hzC ↦ hzF (hC_sub hzC)
      · exact hwC
  rw [hcomp]
  exact hF.isOpen_compl.union
    (hO.isOpenEmbedding_subtypeVal.isOpenMap _ hC_rel.isOpen_compl)

/-- Every open chart preimage `π⁻¹(c.source)` inside `FrechetTangentBundle X` is metrizable
via its chart homeomorphism onto `c.target ×ˢ Set.univ ⊆ c.Model × c.Model`. -/
private theorem metrizableSpace_tangentBundle_chartSource {X : Type u} [TopologicalSpace X]
    [FrechetManifold X] (c : SomeFrechetChart X)
    (hc : c ∈ (FrechetManifold.atlas (X := X)).charts) (hne : c.chart.source.Nonempty) :
    TopologicalSpace.MetrizableSpace
      (↥(FrechetTangentBundle.proj (X := X) ⁻¹' c.chart.source)) := by
  let Φ := tangentBundleChart c hc hne
  have _ : IsFrechetSpace ℝ (c.Model × c.Model) := IsFrechetSpace.prod
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace (c.Model × c.Model) :=
    IsFrechetSpace.isCompletelyMetrizableSpace (𝕜 := ℝ) (E := c.Model × c.Model)
  let e : ↥Φ.source ≃ₜ ↥Φ.target := Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget
  exact e.isEmbedding.metrizableSpace

/-- **Unconditional paracompactness of the tangent bundle**: for any Fréchet manifold `X`,
`FrechetTangentBundle X` is paracompact. -/
instance instParacompactSpaceFrechetTangentBundle (X : Type u) [TopologicalSpace X]
    [FrechetManifold X] : ParacompactSpace (FrechetTangentBundle X) := by
  have _ : T2Space X := FrechetManifold.t2Space (X := X)
  have _ : ParacompactSpace X := FrechetManifold.paracompactSpace (X := X)
  have _ : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  have _ : RegularSpace X := (inferInstance : T4Space X).t3Space.toRegularSpace
  choose c hc hxc using fun x : X ↦ FrechetManifold.covers x
  choose W hWx hWc hWsub using fun x : X ↦
    exists_mem_nhds_isClosed_subset ((c x).chart.isOpen_source.mem_nhds (hxc x))
  have hWo : ∀ x : X, IsOpen (interior (W x)) := fun _ ↦ isOpen_interior
  have hWcov : ⋃ x : X, interior (W x) = univ :=
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, mem_interior_iff_mem_nhds.mpr (hWx x)⟩
  obtain ⟨U, hUo, hUcov, hUlf, hUW⟩ := precise_refinement (fun x : X ↦ interior (W x)) hWo hWcov
  let F : X → Set X := fun x ↦ closure (U x)
  have hFc : ∀ x : X, IsClosed (F x) := fun _ ↦ isClosed_closure
  have hFcov : ⋃ x : X, F x = univ :=
    eq_univ_of_subset (iUnion_mono fun _ ↦ subset_closure) hUcov
  have hFlf : LocallyFinite F := hUlf.closure
  have hFsub : ∀ x : X, F x ⊆ (c x).chart.source := fun x ↦
    (closure_minimal ((hUW x).trans interior_subset) (hWc x)).trans (hWsub x)
  refine paracompactSpace_of_closed_locallyFinite_refinement fun α G hGo hGcov ↦ ?_
  let O : X → Set (FrechetTangentBundle X) :=
    fun x ↦ FrechetTangentBundle.proj ⁻¹' (c x).chart.source
  have hOo : ∀ x : X, IsOpen (O x) := fun x ↦
    (c x).chart.isOpen_source.preimage continuous_tangentBundleProj
  have hmet : ∀ x : X, TopologicalSpace.MetrizableSpace (O x) := fun x ↦
    metrizableSpace_tangentBundle_chartSource (c x) (hc x) ⟨x, hxc x⟩
  let ref := fun x : X ↦
    let _ : MetricSpace (O x) := TopologicalSpace.metrizableSpaceMetric (O x)
    TopologicalSpace.closed_locallyFinite_refinement_of_metricSpace α
      (fun a : α ↦ (Subtype.val : O x → FrechetTangentBundle X) ⁻¹' G a)
      (fun a ↦ hGo a |>.preimage continuous_subtype_val)
      (by
        ext z
        simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        exact iUnion_eq_univ_iff.mp hGcov z.1)
  choose β E hEc hEcov hElf hEref using ref
  let P : (Σ x : X, β x) → Set (FrechetTangentBundle X) := fun ⟨x, b⟩ ↦
    ((Subtype.val : O x → FrechetTangentBundle X) '' E x b) ∩
      (FrechetTangentBundle.proj ⁻¹' F x)
  have hPF_sub : ∀ x b, P ⟨x, b⟩ ⊆ FrechetTangentBundle.proj ⁻¹' F x := fun _ _ ↦
    inter_subset_right
  have hP_pre : ∀ x b, (Subtype.val : O x → FrechetTangentBundle X) ⁻¹' P ⟨x, b⟩ =
      E x b ∩ ((Subtype.val : O x → FrechetTangentBundle X) ⁻¹'
        (FrechetTangentBundle.proj ⁻¹' F x)) := fun x b ↦ by
    ext z
    simp [P]
  refine ⟨Σ x : X, β x, P, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, b⟩
    refine isClosed_image_val_of_subset_closed (hOo x)
      ((hFc x).preimage continuous_tangentBundleProj) (fun _ hx ↦ hFsub x hx)
      (hPF_sub x b) ?_
    rw [hP_pre x b]
    exact (hEc x b).inter (((hFc x).preimage continuous_tangentBundleProj).preimage
      continuous_subtype_val)
  · refine iUnion_eq_univ_iff.mpr fun z ↦ ?_
    obtain ⟨x, hxF⟩ := iUnion_eq_univ_iff.mp hFcov z.1
    have hzO : z ∈ O x := hFsub x hxF
    obtain ⟨b, hzb⟩ := iUnion_eq_univ_iff.mp (hEcov x) ⟨z, hzO⟩
    exact ⟨⟨x, b⟩, ⟨⟨⟨z, hzO⟩, hzb, rfl⟩, hxF⟩⟩
  · intro z
    let S : Set X := {x : X | z.1 ∈ F x}
    have hSfin : S.Finite := hFlf.point_finite z.1
    obtain ⟨N₁, hN₁z, hN₁sub⟩ := hFlf.eventually_subset hFc z.1 |>.exists_mem
    have hExV : ∀ x : S, ∃ V : Set (FrechetTangentBundle X),
        IsOpen V ∧ z ∈ V ∧ {b : β x.1 |
          (E x.1 b ∩ ((Subtype.val : O x.1 → FrechetTangentBundle X) ⁻¹' V)).Nonempty}.Finite := by
      rintro ⟨x, hzx⟩
      have hzO : z ∈ O x := hFsub x hzx
      obtain ⟨M, hMz, hMfin⟩ := hElf x ⟨z, hzO⟩
      obtain ⟨M₀, hM₀M, hM₀o, hzxM₀⟩ := mem_nhds_iff.mp hMz
      refine ⟨(Subtype.val : O x → FrechetTangentBundle X) '' M₀,
        (hOo x).isOpenEmbedding_subtypeVal.isOpenMap _ hM₀o, ⟨⟨z, hzO⟩, hzxM₀, rfl⟩, ?_⟩
      refine hMfin.subset fun b ⟨w, hwE, hwV⟩ ↦ ?_
      rcases hwV with ⟨u, huM₀, huw⟩
      rw [Subtype.val_injective huw] at huM₀
      exact ⟨w, hwE, hM₀M huM₀⟩
    choose V hVo hzV hVfin using hExV
    let W₀ : Set (FrechetTangentBundle X) :=
      (FrechetTangentBundle.proj ⁻¹' N₁) ∩ ⋂ x : S, V x
    have _ : Finite S := hSfin.to_subtype
    have hW₀z : W₀ ∈ 𝓝 z := by
      refine Filter.inter_mem (continuous_tangentBundleProj.continuousAt.preimage_mem_nhds hN₁z) ?_
      exact Filter.iInter_mem.mpr fun x ↦ (hVo x).mem_nhds (hzV x)
    refine ⟨W₀, hW₀z, ?_⟩
    let T : (x : X) → Set (β x) := fun x ↦
      {b : β x | ∃ hx : x ∈ S,
        (E x b ∩ ((Subtype.val : O x → FrechetTangentBundle X) ⁻¹' V ⟨x, hx⟩)).Nonempty}
    have hTfin : ∀ x ∈ S, (T x).Finite := fun x hx ↦
      (hVfin ⟨x, hx⟩).subset fun b ⟨_, hb⟩ ↦ hb
    refine (hSfin.sigma hTfin).subset ?_
    rintro ⟨x, b⟩ ⟨w, ⟨⟨⟨w', hw'O⟩, hw'E, hw'eq⟩, hwFx⟩, ⟨hwN₁, hwV⟩⟩
    subst hw'eq
    have hxS : x ∈ S := hN₁sub w'.1 hwN₁ hwFx
    exact ⟨hxS, hxS, ⟨w', hw'O⟩, hw'E, mem_iInter.mp hwV ⟨x, hxS⟩⟩
  · rintro ⟨x, b⟩
    obtain ⟨a, ha⟩ := hEref x b
    refine ⟨a, fun z ⟨⟨⟨z', hz'O⟩, hz'E, hz'eq⟩, _⟩ ↦ ?_⟩
    subst hz'eq
    exact ha hz'E

/-- **Unconditional Fréchet manifold structure on `FrechetTangentBundle X`**: for every Fréchet
manifold `X`, `FrechetTangentBundle X` carries a canonical `FrechetManifold` structure. -/
noncomputable instance instFrechetManifoldTangentBundle (X : Type u) [TopologicalSpace X]
    [FrechetManifold X] : FrechetManifold (FrechetTangentBundle X) :=
  FrechetManifold.ofAtlas (tangentBundleAtlas X)

/-- For any real Fréchet space `F`, `FrechetTangentBundle F` is canonically homeomorphic to
`F × F`. -/
noncomputable def tangentBundleHomeomorphProd (F : Type u) [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] :
    FrechetTangentBundle F ≃ₜ F × F :=
  let c := (frechetChartSelf F).toSomeChart
  let hc : c ∈ (FrechetManifold.atlas (X := F)).charts :=
    FrechetAtlas.subset_maximalAtlas _ (mem_singleton _)
  let hne : c.chart.source.Nonempty := ⟨0, mem_univ 0⟩
  { toFun := tangentBundleToFun c hc
    invFun := tangentBundleInvFun c hc hne
    left_inv := fun z ↦
      (tangentBundleChart c hc hne).left_inv (mem_univ _)
    right_inv := fun q ↦
      (tangentBundleChart c hc hne).right_inv ⟨mem_univ _, mem_univ _⟩
    continuous_toFun := by
      have hcOn := (tangentBundleChart c hc hne).continuousOn
      have huniv : (tangentBundleChart c hc hne).source = Set.univ := rfl
      exact (continuousOn_univ.mp (huniv ▸ hcOn))
    continuous_invFun := by
      have hcOn := (tangentBundleChart c hc hne).continuousOn_symm
      have huniv : (tangentBundleChart c hc hne).target = Set.univ := Set.univ_prod_univ
      exact (continuousOn_univ.mp (huniv ▸ hcOn)) }

end TangentBundleManifold

/-! ### Proposition 1.5(3): Cotangent spaces and compactly supported distributions -/

section CotangentSpaces

/-- The **cotangent space** `T_p^* X := StrongDual ℝ (T_p X)` at `p : X`. -/
abbrev FrechetCotangentSpace (X : Type u) [TopologicalSpace X] [FrechetManifold X] (p : X) :
    Type u :=
  StrongDual ℝ (FrechetTangentSpace X p)

/-- Canonical `ℝ`-linear isomorphism `FrechetCotangentSpace X p ≃ₗ[ℝ] StrongDual ℝ F` induced by
any chart covering `p`. -/
noncomputable def cotangentSpaceLinearEquiv {X : Type u} [TopologicalSpace X] [FrechetManifold X]
    {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    {p : X} (c : FrechetChart X F) (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source) :
    FrechetCotangentSpace X p ≃ₗ[ℝ] StrongDual ℝ F :=
  let e := tangentSpaceContinuousLinearEquiv c hc hp
  { toFun := fun ℓ ↦ ℓ.comp e.symm.toContinuousLinearMap
    invFun := fun μ ↦ μ.comp e.toContinuousLinearMap
    map_add' := fun ℓ₁ ℓ₂ ↦ by ext v; simp
    map_smul' := fun r ℓ ↦ by ext v; simp
    left_inv := fun ℓ ↦ by ext v; simp
    right_inv := fun μ ↦ by ext v; simp }

/-- Canonical `ℝ`-linear isomorphism between
`StrongDual ℝ (SmoothMap Ω (EuclideanSpace ℝ (Fin d)))` and the space of compactly supported
`(EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)`-valued distributions on `Ω`. -/
noncomputable def smoothMapCotangentDistribEquiv (n d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    StrongDual ℝ (SmoothMap Ω (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℝ]
      Distribution.compactSupportSubmodule Ω (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  SmoothMap.dualEquivCompactSupportDistribution

/-- Scalar specialization: canonical `ℝ`-linear isomorphism between `StrongDual ℝ (SmoothMap Ω ℝ)`
and compactly supported scalar distributions `Distribution.compactSupportSubmodule Ω ℝ`. -/
noncomputable def smoothMapRealCotangentDistribEquiv (n : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    StrongDual ℝ (SmoothMap Ω ℝ) ≃ₗ[ℝ] Distribution.compactSupportSubmodule Ω ℝ :=
  SmoothMap.dualEquivCompactSupportDistributionReal

/-- For a Fréchet manifold modelled on `SmoothMap Ω (EuclideanSpace ℝ (Fin d))`, the cotangent
space at `p` is canonically `ℝ`-linearly isomorphic to compactly supported distributions via any
chart covering `p`. -/
noncomputable def cotangentSpaceSmoothMapDistribEquiv {n d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {X : Type} [TopologicalSpace X] [FrechetManifold X]
    {p : X} (c : FrechetChart X (SmoothMap Ω (EuclideanSpace ℝ (Fin d))))
    (hc : FrechetManifold.IsChartInAtlas c) (hp : p ∈ c.source) :
    FrechetCotangentSpace X p ≃ₗ[ℝ]
      Distribution.compactSupportSubmodule Ω (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  (cotangentSpaceLinearEquiv c hc hp).trans (smoothMapCotangentDistribEquiv n d Ω)

end CotangentSpaces

end Papers.arxiv_2609_11566
