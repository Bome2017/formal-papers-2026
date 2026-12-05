module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burçin Doğan, "Parallel Radical and Screen
   Distributions on Lightlike Hypersurfaces of Indefinite Statistical Manifolds", arXiv:2609.17931
   (v1), https://arxiv.org/abs/2609.17931. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17931.MetricConnections
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Involutivity and Levi–Civita Geometry of Screen Leaves

This module formalizes Corollary 3.9 (`\label{cor:screen-leaves}`) from `\label{sec:parallel}` of
Burçin Doğan, *Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of Indefinite
Statistical Manifolds* (`arXiv:2609.17931v1`):
- Involutivity of a parallel screen distribution `L.screen` on an open subset `U ⊆ M`
  (`TauCeti.IsInvolutiveDistributionOn I L.screen U`).
- For every smooth integral manifold `(SLeaf, j)` of `L.screen`
  (`TauCeti.IsIntegralManifold J ∞ L.screen j`): the nondegenerate leaf metric `inducedLeafMetric`
  induced by `L.inducedMetric`, the leaf-level screen connections `inducedLeafScreenCovDeriv`,
  their compatibility with `∇^S` and `∇^{*S}` on `j`-related vector fields
  (`inducedLeafScreenCovDeriv_extends`), and coincidence of both restricted screen connections with
  the Levi–Civita connection of `inducedLeafMetric` (`corollary_screen_leaves`).
- Existence via Frobenius's theorem of an embedded smooth integral leaf inside `U` through every
  point `x ∈ U` when `[I.Boundaryless]` (`corollary_screen_leaves_exists_integralManifoldOn`),
  together with its global specialization `U = Set.univ`
  (`corollary_screen_leaves_exists_integralManifold`).

## Main declarations

- `leafScreenProj`, `inducedLeafMetric`, `inducedLeafScreenCovDeriv`,
  `inducedLeafScreenCovDeriv_extends`, `corollary_screen_leaves`,
  `corollary_screen_leaves_exists_integralManifoldOn`,
  `corollary_screen_leaves_exists_integralManifold`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`
  (`\label{sec:parallel}`):
  - `\label{cor:screen-leaves}`: `leafScreenProj`, `inducedLeafMetric`,
    `inducedLeafScreenCovDeriv`, `inducedLeafScreenCovDeriv_extends`, `corollary_screen_leaves`,
    `corollary_screen_leaves_exists_integralManifoldOn`,
    `corollary_screen_leaves_exists_integralManifold`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

section ScreenLeaves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {SLeaf : Type*} [TopologicalSpace SLeaf] [ChartedSpace H' SLeaf] [IsManifold J ∞ SLeaf]

private theorem mdifferentiableAt_pullbackCoord_along
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 2 M₂]
    {b : M₁ → M₂} {Z : Π x : M₁, TangentSpace I₂ (b x)} {x : M₁}
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' E₂ (b y) (Z y)) x) :
    MDifferentiableAt I₁ 𝓘(ℝ, E₂)
      (fun y ↦ (trivializationAt E₂ (TangentSpace I₂) (b x)).continuousLinearMapAt ℝ
        (b y) (Z y)) x := by
  let e := trivializationAt E₂ (TangentSpace I₂) (b x)
  have hx : b x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E₂ (TangentSpace I₂) (b x)
  have hb : MDifferentiableAt I₁ I₂ b x :=
    ((contMDiff_proj (TangentSpace I₂)).mdifferentiableAt one_ne_zero).comp x hZ
  have he_md : MDifferentiableAt (I₂.prod 𝓘(ℝ, E₂)) (I₂.prod 𝓘(ℝ, E₂)) e
      (TotalSpace.mk' E₂ (b x) (Z x)) :=
    ((e.contMDiffOn (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_source.mem_nhds ((e.coe_mem_source).2 hx))
  have htot : MDifferentiableAt I₁ 𝓘(ℝ, E₂)
      (fun y ↦ (e (TotalSpace.mk' E₂ (b y) (Z y))).2) x :=
    mdifferentiableAt_snd.comp x (he_md.comp x hZ)
  have hev : ∀ᶠ y in 𝓝 x, b y ∈ e.baseSet :=
    hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)
  refine htot.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Z y)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ SLeaf] in
private theorem pullbackCovDeriv_comp_along
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {ι : M → Mbar} {j : SLeaf → M} {W : Π x : M, TangentSpace Ibar (ι x)} {y : SLeaf}
    (hι : MDifferentiableAt I Ibar ι (j y)) (hj : MDifferentiableAt J I j y)
    (hW : MDiffAt (fun x ↦ TotalSpace.mk' Ebar (ι x) (W x)) (j y))
    (v : TangentSpace J y) :
    pullbackCovDeriv covBar (ι ∘ j) (fun z ↦ W (j z)) y v =
      pullbackCovDeriv covBar ι W (j y) (mfderiv J I j y v) := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι (j y))
  have h1 : (fun z ↦ e.continuousLinearMapAt ℝ ((ι ∘ j) z) (W (j z))) =
      (fun x ↦ e.continuousLinearMapAt ℝ (ι x) (W x)) ∘ j := rfl
  have hw : MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun x ↦ e.continuousLinearMapAt ℝ (ι x) (W x)) (j y) :=
    mdifferentiableAt_pullbackCoord_along hW
  have hmv1 : mvfderiv J (fun z ↦ e.continuousLinearMapAt ℝ ((ι ∘ j) z) (W (j z))) y v =
      mvfderiv I (fun x ↦ e.continuousLinearMapAt ℝ (ι x) (W x)) (j y) (mfderiv J I j y v) := by
    rw [h1, mvfderiv_comp_apply y hw hj v]
  have hx : ι (j y) ∈ (chartAt Hbar (ι (j y))).source := mem_chart_source Hbar (ι (j y))
  have hchart : MDifferentiableAt Ibar 𝓘(ℝ, Ebar) (extChartAt Ibar (ι (j y))) (ι (j y)) :=
    mdifferentiableAt_extChartAt (by simp [hx])
  have hmv2 : mvfderiv J (extChartAt Ibar (ι (j y)) ∘ (ι ∘ j)) y v =
      mvfderiv I (extChartAt Ibar (ι (j y)) ∘ ι) (j y) (mfderiv J I j y v) := by
    rw [← Function.comp_assoc, mvfderiv_comp_apply y (hchart.comp (j y) hι) hj v]
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact congrArg (e.symmL ℝ (ι (j y))) (congrArg₂ (· + ·) hmv1 (congrArg _ hmv2))

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_section_sum
    {ι : Type*} (s : Finset ι) {f : ι → Π x : M, TangentSpace I x} {x : M}
    (hf : ∀ i ∈ s, MDiffAt (T% (f i)) x) :
    MDiffAt (T% (fun y ↦ ∑ i ∈ s, f i y)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ((mdifferentiable_zeroSection ℝ (TangentSpace I)).mdifferentiableAt
      (x := x)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    ext
    · rfl
    · simp only [Finset.sum_empty]
      rfl
  | @insert i s hi ih =>
    refine (mdifferentiableAt_add_section (hf i (Finset.mem_insert_self i s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    ext
    · rfl
    · simp only [Finset.sum_insert hi, Pi.add_apply]
      rfl

private theorem mdifferentiableAt_mfderiv_comp
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂]
    {f : M₁ → M₂} (hf : ContMDiff I₁ I₂ ∞ f)
    {Y : Π y : M₁, TangentSpace I₁ y} {y : M₁} (hY : MDiffAt (T% Y) y) :
    MDiffAt (fun z ↦ TotalSpace.mk' E₂ (f z) (mfderiv I₁ I₂ f z (Y z))) y :=
  ((hf.contMDiff_tangentMap (m := (1 : ℕ∞)) (by simp)).mdifferentiable one_ne_zero _).comp y hY

omit [FiniteDimensional ℝ Ebar] [FiniteDimensional ℝ F] in
private theorem contMDiff_pullbackMetric_along
    (f : SLeaf → Mbar) (hf : ContMDiff J Ibar ∞ f) :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : SLeaf ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ) y
        (((mfderiv J Ibar f y).precomp ℝ).comp ((gbar (f y)).comp (mfderiv J Ibar f y)))) := by
  intro y
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let a : SLeaf → F →L[ℝ] Ebar := inTangentCoordinates J Ibar id f (mfderiv J Ibar f) y
  let q : SLeaf → Ebar →L[ℝ] Ebar →L[ℝ] ℝ := fun z ↦ gbar.inCoordinates (f y) (f z)
  have ha : ContMDiffAt J 𝓘(ℝ, F →L[ℝ] Ebar) ∞ a y :=
    (hf y).mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hq : ContMDiffAt J 𝓘(ℝ, Ebar →L[ℝ] Ebar →L[ℝ] ℝ) ∞ q y :=
    (gbar.contMDiffAt_inCoordinates (f y)
      (mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (f y))).comp y (hf y)
  have hc := (ha.clm_precomp (F₃ := ℝ)).clm_comp (hq.clm_comp ha)
  refine hc.congr_of_eventuallyEq ?_
  have hnearL : ∀ᶠ z in 𝓝 y, z ∈ (chartAt H' y).source := chart_source_mem_nhds H' y
  have hnearBar : ∀ᶠ z in 𝓝 y, f z ∈ (chartAt Hbar (f y)).source :=
    (hf y).continuousAt.preimage_mem_nhds (chart_source_mem_nhds Hbar (f y))
  filter_upwards [hnearL, hnearBar] with z hzL hzBar
  have hzB : z ∈ (trivializationAt F (TangentSpace J) y).baseSet := by simpa using hzL
  have hfzB : f z ∈ (trivializationAt Ebar (TangentSpace Ibar) (f y)).baseSet := by
    simpa using hzBar
  dsimp only [a, q, inTangentCoordinates, id_eq]
  have hinv (w : TangentSpace Ibar (f z)) :
      (trivializationAt Ebar (TangentSpace Ibar) (f y)).symm (f z)
        ((trivializationAt Ebar (TangentSpace Ibar) (f y)).continuousLinearEquivAt ℝ (f z)
          hfzB w) = w := by
    rw [← (trivializationAt Ebar (TangentSpace Ibar) (f y)).continuousLinearEquivAt_symm_apply
      ℝ (f z) hfzB, ContinuousLinearEquiv.symm_apply_apply]
  ext u v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  rw [inCoordinates_apply_eq₂ hzB hzB (by simp), gbar.inCoordinates_apply (f y) hfzB,
    ContinuousLinearMap.inCoordinates_eq hzB hfzB]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_symm_apply, hinv]

/-- Pointwise continuous linear projection `T_{j(y)} M →L[ℝ] T_y SLeaf` along `Rad(TM)_{j(y)}`
onto the differential image `range(dj_y) = L.screen (j y)` of an integral manifold `(SLeaf, j)` of
`L.screen`. -/
def leafScreenProj
    (L : LightlikeHypersurface I Ibar gbar M)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j) (y : SLeaf) :
    TangentSpace I (j y) →L[ℝ] TangentSpace J y :=
  let e := LinearEquiv.ofInjective (mfderiv J I j y).toLinearMap
    (hj.isImmersion.mfderiv_injective (by simp) y)
  let subEq := LinearEquiv.ofEq _ _ (hj.range_mfderiv y)
  let pS := (L.screen (j y)).projectionOnto (L.radicalSubspace (j y))
    (L.isCompl_screen_radicalSubspace (j y))
  LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp (subEq.symm.toLinearMap.comp pS))

omit [FiniteDimensional ℝ Ebar] [FiniteDimensional ℝ F] [IsManifold J ∞ SLeaf] in
@[simp]
theorem leafScreenProj_mfderiv
    (L : LightlikeHypersurface I Ibar gbar M)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j) (y : SLeaf)
    (u : TangentSpace J y) :
    leafScreenProj L hj y (mfderiv J I j y u) = u := by
  let e := LinearEquiv.ofInjective (mfderiv J I j y).toLinearMap
    (hj.isImmersion.mfderiv_injective (by simp) y)
  let subEq := LinearEquiv.ofEq _ _ (hj.range_mfderiv y)
  have huS : mfderiv J I j y u ∈ L.screen (j y) := by
    rw [← hj.range_mfderiv y]
    exact LinearMap.mem_range_self _ u
  change e.symm (subEq.symm ((L.screen (j y)).projectionOnto (L.radicalSubspace (j y))
    (L.isCompl_screen_radicalSubspace (j y)) (mfderiv J I j y u))) = u
  rw [Submodule.projectionOnto_apply_left (L.isCompl_screen_radicalSubspace (j y))
    ⟨mfderiv J I j y u, huS⟩]
  have hsub : subEq.symm ⟨mfderiv J I j y u, huS⟩ = e u := by
    ext; rfl
  rw [hsub, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ Ebar] [FiniteDimensional ℝ F] [IsManifold J ∞ SLeaf] in
theorem mfderiv_leafScreenProj
    (L : LightlikeHypersurface I Ibar gbar M)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j) (y : SLeaf)
    (w : TangentSpace I (j y)) :
    mfderiv J I j y (leafScreenProj L hj y w) = L.screenProj (j y) w := by
  let e := LinearEquiv.ofInjective (mfderiv J I j y).toLinearMap
    (hj.isImmersion.mfderiv_injective (by simp) y)
  let subEq := LinearEquiv.ofEq _ _ (hj.range_mfderiv y)
  let pS := (L.screen (j y)).projectionOnto (L.radicalSubspace (j y))
    (L.isCompl_screen_radicalSubspace (j y))
  have h_e : e (leafScreenProj L hj y w) = subEq.symm (pS w) := by
    change e (e.symm (subEq.symm (pS w))) = subEq.symm (pS w)
    exact e.apply_symm_apply _
  rw [L.screenProj_def]
  exact (congrArg Subtype.val h_e : _)

/-- Smooth nondegenerate semi-Riemannian metric induced on an integral manifold `(SLeaf, j)` of
the screen distribution `L.screen` by pulling back `L.inducedMetric` along `j` (equivalently,
`gbar` along `L.immersion ∘ j`). -/
def inducedLeafMetric
    (L : LightlikeHypersurface I Ibar gbar M)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j) :
    ContMDiffNondegenerateMetric (I := J) (M := SLeaf) where
  toContMDiffSection :=
    ⟨fun y ↦ (((mfderiv J Ibar (L.immersion ∘ j) y).precomp ℝ).comp
        ((gbar ((L.immersion ∘ j) y)).comp (mfderiv J Ibar (L.immersion ∘ j) y))),
      contMDiff_pullbackMetric_along (L.immersion ∘ j) (L.contMDiff_immersion.comp hj.contMDiff)⟩
  symm y := ⟨fun u v ↦ gbar.apply_comm _ _ _⟩
  nondegenerate y := by
    refine LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr ?_
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu_S : mfderiv J I j y u ∈ L.screen (j y) := by
      rw [← hj.range_mfderiv y]
      exact LinearMap.mem_range_self _ u
    have hj_md : MDifferentiableAt J I j y := hj.contMDiff.mdifferentiable (by simp) y
    have hι_md : MDifferentiableAt I Ibar L.immersion (j y) :=
      L.contMDiff_immersion.mdifferentiable (by simp) (j y)
    have horth : ∀ z ∈ L.screen (j y), L.inducedMetric (j y) (mfderiv J I j y u) z = 0 := by
      intro z hz
      rw [← hj.range_mfderiv y, LinearMap.mem_range] at hz
      obtain ⟨v, rfl⟩ := hz
      have h0 := congrArg (fun f : TangentSpace J y →ₗ[ℝ] ℝ ↦ f v) hu
      rw [LinearMap.zero_apply, ContinuousLinearMap.toBilinForm_apply] at h0
      change gbar (L.immersion (j y))
        (mfderiv J Ibar (L.immersion ∘ j) y u) (mfderiv J Ibar (L.immersion ∘ j) y v) = 0 at h0
      rw [mfderiv_comp y hι_md hj_md, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← L.inducedMetric_apply] at h0
      exact h0
    have hdj_zero : mfderiv J I j y u = 0 :=
      eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero L hu_S horth
    exact hj.isImmersion.mfderiv_injective (by simp) y (hdj_zero.trans (map_zero _).symm)

omit [FiniteDimensional ℝ Ebar] in
/-- Pointwise evaluation of `inducedLeafMetric` as the pullback of `L.inducedMetric` along `j`. -/
@[simp]
theorem inducedLeafMetric_apply
    (L : LightlikeHypersurface I Ibar gbar M)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j)
    (y : SLeaf) (u v : TangentSpace J y) :
    inducedLeafMetric L hj y u v =
      L.inducedMetric (j y) (mfderiv J I j y u) (mfderiv J I j y v) := by
  have hj_md : MDifferentiableAt J I j y := hj.contMDiff.mdifferentiable (by simp) y
  have hι_md : MDifferentiableAt I Ibar L.immersion (j y) :=
    L.contMDiff_immersion.mdifferentiable (by simp) (j y)
  change gbar (L.immersion (j y))
    (mfderiv J Ibar (L.immersion ∘ j) y u) (mfderiv J Ibar (L.immersion ∘ j) y v) = _
  rw [L.inducedMetric_apply, mfderiv_comp y hι_md hj_md, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

/-- Linear connection `∇^{S,L}` induced on an integral manifold `(SLeaf, j)` of `L.screen` by
pulling back `L.inducedCovDeriv covBar hrig` along `j` and projecting onto
`dj(T_y SLeaf) = L.screen (j y)`. -/
def inducedLeafScreenCovDeriv
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j) :
    CovariantDerivative J F (fun y : SLeaf ↦ TangentSpace J y) where
  toFun Y y :=
    (leafScreenProj L hj y).comp
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            pullbackCovDeriv (L.inducedCovDeriv covBar hrig) j
              (fun z ↦ mfderiv J I j z (Y z)) y v
          map_add' := fun _ _ ↦ pullbackCovDeriv_map_add _ _ _ _ _ _
          map_smul' := fun _ _ ↦ pullbackCovDeriv_map_smul _ _ _ _ _ _ })
  isCovariantDerivativeOnUniv :=
    { add := fun {Y₁ Y₂ y} hY₁ hY₂ _ ↦ by
        ext v
        have hsplit : (fun z ↦ mfderiv J I j z ((Y₁ + Y₂) z)) =
            fun z ↦ mfderiv J I j z (Y₁ z) + mfderiv J I j z (Y₂ z) := by
          ext z; simp only [Pi.add_apply, map_add]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, add_apply, hsplit,
          pullbackCovDeriv_add (L.inducedCovDeriv covBar hrig)
            (mdifferentiableAt_mfderiv_comp hj.contMDiff hY₁)
            (mdifferentiableAt_mfderiv_comp hj.contMDiff hY₂) v,
          map_add]
      leibniz := fun {Y g y} hY hg _ ↦ by
        ext v
        have hsplit : (fun z ↦ mfderiv J I j z ((g • Y) z)) =
            fun z ↦ g z • mfderiv J I j z (Y z) := by
          ext z; simp only [Pi.smul_apply', map_smul]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, hsplit,
          pullbackCovDeriv_smul (L.inducedCovDeriv covBar hrig)
            hg (mdifferentiableAt_mfderiv_comp hj.contMDiff hY) v,
          map_add, map_smul, leafScreenProj_mfderiv]
        abel }

/-- Pointwise evaluation of `inducedLeafScreenCovDeriv`. -/
@[simp]
theorem inducedLeafScreenCovDeriv_apply
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j)
    (Y : Π y : SLeaf, TangentSpace J y) (y : SLeaf) (v : TangentSpace J y) :
    inducedLeafScreenCovDeriv L covBar hrig hj Y y v =
      leafScreenProj L hj y
        (pullbackCovDeriv (L.inducedCovDeriv covBar hrig) j
          (fun z ↦ mfderiv J I j z (Y z)) y v) := by
  rfl

/-- **Compatibility of `inducedLeafScreenCovDeriv` with `∇^S`**: if `Z` on `SLeaf` and `W` on `M`
are `j`-related near `y` (`dj_z (Z z) = W (j z)` near `y`) with `W` differentiable at `j y`, then
`dj_y (∇^{S,L}_v Z) = ∇^S_{dj_y v} W`. -/
theorem inducedLeafScreenCovDeriv_extends
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j)
    {Z : Π y : SLeaf, TangentSpace J y} {W : Π x : M, TangentSpace I x} {y : SLeaf}
    (hW : MDiffAt (T% W) (j y))
    (hrel : ∀ᶠ z in 𝓝 y, mfderiv J I j z (Z z) = W (j z))
    (v : TangentSpace J y) :
    mfderiv J I j y (inducedLeafScreenCovDeriv L covBar hrig hj Z y v) =
      L.screenCovDeriv covBar hrig W (j y) (mfderiv J I j y v) := by
  let cov := L.inducedCovDeriv covBar hrig
  let e := trivializationAt E (TangentSpace I) (j y)
  have hpb_eq : pullbackCovDeriv cov j (fun z ↦ mfderiv J I j z (Z z)) y v =
      pullbackCovDeriv cov j (fun z ↦ W (j z)) y v := by
    have hcoord : (fun z ↦ e.continuousLinearMapAt ℝ (j z) (mfderiv J I j z (Z z))) =ᶠ[𝓝 y]
        fun z ↦ e.continuousLinearMapAt ℝ (j z) (W (j z)) :=
      hrel.mono fun z hz ↦ by dsimp only; rw [hz]
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    change e.symmL ℝ (j y) _ = e.symmL ℝ (j y) _
    rw [hcoord.mvfderiv_eq, hrel.self_of_nhds]
  rw [inducedLeafScreenCovDeriv_apply, mfderiv_leafScreenProj, hpb_eq,
    pullbackCovDeriv_comp_eq cov (hj.contMDiff.mdifferentiable (by simp) y) hW v,
    L.screenCovDeriv_apply]

private theorem inducedLeafScreenCovDeriv_isTorsionFree
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j) :
    (inducedLeafScreenCovDeriv L covBar hrig hj).IsTorsionFree := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let _ : IsManifold J 2 SLeaf := (inferInstance : IsManifold J ∞ SLeaf).of_le (by simp)
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y y hX hY
  have htor := pullbackCovDeriv_mfderiv_sub_swap_eq_mlieBracket
    (L.isTorsionFree_inducedCovDeriv hcovBar hrig)
    ((hj.contMDiff.of_le (by simp)) y) hX hY
  have hproj := congrArg (leafScreenProj L hj y) htor
  simpa only [map_sub, leafScreenProj_mfderiv, inducedLeafScreenCovDeriv_apply] using hproj

omit [FiniteDimensional ℝ F] in
private theorem pullbackCovDeriv_leaf_frame_formulas
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j)
    {y₀ : SLeaf} (hy₀U : j y₀ ∈ U)
    {Y : Π y : SLeaf, TangentSpace J y} (hY : MDiffAt (T% Y) y₀)
    (v : TangentSpace J y₀) :
    let e := trivializationAt E (TangentSpace I) (j y₀)
    let b := Module.finBasis ℝ E
    let S_Y : Π y : SLeaf, TangentSpace I (j y) := fun y ↦ mfderiv J I j y (Y y)
    let c : Fin (Module.finrank ℝ E) → SLeaf → ℝ :=
      fun i y ↦ e.localFrameCoeff I b i (j y) (S_Y y)
    pullbackCovDeriv (L.inducedCovDeriv covBar hrig) j S_Y y₀ v =
      ∑ i, (mvfderiv J (c i) y₀ v • e.localFrame (V := TangentSpace I) b i (j y₀) +
        c i y₀ • L.inducedCovDeriv covBar hrig
          (e.localFrame (V := TangentSpace I) b i) (j y₀) (mfderiv J I j y₀ v)) ∧
    pullbackCovDeriv covBar (L.immersion ∘ j)
        (fun y ↦ mfderiv J Ibar (L.immersion ∘ j) y (Y y)) y₀ v =
      mfderiv I Ibar L.immersion (j y₀)
        (pullbackCovDeriv (L.inducedCovDeriv covBar hrig) j S_Y y₀ v) +
        (∑ i, c i y₀ * L.secondFundamentalForm covBar ξ (j y₀)
          (mfderiv J I j y₀ v) (e.localFrame (V := TangentSpace I) b i (j y₀))) • N (j y₀) := by
  intro e b S_Y c
  let cov := L.inducedCovDeriv covBar hrig
  have hj_md : MDifferentiableAt J I j y₀ := hj.contMDiff.mdifferentiable (by simp) y₀
  have hι_md : MDifferentiableAt I Ibar L.immersion (j y₀) :=
    L.contMDiff_immersion.mdifferentiable (by simp) (j y₀)
  have hx₀ : j y₀ ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (j y₀)
  have hbase : ∀ᶠ y in 𝓝 y₀, j y ∈ e.baseSet :=
    hj_md.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)
  have hS_Y : MDiffAt (fun y ↦ TotalSpace.mk' E (j y) (S_Y y)) y₀ :=
    mdifferentiableAt_mfderiv_comp hj.contMDiff hY
  have hcoord : MDifferentiableAt J 𝓘(ℝ, E)
      (fun y ↦ e.continuousLinearMapAt ℝ (j y) (S_Y y)) y₀ :=
    mdifferentiableAt_pullbackCoord_along hS_Y
  have hc_diff (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt J 𝓘(ℝ) (c i) y₀ := by
    have hev : c i =ᶠ[𝓝 y₀]
        fun y ↦ (b.coord i).toContinuousLinearMap (e.continuousLinearMapAt ℝ (j y) (S_Y y)) := by
      refine hbase.mono fun y hy ↦ ?_
      have hcoeff := e.localFrameCoeff_eq_coeff (I := I) (b := b) (i := i)
        (s := extend E (S_Y y)) hy
      simp only [extend_apply_self] at hcoeff
      rw [show c i y = e.localFrameCoeff I b i (j y) (S_Y y) from rfl, hcoeff,
        ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (S_Y y)]
      rfl
    exact (((b.coord i).toContinuousLinearMap.mdifferentiableAt).comp y₀
      hcoord).congr_of_eventuallyEq hev
  have hS_exp : ∀ᶠ y in 𝓝 y₀,
      S_Y y = ∑ i, c i y • e.localFrame (V := TangentSpace I) b i (j y) := by
    refine hbase.mono fun y hy ↦ ?_
    simpa only [c, extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := extend E (S_Y y)) hy
  have hfi_md (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (T% (e.localFrame (V := TangentSpace I) b i)) (j y₀) :=
    ((e.contMDiffOn_localFrame_baseSet (1 : ℕ∞) b i).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)).mdifferentiableAt one_ne_zero
  have hfi_pull (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ TotalSpace.mk' E (j y) (e.localFrame (V := TangentSpace I) b i (j y)))
        y₀ :=
    (hfi_md i).comp y₀ hj_md
  have hterm_md (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ TotalSpace.mk' E (j y)
        (c i y • e.localFrame (V := TangentSpace I) b i (j y))) y₀ := by
    have hsm : MDifferentiableAt J 𝓘(ℝ, E)
        (fun y ↦ e.continuousLinearMapAt ℝ (j y)
          (c i y • e.localFrame (V := TangentSpace I) b i (j y))) y₀ := by
      have hc0 := mdifferentiableAt_pullbackCoord_along (hfi_pull i)
      have hev : (fun y ↦ e.continuousLinearMapAt ℝ (j y)
          (c i y • e.localFrame (V := TangentSpace I) b i (j y))) =
          fun y ↦ c i y • e.continuousLinearMapAt ℝ (j y)
            (e.localFrame (V := TangentSpace I) b i (j y)) := by
        ext y; exact map_smul _ _ _
      rw [hev]
      exact (hc_diff i).smul hc0
    rw [mdifferentiableAt_totalSpace]
    refine ⟨hj_md, hsm.congr_of_eventuallyEq (hbase.mono fun y hy ↦ ?_)⟩
    dsimp only
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hy _).symm
  have hsum_md (s : Finset (Fin (Module.finrank ℝ E))) :
      MDiffAt (fun y ↦ TotalSpace.mk' E (j y)
        (∑ i ∈ s, c i y • e.localFrame (V := TangentSpace I) b i (j y))) y₀ := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ((mdifferentiable_zeroSection ℝ (TangentSpace I)).mdifferentiableAt).comp y₀ hj_md
    | @insert i s hi ih =>
      have hsub : (fun y ↦ TotalSpace.mk' E (j y)
          (∑ k ∈ insert i s, c k y • e.localFrame (V := TangentSpace I) b k (j y))) =
          fun y ↦ TotalSpace.mk' E (j y)
            (c i y • e.localFrame (V := TangentSpace I) b i (j y) +
              ∑ k ∈ s, c k y • e.localFrame (V := TangentSpace I) b k (j y)) := by
        funext y
        exact congrArg (TotalSpace.mk' E (j y)) (Finset.sum_insert hi)
      rw [hsub, mdifferentiableAt_totalSpace]
      have hti := ((mdifferentiableAt_totalSpace I _).mp (hterm_md i)).2
      have hts := ((mdifferentiableAt_totalSpace I _).mp ih).2
      refine ⟨hj_md, (hti.add hts).congr_of_eventuallyEq (hbase.mono fun y hy ↦ ?_)⟩
      change (e (TotalSpace.mk' E (j y) _)).2 =
        (e (TotalSpace.mk' E (j y) _)).2 + (e (TotalSpace.mk' E (j y) _)).2
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy,
        ← e.continuousLinearMapAt_apply_of_mem ℝ hy,
        ← e.continuousLinearMapAt_apply_of_mem ℝ hy, map_add]
  have hpb_M : pullbackCovDeriv cov j S_Y y₀ v =
      ∑ i, (mvfderiv J (c i) y₀ v • e.localFrame (V := TangentSpace I) b i (j y₀) +
        c i y₀ • cov (e.localFrame (V := TangentSpace I) b i) (j y₀) (mfderiv J I j y₀ v)) := by
    have hcongr : pullbackCovDeriv cov j S_Y y₀ v =
        pullbackCovDeriv cov j
          (fun y ↦ ∑ i, c i y • e.localFrame (V := TangentSpace I) b i (j y)) y₀ v := by
      have hcoord_eq : (fun y ↦ e.continuousLinearMapAt ℝ (j y) (S_Y y)) =ᶠ[𝓝 y₀]
          fun y ↦ e.continuousLinearMapAt ℝ (j y)
            (∑ i, c i y • e.localFrame (V := TangentSpace I) b i (j y)) :=
        hS_exp.mono fun y hy ↦ by dsimp only; rw [hy]
      rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
      change e.symmL ℝ (j y₀) _ = e.symmL ℝ (j y₀) _
      rw [hcoord_eq.mvfderiv_eq, hS_exp.self_of_nhds]
    have hlin (s : Finset (Fin (Module.finrank ℝ E))) :
        pullbackCovDeriv cov j
            (fun y ↦ ∑ i ∈ s, c i y • e.localFrame (V := TangentSpace I) b i (j y)) y₀ v =
          ∑ i ∈ s, pullbackCovDeriv cov j
            (fun y ↦ c i y • e.localFrame (V := TangentSpace I) b i (j y)) y₀ v := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hfun : (fun y ↦ ∑ k ∈ insert i s,
            c k y • e.localFrame (V := TangentSpace I) b k (j y)) =
            fun y ↦ c i y • e.localFrame (V := TangentSpace I) b i (j y) +
              ∑ k ∈ s, c k y • e.localFrame (V := TangentSpace I) b k (j y) := by
          ext y; exact Finset.sum_insert hi
        rw [hfun, Finset.sum_insert hi, pullbackCovDeriv_add cov (hterm_md i) (hsum_md s) v, ih]
    rw [hcongr, hlin Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pullbackCovDeriv_smul cov (hc_diff i) (hfi_pull i) v,
      pullbackCovDeriv_comp_eq cov hj_md (hfi_md i) v, add_comm]
  refine ⟨hpb_M, ?_⟩
  let W_i (i : Fin (Module.finrank ℝ E)) (x : M) : TangentSpace Ibar (L.immersion x) :=
    mfderiv I Ibar L.immersion x (e.localFrame (V := TangentSpace I) b i x)
  have hWi_md (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (W_i i x)) (j y₀) :=
    mdifferentiableAt_mfderiv_comp L.contMDiff_immersion (hfi_md i)
  have hWi_pull (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar ((L.immersion ∘ j) y) (W_i i (j y))) y₀ :=
    (hWi_md i).comp y₀ hj_md
  let ex := trivializationAt Ebar (TangentSpace Ibar) (L.immersion (j y₀))
  have hx_bar : (L.immersion ∘ j) y₀ ∈ ex.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (L.immersion (j y₀))
  have hbase_bar : ∀ᶠ y in 𝓝 y₀, (L.immersion ∘ j) y ∈ ex.baseSet :=
    (hι_md.comp y₀ hj_md).continuousAt.preimage_mem_nhds (ex.open_baseSet.mem_nhds hx_bar)
  have hterm_bar (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar ((L.immersion ∘ j) y) (c i y • W_i i (j y))) y₀ := by
    have hsm : MDifferentiableAt J 𝓘(ℝ, Ebar)
        (fun y ↦ ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y) (c i y • W_i i (j y))) y₀ := by
      have hc0 := mdifferentiableAt_pullbackCoord_along (hWi_pull i)
      have hev :
          (fun y ↦ ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y) (c i y • W_i i (j y))) =
          fun y ↦ c i y • ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y) (W_i i (j y)) := by
        ext y; exact map_smul _ _ _
      rw [hev]
      exact (hc_diff i).smul hc0
    rw [mdifferentiableAt_totalSpace]
    refine ⟨hι_md.comp y₀ hj_md, hsm.congr_of_eventuallyEq (hbase_bar.mono fun y hy ↦ ?_)⟩
    dsimp only
    exact (ex.continuousLinearMapAt_apply_of_mem ℝ hy _).symm
  have hsum_bar (s : Finset (Fin (Module.finrank ℝ E))) :
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar ((L.immersion ∘ j) y)
        (∑ i ∈ s, c i y • W_i i (j y))) y₀ := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ((mdifferentiable_zeroSection ℝ (TangentSpace Ibar)).mdifferentiableAt).comp y₀
        (hι_md.comp y₀ hj_md)
    | @insert i s hi ih =>
      have hsub : (fun y ↦ TotalSpace.mk' Ebar ((L.immersion ∘ j) y)
          (∑ k ∈ insert i s, c k y • W_i k (j y))) =
          fun y ↦ TotalSpace.mk' Ebar ((L.immersion ∘ j) y)
            (c i y • W_i i (j y) + ∑ k ∈ s, c k y • W_i k (j y)) := by
        funext y
        exact congrArg (TotalSpace.mk' Ebar ((L.immersion ∘ j) y)) (Finset.sum_insert hi)
      rw [hsub, mdifferentiableAt_totalSpace]
      have hti := ((mdifferentiableAt_totalSpace Ibar _).mp (hterm_bar i)).2
      have hts := ((mdifferentiableAt_totalSpace Ibar _).mp ih).2
      refine ⟨hι_md.comp y₀ hj_md,
        (hti.add hts).congr_of_eventuallyEq (hbase_bar.mono fun y hy ↦ ?_)⟩
      change (ex (TotalSpace.mk' Ebar ((L.immersion ∘ j) y) _)).2 =
        (ex (TotalSpace.mk' Ebar ((L.immersion ∘ j) y) _)).2 +
          (ex (TotalSpace.mk' Ebar ((L.immersion ∘ j) y) _)).2
      rw [← ex.continuousLinearMapAt_apply_of_mem ℝ hy,
        ← ex.continuousLinearMapAt_apply_of_mem ℝ hy,
        ← ex.continuousLinearMapAt_apply_of_mem ℝ hy, map_add]
  have hcomp_exp : ∀ᶠ y in 𝓝 y₀,
      mfderiv J Ibar (L.immersion ∘ j) y (Y y) = ∑ i, c i y • W_i i (j y) := by
    refine hS_exp.mono fun y hy ↦ ?_
    have hj_y : MDifferentiableAt J I j y := hj.contMDiff.mdifferentiable (by simp) y
    have hι_y : MDifferentiableAt I Ibar L.immersion (j y) :=
      L.contMDiff_immersion.mdifferentiable (by simp) (j y)
    rw [mfderiv_comp y hι_y hj_y, ContinuousLinearMap.comp_apply]
    change mfderiv I Ibar L.immersion (j y) (S_Y y) = _
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have hcongr_bar :
      pullbackCovDeriv covBar (L.immersion ∘ j)
          (fun y ↦ mfderiv J Ibar (L.immersion ∘ j) y (Y y)) y₀ v =
        pullbackCovDeriv covBar (L.immersion ∘ j) (fun y ↦ ∑ i, c i y • W_i i (j y)) y₀ v := by
    have hcoord_eq : (fun y ↦ ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y)
        (mfderiv J Ibar (L.immersion ∘ j) y (Y y))) =ᶠ[𝓝 y₀]
        fun y ↦ ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y)
          (∑ i, c i y • W_i i (j y)) :=
      hcomp_exp.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    change ex.symmL ℝ (L.immersion (j y₀))
        (mvfderiv J (fun y ↦ ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y)
          (mfderiv J Ibar (L.immersion ∘ j) y (Y y))) y₀ v + _) =
      ex.symmL ℝ (L.immersion (j y₀))
        (mvfderiv J (fun y ↦ ex.continuousLinearMapAt ℝ ((L.immersion ∘ j) y)
          (∑ i, c i y • W_i i (j y))) y₀ v + _)
    rw [hcoord_eq.mvfderiv_eq, hcomp_exp.self_of_nhds]
  have hlin_bar (s : Finset (Fin (Module.finrank ℝ E))) :
      pullbackCovDeriv covBar (L.immersion ∘ j)
          (fun y ↦ ∑ i ∈ s, c i y • W_i i (j y)) y₀ v =
        ∑ i ∈ s, pullbackCovDeriv covBar (L.immersion ∘ j)
          (fun y ↦ c i y • W_i i (j y)) y₀ v := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hfun : (fun y ↦ ∑ k ∈ insert i s, c k y • W_i k (j y)) =
          fun y ↦ c i y • W_i i (j y) + ∑ k ∈ s, c k y • W_i k (j y) := by
        ext y; exact Finset.sum_insert hi
      rw [hfun, Finset.sum_insert hi,
        pullbackCovDeriv_add covBar (hterm_bar i) (hsum_bar s) v, ih]
  rw [hcongr_bar, hlin_bar Finset.univ, hpb_M, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pullbackCovDeriv_smul covBar (hc_diff i) (hWi_pull i) v,
    pullbackCovDeriv_comp_along covBar hι_md hj_md (hWi_md i) v,
    L.gauss_formula covBar hrig hy₀U (hfi_md i) (mfderiv J I j y₀ v),
    map_add, map_smul, map_smul, smul_add, smul_smul]
  dsimp only [W_i, cov]
  abel

omit [FiniteDimensional ℝ F] [IsManifold J ∞ SLeaf] in
/-- Involutivity of a parallel screen distribution `L.screen` on an open subset `U ⊆ M`. -/
theorem isInvolutiveDistributionOn_screen
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hparS : IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U) :
    TauCeti.IsInvolutiveDistributionOn I L.screen U := by
  rw [TauCeti.isInvolutiveDistributionOn_iff]
  intro V_op hV_open hVU X Y hX hY hXS hYS x hxV
  have hxU : x ∈ U := hVU hxV
  have hX_at : MDiffAt (T% X) x := hX.mdifferentiableAt (hV_open.mem_nhds hxV)
  have hY_at : MDiffAt (T% Y) x := hY.mdifferentiableAt (hV_open.mem_nhds hxV)
  let PX : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (X y)
  let PY : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Y y)
  have hX_ev : X =ᶠ[𝓝 x] PX := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    exact (L.screenProj_apply_of_mem_screen (hXS y hy)).symm
  have hY_ev : Y =ᶠ[𝓝 x] PY := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    exact (L.screenProj_apply_of_mem_screen (hYS y hy)).symm
  have hPX_at : MDiffAt (T% PX) x :=
    hX_at.congr_of_eventuallyEq (hX_ev.symm.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)
  have hPY_at : MDiffAt (T% PY) x :=
    hY_at.congr_of_eventuallyEq (hY_ev.symm.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)
  let cov := L.inducedCovDeriv covBar hrig
  have hcovY : cov Y x (X x) ∈ L.screen x := by
    have hcongr := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g (X x))
      (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY_at hPY_at Filter.univ_mem hY_ev)
    rw [hcongr]
    exact hparS hxU hPY_at (fun y _ ↦ L.screenProj_mem_screen y _) (X x)
  have hcovX : cov X x (Y x) ∈ L.screen x := by
    have hcongr := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g (Y x))
      (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hX_at hPX_at Filter.univ_mem hX_ev)
    rw [hcongr]
    exact hparS hxU hPX_at (fun y _ ↦ L.screenProj_mem_screen y _) (Y x)
  have htor := (CovariantDerivative.isTorsionFree_iff cov).mp
    (L.isTorsionFree_inducedCovDeriv hcovBar hrig) hX_at hY_at
  rw [← htor]
  exact Submodule.sub_mem (L.screen x) hcovY hcovX

/-- Suppose that both `Rad(TM)` and `S(TM)` are parallel on an open subset `U ⊆ M` with respect to
both induced connections `∇` and `∇*`, and that `∇` is a metric connection on `U`. Then:
1. The screen distribution `L.screen` is involutive on `U`
   (`TauCeti.IsInvolutiveDistributionOn I L.screen U`).
2. For every smooth integral manifold `(SLeaf, j)` of `L.screen` whose image lies in `U`, both
   restricted screen connections `inducedLeafScreenCovDeriv L covBar` and
   `inducedLeafScreenCovDeriv L covBarStar` are Levi–Civita connections of the nondegenerate
   induced leaf metric `inducedLeafMetric L hj`, and agree with
   `(inducedLeafMetric L hj).leviCivitaConnection` on every differentiable tangent vector field on
   `SLeaf`. -/
theorem corollary_screen_leaves
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    (hmet : IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) U) :
    TauCeti.IsInvolutiveDistributionOn I L.screen U ∧
      ∀ {j : SLeaf → M} (hj : TauCeti.IsIntegralManifold J ∞ L.screen j),
        Set.range j ⊆ U →
        (inducedLeafMetric L hj).IsLeviCivitaConnection
            (inducedLeafScreenCovDeriv L covBar hrig hj) ∧
          (inducedLeafMetric L hj).IsLeviCivitaConnection
            (inducedLeafScreenCovDeriv L covBarStar hrig hj) ∧
          ∀ [T2Space SLeaf] {Y : Π y : SLeaf, TangentSpace J y} {y : SLeaf},
            MDiffAt (T% Y) y → ∀ v : TangentSpace J y,
              inducedLeafScreenCovDeriv L covBar hrig hj Y y v =
                (inducedLeafMetric L hj).leviCivitaConnection Y y v ∧
              inducedLeafScreenCovDeriv L covBarStar hrig hj Y y v =
                (inducedLeafMetric L hj).leviCivitaConnection Y y v := by
  have hinv := isInvolutiveDistributionOn_screen L hstat.isTorsionFree hrig hboth.2.1
  refine ⟨hinv, ?_⟩
  intro j hj hrange
  have hK0 := ((theorem_metric_connections L hstat hrig hU hξ hN hboth).out 1 3 rfl rfl).mp hmet
  have hK_comm := ((theorem_both_distributions L hstat hrig hU hξ hN).out 1 4 rfl rfl).mp hboth |>.2
  have hconn_eq : ∀ {Y : Π y : SLeaf, TangentSpace J y} {y : SLeaf}, MDiffAt (T% Y) y →
      ∀ v : TangentSpace J y,
        inducedLeafScreenCovDeriv L covBar hrig hj Y y v =
          inducedLeafScreenCovDeriv L covBarStar hrig hj Y y v := by
    intro Y y hY v
    have hyU : j y ∈ U := hrange (Set.mem_range_self y)
    let e := trivializationAt E (TangentSpace I) (j y)
    let b := Module.finBasis ℝ E
    let S_Y : Π z : SLeaf, TangentSpace I (j z) := fun z ↦ mfderiv J I j z (Y z)
    let c : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ e.localFrameCoeff I b i (j y) (S_Y y)
    have hx₀ : j y ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (j y)
    have hfi_md (i : Fin (Module.finrank ℝ E)) :
        MDiffAt (T% (e.localFrame (V := TangentSpace I) b i)) (j y) :=
      ((e.contMDiffOn_localFrame_baseSet (1 : ℕ∞) b i).contMDiffAt
        (e.open_baseSet.mem_nhds hx₀)).mdifferentiableAt one_ne_zero
    let W : Π x : M, TangentSpace I x :=
      fun x ↦ ∑ i, c i • e.localFrame (V := TangentSpace I) b i x
    have hW_term (i : Fin (Module.finrank ℝ E)) :
        MDiffAt (T% (fun x ↦ c i • e.localFrame (V := TangentSpace I) b i x)) (j y) :=
      (mdifferentiableAt_const (c := c i)).smul_section (hfi_md i)
    have hW_md : MDiffAt (T% W) (j y) :=
      mdifferentiableAt_section_sum Finset.univ fun i _ ↦ hW_term i
    let PW : Π x : M, TangentSpace I x := fun x ↦ L.screenProj x (W x)
    have hPW_md : MDiffAt (T% PW) (j y) :=
      mdifferentiableAt_screenProj L hrig hU hyU (hξ (j y) hyU) (hN (j y) hyU) hW_md
    let Xv := coordConstVectorField (j y) (mfderiv J I j y v)
    have hPK0 : L.screenProj (j y)
        (tangentialDifferenceTensor L covBar covBarStar hrig Xv W (j y)) = 0 := by
      rw [← hK_comm (j y) hyU Xv W hW_md,
        hK0 (j y) hyU Xv PW hPW_md (fun x _ ↦ L.screenProj_mem_screen x _)]
    have hW_cov (c_amb : CovariantDerivative Ibar Ebar (fun z : Mbar ↦ TangentSpace Ibar z)) :
        L.inducedCovDeriv c_amb hrig W (j y) (Xv (j y)) =
          ∑ i, c i • L.inducedCovDeriv c_amb hrig
            (e.localFrame (V := TangentSpace I) b i) (j y) (mfderiv J I j y v) := by
      let cov_m := L.inducedCovDeriv c_amb hrig
      have hself : Xv (j y) = mfderiv J I j y v := coordConstVectorField_self (j y) _
      have hsum := congrArg
        (fun f : TangentSpace I (j y) →L[ℝ] TangentSpace I (j y) ↦ f (Xv (j y)))
        (TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ) (cov := cov_m)
          cov_m.isCovariantDerivativeOnUniv (mem_univ (j y)) fun i _ ↦ hW_term i)
      have hW_eq : W = ∑ i, fun x ↦ c i • e.localFrame (V := TangentSpace I) b i x := by
        ext x
        simp only [W, Finset.sum_apply]
      change cov_m W (j y) (Xv (j y)) = _
      rw [hW_eq, hsum, sum_apply, hself]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change cov_m ((fun _ : M ↦ c i) • e.localFrame (V := TangentSpace I) b i)
        (j y) (mfderiv J I j y v) = _
      rw [cov_m.covariantDerivative_smul_section_apply mdifferentiableAt_const (hfi_md i),
        mvfderiv_const, zero_apply, zero_smul, add_zero]
    have hpb1 := (pullbackCovDeriv_leaf_frame_formulas L covBar hrig hj hyU hY v).1
    have hpb2 := (pullbackCovDeriv_leaf_frame_formulas L covBarStar hrig hj hyU hY v).1
    have hpb_diff :
        pullbackCovDeriv (L.inducedCovDeriv covBar hrig) j S_Y y v -
          pullbackCovDeriv (L.inducedCovDeriv covBarStar hrig) j S_Y y v =
        (2 : ℝ) • tangentialDifferenceTensor L covBar covBarStar hrig Xv W (j y) := by
      rw [hpb1, hpb2, ← Finset.sum_sub_distrib, tangentialDifferenceTensor_apply, hW_cov covBar,
        hW_cov covBarStar, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num, one_smul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      module
    have hdiff_dj :
        mfderiv J I j y
          (inducedLeafScreenCovDeriv L covBar hrig hj Y y v -
            inducedLeafScreenCovDeriv L covBarStar hrig hj Y y v) = 0 := by
      rw [map_sub, inducedLeafScreenCovDeriv_apply, inducedLeafScreenCovDeriv_apply,
        mfderiv_leafScreenProj, mfderiv_leafScreenProj, ← map_sub, hpb_diff, map_smul, hPK0,
        smul_zero]
    exact sub_eq_zero.mp (hj.isImmersion.mfderiv_injective (by simp) y
      (hdiff_dj.trans (map_zero _).symm))
  have hmet_L : (inducedLeafMetric L hj).IsMetricCompatible
      (inducedLeafScreenCovDeriv L covBar hrig hj) := by
    rw [(inducedLeafMetric L hj).isMetricCompatible_def]
    intro y Y Z hY hZ v
    have hyU : j y ∈ U := hrange (Set.mem_range_self y)
    have hιj : ContMDiff J Ibar ∞ (L.immersion ∘ j) := L.contMDiff_immersion.comp hj.contMDiff
    have hmv : mvfderiv J (fun z ↦ inducedLeafMetric L hj z (Y z) (Z z)) y v =
        gbar ((L.immersion ∘ j) y)
          (pullbackCovDeriv covBar (L.immersion ∘ j)
            (fun z ↦ mfderiv J Ibar (L.immersion ∘ j) z (Y z)) y v)
          (mfderiv J Ibar (L.immersion ∘ j) y (Z y)) +
        gbar ((L.immersion ∘ j) y)
          (mfderiv J Ibar (L.immersion ∘ j) y (Y y))
          (pullbackCovDeriv covBarStar (L.immersion ∘ j)
            (fun z ↦ mfderiv J Ibar (L.immersion ∘ j) z (Z z)) y v) := by
      have heq : (fun z ↦ inducedLeafMetric L hj z (Y z) (Z z)) =
          fun z ↦ gbar ((L.immersion ∘ j) z)
            (mfderiv J Ibar (L.immersion ∘ j) z (Y z))
            (mfderiv J Ibar (L.immersion ∘ j) z (Z z)) := by
        ext z; rfl
      rw [heq]
      exact mvfderiv_apply_pullback_eq_of_areConjugateConnections hstat.areConjugate
        (mdifferentiableAt_mfderiv_comp hιj hY) (mdifferentiableAt_mfderiv_comp hιj hZ) v
    have hj_md : MDifferentiableAt J I j y := hj.contMDiff.mdifferentiable (by simp) y
    have hι_md : MDifferentiableAt I Ibar L.immersion (j y) :=
      L.contMDiff_immersion.mdifferentiable (by simp) (j y)
    have hyS : mfderiv J I j y (Y y) ∈ L.screen (j y) := by
      rw [← hj.range_mfderiv y]; exact LinearMap.mem_range_self _ (Y y)
    have hzS : mfderiv J I j y (Z y) ∈ L.screen (j y) := by
      rw [← hj.range_mfderiv y]; exact LinearMap.mem_range_self _ (Z y)
    have hpb1 := (pullbackCovDeriv_leaf_frame_formulas L covBar hrig hj hyU hY v).2
    have hpb2 := (pullbackCovDeriv_leaf_frame_formulas L covBarStar hrig hj hyU hZ v).2
    have hpair1 :
        gbar ((L.immersion ∘ j) y)
          (pullbackCovDeriv covBar (L.immersion ∘ j)
            (fun z ↦ mfderiv J Ibar (L.immersion ∘ j) z (Y z)) y v)
          (mfderiv J Ibar (L.immersion ∘ j) y (Z y)) =
        inducedLeafMetric L hj y (inducedLeafScreenCovDeriv L covBar hrig hj Y y v) (Z y) := by
      rw [hpb1, Function.comp_apply, mfderiv_comp y hι_md hj_md, ContinuousLinearMap.comp_apply,
        map_add, add_apply, gbar.apply_comm (L.immersion (j y)) (_ • N (j y)), map_smul,
        smul_eq_mul, gbar.apply_comm (L.immersion (j y)) _ (N (j y)),
        hrig.orthogonal_screen hyU hzS, mul_zero, add_zero, inducedLeafMetric_apply,
        inducedLeafScreenCovDeriv_apply, mfderiv_leafScreenProj]
      have hdecomp := L.eq_screenProj_add_transversalOneForm_smul hrig hyU
        (pullbackCovDeriv (L.inducedCovDeriv covBar hrig) j
          (fun z ↦ mfderiv J I j z (Y z)) y v)
      conv_lhs =>
        rw [← L.inducedMetric_apply, hdecomp]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        (L.mem_radicalSubspace_iff (j y) (ξ (j y))).mp (hrig.radical_mem hyU) _,
        mul_zero, add_zero]
    have hpair2 :
        gbar ((L.immersion ∘ j) y)
          (mfderiv J Ibar (L.immersion ∘ j) y (Y y))
          (pullbackCovDeriv covBarStar (L.immersion ∘ j)
            (fun z ↦ mfderiv J Ibar (L.immersion ∘ j) z (Z z)) y v) =
        inducedLeafMetric L hj y (Y y) (inducedLeafScreenCovDeriv L covBar hrig hj Z y v) := by
      rw [hpb2, Function.comp_apply, mfderiv_comp y hι_md hj_md, ContinuousLinearMap.comp_apply,
        map_add, map_smul, smul_eq_mul, gbar.apply_comm (L.immersion (j y)) _ (N (j y)),
        hrig.orthogonal_screen hyU hyS, mul_zero, add_zero, inducedLeafMetric_apply,
        hconn_eq hZ v, inducedLeafScreenCovDeriv_apply, mfderiv_leafScreenProj]
      have hdecomp := L.eq_screenProj_add_transversalOneForm_smul hrig hyU
        (pullbackCovDeriv (L.inducedCovDeriv covBarStar hrig) j
          (fun z ↦ mfderiv J I j z (Z z)) y v)
      conv_lhs =>
        rw [← L.inducedMetric_apply, hdecomp]
      simp only [map_add, map_smul, smul_eq_mul,
        (L.mem_radicalSubspace_iff_right (j y) (ξ (j y))).mp (hrig.radical_mem hyU) _,
        mul_zero, add_zero]
    rw [hmv, hpair1, hpair2]
  have hlc : (inducedLeafMetric L hj).IsLeviCivitaConnection
      (inducedLeafScreenCovDeriv L covBar hrig hj) :=
    ⟨hmet_L, (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
      (inducedLeafScreenCovDeriv_isTorsionFree L hstat.isTorsionFree hrig hj)⟩
  have hmet_star : (inducedLeafMetric L hj).IsMetricCompatible
      (inducedLeafScreenCovDeriv L covBarStar hrig hj) := by
    rw [(inducedLeafMetric L hj).isMetricCompatible_def]
    intro y Y Z hY hZ v
    rw [← hconn_eq hY v, ← hconn_eq hZ v]
    exact hmet_L.mvfderiv_eq hY hZ v
  have hlc_star : (inducedLeafMetric L hj).IsLeviCivitaConnection
      (inducedLeafScreenCovDeriv L covBarStar hrig hj) :=
    ⟨hmet_star, (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
      (inducedLeafScreenCovDeriv_isTorsionFree L hstat.isTorsionFree_star hrig hj)⟩
  refine ⟨hlc, hlc_star, fun hY v ↦ ?_⟩
  have hlc_std := (inducedLeafMetric L hj).isLeviCivitaConnection_leviCivitaConnection
  exact ⟨hlc.uniqueness hlc_std hY v, hlc_star.uniqueness hlc_std hY v⟩

private def restrictDist
    (Ω : TopologicalSpace.Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (z : Ω) :
    Submodule ℝ (TangentSpace I z) :=
  (D z.1).comap (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem restrictDist_eq_comap_mfderiv
    (Ω : TopologicalSpace.Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (z : Ω) :
    restrictDist Ω D z =
      (D z.1).comap (mfderiv I I (Subtype.val : Ω → M) z).toLinearMap := by
  rw [restrictDist, TauCeti.Manifold.mfderiv_subtype_val]
  rfl

private theorem isDistributionFrameOn_restrictDist
    {Ω : TopologicalSpace.Opens M}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {ι : Type*} {X : ι → Π y : M, TangentSpace I y} {V₀ : Set M}
    (hV₀ : IsOpen V₀) (hX : TauCeti.IsDistributionFrameOn I ∞ D X V₀) :
    TauCeti.IsDistributionFrameOn I ∞ (restrictDist Ω D)
      (fun i ↦ VectorField.mpullback I I (Subtype.val : Ω → M) (X i))
      ((Subtype.val : Ω → M) ⁻¹' V₀) := by
  have hinv (y : Ω) : (mfderiv I I (Subtype.val : Ω → M) y).IsInvertible :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) y).isInvertible_mfderiv (by simp)
  refine ⟨fun i y hy ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩
  · have hXi : CMDiffAt (⊤ : ℕ∞) (T% (X i)) y.1 :=
      (hX.contMDiffOn i).contMDiffAt (hV₀.mem_nhds hy)
    exact (hXi.mpullback_vectorField_preimage
      (contMDiff_subtype_val (I := I) (U := Ω) (n := ∞)).contMDiffAt (hinv y)
      (by simp)).contMDiffWithinAt
  · have hli : LinearIndependent ℝ (fun i ↦
        mfderiv I I (Subtype.val : Ω → M) y
          (VectorField.mpullback I I (Subtype.val : Ω → M) (X i) y)) := by
      simpa only [VectorField.mpullback_apply, (hinv y).self_apply_inverse] using
        hX.linearIndependent hy
    exact hli.of_comp (mfderiv I I (Subtype.val : Ω → M) y).toLinearMap
  · apply Submodule.map_injective_of_injective (hinv y).injective
    have hrange :
        Set.range (fun i ↦
          mfderiv I I (Subtype.val : Ω → M) y
            (VectorField.mpullback I I (Subtype.val : Ω → M) (X i) y)) =
        Set.range (fun i ↦ X i y.1) := by
      congr 1
      funext i
      exact (hinv y).self_apply_inverse _
    rw [restrictDist_eq_comap_mfderiv, Submodule.map_comap_eq_of_surjective (hinv y).surjective,
      Submodule.map_span, ← Set.range_comp]
    change Submodule.span ℝ (Set.range (fun i ↦
      mfderiv I I (Subtype.val : Ω → M) y
        (VectorField.mpullback I I (Subtype.val : Ω → M) (X i) y))) = D y.1
    rw [hrange, ← hX.span_eq hy]

private theorem isContMDiffDistribution_restrictDist
    (Ω : TopologicalSpace.Opens M) {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    TauCeti.IsContMDiffDistribution I ∞ k (restrictDist Ω D) := by
  rw [TauCeti.isContMDiffDistribution_iff]
  intro z
  obtain ⟨V₀, hV₀, hzV₀, X, hX⟩ := (TauCeti.isContMDiffDistribution_iff.mp hD) z.1
  exact ⟨(Subtype.val : Ω → M) ⁻¹' V₀, hV₀.preimage continuous_subtype_val, hzV₀, _,
    isDistributionFrameOn_restrictDist hV₀ hX⟩

private theorem isInvolutiveDistribution_restrictDist
    (Ω : TopologicalSpace.Opens M) {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (hinv : TauCeti.IsInvolutiveDistributionOn I D (Ω : Set M)) :
    TauCeti.IsInvolutiveDistribution I (restrictDist Ω D) := by
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U' hU' V W hV hW hVD hWD z hz
  obtain ⟨V₀, hV₀, hzV₀, X, hX⟩ := (TauCeti.isContMDiffDistribution_iff.mp hD) z.1
  let Y : Fin k → Π y : Ω, TangentSpace I y :=
    fun i ↦ VectorField.mpullback I I (Subtype.val : Ω → M) (X i)
  have hY : TauCeti.IsDistributionFrameOn I ∞ (restrictDist Ω D) Y
      ((Subtype.val : Ω → M) ⁻¹' V₀) :=
    isDistributionFrameOn_restrictDist hV₀ hX
  have hS_nhds : (Subtype.val : Ω → M) ⁻¹' V₀ ∈ 𝓝 z :=
    (hV₀.preimage continuous_subtype_val).mem_nhds hzV₀
  have hU'_nhds : U' ∈ 𝓝 z := hU'.mem_nhds hz
  obtain ⟨f, hf, hVf⟩ := hY.exists_mdifferentiableAt_coeff (by simp) hS_nhds
    (hV.mdifferentiableAt hU'_nhds) (eventually_of_mem hU'_nhds hVD)
  obtain ⟨g, hg, hWg⟩ := hY.exists_mdifferentiableAt_coeff (by simp) hS_nhds
    (hW.mdifferentiableAt hU'_nhds) (eventually_of_mem hU'_nhds hWD)
  have hVf' : V =ᶠ[𝓝 z] ∑ i, f i • Y i :=
    hVf.mono fun y hy ↦ hy.trans (Finset.sum_apply y Finset.univ fun i ↦ f i • Y i).symm
  have hWg' : W =ᶠ[𝓝 z] ∑ j, g j • Y j :=
    hWg.mono fun y hy ↦ hy.trans (Finset.sum_apply y Finset.univ fun j ↦ g j • Y j).symm
  rw [hVf'.mlieBracket_vectorField_eq hWg']
  refine TauCeti.mlieBracket_sum_smul_mem
    (fun i _ ↦ ((hY.contMDiffOn i).contMDiffAt hS_nhds).mdifferentiableAt (by simp))
    (fun i _ ↦ hY.isSubbundleFrameOn.apply_mem i hzV₀)
    (fun i _ j _ ↦ ?_) (fun i _ ↦ hf i) (fun j _ ↦ hg j)
  have hXi : MDiffAt (T% (X i)) z.1 :=
    ((hX.contMDiffOn i).contMDiffAt (hV₀.mem_nhds hzV₀)).mdifferentiableAt (by simp)
  have hXj : MDiffAt (T% (X j)) z.1 :=
    ((hX.contMDiffOn j).contMDiffAt (hV₀.mem_nhds hzV₀)).mdifferentiableAt (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) Ω := IsManifold.of_le (n := ∞) (by simp)
  have hbr_eq : mlieBracket I (Y i) (Y j) z =
      mpullback I I (Subtype.val : Ω → M) (mlieBracket I (X i) (X j)) z :=
    (VectorField.mpullback_mlieBracket hXi hXj
      (contMDiff_subtype_val (I := I) (U := Ω) (n := ∞)).contMDiffAt (by simp)).symm
  have hinv_z := (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) z).isInvertible_mfderiv
    (by simp)
  rw [hbr_eq, restrictDist_eq_comap_mfderiv, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mpullback_apply, hinv_z.self_apply_inverse _]
  exact hinv.mlieBracket_mem (Ω.isOpen.inter hV₀) inter_subset_left
    (((hX.contMDiffOn i).mono inter_subset_right).mdifferentiableOn (by simp))
    (((hX.contMDiffOn j).mono inter_subset_right).mdifferentiableOn (by simp))
    (fun y hy ↦ hX.isSubbundleFrameOn.apply_mem i hy.2)
    (fun y hy ↦ hX.isSubbundleFrameOn.apply_mem j hy.2)
    ⟨z.2, hzV₀⟩

omit [FiniteDimensional ℝ F] [IsManifold J ∞ SLeaf] in
/-- When `I` is boundaryless and both `Rad(TM)` and `S(TM)` are parallel on an open subset
`U ⊆ M` with `∇` metric on `U`, every point `x ∈ U` lies on an embedded smooth integral leaf
`(V, j)` of `L.screen` whose image lies in `U`, whose induced leaf metric is nondegenerate, and
whose restricted screen connections `∇^S` and `∇^{*S}` both equal its Levi–Civita connection. -/
theorem corollary_screen_leaves_exists_integralManifoldOn
    [I.Boundaryless]
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    (hmet : IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) U)
    {x : M} (hx : x ∈ U) :
    ∃ (W : Submodule ℝ E) (V : TopologicalSpace.Opens W) (u : V) (j : V → M)
      (hj : TauCeti.IsIntegralManifold 𝓘(ℝ, W) ∞ L.screen j),
      Module.finrank ℝ W = Module.finrank ℝ E - 1 ∧
        j u = x ∧ Set.range j ⊆ U ∧ Topology.IsEmbedding j ∧
        (inducedLeafMetric L hj).IsLeviCivitaConnection
          (inducedLeafScreenCovDeriv L covBar hrig hj) ∧
        (inducedLeafMetric L hj).IsLeviCivitaConnection
          (inducedLeafScreenCovDeriv L covBarStar hrig hj) ∧
        ∀ {Y : Π y : V, TangentSpace 𝓘(ℝ, W) y} {y : V},
          MDifferentiableAt 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W))
              (fun z : V ↦ TotalSpace.mk' (W : Type _) (E := TangentSpace 𝓘(ℝ, W)) z (Y z)) y →
            ∀ v : TangentSpace 𝓘(ℝ, W) y,
              inducedLeafScreenCovDeriv L covBar hrig hj Y y v =
                (inducedLeafMetric L hj).leviCivitaConnection Y y v ∧
              inducedLeafScreenCovDeriv L covBarStar hrig hj Y y v =
                (inducedLeafMetric L hj).leviCivitaConnection Y y v := by
  have hmain := corollary_screen_leaves (J := 𝓘(ℝ, E)) (SLeaf := E) L hstat hrig hU hξ hN hboth hmet
  let Ω : TopologicalSpace.Opens M := ⟨U, hU⟩
  have hDΩ := isContMDiffDistribution_restrictDist Ω L.isContMDiffDistribution_screen
  have hinvΩ := isInvolutiveDistribution_restrictDist Ω L.isContMDiffDistribution_screen hmain.1
  obtain ⟨W, _, V, u, j₀, hrank, _, _, hju₀, _, hemb₀, _, hj₀⟩ :=
    hinvΩ.exists_isIntegralManifold (m := (⊤ : ℕ∞)) (r := (∞ : ℕ∞ω))
      (by simp) (by simp) hDΩ ⟨x, hx⟩
  let j : V → M := Subtype.val ∘ j₀
  have hj : TauCeti.IsIntegralManifold 𝓘(ℝ, W) ∞ L.screen j := by
    rw [TauCeti.isIntegralManifold_iff]
    refine ⟨⟨u⟩, TauCeti.isImmersion_subtypeVal_comp_iff.mpr hj₀.isImmersion, fun y ↦ ?_⟩
    rw [TauCeti.Manifold.range_mfderiv_subtype_val_comp y, hj₀.range_mfderiv y]
    dsimp only [restrictDist, j, Function.comp_apply]
    exact Submodule.map_comap_eq_of_surjective
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (j₀ y)).surjective _
  have hju : j u = x := congrArg Subtype.val hju₀
  have hrange : Set.range j ⊆ U := fun y ⟨v, hv⟩ ↦ hv ▸ (j₀ v).2
  have hemb : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal.comp hemb₀
  have hleaf := (corollary_screen_leaves (J := 𝓘(ℝ, W)) (SLeaf := V) L hstat hrig hU hξ hN hboth
    hmet).2 hj hrange
  exact ⟨W, V, u, j, hj, hrank, hju, hrange, hemb, hleaf.1, hleaf.2.1, fun hY v ↦ hleaf.2.2 hY v⟩

omit [FiniteDimensional ℝ F] [IsManifold J ∞ SLeaf] in
/-- When `I` is boundaryless and both `Rad(TM)` and `S(TM)` are globally parallel on `M` with `∇`
metric, every point `x : M` lies on an embedded smooth integral leaf `(V, j)` of `L.screen` whose
induced leaf metric is nondegenerate and whose restricted screen connections `∇^S` and `∇^{*S}`
both equal its Levi–Civita connection. -/
theorem corollary_screen_leaves_exists_integralManifold
    [I.Boundaryless]
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging Set.univ ξ N)
    (hξ : ∀ x : M, MDiffAt (T% ξ) x)
    (hN : ∀ x : M, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace Set.univ ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace Set.univ) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen Set.univ ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen Set.univ))
    (hmet : IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) Set.univ)
    (x : M) :
    ∃ (W : Submodule ℝ E) (V : TopologicalSpace.Opens W) (u : V) (j : V → M)
      (hj : TauCeti.IsIntegralManifold 𝓘(ℝ, W) ∞ L.screen j),
      Module.finrank ℝ W = Module.finrank ℝ E - 1 ∧
        j u = x ∧ Topology.IsEmbedding j ∧
        (inducedLeafMetric L hj).IsLeviCivitaConnection
          (inducedLeafScreenCovDeriv L covBar hrig hj) ∧
        (inducedLeafMetric L hj).IsLeviCivitaConnection
          (inducedLeafScreenCovDeriv L covBarStar hrig hj) ∧
        ∀ {Y : Π y : V, TangentSpace 𝓘(ℝ, W) y} {y : V},
          MDifferentiableAt 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W))
              (fun z : V ↦ TotalSpace.mk' (W : Type _) (E := TangentSpace 𝓘(ℝ, W)) z (Y z)) y →
            ∀ v : TangentSpace 𝓘(ℝ, W) y,
              inducedLeafScreenCovDeriv L covBar hrig hj Y y v =
                (inducedLeafMetric L hj).leviCivitaConnection Y y v ∧
              inducedLeafScreenCovDeriv L covBarStar hrig hj Y y v =
                (inducedLeafMetric L hj).leviCivitaConnection Y y v := by
  obtain ⟨W, V, u, j, hj, hrank, hju, -, hemb, hlc1, hlc2, huniq⟩ :=
    corollary_screen_leaves_exists_integralManifoldOn L hstat isOpen_univ hrig
      (fun y _ ↦ hξ y) (fun y _ ↦ hN y) hboth hmet (Set.mem_univ x)
  exact ⟨W, V, u, j, hj, hrank, hju, hemb, hlc1, hlc2, fun hY v ↦ huniq hY v⟩

end ScreenLeaves

end Papers.arxiv_2609_17931

end
