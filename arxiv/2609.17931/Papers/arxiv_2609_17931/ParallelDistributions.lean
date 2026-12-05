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

public import Papers.arxiv_2609_17931.MeanConnection

import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Parallel Radical and Screen Distributions on Lightlike Hypersurfaces

This module formalizes the first part of Section 3 (`\label{sec:parallel}`) of Burçin Doğan,
*Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of Indefinite Statistical
Manifolds* (`arXiv:2609.17931v1`):
- Definition of parallel distributions (`IsParallelDistribution`), parallel projections
  (`IsParallelProjection`), and totally geodesic lightlike hypersurfaces
  (`IsTotallyGeodesicLightlike`), the geometric characterization
  `isTotallyGeodesicLightlike_iff_pullbackCovDeriv_mem_range`, and automatic differentiability of
  the screen projection along any differentiable null transversal rigging
  (`mdifferentiableAt_screenProj`).
- Necessary and sufficient conditions for `Rad(TM)` to be parallel with respect to both `∇` and
  `∇*` (`theorem_radical_both`).
- Radical–radical decomposition of `B` and `B*` and equivalence of total geodesicity with respect
  to `covBar` and `covBarStar` (`corollary_radical_totally_geodesic`).
- Necessary and sufficient conditions for `S(TM)` to be parallel with respect to both `∇` and
  `∇*` (`theorem_screen_both`).

## Main declarations

- `IsParallelDistribution`, `IsParallelProjection`, `IsTotallyGeodesicLightlike`,
  `isTotallyGeodesicLightlike_iff_pullbackCovDeriv_mem_range`, `mdifferentiableAt_screenProj`,
  `screenLocalSection`.
- `theorem_radical_both`, `corollary_radical_totally_geodesic`, `theorem_screen_both`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`
  (`\label{sec:parallel}`):
  - `\label{thm:radical-both}`: `IsParallelDistribution`, `theorem_radical_both`.
  - `\label{cor:radical-totally-geodesic}`: `IsTotallyGeodesicLightlike`,
    `isTotallyGeodesicLightlike_iff_pullbackCovDeriv_mem_range`,
    `corollary_radical_totally_geodesic`.
  - `\label{thm:screen-both}`: `theorem_screen_both`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

section ParallelDistributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

omit [FiniteDimensional ℝ E] in
/-- A subbundle/distribution `D` on `M` is **parallel** on `U` with respect to a connection
`cov` when `cov_v Y ∈ D x` for every `x ∈ U`, `v ∈ T_x M`, and differentiable section `Y` of
`D` on `U`. -/
@[expose]
def IsParallelDistribution
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (U : Set M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ U → ∀ ⦃Y : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% Y) x → (∀ y ∈ U, Y y ∈ D y) → ∀ v : TangentSpace I x, cov Y x v ∈ D x

omit [FiniteDimensional ℝ E] in
/-- A bundle endomorphism `P` of `TM` is **parallel** on `U` with respect to `cov` when
`(cov_v P)(Y) := cov_v (P Y) - P(cov_v Y) = 0` for all `x ∈ U`, `v ∈ T_x M`, and differentiable
vector fields `Y`. -/
@[expose]
def IsParallelProjection
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (U : Set M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ U → ∀ ⦃Y : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% Y) x → ∀ v : TangentSpace I x, cov (fun y ↦ P y (Y y)) x v = P x (cov Y x v)

/-- A lightlike hypersurface `L` is **totally geodesic** on `U` with respect to an ambient
connection `covBar` when its second fundamental form `B` vanishes identically on `U`. -/
@[expose]
def IsTotallyGeodesicLightlike
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x) (U : Set M) : Prop :=
  ∀ x ∈ U, L.secondFundamentalForm covBar ξ x = 0

/-- Geometric characterization of total geodesicity along a null transversal rigging `(ξ, N)` on
`U`: `L` is totally geodesic on `U` with respect to `covBar` (`B = 0`) if and only if
`(ι^* covBar)_v (dι ∘ Y) ∈ range(dι_x)` for all `x ∈ U`, differentiable vector fields `Y` at `x`,
and `v ∈ T_x M`. -/
theorem isTotallyGeodesicLightlike_iff_pullbackCovDeriv_mem_range
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) :
    IsTotallyGeodesicLightlike L covBar ξ U ↔
      ∀ ⦃x : M⦄, x ∈ U → ∀ ⦃Y : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% Y) x → ∀ v : TangentSpace I x,
          pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v ∈
            LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap := by
  constructor
  · intro htg x hx Y hY v
    rw [L.gauss_formula covBar hrig hx hY v, htg x hx]
    simp only [zero_apply, zero_smul, add_zero]
    exact ⟨L.inducedCovDeriv covBar hrig Y x v, rfl⟩
  · intro hrange x hx
    ext u v
    obtain ⟨w, hw⟩ := hrange hx (mdifferentiableAt_coordConstVectorField x v) u
    rw [zero_apply, zero_apply, L.secondFundamentalForm_def]
    have hw' :
        pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (coordConstVectorField x v y)) x u =
          mfderiv I Ibar L.immersion x w :=
      hw.symm
    rw [hw', ← L.inducedMetric_apply]
    exact (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) w

/-! ### Helper lemmas for tangent splitting, differentiability, and nondegeneracy -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ Ebar] in
theorem mdifferentiableAt_gbar_along
    {ι : M → Mbar} {Z₁ Z₂ : Π y : M, TangentSpace Ibar (ι y)} {x : M}
    (hZ₁ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₁ y)) x)
    (hZ₂ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₂ y)) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ gbar (ι y) (Z₁ y) (Z₂ y)) x := by
  have hι : MDifferentiableAt I Ibar ι x :=
    ((contMDiff_proj (TangentSpace Ibar)).mdifferentiableAt one_ne_zero).comp x hZ₁
  have hgbar_ι : MDiffAt
      (fun z ↦ TotalSpace.mk' (Ebar →L[ℝ] Ebar →L[ℝ] ℝ)
        (E := fun p : Mbar ↦ TangentSpace Ibar p →L[ℝ] TangentSpace Ibar p →L[ℝ] ℝ)
        (ι z) (gbar (ι z))) x :=
    ((gbar.contMDiff (ι x)).mdifferentiableAt (by simp)).comp x hι
  simpa [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using
    mdifferentiableWithinAt_univ.mp
      ((mdifferentiableWithinAt_totalSpace Ibar _).mp
        (hgbar_ι.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial Mbar ℝ) hZ₁ hZ₂)).2

omit [FiniteDimensional ℝ Ebar] in
theorem mdifferentiableAt_transversalOneForm_apply
    (L : LightlikeHypersurface I Ibar gbar M)
    {N : Π x : M, TangentSpace Ibar (L.immersion x)} {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ L.transversalOneForm N y (Y y)) x := by
  simp_rw [L.transversalOneForm_apply]
  have hdY :
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (mfderiv I Ibar L.immersion y (Y y)))
        x :=
    ((L.contMDiff_immersion.contMDiff_tangentMap (m := (1 : ℕ∞)) (by simp)).mdifferentiable
      one_ne_zero _).comp x hY
  exact mdifferentiableAt_gbar_along (gbar := gbar) hdY hN

/-- Along any differentiable null transversal rigging `(ξ, N)` on an open set `U`, the screen
projection `y ↦ L.screenProj y (Y y)` is automatically differentiable at `x ∈ U` whenever `Y` is
differentiable at `x`. -/
theorem mdifferentiableAt_screenProj
    (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% (fun y ↦ L.screenProj y (Y y))) x := by
  let f : M → ℝ := fun y ↦ L.transversalOneForm N y (Y y)
  have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
    mdifferentiableAt_transversalOneForm_apply L hY hN
  have hZ : MDiffAt (T% (Y + (-f) • ξ)) x :=
    mdifferentiableAt_add_section hY (hf.neg.smul_section hξ)
  refine hZ.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  ext
  · rfl
  · refine heq_of_eq ((L.screenProj_eq_sub_transversalOneForm_smul hrig hy (Y y)).trans ?_)
    simp only [Pi.add_apply, Pi.smul_apply', Pi.neg_apply, neg_smul, sub_eq_add_neg, f]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
theorem eq_zero_of_mem_screen_and_radical
    (L : LightlikeHypersurface I Ibar gbar M) {x : M} {u : TangentSpace I x}
    (huS : u ∈ L.screen x) (huR : u ∈ L.radicalSubspace x) : u = 0 := by
  have hmem : u ∈ L.screen x ⊓ L.radicalSubspace x := ⟨huS, huR⟩
  rwa [(L.isCompl_screen_radicalSubspace x).inf_eq_bot, Submodule.mem_bot] at hmem

theorem screenCovDeriv_mem_screen
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (W : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    L.screenCovDeriv covBar hrig W x v ∈ L.screen x := by
  rw [L.screenCovDeriv_apply]
  exact L.screenProj_mem_screen x _

theorem screenWeingartenOperator_mem_screen
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) (v : TangentSpace I x) :
    L.screenWeingartenOperator covBar hrig x v ∈ L.screen x := by
  rw [L.screenWeingartenOperator_apply]
  exact Submodule.neg_mem (L.screen x) (L.screenProj_mem_screen x _)

theorem mem_radicalSubspace_iff_screenProj_eq_zero
    (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u : TangentSpace I x) :
    u ∈ L.radicalSubspace x ↔ L.screenProj x u = 0 := by
  refine ⟨fun hu ↦ L.screenProj_apply_of_mem_radical hu, fun hp ↦ ?_⟩
  rw [L.eq_screenProj_add_transversalOneForm_smul hrig hx u, hp, zero_add]
  exact Submodule.smul_mem _ _ (hrig.radical_mem hx)

omit [FiniteDimensional ℝ Ebar] in
theorem eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero
    (L : LightlikeHypersurface I Ibar gbar M) {x : M} {w : TangentSpace I x}
    (hw : w ∈ L.screen x) (horth : ∀ z ∈ L.screen x, L.inducedMetric x w z = 0) :
    w = 0 := by
  have h0 : (⟨w, hw⟩ : L.screen x) = 0 :=
    (L.nondegenerate_inducedMetric_on_screen x).1 ⟨w, hw⟩ fun z ↦ horth z.1 z.2
  exact congrArg Subtype.val h0

/-- Local screen-valued vector field extending a screen vector `w ∈ L.screen x₀` around `x₀` by
projecting the coordinate-constant vector field `coordConstVectorField x₀ w` onto `L.screen`. -/
def screenLocalSection
    (L : LightlikeHypersurface I Ibar gbar M) (x₀ : M) (w : TangentSpace I x₀)
    (y : M) : TangentSpace I y :=
  L.screenProj y (coordConstVectorField x₀ w y)

omit [FiniteDimensional ℝ Ebar] in
theorem screenLocalSection_mem_screen
    (L : LightlikeHypersurface I Ibar gbar M) (x₀ : M) (w : TangentSpace I x₀) (y : M) :
    screenLocalSection L x₀ w y ∈ L.screen y :=
  L.screenProj_mem_screen y _

omit [FiniteDimensional ℝ Ebar] in
theorem screenLocalSection_apply_self
    (L : LightlikeHypersurface I Ibar gbar M) {x₀ : M} {w : TangentSpace I x₀}
    (hw : w ∈ L.screen x₀) :
    screenLocalSection L x₀ w x₀ = w := by
  simp only [screenLocalSection, coordConstVectorField_self, L.screenProj_apply_of_mem_screen hw]

theorem mdifferentiableAt_screenLocalSection
    (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U)
    (hξ : MDiffAt (T% ξ) x₀)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x₀)
    (w : TangentSpace I x₀) :
    MDiffAt (T% (screenLocalSection L x₀ w)) x₀ :=
  mdifferentiableAt_screenProj L hrig hU hx₀ hξ hN (mdifferentiableAt_coordConstVectorField x₀ w)

/-! ### Parallel radical distribution -/

/-- On an open set `U`, the following four assertions are equivalent for a lightlike hypersurface
`L` with induced connections `∇, ∇*`, mean connection `∇^0`, and difference tensor `K`:
1. `Rad(TM)` is parallel with respect to both `∇` and `∇*`;
2. `A_ξ = A*_ξ = 0` on `U`;
3. `∇^0` is a metric connection on `U` and `K(X, ξ) ∈ Rad(TM)` for all `X`;
4. `B(u, w) = B*(u, w) = 0` for all `u ∈ T_x M` and `w ∈ L.screen x` on `U`. -/
theorem theorem_radical_both
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x) :
    List.TFAE
      [ IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U,
        ∀ x ∈ U,
          L.screenWeingartenOperator covBar hrig x = 0 ∧
          L.screenWeingartenOperator covBarStar hrig x = 0,
        IsMetricHypersurfaceConnection L (meanInducedCovDeriv L covBar covBarStar hrig) U ∧
        ∀ x ∈ U, ∀ X : Π y : M, TangentSpace I y,
          tangentialDifferenceTensor L covBar covBarStar hrig X ξ x ∈ L.radicalSubspace x,
        ∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
          L.secondFundamentalForm covBar ξ x u w = 0 ∧
          L.secondFundamentalForm covBarStar ξ x u w = 0 ] := by
  have h12 :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ↔
      (∀ x ∈ U,
        L.screenWeingartenOperator covBar hrig x = 0 ∧
        L.screenWeingartenOperator covBarStar hrig x = 0) := by
    constructor
    · rintro ⟨hpar, hpar_star⟩ x hx
      refine ⟨?_, ?_⟩
      · ext v
        have hmem : L.inducedCovDeriv covBar hrig ξ x v ∈ L.radicalSubspace x :=
          hpar hx (hξ x hx) (fun _ hy ↦ hrig.radical_mem hy) v
        rw [xi_derivative L hstat.areConjugate hrig hU hx (hξ x hx) (hN x hx) v] at hmem
        have hA_rad : L.screenWeingartenOperator covBar hrig x v ∈ L.radicalSubspace x := by
          have hsub := Submodule.sub_mem (L.radicalSubspace x)
            (Submodule.smul_mem _ (-L.transversalConnectionOneForm covBarStar ξ N x v)
              (hrig.radical_mem hx)) hmem
          convert hsub using 1
          module
        exact eq_zero_of_mem_screen_and_radical L
          (screenWeingartenOperator_mem_screen L covBar hrig x v) hA_rad
      · ext v
        have hmem : L.inducedCovDeriv covBarStar hrig ξ x v ∈ L.radicalSubspace x :=
          hpar_star hx (hξ x hx) (fun _ hy ↦ hrig.radical_mem hy) v
        rw [xi_derivative_star L hstat.areConjugate hrig hU hx (hξ x hx) (hN x hx) v] at hmem
        have hA_rad : L.screenWeingartenOperator covBarStar hrig x v ∈ L.radicalSubspace x := by
          have hsub := Submodule.sub_mem (L.radicalSubspace x)
            (Submodule.smul_mem _ (-L.transversalConnectionOneForm covBar ξ N x v)
              (hrig.radical_mem hx)) hmem
          convert hsub using 1
          module
        exact eq_zero_of_mem_screen_and_radical L
          (screenWeingartenOperator_mem_screen L covBarStar hrig x v) hA_rad
    · intro hA
      have hsingle :
          ∀ {c₁ c₂ : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)},
          gbar.AreConjugateConnections c₁ c₂ →
          (∀ x ∈ U, L.screenWeingartenOperator c₁ hrig x = 0) →
          IsParallelDistribution (L.inducedCovDeriv c₁ hrig) L.radicalSubspace U := by
        intro c₁ c₂ hc hA₁ x hx Y hY hYrad v
        let f : M → ℝ := fun y ↦ L.transversalOneForm N y (Y y)
        have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
          mdifferentiableAt_transversalOneForm_apply L hY (hN x hx)
        have hev : Y =ᶠ[𝓝 x] f • ξ := by
          filter_upwards [hU.mem_nhds hx] with y hy
          have hP0 : L.screenProj y (Y y) = 0 :=
            (mem_radicalSubspace_iff_screenProj_eq_zero L hrig hy (Y y)).mp (hYrad y hy)
          calc Y y = L.screenProj y (Y y) + f y • ξ y :=
                L.eq_screenProj_add_transversalOneForm_smul hrig hy (Y y)
            _ = (f • ξ) y := by rw [hP0, zero_add]; rfl
        let cov := L.inducedCovDeriv c₁ hrig
        have hcongr := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
          (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY (hf.smul_section (hξ x hx))
            Filter.univ_mem hev)
        rw [hcongr, cov.covariantDerivative_smul_section_apply hf (hξ x hx) v]
        change f x • L.inducedCovDeriv c₁ hrig ξ x v +
          mvfderiv I f x v • ξ x ∈ L.radicalSubspace x
        rw [xi_derivative L hc hrig hU hx (hξ x hx) (hN x hx) v, hA₁ x hx]
        have hcomb :
            f x • (-(0 : TangentSpace I x →L[ℝ] TangentSpace I x) v -
              L.transversalConnectionOneForm c₂ ξ N x v • ξ x) +
            mvfderiv I f x v • ξ x =
            (mvfderiv I f x v - f x * L.transversalConnectionOneForm c₂ ξ N x v) • ξ x := by
          simp only [zero_apply, neg_zero, zero_sub]
          module
        rw [hcomb]
        exact Submodule.smul_mem _ _ (hrig.radical_mem hx)
      exact ⟨hsingle hstat.areConjugate (fun x hx ↦ (hA x hx).1),
        hsingle ((gbar.areConjugateConnections_comm covBar covBarStar).mp hstat.areConjugate)
          (fun x hx ↦ (hA x hx).2)⟩
  have h24 :
      (∀ x ∈ U,
        L.screenWeingartenOperator covBar hrig x = 0 ∧
        L.screenWeingartenOperator covBarStar hrig x = 0) ↔
      (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
        L.secondFundamentalForm covBar ξ x u w = 0 ∧
        L.secondFundamentalForm covBarStar ξ x u w = 0) := by
    constructor
    · intro hA x hx u w hw
      rw [B_shape L hstat.areConjugate hrig hU hx (hξ x hx) u hw,
        B_star_shape L hstat.areConjugate hrig hU hx (hξ x hx) u hw,
        (hA x hx).1, (hA x hx).2]
      simp
    · intro hB x hx
      refine ⟨?_, ?_⟩
      · ext u
        refine eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero L
          (screenWeingartenOperator_mem_screen L covBar hrig x u) fun w hw ↦ ?_
        rw [← B_star_shape L hstat.areConjugate hrig hU hx (hξ x hx) u hw]
        exact (hB x hx u hw).2
      · ext u
        refine eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero L
          (screenWeingartenOperator_mem_screen L covBarStar hrig x u) fun w hw ↦ ?_
        rw [← B_shape L hstat.areConjugate hrig hU hx (hξ x hx) u hw]
        exact (hB x hx u hw).1
  have h23 :
      (∀ x ∈ U,
        L.screenWeingartenOperator covBar hrig x = 0 ∧
        L.screenWeingartenOperator covBarStar hrig x = 0) ↔
      (IsMetricHypersurfaceConnection L (meanInducedCovDeriv L covBar covBarStar hrig) U ∧
        ∀ x ∈ U, ∀ X : Π y : M, TangentSpace I y,
          tangentialDifferenceTensor L covBar covBarStar hrig X ξ x ∈ L.radicalSubspace x) := by
    constructor
    · intro hA
      refine ⟨?_, ?_⟩
      · refine (meanInducedCovDeriv_isMetric_iff L hstat hrig hU hξ).mpr fun x hx ↦ ?_
        have hB := (h24.mp hA) x hx
        ext u v
        rw [zero_apply, zero_apply,
          L.eq_screenProj_add_transversalOneForm_smul hrig hx v,
          map_add, meanSecondFundamentalForm_apply,
          (hB u (L.screenProj_mem_screen x v)).1,
          (hB u (L.screenProj_mem_screen x v)).2,
          add_zero, mul_zero, zero_add, map_smul, smul_eq_mul,
          meanSecondFundamentalForm_apply_radical_eq_zero L hstat.areConjugate hrig hU hx
            (hξ x hx) u,
          mul_zero]
      · intro x hx X
        rw [tangentialDifferenceTensor_radical L hstat.areConjugate hrig hU hx
          (hξ x hx) (hN x hx) X, (hA x hx).1, (hA x hx).2]
        simp only [zero_apply, sub_self, smul_zero, zero_sub]
        exact Submodule.neg_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hrig.radical_mem hx)))
    · rintro ⟨hmet, hKrad⟩ x hx
      have hB0 := (meanInducedCovDeriv_isMetric_iff L hstat hrig hU hξ).mp hmet x hx
      have hsum : ∀ u : TangentSpace I x,
          L.screenWeingartenOperator covBar hrig x u +
            L.screenWeingartenOperator covBarStar hrig x u = 0 := by
        intro u
        refine eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero L
          (Submodule.add_mem _
            (screenWeingartenOperator_mem_screen L covBar hrig x u)
            (screenWeingartenOperator_mem_screen L covBarStar hrig x u)) fun w hw ↦ ?_
        have h0 : meanSecondFundamentalForm L covBar covBarStar ξ x u w = 0 := by
          rw [hB0]; simp
        rw [meanSecondFundamentalForm_apply,
          B_shape L hstat.areConjugate hrig hU hx (hξ x hx) u hw,
          B_star_shape L hstat.areConjugate hrig hU hx (hξ x hx) u hw] at h0
        simp only [map_add, add_apply]
        linarith
      have hdiff : ∀ u : TangentSpace I x,
          L.screenWeingartenOperator covBar hrig x u -
            L.screenWeingartenOperator covBarStar hrig x u = 0 := by
        intro u
        have hK := hKrad x hx (coordConstVectorField x u)
        rw [tangentialDifferenceTensor_radical L hstat.areConjugate hrig hU hx
          (hξ x hx) (hN x hx), coordConstVectorField_self] at hK
        have hSmem : -(1 / 2 : ℝ) •
            (L.screenWeingartenOperator covBar hrig x u -
              L.screenWeingartenOperator covBarStar hrig x u) ∈ L.screen x :=
          Submodule.smul_mem _ _ (Submodule.sub_mem _
            (screenWeingartenOperator_mem_screen L covBar hrig x u)
            (screenWeingartenOperator_mem_screen L covBarStar hrig x u))
        have hRmem : -(1 / 2 : ℝ) •
            (L.screenWeingartenOperator covBar hrig x u -
              L.screenWeingartenOperator covBarStar hrig x u) ∈ L.radicalSubspace x := by
          have hrad2 : (1 / 2 : ℝ) •
              (L.transversalConnectionOneForm covBarStar ξ N x u -
                L.transversalConnectionOneForm covBar ξ N x u) • ξ x ∈
              L.radicalSubspace x :=
            Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hrig.radical_mem hx))
          simpa only [sub_add_cancel] using Submodule.add_mem (L.radicalSubspace x) hK hrad2
        have h0 := eq_zero_of_mem_screen_and_radical L hSmem hRmem
        have hmul := congrArg (fun z : TangentSpace I x ↦ (-2 : ℝ) • z) h0
        simpa [smul_smul] using hmul
      refine ⟨?_, ?_⟩
      · ext u
        have hs := hsum u
        have hd := hdiff u
        have h2u : (2 : ℝ) • L.screenWeingartenOperator covBar hrig x u = 0 := by
          calc (2 : ℝ) • L.screenWeingartenOperator covBar hrig x u
            _ = (L.screenWeingartenOperator covBar hrig x u +
                  L.screenWeingartenOperator covBarStar hrig x u) +
                (L.screenWeingartenOperator covBar hrig x u -
                  L.screenWeingartenOperator covBarStar hrig x u) := by module
            _ = 0 := by rw [hs, hd, add_zero]
        simpa [smul_smul] using congrArg (fun z : TangentSpace I x ↦ (1 / 2 : ℝ) • z) h2u
      · ext u
        have hs := hsum u
        have hd := hdiff u
        have h2u : (2 : ℝ) • L.screenWeingartenOperator covBarStar hrig x u = 0 := by
          calc (2 : ℝ) • L.screenWeingartenOperator covBarStar hrig x u
            _ = (L.screenWeingartenOperator covBar hrig x u +
                  L.screenWeingartenOperator covBarStar hrig x u) -
                (L.screenWeingartenOperator covBar hrig x u -
                  L.screenWeingartenOperator covBarStar hrig x u) := by module
            _ = 0 := by rw [hs, hd, sub_zero]
        simpa [smul_smul] using congrArg (fun z : TangentSpace I x ↦ (1 / 2 : ℝ) • z) h2u
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- If `Rad(TM)` is parallel on `U` with respect to both `∇` and `∇*`, then
`B(u, v) = η(u) η(v) B(ξ, ξ)` and `B*(u, v) = -η(u) η(v) B(ξ, ξ)`, and `L` is totally geodesic
with respect to `covBar` if and only if it is totally geodesic with respect to `covBarStar`, if and
only if `B(ξ, ξ) = 0` on `U`. -/
theorem corollary_radical_totally_geodesic
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hrad :
      IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
      IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) :
    (∀ x ∈ U, ∀ u v : TangentSpace I x,
      L.secondFundamentalForm covBar ξ x u v =
        L.transversalOneForm N x u * L.transversalOneForm N x v *
          L.secondFundamentalForm covBar ξ x (ξ x) (ξ x) ∧
      L.secondFundamentalForm covBarStar ξ x u v =
        -(L.transversalOneForm N x u * L.transversalOneForm N x v *
          L.secondFundamentalForm covBar ξ x (ξ x) (ξ x))) ∧
    ((IsTotallyGeodesicLightlike L covBar ξ U ↔
        IsTotallyGeodesicLightlike L covBarStar ξ U) ∧
      (IsTotallyGeodesicLightlike L covBar ξ U ↔
        ∀ x ∈ U, L.secondFundamentalForm covBar ξ x (ξ x) (ξ x) = 0)) := by
  have hB_screen := ((theorem_radical_both L hstat hrig hU hξ hN).out 1 4).mp hrad
  have hforms : ∀ x ∈ U, ∀ u v : TangentSpace I x,
      L.secondFundamentalForm covBar ξ x u v =
        L.transversalOneForm N x u * L.transversalOneForm N x v *
          L.secondFundamentalForm covBar ξ x (ξ x) (ξ x) ∧
      L.secondFundamentalForm covBarStar ξ x u v =
        -(L.transversalOneForm N x u * L.transversalOneForm N x v *
          L.secondFundamentalForm covBar ξ x (ξ x) (ξ x)) := by
    intro x hx u v
    have hu := L.eq_screenProj_add_transversalOneForm_smul hrig hx u
    have hv := L.eq_screenProj_add_transversalOneForm_smul hrig hx v
    have hPu := L.screenProj_mem_screen x u
    have hPv := L.screenProj_mem_screen x v
    have hB_Pv : L.secondFundamentalForm covBar ξ x u (L.screenProj x v) = 0 :=
      (hB_screen x hx u hPv).1
    have hB_Pu : L.secondFundamentalForm covBar ξ x (L.screenProj x u) (ξ x) = 0 := by
      rw [L.secondFundamentalForm_comm hstat.isTorsionFree hrig hx]
      exact (hB_screen x hx (ξ x) hPu).1
    have hBs_Pv : L.secondFundamentalForm covBarStar ξ x u (L.screenProj x v) = 0 :=
      (hB_screen x hx u hPv).2
    have hBs_Pu : L.secondFundamentalForm covBarStar ξ x (L.screenProj x u) (ξ x) = 0 := by
      rw [L.secondFundamentalForm_comm hstat.isTorsionFree_star hrig hx]
      exact (hB_screen x hx (ξ x) hPu).2
    have hB_val : L.secondFundamentalForm covBar ξ x u v =
        L.transversalOneForm N x u * L.transversalOneForm N x v *
          L.secondFundamentalForm covBar ξ x (ξ x) (ξ x) := by
      conv_lhs => rw [hv]
      rw [map_add, hB_Pv, zero_add, map_smul, smul_eq_mul]
      conv_lhs => rw [hu]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hB_Pu, zero_add]
      ring
    have hBs_val : L.secondFundamentalForm covBarStar ξ x u v =
        -(L.transversalOneForm N x u * L.transversalOneForm N x v *
          L.secondFundamentalForm covBar ξ x (ξ x) (ξ x)) := by
      conv_lhs => rw [hv]
      rw [map_add, hBs_Pv, zero_add, map_smul, smul_eq_mul]
      conv_lhs => rw [hu]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hBs_Pu, zero_add]
      have hxi_sum := B_xi_add_B_star_xi L hstat.areConjugate hrig hU hx (hξ x hx) (ξ x)
      have hxi_eq : L.secondFundamentalForm covBarStar ξ x (ξ x) (ξ x) =
          -L.secondFundamentalForm covBar ξ x (ξ x) (ξ x) := by linarith
      rw [hxi_eq]
      ring
    exact ⟨hB_val, hBs_val⟩
  refine ⟨hforms, ?_, ?_⟩
  · constructor
    · intro htg x hx
      ext u v
      rw [zero_apply, zero_apply, (hforms x hx u v).2, htg x hx,
        zero_apply, zero_apply, mul_zero, neg_zero]
    · intro htg x hx
      ext u v
      have h0 : L.secondFundamentalForm covBarStar ξ x (ξ x) (ξ x) = 0 := by
        rw [htg x hx]; simp
      rw [(hforms x hx (ξ x) (ξ x)).2,
        L.transversalOneForm_apply_radical_section hrig hx] at h0
      have hBxi : L.secondFundamentalForm covBar ξ x (ξ x) (ξ x) = 0 := by
        linarith
      rw [zero_apply, zero_apply, (hforms x hx u v).1, hBxi, mul_zero]
  · constructor
    · intro htg x hx
      rw [htg x hx]; simp
    · intro hBxi x hx
      ext u v
      rw [zero_apply, zero_apply, (hforms x hx u v).1, hBxi x hx, mul_zero]

/-! ### Parallel screen distribution -/

/-- On an open set `U`, the following four assertions are equivalent for the screen distribution
`L.screen`:
1. `S(TM)` is parallel with respect to both `∇` and `∇*`;
2. `C = C* = 0` on `TM × S(TM)`;
3. `A_N X, A*_N X ∈ Rad(TM)` for all `X`;
4. `S(TM)` is parallel with respect to `∇^0` and `K(X, W) ∈ S(TM)` for all `X` and
   `W ∈ Γ(S(TM))`. -/
theorem theorem_screen_both
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x) :
    List.TFAE
      [ IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U,
        ∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
          L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
          L.screenSecondFundamentalForm covBar N x u w = 0,
        ∀ x ∈ U, ∀ u : TangentSpace I x,
          L.weingartenOperator covBarStar hrig x u ∈ L.radicalSubspace x ∧
          L.weingartenOperator covBar hrig x u ∈ L.radicalSubspace x,
        IsParallelDistribution (meanInducedCovDeriv L covBar covBarStar hrig) L.screen U ∧
        ∀ x ∈ U, ∀ (X W : Π y : M, TangentSpace I y),
          MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
          tangentialDifferenceTensor L covBar covBarStar hrig X W x ∈ L.screen x ] := by
  have h12 :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U) ↔
      (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
        L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
        L.screenSecondFundamentalForm covBar N x u w = 0) := by
    constructor
    · rintro ⟨hpar, hpar_star⟩ x hx u w hw
      have hW := mdifferentiableAt_screenLocalSection L hrig hU hx (hξ x hx) (hN x hx) w
      have hWS : ∀ y ∈ U, screenLocalSection L x w y ∈ L.screen y :=
        fun y _ ↦ screenLocalSection_mem_screen L x w y
      have hWx := screenLocalSection_apply_self L hw
      refine ⟨?_, ?_⟩
      · have hmem := hpar hx hW hWS u
        rw [screen_gauss_formula L hstat.areConjugate hrig hU hx hW (hN x hx) hWS u,
          hWx] at hmem
        have hrad : L.screenSecondFundamentalForm covBarStar N x u w • ξ x ∈ L.screen x := by
          simpa only [add_sub_cancel_left] using
            Submodule.sub_mem (L.screen x) hmem
              (screenCovDeriv_mem_screen L covBar hrig (screenLocalSection L x w) x u)
        have hrad_r : L.screenSecondFundamentalForm covBarStar N x u w • ξ x ∈
            L.radicalSubspace x :=
          Submodule.smul_mem _ _ (hrig.radical_mem hx)
        have h0 := eq_zero_of_mem_screen_and_radical L hrad hrad_r
        have hη := congrArg (L.transversalOneForm N x) h0
        simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
          smul_eq_mul, mul_one, map_zero] at hη
        exact hη
      · have hmem := hpar_star hx hW hWS u
        rw [screen_gauss_formula_star L hstat.areConjugate hrig hU hx hW (hN x hx) hWS u,
          hWx] at hmem
        have hrad : L.screenSecondFundamentalForm covBar N x u w • ξ x ∈ L.screen x := by
          simpa only [add_sub_cancel_left] using
            Submodule.sub_mem (L.screen x) hmem
              (screenCovDeriv_mem_screen L covBarStar hrig (screenLocalSection L x w) x u)
        have hrad_r : L.screenSecondFundamentalForm covBar N x u w • ξ x ∈
            L.radicalSubspace x :=
          Submodule.smul_mem _ _ (hrig.radical_mem hx)
        have h0 := eq_zero_of_mem_screen_and_radical L hrad hrad_r
        have hη := congrArg (L.transversalOneForm N x) h0
        simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
          smul_eq_mul, mul_one, map_zero] at hη
        exact hη
    · intro hC
      refine ⟨?_, ?_⟩
      · intro x hx W hW hWS v
        rw [screen_gauss_formula L hstat.areConjugate hrig hU hx hW (hN x hx) hWS v,
          (hC x hx v (hWS x hx)).1, zero_smul, add_zero]
        exact screenCovDeriv_mem_screen L covBar hrig W x v
      · intro x hx W hW hWS v
        rw [screen_gauss_formula_star L hstat.areConjugate hrig hU hx hW (hN x hx) hWS v,
          (hC x hx v (hWS x hx)).2, zero_smul, add_zero]
        exact screenCovDeriv_mem_screen L covBarStar hrig W x v
  have h23 :
      (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
        L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
        L.screenSecondFundamentalForm covBar N x u w = 0) ↔
      (∀ x ∈ U, ∀ u : TangentSpace I x,
        L.weingartenOperator covBarStar hrig x u ∈ L.radicalSubspace x ∧
        L.weingartenOperator covBar hrig x u ∈ L.radicalSubspace x) := by
    constructor
    · intro hC x hx u
      refine ⟨?_, ?_⟩
      · rw [L.mem_radicalSubspace_iff_forall_screen_eq_zero]
        intro w hw
        rw [← C_shape L covBarStar hrig hx u hw]
        exact (hC x hx u hw).1
      · rw [L.mem_radicalSubspace_iff_forall_screen_eq_zero]
        intro w hw
        rw [← C_star_shape L covBar hrig hx u hw]
        exact (hC x hx u hw).2
    · intro hAN x hx u w hw
      refine ⟨?_, ?_⟩
      · rw [C_shape L covBarStar hrig hx u hw]
        exact (L.mem_radicalSubspace_iff_forall_screen_eq_zero x _).mp (hAN x hx u).1 w hw
      · rw [C_star_shape L covBar hrig hx u hw]
        exact (L.mem_radicalSubspace_iff_forall_screen_eq_zero x _).mp (hAN x hx u).2 w hw
  have h24 :
      (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
        L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
        L.screenSecondFundamentalForm covBar N x u w = 0) ↔
      (IsParallelDistribution (meanInducedCovDeriv L covBar covBarStar hrig) L.screen U ∧
        ∀ x ∈ U, ∀ (X W : Π y : M, TangentSpace I y),
          MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
          tangentialDifferenceTensor L covBar covBarStar hrig X W x ∈ L.screen x) := by
    constructor
    · intro hC
      refine ⟨?_, ?_⟩
      · intro x hx W hW hWS v
        have hsplit := (meanInducedCovDeriv_and_difference_screen L hstat.areConjugate hrig
          hU hx hW (hN x hx) hWS (coordConstVectorField x v)).1
        rw [coordConstVectorField_self] at hsplit
        rw [hsplit, (hC x hx v (hWS x hx)).1, (hC x hx v (hWS x hx)).2,
          add_zero, zero_smul, smul_zero, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (screenCovDeriv_mem_screen L covBar hrig W x v)
          (screenCovDeriv_mem_screen L covBarStar hrig W x v))
      · intro x hx X W hW hWS
        have hsplit := (meanInducedCovDeriv_and_difference_screen L hstat.areConjugate hrig
          hU hx hW (hN x hx) hWS X).2
        rw [hsplit, (hC x hx (X x) (hWS x hx)).1, (hC x hx (X x) (hWS x hx)).2,
          sub_self, zero_smul, smul_zero, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (screenCovDeriv_mem_screen L covBar hrig W x (X x))
          (screenCovDeriv_mem_screen L covBarStar hrig W x (X x)))
    · rintro ⟨hpar0, hKS⟩ x hx u w hw
      have hW := mdifferentiableAt_screenLocalSection L hrig hU hx (hξ x hx) (hN x hx) w
      have hWS : ∀ y ∈ U, screenLocalSection L x w y ∈ L.screen y :=
        fun y _ ↦ screenLocalSection_mem_screen L x w y
      have hWx := screenLocalSection_apply_self L hw
      have hsplit := meanInducedCovDeriv_and_difference_screen L hstat.areConjugate hrig
        hU hx hW (hN x hx) hWS (coordConstVectorField x u)
      rw [coordConstVectorField_self, hWx] at hsplit
      have hsum_zero : L.screenSecondFundamentalForm covBarStar N x u w +
          L.screenSecondFundamentalForm covBar N x u w = 0 := by
        have hmem := hpar0 hx hW hWS u
        rw [hsplit.1] at hmem
        have hSpart : (1 / 2 : ℝ) •
            (L.screenCovDeriv covBar hrig (screenLocalSection L x w) x u +
              L.screenCovDeriv covBarStar hrig (screenLocalSection L x w) x u) ∈ L.screen x :=
          Submodule.smul_mem _ _ (Submodule.add_mem _
            (screenCovDeriv_mem_screen L covBar hrig _ x u)
            (screenCovDeriv_mem_screen L covBarStar hrig _ x u))
        have hRpart : (1 / 2 : ℝ) •
            ((L.screenSecondFundamentalForm covBarStar N x u w +
              L.screenSecondFundamentalForm covBar N x u w) • ξ x) ∈ L.screen x := by
          simpa only [add_sub_cancel_left] using Submodule.sub_mem (L.screen x) hmem hSpart
        have hRrad : (1 / 2 : ℝ) •
            ((L.screenSecondFundamentalForm covBarStar N x u w +
              L.screenSecondFundamentalForm covBar N x u w) • ξ x) ∈ L.radicalSubspace x :=
          Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hrig.radical_mem hx))
        have h0 := eq_zero_of_mem_screen_and_radical L hRpart hRrad
        have hη := congrArg (L.transversalOneForm N x) h0
        simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
          smul_eq_mul, mul_one, map_zero] at hη
        linarith
      have hdiff_zero : L.screenSecondFundamentalForm covBarStar N x u w -
          L.screenSecondFundamentalForm covBar N x u w = 0 := by
        have hmem := hKS x hx (coordConstVectorField x u) (screenLocalSection L x w) hW hWS
        rw [hsplit.2] at hmem
        have hSpart : (1 / 2 : ℝ) •
            (L.screenCovDeriv covBar hrig (screenLocalSection L x w) x u -
              L.screenCovDeriv covBarStar hrig (screenLocalSection L x w) x u) ∈ L.screen x :=
          Submodule.smul_mem _ _ (Submodule.sub_mem _
            (screenCovDeriv_mem_screen L covBar hrig _ x u)
            (screenCovDeriv_mem_screen L covBarStar hrig _ x u))
        have hRpart : (1 / 2 : ℝ) •
            ((L.screenSecondFundamentalForm covBarStar N x u w -
              L.screenSecondFundamentalForm covBar N x u w) • ξ x) ∈ L.screen x := by
          simpa only [add_sub_cancel_left] using Submodule.sub_mem (L.screen x) hmem hSpart
        have hRrad : (1 / 2 : ℝ) •
            ((L.screenSecondFundamentalForm covBarStar N x u w -
              L.screenSecondFundamentalForm covBar N x u w) • ξ x) ∈ L.radicalSubspace x :=
          Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hrig.radical_mem hx))
        have h0 := eq_zero_of_mem_screen_and_radical L hRpart hRrad
        have hη := congrArg (L.transversalOneForm N x) h0
        simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
          smul_eq_mul, mul_one, map_zero] at hη
        linarith
      exact ⟨by linarith, by linarith⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

end ParallelDistributions

end Papers.arxiv_2609_17931

end
