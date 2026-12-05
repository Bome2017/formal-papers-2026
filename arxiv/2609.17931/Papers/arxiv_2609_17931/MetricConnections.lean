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

public import Papers.arxiv_2609_17931.SimultaneousParallel

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Metric Induced Connections and Radical Rigidity

This module formalizes metric induced connections and radical rigidity of the tangential
difference tensor from `\label{sec:parallel}` of Burçin Doğan, *Parallel Radical and Screen
Distributions on Lightlike Hypersurfaces of Indefinite Statistical Manifolds*
(`arXiv:2609.17931v1`):
- Symmetry of the tangential difference tensor `K` with respect to the induced metric on `S(TM)`
  and the screen metric-derivative formulas `(∇_X g)(U₁, U₂) = -2 g(K(X, U₁), U₂)` and
  `(∇*_X g)(U₁, U₂) = 2 g(K(X, U₁), U₂)` (`differenceTensor_inducedMetric_symm`,
  `covDeriv_metric_screen_eq_differenceTensor`,
  `covDeriv_star_metric_screen_eq_differenceTensor`).
- Equivalence of metricity of `∇`, metricity of `∇*`, vanishing of `K` on `TM × S(TM)`, and
  coincidence of the screen connections `∇^S` and `∇^{*S}` (`theorem_metric_connections`).
- Radical rank-one collapse `K(X, Y) = η(X) η(Y) K(ξ, ξ)` and equivalence of `∇ = ∇*`,
  `K(ξ, ξ) = 0`, `τ(ξ) = τ*(ξ)`, and `τ = τ*` (`corollary_metric_rigidity`).

## Main declarations

- `differenceTensor_inducedMetric_symm`, `covDeriv_metric_screen_eq_differenceTensor`,
  `covDeriv_star_metric_screen_eq_differenceTensor`.
- `theorem_metric_connections`, `corollary_metric_rigidity`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`
  (`\label{sec:parallel}`):
  - `\label{eq:metric-K-screen}`: `differenceTensor_inducedMetric_symm`,
    `covDeriv_metric_screen_eq_differenceTensor`,
    `covDeriv_star_metric_screen_eq_differenceTensor`.
  - `\label{thm:metric-connections}`: `theorem_metric_connections`.
  - `\label{cor:metric-rigidity}`, `\label{eq:K-metric-radical}`,
    `\label{eq:connection-rigidity-equivalences}`: `corollary_metric_rigidity`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

section MetricConnections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

/-- When both the radical distribution and the screen distribution are parallel on an open set `U`
with respect to both induced connections, the tangential difference tensor `K(X, ·)` is symmetric
with respect to the induced metric on differentiable sections of `S(TM)`:
`g_x(K(X, U₁)_x, U₂ x) = g_x(U₁ x, K(X, U₂)_x)`. -/
theorem differenceTensor_inducedMetric_symm
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ y ∈ U, MDiffAt (T% ξ) y)
    (hN : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    {x : M} (hx : x ∈ U)
    (X : Π y : M, TangentSpace I y)
    {U₁ U₂ : Π y : M, TangentSpace I y}
    (hU₁ : MDiffAt (T% U₁) x) (hU₂ : MDiffAt (T% U₂) x)
    (hU₁S : ∀ y ∈ U, U₁ y ∈ L.screen y) (hU₂S : ∀ y ∈ U, U₂ y ∈ L.screen y) :
    L.inducedMetric x (tangentialDifferenceTensor L covBar covBarStar hrig X U₁ x) (U₂ x) =
      L.inducedMetric x (U₁ x) (tangentialDifferenceTensor L covBar covBarStar hrig X U₂ x) := by
  have hmet0 : IsMetricHypersurfaceConnection L (meanInducedCovDeriv L covBar covBarStar hrig) U :=
    (((theorem_radical_both L hstat hrig hU hξ hN).out 1 3 rfl rfl).mp hboth.1).1
  have hC0 :=
    ((theorem_screen_both L hstat hrig hU hξ hN).out 1 2 rfl rfl).mp hboth.2
  have hm0 := hmet0 hx hU₁ hU₂ (X x)
  have hdual := screen_duality L hstat.areConjugate hrig hx hU₁ hU₂
    (hU₁S x hx) (hU₂S x hx) (X x)
  have hsg1 := screen_gauss_formula L hstat.areConjugate hrig hU hx hU₁ (hN x hx)
    hU₁S (X x)
  have hsg2 := screen_gauss_formula_star L hstat.areConjugate hrig hU hx hU₂ (hN x hx)
    hU₂S (X x)
  rw [(hC0 x hx (X x) (hU₁S x hx)).1, zero_smul, add_zero] at hsg1
  rw [(hC0 x hx (X x) (hU₂S x hx)).2, zero_smul, add_zero] at hsg2
  rw [← hsg1, ← hsg2,
    (connection_decomposition L covBar covBarStar hrig X U₁ x).1,
    (connection_decomposition L covBar covBarStar hrig X U₂ x).2] at hdual
  simp only [map_add, add_apply, map_sub] at hdual
  linarith

/-- Under simultaneous parallelism of `Rad(TM)` and `S(TM)` on `U`, the covariant derivative of
the induced metric along `∇` on differentiable sections of `S(TM)` satisfies
`(∇_X g)(U₁, U₂) = -2 * g(K(X, U₁), U₂)`. -/
theorem covDeriv_metric_screen_eq_differenceTensor
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ y ∈ U, MDiffAt (T% ξ) y)
    (hN : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    {x : M} (hx : x ∈ U)
    (X : Π y : M, TangentSpace I y)
    {U₁ U₂ : Π y : M, TangentSpace I y}
    (hU₁ : MDiffAt (T% U₁) x) (hU₂ : MDiffAt (T% U₂) x)
    (hU₁S : ∀ y ∈ U, U₁ y ∈ L.screen y) (hU₂S : ∀ y ∈ U, U₂ y ∈ L.screen y) :
    mvfderiv I (fun y ↦ L.inducedMetric y (U₁ y) (U₂ y)) x (X x) -
      L.inducedMetric x (L.inducedCovDeriv covBar hrig U₁ x (X x)) (U₂ x) -
      L.inducedMetric x (U₁ x) (L.inducedCovDeriv covBar hrig U₂ x (X x)) =
      -2 * L.inducedMetric x
        (tangentialDifferenceTensor L covBar covBarStar hrig X U₁ x) (U₂ x) := by
  have hmet0 : IsMetricHypersurfaceConnection L (meanInducedCovDeriv L covBar covBarStar hrig) U :=
    (((theorem_radical_both L hstat hrig hU hξ hN).out 1 3 rfl rfl).mp hboth.1).1
  have hm0 := hmet0 hx hU₁ hU₂ (X x)
  have hsym := differenceTensor_inducedMetric_symm L hstat hrig hU hξ hN
    hboth hx X hU₁ hU₂ hU₁S hU₂S
  rw [(connection_decomposition L covBar covBarStar hrig X U₁ x).1,
    (connection_decomposition L covBar covBarStar hrig X U₂ x).1]
  simp only [map_add, add_apply]
  linarith

/-- Under simultaneous parallelism of `Rad(TM)` and `S(TM)` on `U`, the covariant derivative of
the induced metric along `∇*` on differentiable sections of `S(TM)` satisfies
`(∇*_X g)(U₁, U₂) = 2 * g(K(X, U₁), U₂)`. -/
theorem covDeriv_star_metric_screen_eq_differenceTensor
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ y ∈ U, MDiffAt (T% ξ) y)
    (hN : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    {x : M} (hx : x ∈ U)
    (X : Π y : M, TangentSpace I y)
    {U₁ U₂ : Π y : M, TangentSpace I y}
    (hU₁ : MDiffAt (T% U₁) x) (hU₂ : MDiffAt (T% U₂) x)
    (hU₁S : ∀ y ∈ U, U₁ y ∈ L.screen y) (hU₂S : ∀ y ∈ U, U₂ y ∈ L.screen y) :
    mvfderiv I (fun y ↦ L.inducedMetric y (U₁ y) (U₂ y)) x (X x) -
      L.inducedMetric x (L.inducedCovDeriv covBarStar hrig U₁ x (X x)) (U₂ x) -
      L.inducedMetric x (U₁ x) (L.inducedCovDeriv covBarStar hrig U₂ x (X x)) =
      2 * L.inducedMetric x
        (tangentialDifferenceTensor L covBar covBarStar hrig X U₁ x) (U₂ x) := by
  have hmet0 : IsMetricHypersurfaceConnection L (meanInducedCovDeriv L covBar covBarStar hrig) U :=
    (((theorem_radical_both L hstat hrig hU hξ hN).out 1 3 rfl rfl).mp hboth.1).1
  have hm0 := hmet0 hx hU₁ hU₂ (X x)
  have hsym := differenceTensor_inducedMetric_symm L hstat hrig hU hξ hN
    hboth hx X hU₁ hU₂ hU₁S hU₂S
  rw [(connection_decomposition L covBar covBarStar hrig X U₁ x).2,
    (connection_decomposition L covBar covBarStar hrig X U₂ x).2]
  simp only [map_sub, sub_apply]
  linarith

/-- On an open set `U` where both `Rad(TM)` and `S(TM)` are parallel with respect to both induced
connections `∇` and `∇*`, the following four assertions are equivalent:
1. `∇` is a metric connection on `U`;
2. `∇*` is a metric connection on `U`;
3. `K(X, W) = 0` on `U` for all `X` and all differentiable sections `W` of `S(TM)`;
4. `∇^S_v W = ∇^{*S}_v W` on `U` for all differentiable sections `W` of `S(TM)` and `v ∈ T_x M`. -/
theorem theorem_metric_connections
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ y ∈ U, MDiffAt (T% ξ) y)
    (hN : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U)) :
    List.TFAE
      [ IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) U,
        IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBarStar hrig) U,
        ∀ x ∈ U, ∀ (X W : Π y : M, TangentSpace I y),
          MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
          tangentialDifferenceTensor L covBar covBarStar hrig X W x = 0,
        ∀ x ∈ U, ∀ (W : Π y : M, TangentSpace I y),
          MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) → ∀ v : TangentSpace I x,
          L.screenCovDeriv covBar hrig W x v = L.screenCovDeriv covBarStar hrig W x v ] := by
  have hKS :=
    (((theorem_screen_both L hstat hrig hU hξ hN).out 1 4 rfl rfl).mp hboth.2).2
  have hC0 :=
    ((theorem_screen_both L hstat hrig hU hξ hN).out 1 2 rfl rfl).mp hboth.2
  have hmetric_of_screen :
      ∀ {c : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)},
        IsParallelDistribution (L.inducedCovDeriv c hrig) L.radicalSubspace U →
        (∀ x ∈ U, ∀ {U₁ U₂ : Π y : M, TangentSpace I y},
          MDiffAt (T% U₁) x → MDiffAt (T% U₂) x →
          (∀ y ∈ U, U₁ y ∈ L.screen y) → (∀ y ∈ U, U₂ y ∈ L.screen y) → ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ L.inducedMetric y (U₁ y) (U₂ y)) x v =
            L.inducedMetric x (L.inducedCovDeriv c hrig U₁ x v) (U₂ x) +
            L.inducedMetric x (U₁ x) (L.inducedCovDeriv c hrig U₂ x v)) →
        IsMetricHypersurfaceConnection L (L.inducedCovDeriv c hrig) U := by
    intro c hrad_c hscr x hx Y Z hY hZ v
    let PY : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Y y)
    let PZ : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Z y)
    let fY : M → ℝ := fun y ↦ L.transversalOneForm N y (Y y)
    let fZ : M → ℝ := fun y ↦ L.transversalOneForm N y (Z y)
    have hPY : MDiffAt (T% PY) x :=
      mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hY
    have hPZ : MDiffAt (T% PZ) x :=
      mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hZ
    have hfY : MDifferentiableAt I 𝓘(ℝ) fY x :=
      mdifferentiableAt_transversalOneForm_apply L hY (hN x hx)
    have hfZ : MDifferentiableAt I 𝓘(ℝ) fZ x :=
      mdifferentiableAt_transversalOneForm_apply L hZ (hN x hx)
    have hevY : Y =ᶠ[𝓝 x] PY + fY • ξ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (Y y)
    have hevZ : Z =ᶠ[𝓝 x] PZ + fZ • ξ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (Z y)
    have hev_g : (fun y ↦ L.inducedMetric y (Y y) (Z y)) =ᶠ[𝓝 x]
        fun y ↦ L.inducedMetric y (PY y) (PZ y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hY_dec := L.eq_screenProj_add_transversalOneForm_smul hrig hy (Y y)
      have hZ_dec := L.eq_screenProj_add_transversalOneForm_smul hrig hy (Z y)
      conv_lhs => rw [hY_dec, hZ_dec]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        (L.mem_radicalSubspace_iff y (ξ y)).mp (hrig.radical_mem hy) _,
        (L.mem_radicalSubspace_iff_right y (ξ y)).mp (hrig.radical_mem hy) _,
        mul_zero, add_zero]
      rfl
    let cov := L.inducedCovDeriv c hrig
    have hcovY : cov Y x v = cov PY x v + fY x • cov ξ x v + mvfderiv I fY x v • ξ x := by
      have hc := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
        (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY
          (mdifferentiableAt_add_section hPY (hfY.smul_section (hξ x hx))) Filter.univ_mem hevY)
      have ha := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
        (cov.isCovariantDerivativeOnUniv.add hPY (hfY.smul_section (hξ x hx)))
      have hs := cov.covariantDerivative_smul_section_apply hfY (hξ x hx) v
      rw [hc, ha, add_apply, hs]
      abel
    have hcovZ : cov Z x v = cov PZ x v + fZ x • cov ξ x v + mvfderiv I fZ x v • ξ x := by
      have hc := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
        (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZ
          (mdifferentiableAt_add_section hPZ (hfZ.smul_section (hξ x hx))) Filter.univ_mem hevZ)
      have ha := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
        (cov.isCovariantDerivativeOnUniv.add hPZ (hfZ.smul_section (hξ x hx)))
      have hs := cov.covariantDerivative_smul_section_apply hfZ (hξ x hx) v
      rw [hc, ha, add_apply, hs]
      abel
    have hcovξ_rad : cov ξ x v ∈ L.radicalSubspace x :=
      hrad_c hx (hξ x hx) (fun _ hy ↦ hrig.radical_mem hy) v
    have hξ_rad : ξ x ∈ L.radicalSubspace x := hrig.radical_mem hx
    have h1 : L.inducedMetric x (cov Y x v) (Z x) = L.inducedMetric x (cov PY x v) (PZ x) := by
      rw [hcovY, L.eq_screenProj_add_transversalOneForm_smul hrig hx (Z x)]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        (L.mem_radicalSubspace_iff x _).mp hcovξ_rad _,
        (L.mem_radicalSubspace_iff x (ξ x)).mp hξ_rad _,
        (L.mem_radicalSubspace_iff_right x (ξ x)).mp hξ_rad _,
        mul_zero, add_zero]
      rfl
    have h2 : L.inducedMetric x (Y x) (cov Z x v) = L.inducedMetric x (PY x) (cov PZ x v) := by
      rw [hcovZ, L.eq_screenProj_add_transversalOneForm_smul hrig hx (Y x)]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        (L.mem_radicalSubspace_iff x (ξ x)).mp hξ_rad _,
        (L.mem_radicalSubspace_iff_right x _).mp hcovξ_rad _,
        (L.mem_radicalSubspace_iff_right x (ξ x)).mp hξ_rad _,
        mul_zero, add_zero]
      rfl
    rw [hev_g.mvfderiv_eq, h1, h2]
    exact hscr x hx hPY hPZ (fun y _ ↦ L.screenProj_mem_screen y _)
      (fun y _ ↦ L.screenProj_mem_screen y _) v
  have h13 :
      IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) U ↔
      (∀ x ∈ U, ∀ (X W : Π y : M, TangentSpace I y),
        MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
        tangentialDifferenceTensor L covBar covBarStar hrig X W x = 0) := by
    constructor
    · intro hmet x hx X W hW hWS
      refine eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero L
        (hKS x hx X W hW hWS) fun z hz ↦ ?_
      have hZ := mdifferentiableAt_screenLocalSection L hrig hU hx (hξ x hx) (hN x hx) z
      have hZS : ∀ y ∈ U, screenLocalSection L x z y ∈ L.screen y :=
        fun y _ ↦ screenLocalSection_mem_screen L x z y
      have hZx := screenLocalSection_apply_self L hz
      have hform := covDeriv_metric_screen_eq_differenceTensor L hstat hrig hU
        hξ hN hboth hx X hW hZ hWS hZS
      rw [hmet hx hW hZ (X x), hZx] at hform
      linarith
    · intro hK0
      refine hmetric_of_screen hboth.1.1 fun x hx U₁ U₂ hU₁ hU₂ hU₁S hU₂S v ↦ ?_
      have hform := covDeriv_metric_screen_eq_differenceTensor L hstat hrig hU
        hξ hN hboth hx (coordConstVectorField x v) hU₁ hU₂ hU₁S hU₂S
      rw [hK0 x hx (coordConstVectorField x v) U₁ hU₁ hU₁S, coordConstVectorField_self] at hform
      simp only [map_zero, zero_apply, mul_zero] at hform
      linarith
  have h23 :
      IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBarStar hrig) U ↔
      (∀ x ∈ U, ∀ (X W : Π y : M, TangentSpace I y),
        MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
        tangentialDifferenceTensor L covBar covBarStar hrig X W x = 0) := by
    constructor
    · intro hmet x hx X W hW hWS
      refine eq_zero_of_mem_screen_of_forall_inducedMetric_eq_zero L
        (hKS x hx X W hW hWS) fun z hz ↦ ?_
      have hZ := mdifferentiableAt_screenLocalSection L hrig hU hx (hξ x hx) (hN x hx) z
      have hZS : ∀ y ∈ U, screenLocalSection L x z y ∈ L.screen y :=
        fun y _ ↦ screenLocalSection_mem_screen L x z y
      have hZx := screenLocalSection_apply_self L hz
      have hform := covDeriv_star_metric_screen_eq_differenceTensor L hstat hrig hU
        hξ hN hboth hx X hW hZ hWS hZS
      rw [hmet hx hW hZ (X x), hZx] at hform
      linarith
    · intro hK0
      refine hmetric_of_screen hboth.1.2 fun x hx U₁ U₂ hU₁ hU₂ hU₁S hU₂S v ↦ ?_
      have hform := covDeriv_star_metric_screen_eq_differenceTensor L hstat hrig hU
        hξ hN hboth hx (coordConstVectorField x v) hU₁ hU₂ hU₁S hU₂S
      rw [hK0 x hx (coordConstVectorField x v) U₁ hU₁ hU₁S, coordConstVectorField_self] at hform
      simp only [map_zero, zero_apply, mul_zero] at hform
      linarith
  have h34 :
      (∀ x ∈ U, ∀ (X W : Π y : M, TangentSpace I y),
        MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
        tangentialDifferenceTensor L covBar covBarStar hrig X W x = 0) ↔
      (∀ x ∈ U, ∀ (W : Π y : M, TangentSpace I y),
        MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) → ∀ v : TangentSpace I x,
        L.screenCovDeriv covBar hrig W x v = L.screenCovDeriv covBarStar hrig W x v) := by
    constructor
    · intro hK0 x hx W hW hWS v
      have hsplit := (meanInducedCovDeriv_and_difference_screen L hstat.areConjugate hrig
        hU hx hW (hN x hx) hWS (coordConstVectorField x v)).2
      rw [hK0 x hx (coordConstVectorField x v) W hW hWS, coordConstVectorField_self,
        (hC0 x hx v (hWS x hx)).1, (hC0 x hx v (hWS x hx)).2,
        sub_self, zero_smul, smul_zero, add_zero] at hsplit
      have hmul := congrArg (fun z : TangentSpace I x ↦ (2 : ℝ) • z) hsplit.symm
      rw [smul_zero, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num, one_smul] at hmul
      exact sub_eq_zero.mp hmul
    · intro hscr_eq x hx X W hW hWS
      have hsplit := (meanInducedCovDeriv_and_difference_screen L hstat.areConjugate hrig
        hU hx hW (hN x hx) hWS X).2
      rw [hsplit, hscr_eq x hx W hW hWS (X x), sub_self, smul_zero,
        (hC0 x hx (X x) (hWS x hx)).1, (hC0 x hx (X x) (hWS x hx)).2,
        sub_self, zero_smul, smul_zero, add_zero]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- If both `Rad(TM)` and `S(TM)` are parallel on an open set `U` with respect to both induced
connections `∇` and `∇*` and `∇` is a metric connection on `U`, then:
1. `K(X, Y) = (η(X) η(Y)) • K(ξ, ξ)` on `U` for all differentiable vector fields `X, Y`;
2. The following four assertions are equivalent:
   - `∇` and `∇*` agree on all differentiable vector fields at every point of `U`;
   - `K(ξ, ξ) = 0` on `U`;
   - `τ(ξ) = τ*(ξ)` on `U`;
   - `τ = τ*` on `U`. -/
theorem corollary_metric_rigidity
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ y ∈ U, MDiffAt (T% ξ) y)
    (hN : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    (hmet : IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) U) :
    (∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
        (L.transversalOneForm N x (X x) * L.transversalOneForm N x (Y x)) •
          tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x) ∧
    List.TFAE
      [ ∀ x ∈ U, ∀ {Y : Π y : M, TangentSpace I y}, MDiffAt (T% Y) x → ∀ v : TangentSpace I x,
          L.inducedCovDeriv covBar hrig Y x v = L.inducedCovDeriv covBarStar hrig Y x v,
        ∀ x ∈ U, tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x = 0,
        ∀ x ∈ U, L.transversalConnectionOneForm covBarStar ξ N x (ξ x) =
          L.transversalConnectionOneForm covBar ξ N x (ξ x),
        ∀ x ∈ U, L.transversalConnectionOneForm covBarStar ξ N x =
          L.transversalConnectionOneForm covBar ξ N x ] := by
  have hK0 := ((theorem_metric_connections L hstat hrig hU hξ hN hboth).out 1 3 rfl rfl).mp hmet
  have hsplit := theorem_K_splitting L hstat hrig hU hξ hN hboth
  have hA0 := ((theorem_radical_both L hstat hrig hU hξ hN).out 1 2 rfl rfl).mp hboth.1
  have hK_rank1 : ∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
        (L.transversalOneForm N x (X x) * L.transversalOneForm N x (Y x)) •
          tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x := by
    intro x hx X Y hX hY
    rw [hsplit.2.1 x hx hX hY,
      hK0 x hx (fun y ↦ L.screenProj y (X y)) (fun y ↦ L.screenProj y (Y y))
        (mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hY)
        (fun y _ ↦ L.screenProj_mem_screen y _),
      zero_add]
  refine ⟨hK_rank1, ?_⟩
  have h12 :
      (∀ x ∈ U, ∀ {Y : Π y : M, TangentSpace I y}, MDiffAt (T% Y) x → ∀ v : TangentSpace I x,
        L.inducedCovDeriv covBar hrig Y x v = L.inducedCovDeriv covBarStar hrig Y x v) ↔
      (∀ x ∈ U, tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x = 0) := by
    constructor
    · intro heq x hx
      rw [tangentialDifferenceTensor_apply, heq x hx (hξ x hx) (ξ x), sub_self, smul_zero]
    · intro hKxi x hx Y hY v
      let Xv := coordConstVectorField x v
      have hXv : MDiffAt (T% Xv) x := mdifferentiableAt_coordConstVectorField x v
      have hself : Xv x = v := coordConstVectorField_self x v
      have hK_eq := hK_rank1 x hx hXv hY
      rw [hKxi x hx, smul_zero] at hK_eq
      have hdec := connection_decomposition L covBar covBarStar hrig Xv Y x
      rw [hK_eq, add_zero, sub_zero, hself] at hdec
      exact hdec.1.trans hdec.2.symm
  have h23 :
      (∀ x ∈ U, tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x = 0) ↔
      (∀ x ∈ U, L.transversalConnectionOneForm covBarStar ξ N x (ξ x) =
        L.transversalConnectionOneForm covBar ξ N x (ξ x)) := by
    constructor
    · intro hKxi x hx
      have hrad := tangentialDifferenceTensor_radical L hstat.areConjugate hrig hU hx
        (hξ x hx) (hN x hx) ξ
      rw [hKxi x hx, (hA0 x hx).1, (hA0 x hx).2] at hrad
      simp only [zero_apply, sub_self, smul_zero, zero_sub] at hrad
      have hη := congrArg (L.transversalOneForm N x) hrad.symm
      simp only [map_neg, map_smul, L.transversalOneForm_apply_radical_section hrig hx,
        smul_eq_mul, mul_one, map_zero] at hη
      linarith
    · intro htau x hx
      rw [tangentialDifferenceTensor_radical L hstat.areConjugate hrig hU hx
        (hξ x hx) (hN x hx) ξ, (hA0 x hx).1, (hA0 x hx).2, htau x hx]
      simp only [zero_apply, sub_self, smul_zero, zero_smul]
  have h34 :
      (∀ x ∈ U, L.transversalConnectionOneForm covBarStar ξ N x (ξ x) =
        L.transversalConnectionOneForm covBar ξ N x (ξ x)) ↔
      (∀ x ∈ U, L.transversalConnectionOneForm covBarStar ξ N x =
        L.transversalConnectionOneForm covBar ξ N x) := by
    constructor
    · intro htau x hx
      ext u
      have hdiff := (hsplit.2.2.2 x hx).2 u
      rw [htau x hx, sub_self, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    · intro htau x hx
      rw [htau x hx]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

end MetricConnections

end Papers.arxiv_2609_17931

end
