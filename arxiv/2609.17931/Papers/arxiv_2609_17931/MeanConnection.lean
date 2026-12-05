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

public import PaperLib.Geometry.PseudoRiemannian.StatisticalLightlike

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# Mean Induced Connection and Difference Tensor on Lightlike Hypersurfaces

This module formalizes the preliminaries (`\label{sec:preliminaries}`) and the radical and screen
splitting formulas (`\label{eq:K-xi}`, `\label{eq:nabla0-screen}`, `\label{eq:K-screen}`) of
Burçin Doğan, *Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of Indefinite
Statistical Manifolds* (`arXiv:2609.17931v1`):
- The indefinite statistical manifold structure `(Mbar, gbar, covBar, covBarStar)`, its Codazzi and
  duality identities, dual statistical structure of `covBarStar`, and the Levi–Civita midpoint
  connection `covBar^0 = (1 / 2) * (covBar + covBarStar)`.
- The lightlike hypersurface tangent splitting `TM = S(TM) ⊕ Rad(TM)` on
  `L : PseudoRiemannian.LightlikeHypersurface I Ibar gbar M`, null transversal rigging `(ξ, N)`,
  tangential decomposition `X = P X + η(X) ξ`, and induced Gauss, Weingarten, and screen
  Gauss–Weingarten formulas.
- The mean induced connection `∇^0 = (1 / 2) * (∇ + ∇*)`, the tangential difference tensor
  `K(X, Y) = (1 / 2) * (∇_X Y - ∇*_X Y)`, the mean second fundamental form
  `B^0 = (1 / 2) * (B + B*)`, symmetry of `K` and `B^0`, identification of `∇^0` with the
  connection induced by `covBar^0`, the non-metricity identity
  `(∇^0_X g)(Y, Z) = B^0(X, Y) η(Z) + B^0(X, Z) η(Y)` with `B^0(X, ξ) = 0`, and the radical and
  screen splitting formulas for `∇^0` and `K`.

## Main declarations

- `IsStatisticalManifold`, `IsStatisticalManifold.isTorsionFree_star`,
  `IsStatisticalManifold.isStatistical_star`, `codazzi_equation`, `duality_equation`,
  `ambient_leviCivita_mean`.
- `induced_isTorsionFree`, `induced_star_isTorsionFree`, `B_symm`, `B_star_symm`.
- `meanInducedCovDeriv`, `tangentialDifferenceTensor`, `meanSecondFundamentalForm`,
  `connection_decomposition`, `tangentialDifferenceTensor_comm`,
  `meanInducedCovDeriv_eq_induced_ambient_mean`, `meanInducedCovDeriv_metric_deriv`,
  `IsMetricHypersurfaceConnection`, `meanInducedCovDeriv_isMetric_iff`.
- `tangentialDifferenceTensor_radical`, `meanInducedCovDeriv_and_difference_screen`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`:
  - `\label{eq:codazzi}`--`\label{eq:levicivita-mean}`: `IsStatisticalManifold`,
    `IsStatisticalManifold.isTorsionFree_star`, `IsStatisticalManifold.isStatistical_star`,
    `codazzi_equation`, `duality_equation`, `ambient_leviCivita_mean`.
  - `\label{eq:projection}`: `tangent_decomposition_projection`.
  - `\label{eq:gauss}`--`\label{eq:gauss-star}`: `gauss_formula`, `gauss_formula_star`,
    `induced_isTorsionFree`, `induced_star_isTorsionFree`, `B_symm`, `B_star_symm`.
  - `\label{eq:weingarten}`--`\label{eq:B-xi}`: `weingarten_formula`, `weingarten_formula_star`,
    `screen_gauss_formula`, `screen_gauss_formula_star`, `xi_derivative`, `xi_derivative_star`,
    `induced_duality`, `screen_duality`, `B_shape`, `B_star_shape`, `C_shape`, `C_star_shape`,
    `B_xi_add_B_star_xi`.
  - `\label{eq:mean-difference}`--`\label{eq:nabla0-g}`: `meanInducedCovDeriv`,
    `tangentialDifferenceTensor`, `meanSecondFundamentalForm`, `connection_decomposition`,
    `tangentialDifferenceTensor_comm`, `meanSecondFundamentalForm_comm`,
    `meanInducedCovDeriv_eq_induced_ambient_mean`, `meanInducedCovDeriv_metric_deriv`,
    `meanSecondFundamentalForm_apply_radical_eq_zero`, `IsMetricHypersurfaceConnection`,
    `meanInducedCovDeriv_isMetric_iff`.
  - `\label{eq:K-xi}`, `\label{eq:nabla0-screen}`, `\label{eq:K-screen}`:
    `tangentialDifferenceTensor_radical`, `meanInducedCovDeriv_and_difference_screen`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

section StatisticalPreliminaries

variable {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]

/-- An **indefinite statistical manifold** `(Mbar, gbar, covBar, covBarStar)` consists of a smooth
semi-Riemannian metric `gbar`, a torsion-free Codazzi connection `covBar`, and its `gbar`-conjugate
connection `covBarStar`. -/
structure IsStatisticalManifold
    (gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar))
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)) :
    Prop where
  /-- The connection `covBar` is torsion-free and satisfies the Codazzi equation for `gbar`. -/
  isStatistical : gbar.IsStatisticalConnection covBar
  /-- The connections `covBar` and `covBarStar` are conjugate with respect to `gbar`. -/
  areConjugate : gbar.AreConjugateConnections covBar covBarStar

/-- The primary connection `covBar` of an indefinite statistical manifold is torsion-free. -/
theorem IsStatisticalManifold.isTorsionFree
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar) :
    covBar.IsTorsionFree :=
  hstat.isStatistical.isTorsionFree

/-- The dual connection `covBarStar` of an indefinite statistical manifold is torsion-free. -/
theorem IsStatisticalManifold.isTorsionFree_star
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar) :
    covBarStar.IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  have h1 := hstat.areConjugate.apply_eq_conjugateConnection hY (X x)
  have h2 := hstat.areConjugate.apply_eq_conjugateConnection hX (Y x)
  have hdiff_symm : gbar.conjugateDiffOneForm covBar x (Y x) (X x) =
      gbar.conjugateDiffOneForm covBar x (X x) (Y x) := by
    rw [← sub_eq_zero]
    refine (gbar.nondegenerate x).2 _ fun z ↦ ?_
    change gbar x z (gbar.conjugateDiffOneForm covBar x (Y x) (X x) -
      gbar.conjugateDiffOneForm covBar x (X x) (Y x)) = 0
    rw [map_sub, gbar.apply_conjugateDiffOneForm, gbar.apply_conjugateDiffOneForm]
    have hcod := hstat.isStatistical.isCodazziPair.cubicForm_swap_first_third x (X x) z (Y x)
    simp only [ContMDiffNondegenerateMetric.cubicForm_apply] at hcod
    linarith
  have htor := (CovariantDerivative.isTorsionFree_iff covBar).mp hstat.isTorsionFree hX hY
  rw [h1, h2, gbar.conjugateConnection_apply, gbar.conjugateConnection_apply, hdiff_symm,
    add_sub_add_right_eq_sub, htor]

/-- The dual connection `covBarStar` of an indefinite statistical manifold forms a statistical
structure with `gbar`. -/
theorem IsStatisticalManifold.isStatistical_star
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar) :
    gbar.IsStatisticalConnection covBarStar := by
  rw [gbar.isStatisticalConnection_iff]
  refine ⟨hstat.isTorsionFree_star, ?_⟩
  rw [gbar.isCodazziPair_iff]
  intro x u v w
  have hb : ∀ ⦃σ τ : Π y : Mbar, TangentSpace Ibar y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ gbar y (σ y) (τ y)) x := fun _ _ ↦ gbar.mdifferentiableAt_apply
  have hdb (a b c : TangentSpace Ibar x) :
      covBarStar.derivBilinearTensor gbar x a b c =
        (gbar.conjugateConnection covBar).derivBilinearTensor gbar x a b c := by
    rw [covBarStar.derivBilinearTensor_apply_eq_extend hb,
      (gbar.conjugateConnection covBar).derivBilinearTensor_apply_eq_extend hb,
      hstat.areConjugate.apply_eq_conjugateConnection (mdifferentiableAt_extend Ibar Ebar a) c,
      hstat.areConjugate.apply_eq_conjugateConnection (mdifferentiableAt_extend Ibar Ebar b) c]
  rw [hdb v w u, hdb u w v, gbar.derivBilinearTensor_conjugateConnection, neg_apply, neg_apply,
    neg_apply, neg_apply, neg_apply, neg_apply]
  have hcod := (gbar.isCodazziPair_iff covBar).mp hstat.isStatistical.isCodazziPair x u v w
  linarith

/-- Codazzi symmetry `(covBar_X gbar)(Y, Z) = (covBar_Y gbar)(X, Z)` for a statistical manifold. -/
theorem codazzi_equation
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    (x : Mbar) (u v w : TangentSpace Ibar x) :
    gbar.cubicForm covBar x u v w = gbar.cubicForm covBar x v u w :=
  (gbar.isCodazziPair_def covBar).mp hstat.isStatistical.isCodazziPair x u v w

/-- Metric duality relation `v(gbar(Y, Z)) = gbar(covBar_v Y, Z) + gbar(Y, covBarStar_v Z)`. -/
theorem duality_equation
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {x : Mbar} {Y Z : Π y : Mbar, TangentSpace Ibar y}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (v : TangentSpace Ibar x) :
    mvfderiv Ibar (fun y ↦ gbar y (Y y) (Z y)) x v =
      gbar x (covBar Y x v) (Z x) + gbar x (Y x) (covBarStar Z x v) :=
  (gbar.areConjugateConnections_iff covBar covBarStar).mp hstat.areConjugate hY hZ v

/-- The midpoint connection `covBar^0 = (1 / 2) * (covBar + covBarStar)` is the Levi–Civita
connection of `gbar`. -/
theorem ambient_leviCivita_mean
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar) :
    gbar.IsLeviCivitaConnection (covBar.affineCombination covBarStar (fun _ ↦ 1 / 2)) :=
  hstat.areConjugate.isLeviCivitaConnection_midpoint hstat.isTorsionFree hstat.isTorsionFree_star

end StatisticalPreliminaries

section LightlikeHypersurfaceFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

/-- Tangential decomposition `u = P_x(u) + η_x(u) ξ_x` at every `x ∈ U`. -/
theorem tangent_decomposition_projection
    (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u : TangentSpace I x) :
    u = L.screenProj x u + L.transversalOneForm N x u • ξ x :=
  L.eq_screenProj_add_transversalOneForm_smul hrig hx u

/-- Gauss formula for the induced connection `∇` of `covBar`. -/
theorem gauss_formula
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v =
      mfderiv I Ibar L.immersion x (L.inducedCovDeriv covBar hrig Y x v) +
        L.secondFundamentalForm covBar ξ x v (Y x) • N x :=
  L.gauss_formula covBar hrig hx hY v

/-- Gauss formula for the dual induced connection `∇*` of `covBarStar`. -/
theorem gauss_formula_star
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBarStar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v =
      mfderiv I Ibar L.immersion x (L.inducedCovDeriv covBarStar hrig Y x v) +
        L.secondFundamentalForm covBarStar ξ x v (Y x) • N x :=
  L.gauss_formula covBarStar hrig hx hY v

/-- Torsion-freeness of the induced connection `∇` when `covBar` is torsion-free. -/
theorem induced_isTorsionFree
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) :
    (L.inducedCovDeriv covBar hrig).IsTorsionFree :=
  L.isTorsionFree_inducedCovDeriv hcovBar hrig

/-- Torsion-freeness of the dual induced connection `∇*` when `covBarStar` is torsion-free. -/
theorem induced_star_isTorsionFree
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBarStar : covBarStar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) :
    (L.inducedCovDeriv covBarStar hrig).IsTorsionFree :=
  L.isTorsionFree_inducedCovDeriv hcovBarStar hrig

/-- Symmetry of the second fundamental form `B` when `covBar` is torsion-free. -/
theorem B_symm
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u v = L.secondFundamentalForm covBar ξ x v u :=
  L.secondFundamentalForm_comm hcovBar hrig hx u v

/-- Symmetry of the dual second fundamental form `B*` when `covBarStar` is torsion-free. -/
theorem B_star_symm
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBarStar : covBarStar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    L.secondFundamentalForm covBarStar ξ x u v = L.secondFundamentalForm covBarStar ξ x v u :=
  L.secondFundamentalForm_comm hcovBarStar hrig hx u v

/-- Weingarten formula `(ι^* covBar)_v N = -dι_x(A*_N v) + τ*(v) N_x`. -/
theorem weingarten_formula
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    pullbackCovDeriv covBar L.immersion N x v =
      -mfderiv I Ibar L.immersion x (L.weingartenOperator covBar hrig x v) +
        L.transversalConnectionOneForm covBar ξ N x v • N x :=
  L.weingarten_formula covBar hrig hx v

/-- Dual Weingarten formula `(ι^* covBarStar)_v N = -dι_x(A_N v) + τ(v) N_x`. -/
theorem weingarten_formula_star
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    pullbackCovDeriv covBarStar L.immersion N x v =
      -mfderiv I Ibar L.immersion x (L.weingartenOperator covBarStar hrig x v) +
        L.transversalConnectionOneForm covBarStar ξ N x v • N x :=
  L.weingarten_formula covBarStar hrig hx v

/-- Screen Gauss formula `∇_v W = ∇^S_v W + C(v, W_x) ξ_x` for a section `W` of `L.screen`. -/
theorem screen_gauss_formula
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hWS : ∀ y ∈ U, W y ∈ L.screen y) (v : TangentSpace I x) :
    L.inducedCovDeriv covBar hrig W x v =
      L.screenCovDeriv covBar hrig W x v +
        L.screenSecondFundamentalForm covBarStar N x v (W x) • ξ x :=
  L.screen_gauss_formula hgbar hrig hU hx hW hN hWS v

/-- Dual screen Gauss formula `∇*_v W = ∇^{*S}_v W + C*(v, W_x) ξ_x` for a section `W` of
`L.screen`. -/
theorem screen_gauss_formula_star
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hWS : ∀ y ∈ U, W y ∈ L.screen y) (v : TangentSpace I x) :
    L.inducedCovDeriv covBarStar hrig W x v =
      L.screenCovDeriv covBarStar hrig W x v +
        L.screenSecondFundamentalForm covBar N x v (W x) • ξ x :=
  L.screen_gauss_formula ((gbar.areConjugateConnections_comm covBar covBarStar).mp hgbar)
    hrig hU hx hW hN hWS v

/-- Radical derivative formula `∇_v ξ = -A_ξ v - τ(v) ξ_x`. -/
theorem xi_derivative
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (v : TangentSpace I x) :
    L.inducedCovDeriv covBar hrig ξ x v =
      -L.screenWeingartenOperator covBar hrig x v -
        L.transversalConnectionOneForm covBarStar ξ N x v • ξ x := by
  rw [L.screen_weingarten_formula covBar hrig hx v,
    L.screenTransversalOneForm_eq_transversalConnectionOneForm hgbar hrig hU hx hξ hN v]

/-- Dual radical derivative formula `∇*_v ξ = -A*_ξ v - τ*(v) ξ_x`. -/
theorem xi_derivative_star
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (v : TangentSpace I x) :
    L.inducedCovDeriv covBarStar hrig ξ x v =
      -L.screenWeingartenOperator covBarStar hrig x v -
        L.transversalConnectionOneForm covBar ξ N x v • ξ x :=
  xi_derivative L ((gbar.areConjugateConnections_comm covBar covBarStar).mp hgbar)
    hrig hU hx hξ hN v

/-- Failure of duality for `∇` and `∇*` along the degenerate metric `g`:
`v(g(Y, Z)) = g(∇_v Y, Z) + g(Y, ∇*_v Z) + B(v, Y) η(Z) + B*(v, Z) η(Y)`. -/
theorem induced_duality
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ L.inducedMetric y (Y y) (Z y)) x v =
      L.inducedMetric x (L.inducedCovDeriv covBar hrig Y x v) (Z x) +
      L.inducedMetric x (Y x) (L.inducedCovDeriv covBarStar hrig Z x v) +
      L.secondFundamentalForm covBar ξ x v (Y x) * L.transversalOneForm N x (Z x) +
      L.secondFundamentalForm covBarStar ξ x v (Z x) * L.transversalOneForm N x (Y x) :=
  L.mvfderiv_inducedMetric_eq hgbar hrig hx hY hZ v

/-- The induced screen connections `∇^S` and `∇^{*S}` are dual with respect to the induced metric
on `S(TM)`: `v(g(U₁, U₂)) = g(∇^S_v U₁, U₂) + g(U₁, ∇^{*S}_v U₂)`. -/
theorem screen_duality
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {U₁ U₂ : Π y : M, TangentSpace I y} (hU₁ : MDiffAt (T% U₁) x) (hU₂ : MDiffAt (T% U₂) x)
    (hU₁S : U₁ x ∈ L.screen x) (hU₂S : U₂ x ∈ L.screen x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ L.inducedMetric y (U₁ y) (U₂ y)) x v =
      L.inducedMetric x (L.screenCovDeriv covBar hrig U₁ x v) (U₂ x) +
      L.inducedMetric x (U₁ x) (L.screenCovDeriv covBarStar hrig U₂ x v) := by
  have h1 : L.inducedMetric x (L.inducedCovDeriv covBar hrig U₁ x v) (U₂ x) =
      L.inducedMetric x (L.screenCovDeriv covBar hrig U₁ x v) (U₂ x) := by
    have hdecomp := L.eq_screenProj_add_transversalOneForm_smul hrig hx
      (L.inducedCovDeriv covBar hrig U₁ x v)
    rw [← L.screenCovDeriv_apply] at hdecomp
    calc L.inducedMetric x (L.inducedCovDeriv covBar hrig U₁ x v) (U₂ x)
      _ = L.inducedMetric x
            (L.screenCovDeriv covBar hrig U₁ x v +
              L.transversalOneForm N x (L.inducedCovDeriv covBar hrig U₁ x v) • ξ x) (U₂ x) :=
          congrArg (fun z ↦ L.inducedMetric x z (U₂ x)) hdecomp
      _ = L.inducedMetric x (L.screenCovDeriv covBar hrig U₁ x v) (U₂ x) +
          L.transversalOneForm N x (L.inducedCovDeriv covBar hrig U₁ x v) *
            L.inducedMetric x (ξ x) (U₂ x) := by
          simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      _ = L.inducedMetric x (L.screenCovDeriv covBar hrig U₁ x v) (U₂ x) := by
          rw [(L.mem_radicalSubspace_iff x (ξ x)).mp (hrig.radical_mem hx) (U₂ x),
            mul_zero, add_zero]
  have h2 : L.inducedMetric x (U₁ x) (L.inducedCovDeriv covBarStar hrig U₂ x v) =
      L.inducedMetric x (U₁ x) (L.screenCovDeriv covBarStar hrig U₂ x v) := by
    have hdecomp := L.eq_screenProj_add_transversalOneForm_smul hrig hx
      (L.inducedCovDeriv covBarStar hrig U₂ x v)
    rw [← L.screenCovDeriv_apply] at hdecomp
    calc L.inducedMetric x (U₁ x) (L.inducedCovDeriv covBarStar hrig U₂ x v)
      _ = L.inducedMetric x (U₁ x)
            (L.screenCovDeriv covBarStar hrig U₂ x v +
              L.transversalOneForm N x (L.inducedCovDeriv covBarStar hrig U₂ x v) • ξ x) :=
          congrArg (fun z ↦ L.inducedMetric x (U₁ x) z) hdecomp
      _ = L.inducedMetric x (U₁ x) (L.screenCovDeriv covBarStar hrig U₂ x v) +
          L.transversalOneForm N x (L.inducedCovDeriv covBarStar hrig U₂ x v) *
            L.inducedMetric x (U₁ x) (ξ x) := by
          simp only [map_add, map_smul, smul_eq_mul]
      _ = L.inducedMetric x (U₁ x) (L.screenCovDeriv covBarStar hrig U₂ x v) := by
          rw [(L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) (U₁ x),
            mul_zero, add_zero]
  rw [induced_duality L hgbar hrig hx hU₁ hU₂ v, h1, h2,
    L.transversalOneForm_apply_of_mem_screen hrig hx hU₁S,
    L.transversalOneForm_apply_of_mem_screen hrig hx hU₂S,
    mul_zero, mul_zero, add_zero, add_zero]

/-- Pairing between `B` and `A*_ξ`: `B(u, w) = g(A*_ξ u, w)` for `w ∈ L.screen x`. -/
theorem B_shape
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.secondFundamentalForm covBar ξ x u w =
      L.inducedMetric x (L.screenWeingartenOperator covBarStar hrig x u) w :=
  L.secondFundamentalForm_eq_inducedMetric_screenWeingarten
    ((gbar.areConjugateConnections_comm covBar covBarStar).mp hgbar)
    hrig hU hx hξ u hw

/-- Pairing between `B*` and `A_ξ`: `B*(u, w) = g(A_ξ u, w)` for `w ∈ L.screen x`. -/
theorem B_star_shape
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.secondFundamentalForm covBarStar ξ x u w =
      L.inducedMetric x (L.screenWeingartenOperator covBar hrig x u) w :=
  L.secondFundamentalForm_eq_inducedMetric_screenWeingarten hgbar hrig hU hx hξ u hw

/-- Pairing between `C` and `A_N`: `C(u, w) = g(A_N u, w)` for `w ∈ L.screen x`. -/
theorem C_shape
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u : TangentSpace I x) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.screenSecondFundamentalForm covBarStar N x u w =
      L.inducedMetric x (L.weingartenOperator covBarStar hrig x u) w :=
  L.screenSecondFundamentalForm_eq_inducedMetric_weingarten covBarStar hrig hx u hw

/-- Pairing between `C*` and `A*_N`: `C*(u, w) = g(A*_N u, w)` for `w ∈ L.screen x`. -/
theorem C_star_shape
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u : TangentSpace I x) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.screenSecondFundamentalForm covBar N x u w =
      L.inducedMetric x (L.weingartenOperator covBar hrig x u) w :=
  L.screenSecondFundamentalForm_eq_inducedMetric_weingarten covBar hrig hx u hw

/-- Radical sum identity `B(u, ξ_x) + B*(u, ξ_x) = 0`. -/
theorem B_xi_add_B_star_xi
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u (ξ x) +
      L.secondFundamentalForm covBarStar ξ x u (ξ x) = 0 :=
  L.secondFundamentalForm_add_conjugate_apply_radical_eq_zero hgbar hrig hU hx hξ u

/-! ### Mean induced connection `∇^0`, difference tensor `K`, and `B^0` -/

/-- **Mean induced connection** `∇^0 = (1 / 2) * (∇ + ∇*)` on `TM`. -/
def meanInducedCovDeriv
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  (L.inducedCovDeriv covBar hrig).affineCombination
    (L.inducedCovDeriv covBarStar hrig) (fun _ ↦ 1 / 2)

/-- Pointwise evaluation of `meanInducedCovDeriv`:
`∇^0_{X_x} Y = (1 / 2) • (∇_{X_x} Y + ∇*_{X_x} Y)`. -/
@[simp]
theorem meanInducedCovDeriv_apply
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    meanInducedCovDeriv L covBar covBarStar hrig Y x v =
      (1 / 2 : ℝ) •
        (L.inducedCovDeriv covBar hrig Y x v +
          L.inducedCovDeriv covBarStar hrig Y x v) := by
  simp only [meanInducedCovDeriv, CovariantDerivative.affineCombination_toFun, Pi.add_apply,
    Pi.smul_apply', Pi.sub_apply, Pi.one_apply, add_apply, smul_apply]
  norm_num [← smul_add]

/-- **Tangential difference tensor** `K(X, Y)_x = (1 / 2) • (∇_{X_x} Y - ∇*_{X_x} Y)`. -/
def tangentialDifferenceTensor
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x :=
  (1 / 2 : ℝ) •
    (L.inducedCovDeriv covBar hrig Y x (X x) -
      L.inducedCovDeriv covBarStar hrig Y x (X x))

/-- Pointwise evaluation of `tangentialDifferenceTensor`. -/
@[simp]
theorem tangentialDifferenceTensor_apply
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
      (1 / 2 : ℝ) •
        (L.inducedCovDeriv covBar hrig Y x (X x) -
          L.inducedCovDeriv covBarStar hrig Y x (X x)) := by
  rfl

/-- **Mean second fundamental form** `B^0_x = (1 / 2) • (B_x + B*_x)`. -/
def meanSecondFundamentalForm
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (L.secondFundamentalForm covBar ξ x + L.secondFundamentalForm covBarStar ξ x)

/-- Pointwise evaluation of `meanSecondFundamentalForm`. -/
@[simp]
theorem meanSecondFundamentalForm_apply
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    meanSecondFundamentalForm L covBar covBarStar ξ x u v =
      (1 / 2 : ℝ) *
        (L.secondFundamentalForm covBar ξ x u v + L.secondFundamentalForm covBarStar ξ x u v) := by
  simp only [meanSecondFundamentalForm, smul_apply, add_apply, smul_eq_mul]

/-- Symmetry of `B^0` when `covBar` and `covBarStar` are torsion-free. -/
theorem meanSecondFundamentalForm_comm
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree) (hcovBarStar : covBarStar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    meanSecondFundamentalForm L covBar covBarStar ξ x u v =
      meanSecondFundamentalForm L covBar covBarStar ξ x v u := by
  simp only [meanSecondFundamentalForm_apply,
    L.secondFundamentalForm_comm hcovBar hrig hx u v,
    L.secondFundamentalForm_comm hcovBarStar hrig hx u v]

/-- Decomposition `∇_{X_x} Y = ∇^0_{X_x} Y + K(X, Y)_x` and
`∇*_{X_x} Y = ∇^0_{X_x} Y - K(X, Y)_x`. -/
theorem connection_decomposition
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    L.inducedCovDeriv covBar hrig Y x (X x) =
      meanInducedCovDeriv L covBar covBarStar hrig Y x (X x) +
        tangentialDifferenceTensor L covBar covBarStar hrig X Y x ∧
    L.inducedCovDeriv covBarStar hrig Y x (X x) =
      meanInducedCovDeriv L covBar covBarStar hrig Y x (X x) -
        tangentialDifferenceTensor L covBar covBarStar hrig X Y x := by
  simp only [meanInducedCovDeriv_apply, tangentialDifferenceTensor_apply]
  constructor <;> module

/-- Symmetry of the tangential difference tensor `K(X, Y)_x = K(Y, X)_x` when `covBar` and
`covBarStar` are torsion-free. -/
theorem tangentialDifferenceTensor_comm
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree) (hcovBarStar : covBarStar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} {X Y : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
      tangentialDifferenceTensor L covBar covBarStar hrig Y X x := by
  have h1 := (CovariantDerivative.isTorsionFree_iff _).mp
    (L.isTorsionFree_inducedCovDeriv hcovBar hrig) hX hY
  have h2 := (CovariantDerivative.isTorsionFree_iff _).mp
    (L.isTorsionFree_inducedCovDeriv hcovBarStar hrig) hX hY
  have hsub1 : L.inducedCovDeriv covBar hrig Y x (X x) =
      mlieBracket I X Y x + L.inducedCovDeriv covBar hrig X x (Y x) :=
    eq_add_of_sub_eq h1
  have hsub2 : L.inducedCovDeriv covBarStar hrig Y x (X x) =
      mlieBracket I X Y x + L.inducedCovDeriv covBarStar hrig X x (Y x) :=
    eq_add_of_sub_eq h2
  simp only [tangentialDifferenceTensor_apply]
  congr 1
  rw [hsub1, hsub2]
  abel

/-- The mean induced connection `∇^0` is the hypersurface connection induced by the ambient
Levi–Civita midpoint connection `covBar^0 = (1 / 2) * (covBar + covBarStar)`. -/
theorem meanInducedCovDeriv_eq_induced_ambient_mean
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    meanInducedCovDeriv L covBar covBarStar hrig Y x v =
      L.inducedCovDeriv (covBar.affineCombination covBarStar (fun _ ↦ 1 / 2)) hrig Y x v := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (L.immersion x)
  have hx : L.immersion x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (L.immersion x)
  let b := Module.finBasis ℝ Ebar
  have hchris :
      christoffelMap b
        ((covBar.affineCombination covBarStar (fun _ ↦ 1 / 2)).isCovariantDerivativeOn
          (s := e.baseSet)) (L.immersion x) =
      (1 / 2 : ℝ) •
        (christoffelMap b (covBar.isCovariantDerivativeOn (s := e.baseSet)) (L.immersion x) +
          christoffelMap b (covBarStar.isCovariantDerivativeOn (s := e.baseSet))
            (L.immersion x)) := by
    ext w u
    have h1 := covariantDerivative_symm_apply_symm b
      ((covBar.affineCombination covBarStar (fun _ ↦ 1 / 2)).isCovariantDerivativeOn
        (s := e.baseSet)) hx w u
    have h2 := covariantDerivative_symm_apply_symm b
      (covBar.isCovariantDerivativeOn (s := e.baseSet)) hx w u
    have h3 := covariantDerivative_symm_apply_symm b
      (covBarStar.isCovariantDerivativeOn (s := e.baseSet)) hx w u
    have hcomb :
        e.symm (L.immersion x)
          (christoffelMap b
            ((covBar.affineCombination covBarStar (fun _ ↦ 1 / 2)).isCovariantDerivativeOn
              (s := e.baseSet)) (L.immersion x) w u) =
        e.symm (L.immersion x)
          (((1 / 2 : ℝ) •
            (christoffelMap b (covBar.isCovariantDerivativeOn (s := e.baseSet))
              (L.immersion x) +
              christoffelMap b (covBarStar.isCovariantDerivativeOn (s := e.baseSet))
                (L.immersion x))) w u) := by
      rw [← h1, CovariantDerivative.affineCombination_toFun, Pi.add_apply, add_apply,
        Pi.smul_apply', Pi.smul_apply', smul_apply, smul_apply, Pi.sub_apply, Pi.one_apply,
        h2, h3, ← e.symmL_apply (R := ℝ) hx, ← e.symmL_apply (R := ℝ) hx,
        ← e.symmL_apply (R := ℝ) hx, ← map_smul (e.symmL ℝ (L.immersion x)) (1 - 1 / 2),
        ← map_smul (e.symmL ℝ (L.immersion x)) (1 / 2), ← map_add]
      congr 1
      simp only [smul_apply, add_apply]
      module
    have hread := congrArg (fun z : TangentSpace Ibar (L.immersion x) ↦ (e ⟨L.immersion x, z⟩).2)
      hcomb
    simpa only [e.apply_mk_symm hx] using hread
  have hpb :
      pullbackCovDeriv (covBar.affineCombination covBarStar (fun _ ↦ 1 / 2)) L.immersion
        (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v =
      (1 / 2 : ℝ) •
        (pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v +
          pullbackCovDeriv covBarStar L.immersion
            (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v) := by
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
    change e.symmL ℝ (L.immersion x) _ =
      (1 / 2 : ℝ) • (e.symmL ℝ (L.immersion x) _ + e.symmL ℝ (L.immersion x) _)
    rw [hchris]
    simp only [smul_apply, add_apply, map_add, map_smul]
    module
  rw [meanInducedCovDeriv_apply, L.inducedCovDeriv_apply,
    L.inducedCovDeriv_apply, L.inducedCovDeriv_apply, hpb, map_smul, map_add]

/-- Radical annihilation of the mean second fundamental form: `B^0(u, ξ_x) = 0`. -/
theorem meanSecondFundamentalForm_apply_radical_eq_zero
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) :
    meanSecondFundamentalForm L covBar covBarStar ξ x u (ξ x) = 0 := by
  rw [meanSecondFundamentalForm_apply,
    B_xi_add_B_star_xi L hgbar hrig hU hx hξ u, mul_zero]

/-- Non-metricity identity for the mean induced connection `∇^0`:
`(∇^0_v g)(Y, Z) = v(g(Y, Z)) - g(∇^0_v Y, Z) - g(Y, ∇^0_v Z)
  = B^0(v, Y_x) η_x(Z_x) + B^0(v, Z_x) η_x(Y_x)`. -/
theorem meanInducedCovDeriv_metric_deriv
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ L.inducedMetric y (Y y) (Z y)) x v -
        L.inducedMetric x (meanInducedCovDeriv L covBar covBarStar hrig Y x v) (Z x) -
        L.inducedMetric x (Y x) (meanInducedCovDeriv L covBar covBarStar hrig Z x v) =
      meanSecondFundamentalForm L covBar covBarStar ξ x v (Y x) *
          L.transversalOneForm N x (Z x) +
        meanSecondFundamentalForm L covBar covBarStar ξ x v (Z x) *
          L.transversalOneForm N x (Y x) := by
  have h1 := induced_duality L hgbar hrig hx hY hZ v
  have h2 := induced_duality L ((gbar.areConjugateConnections_comm covBar covBarStar).mp hgbar)
    hrig hx hY hZ v
  simp only [meanInducedCovDeriv_apply, meanSecondFundamentalForm_apply, map_smul, map_add,
    smul_apply, add_apply, smul_eq_mul]
  linarith

/-- A linear connection `cov` on `TM` is a **metric connection** on `U` with respect to the
induced metric `L.inducedMetric` when `v(g(Y, Z)) = g(cov_v Y, Z) + g(Y, cov_v Z)` for all `x ∈ U`
and differentiable vector fields `Y, Z`. -/
@[expose]
def IsMetricHypersurfaceConnection
    (L : LightlikeHypersurface I Ibar gbar M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (U : Set M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ U → ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% Y) x → MDiffAt (T% Z) x → ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ L.inducedMetric y (Y y) (Z y)) x v =
        L.inducedMetric x (cov Y x v) (Z x) + L.inducedMetric x (Y x) (cov Z x v)

/-- `∇^0` is a metric connection on `U` if and only if `B^0 = 0` on `U`. -/
theorem meanInducedCovDeriv_isMetric_iff
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x) :
    IsMetricHypersurfaceConnection L (meanInducedCovDeriv L covBar covBarStar hrig) U ↔
      ∀ x ∈ U, meanSecondFundamentalForm L covBar covBarStar ξ x = 0 := by
  constructor
  · intro hmet x hx
    ext u w
    have hξx := hξ x hx
    have hu_ext := mdifferentiableAt_coordConstVectorField x u
    have hself : coordConstVectorField x u x = u := coordConstVectorField_self x u
    have heq := meanInducedCovDeriv_metric_deriv L hstat.areConjugate hrig hx hu_ext hξx w
    rw [hmet hx hu_ext hξx w, hself,
      L.transversalOneForm_apply_radical_section hrig hx, mul_one,
      meanSecondFundamentalForm_apply_radical_eq_zero L hstat.areConjugate hrig hU hx hξx w,
      zero_mul, add_zero] at heq
    rw [meanSecondFundamentalForm_comm L hstat.isTorsionFree hstat.isTorsionFree_star hrig hx,
      zero_apply, zero_apply]
    linarith
  · intro hB0 x hx Y Z hY hZ v
    have heq := meanInducedCovDeriv_metric_deriv L hstat.areConjugate hrig hx hY hZ v
    rw [hB0 x hx] at heq
    simp only [zero_apply, zero_mul, add_zero] at heq
    linarith

/-! ### Radical and screen splitting formulas for `∇^0` and `K` -/

/-- Radical splitting formula for the tangential difference tensor `K(X, ξ)`:
`K(X, ξ)_x = -(1 / 2) • (A_ξ X_x - A*_ξ X_x) - (1 / 2) • (τ(X_x) - τ*(X_x)) • ξ_x`. -/
theorem tangentialDifferenceTensor_radical
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (X : Π y : M, TangentSpace I y) :
    tangentialDifferenceTensor L covBar covBarStar hrig X ξ x =
      -(1 / 2 : ℝ) •
          (L.screenWeingartenOperator covBar hrig x (X x) -
            L.screenWeingartenOperator covBarStar hrig x (X x)) -
        (1 / 2 : ℝ) •
          (L.transversalConnectionOneForm covBarStar ξ N x (X x) -
            L.transversalConnectionOneForm covBar ξ N x (X x)) • ξ x := by
  rw [tangentialDifferenceTensor_apply,
    xi_derivative L hgbar hrig hU hx hξ hN (X x),
    xi_derivative_star L hgbar hrig hU hx hξ hN (X x)]
  module

/-- Screen splitting formulas for `∇^0` and `K`: for `W` valued in `L.screen` on `U`,
`∇^0_{X_x} W = (1 / 2) • (∇^S_{X_x} W + ∇^{*S}_{X_x} W)
  + (1 / 2) • (C(X_x, W_x) + C*(X_x, W_x)) • ξ_x` and
`K(X, W)_x = (1 / 2) • (∇^S_{X_x} W - ∇^{*S}_{X_x} W)
  + (1 / 2) • (C(X_x, W_x) - C*(X_x, W_x)) • ξ_x`. -/
theorem meanInducedCovDeriv_and_difference_screen
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hWS : ∀ y ∈ U, W y ∈ L.screen y) (X : Π y : M, TangentSpace I y) :
    meanInducedCovDeriv L covBar covBarStar hrig W x (X x) =
      (1 / 2 : ℝ) •
          (L.screenCovDeriv covBar hrig W x (X x) +
            L.screenCovDeriv covBarStar hrig W x (X x)) +
        (1 / 2 : ℝ) •
          (L.screenSecondFundamentalForm covBarStar N x (X x) (W x) +
            L.screenSecondFundamentalForm covBar N x (X x) (W x)) • ξ x ∧
    tangentialDifferenceTensor L covBar covBarStar hrig X W x =
      (1 / 2 : ℝ) •
          (L.screenCovDeriv covBar hrig W x (X x) -
            L.screenCovDeriv covBarStar hrig W x (X x)) +
        (1 / 2 : ℝ) •
          (L.screenSecondFundamentalForm covBarStar N x (X x) (W x) -
            L.screenSecondFundamentalForm covBar N x (X x) (W x)) • ξ x := by
  have h1 := screen_gauss_formula L hgbar hrig hU hx hW hN hWS (X x)
  have h2 := screen_gauss_formula_star L hgbar hrig hU hx hW hN hWS (X x)
  rw [meanInducedCovDeriv_apply, tangentialDifferenceTensor_apply, h1, h2]
  constructor <;> module

end LightlikeHypersurfaceFormulas

end Papers.arxiv_2609_17931

end
