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
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature Preservation and Coincidence on Lightlike Statistical Hypersurfaces

This module formalizes the curvature results of Section 3 (`\label{sec:parallel}`) from
Burçin Doğan, *Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of Indefinite
Statistical Manifolds* (`arXiv:2609.17931v1`):
- Exterior derivative normalization (`\label{eq:dtau-convention}`): `oneFormToRoughForm` and
  `halfExtDerivOneForm` implement the paper's normalized exterior derivative `dα` satisfying
  `2 dα(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])` (`two_mul_halfExtDerivOneForm_apply`).
- Curvature preservation (`\label{thm:curvature-preservation}`, `\label{eq:R-commutes-P}` through
  `\label{eq:R0-radical}`): when both `Rad(TM)` and `S(TM)` are parallel with respect to `∇` and
  `∇*`, the curvature operators `R`, `R*`, and `R^0` commute with the screen projection `P`, act on
  `ξ` by `-2 dτ(X, Y) ξ`, `-2 dτ*(X, Y) ξ`, and `-(dτ(X, Y) + dτ*(X, Y)) ξ`, and preserve both
  `S(TM)` and `Rad(TM)` (`theorem_curvature_preservation`).
- Radical curvature vanishing (`\label{cor:radical-curvature}`): `R`, `R*`, and `R^0` vanish on
  `Rad(TM)` if and only if `dτ = 0`, `dτ* = 0`, and `dτ + dτ* = 0`, respectively
  (`corollary_radical_curvature`).
- Metric curvature coincidence (`\label{cor:metric-curvature-coincidence}`,
  `\label{eq:screen-curvature-coincidence}`, `\label{eq:full-curvature-coincidence}`): when `∇` is
  also a metric connection, `R(X, Y) W = R*(X, Y) W = R^0(X, Y) W` on screen sections `W`, and
  `R = R*` holds if and only if `dτ = dτ*`, in which case `R = R* = R^0`
  (`corollary_metric_curvature_coincidence`).

## Main declarations

- `oneFormToRoughForm`, `oneFormToRoughForm_apply`, `halfExtDerivOneForm`,
  `two_mul_halfExtDerivOneForm_apply`.
- `theorem_curvature_preservation`, `corollary_radical_curvature`,
  `corollary_metric_curvature_coincidence`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`:
  - `\label{eq:dtau-convention}`: `oneFormToRoughForm`, `halfExtDerivOneForm`,
    `two_mul_halfExtDerivOneForm_apply`.
  - `\label{thm:curvature-preservation}`, `\label{eq:R-commutes-P}`, `\label{eq:Rstar-commutes-P}`,
    `\label{eq:R0-commutes-P}`, `\label{eq:R-radical}`, `\label{eq:Rstar-radical}`,
    `\label{eq:R0-radical}`: `theorem_curvature_preservation`.
  - `\label{cor:radical-curvature}`: `corollary_radical_curvature`.
  - `\label{cor:metric-curvature-coincidence}`, `\label{eq:screen-curvature-coincidence}`,
    `\label{eq:full-curvature-coincidence}`: `corollary_metric_curvature_coincidence`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap FiberBundle Filter Module PseudoRiemannian
  PseudoRiemannian.LightlikeHypersurface Set TauCeti.Manifold
  TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

section ExteriorDerivativeConvention

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- View a scalar-valued cotangent `1`-form `α : Π x : M, TangentSpace I x →L[ℝ] ℝ` as a degree-`1`
rough differential form `TauCeti.RoughForm I M ℝ 1`. -/
def oneFormToRoughForm (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    TauCeti.RoughForm I M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (α x)

omit [IsManifold I ∞ M] in
@[simp]
theorem oneFormToRoughForm_apply
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (v : Fin 1 → TangentSpace I x) :
    oneFormToRoughForm α x v = α x (v 0) :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (TangentSpace I x) ℝ (0 : Fin 1) (α x) v

/-- Normalized exterior derivative `dα := (1 / 2) • mextDeriv (oneFormToRoughForm α)` of a scalar
`1`-form `α`, characterized on vector fields `X, Y` by `2 dα(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])`.
-/
def halfExtDerivOneForm (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    TauCeti.RoughForm I M ℝ 2 :=
  (1 / 2 : ℝ) • TauCeti.mextDeriv (oneFormToRoughForm α)

omit [IsManifold I ∞ M] in
@[simp]
theorem halfExtDerivOneForm_apply
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (v : Fin 2 → TangentSpace I x) :
    halfExtDerivOneForm α x v = (1 / 2 : ℝ) * TauCeti.mextDeriv (oneFormToRoughForm α) x v := by
  rfl

private theorem mdifferentiableAt_oneFormToRoughForm
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hα : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (oneFormToRoughForm α y)) x := by
  let equiv : (E →L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv
  have hα' : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] Trivial M ℝ z) y (α y)) x := hα
  have hcoord := (mdifferentiableAt_section I
    (fun z : M ↦ (α z : TangentSpace I z →L[ℝ] Trivial M ℝ z))).mp hα'
  rw [mdifferentiableAt_section]
  have hcomp : MDifferentiableAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y ↦ equiv
        ((trivializationAt (E →L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z →L[ℝ] Trivial M ℝ z) x
          (TotalSpace.mk' (E →L[ℝ] ℝ) y (α y))).2)) x :=
    (equiv.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp x hcoord
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  ext v
  rfl

/-- Invariant Cartan formula for the normalized exterior derivative `halfExtDerivOneForm`:
`2 * halfExtDerivOneForm α x ![X x, Y x] = X(α(Y))_x - Y(α(X))_x - α_x([X, Y]_x)`. -/
theorem two_mul_halfExtDerivOneForm_apply
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hα : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    2 * halfExtDerivOneForm α x ![X x, Y x] =
      mvfderiv I (fun y ↦ α y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ α y (X y)) x (Y x) -
        α x (mlieBracket I X Y x) := by
  rw [halfExtDerivOneForm_apply, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num,
    one_mul, TauCeti.mextDeriv_apply_one (mdifferentiableAt_oneFormToRoughForm hα) hX hY]
  simp only [oneFormToRoughForm_apply, Matrix.cons_val_zero]

end ExteriorDerivativeConvention

section CurvaturePreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

omit [FiniteDimensional ℝ Ebar] in
private theorem exists_contMDiff_vectorField_apply_eq [T2Space M]
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (u : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff[U] ∞ (T% X) ∧ X x = u := by
  let e := trivializationAt E (TangentSpace I) x
  have hxe : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hopen : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hopen.mem_nhds ⟨hx, hxe⟩)).mem_iff.mp
      (hopen.mem_nhds ⟨hx, hxe⟩)
  let s : Π y : M, TangentSpace I y := fun y ↦ e.symm y (e.continuousLinearMapAt ℝ x u)
  have hs : CMDiff[e.baseSet] ∞ (T% s) :=
    TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := e) (n := ∞)
      (e.continuousLinearMapAt ℝ x u)
  let X : Π y : M, TangentSpace I y := (ρ : M → ℝ) • s
  have hX : CMDiff ∞ (T% X) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet
      (hρ.trans inter_subset_right) hs
  refine ⟨X, hX.contMDiffOn, ?_⟩
  change ρ x • e.symm x (e.continuousLinearMapAt ℝ x u) = u
  rw [ρ.eq_one, one_smul]
  rw [← e.symmL_apply (R := ℝ) hxe, e.symmL_continuousLinearMapAt (R := ℝ) hxe]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] [IsManifold Ibar ∞ Mbar] in
private theorem contMDiffOn_oneForm_apply
    {U : Set M} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) U)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ α y (Y y)) U := by
  have hα' : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] Trivial M ℝ z) y (α y)) U := hα
  have happ := hα'.clm_bundle_apply hY
  intro x hx
  exact (contMDiffWithinAt_totalSpace_iff.mp (happ x hx)).2

private theorem contMDiffOn_meanInducedCovDeriv
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {A B : Π y : M, TangentSpace I y}
    (h1 : CMDiff[U] ∞ (T% (fun y ↦ L.inducedCovDeriv covBar hrig B y (A y))))
    (h2 : CMDiff[U] ∞ (T% (fun y ↦ L.inducedCovDeriv covBarStar hrig B y (A y)))) :
    CMDiff[U] ∞ (T% (fun y ↦ meanInducedCovDeriv L covBar covBarStar hrig B y (A y))) := by
  have hsum : CMDiff[U] ∞
      (T% ((1 / 2 : ℝ) •
        ((fun y ↦ L.inducedCovDeriv covBar hrig B y (A y)) +
          fun y ↦ L.inducedCovDeriv covBarStar hrig B y (A y)))) :=
    contMDiffOn_const.smul_section (h1.add_section h2)
  refine hsum.congr fun y _ ↦ ?_
  ext
  · rfl
  · exact heq_of_eq (meanInducedCovDeriv_apply L covBar covBarStar hrig B y (A y))

private theorem curvatureOperator_comm_parallel_projection
    (L : LightlikeHypersurface I Ibar gbar M)
    {c : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    (hP : IsParallelProjection c L.screenProj U)
    (hc : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ c B y (A y))))
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    {x : M} (hx : x ∈ U) :
    c.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
      L.screenProj x (c.curvatureOperator X Y Z x) := by
  let PZ : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Z y)
  have hPZ : CMDiff[U] ∞ (T% PZ) := L.contMDiffOn_screenProj hrig hξ hN hZ
  have hZd : ∀ y ∈ U, MDiffAt (T% Z) y := fun y hy ↦
    ((hZ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hYZ : CMDiff[U] ∞ (T% (fun y ↦ c Z y (Y y))) := hc hY hZ
  have hXZ : CMDiff[U] ∞ (T% (fun y ↦ c Z y (X y))) := hc hX hZ
  have hYPZ : CMDiff[U] ∞ (T% (fun y ↦ c PZ y (Y y))) := hc hY hPZ
  have hXPZ : CMDiff[U] ∞ (T% (fun y ↦ c PZ y (X y))) := hc hX hPZ
  have hP_YZ : CMDiff[U] ∞ (T% (fun y ↦ L.screenProj y (c Z y (Y y)))) :=
    L.contMDiffOn_screenProj hrig hξ hN hYZ
  have hP_XZ : CMDiff[U] ∞ (T% (fun y ↦ L.screenProj y (c Z y (X y)))) :=
    L.contMDiffOn_screenProj hrig hξ hN hXZ
  have hevY : (fun y ↦ c PZ y (Y y)) =ᶠ[𝓝 x] fun y ↦ L.screenProj y (c Z y (Y y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hP hy (hZd y hy) (Y y)
  have hevX : (fun y ↦ c PZ y (X y)) =ᶠ[𝓝 x] fun y ↦ L.screenProj y (c Z y (X y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hP hy (hZd y hy) (X y)
  have hterm1 : c (fun y ↦ c PZ y (Y y)) x (X x) =
      L.screenProj x (c (fun y ↦ c Z y (Y y)) x (X x)) := by
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hYPZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hP_YZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      Filter.univ_mem hevY]
    exact hP hx (((hYZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (X x)
  have hterm2 : c (fun y ↦ c PZ y (X y)) x (Y x) =
      L.screenProj x (c (fun y ↦ c Z y (X y)) x (Y x)) := by
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hXPZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hP_XZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      Filter.univ_mem hevX]
    exact hP hx (((hXZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (Y x)
  have hterm3 : c PZ x (mlieBracket I X Y x) = L.screenProj x (c Z x (mlieBracket I X Y x)) :=
    hP hx (hZd x hx) (mlieBracket I X Y x)
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    hterm1, hterm2, hterm3, map_sub, map_sub]

private theorem curvatureOperator_radical_section_of_neg_oneForm_smul
    (L : LightlikeHypersurface I Ibar gbar M)
    {c : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) U)
    (hcξ : ∀ y ∈ U, ∀ v : TangentSpace I y, c ξ y v = -(α y v) • ξ y)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (hZrad : ∀ y ∈ U, Z y ∈ L.radicalSubspace y)
    {x : M} (hx : x ∈ U) :
    c.curvatureOperator X Y Z x = -(2 * halfExtDerivOneForm α x ![X x, Y x]) • Z x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f : M → ℝ := fun y ↦ L.transversalOneForm N y (Z y)
  have hf : ContMDiffOn I 𝓘(ℝ) ∞ f U := L.contMDiffOn_transversalOneForm_apply hN hZ
  have hξd : ∀ y ∈ U, MDiffAt (T% ξ) y := fun y hy ↦
    ((hξ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x :=
    ((hX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x :=
    ((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZd : ∀ y ∈ U, MDiffAt (T% Z) y := fun y hy ↦
    ((hZ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfd : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) f y := fun y hy ↦
    ((hf y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hZ_eq : ∀ y ∈ U, Z y = f y • ξ y := fun y hy ↦ by
    have hP0 : L.screenProj y (Z y) = 0 :=
      L.screenProj_apply_of_mem_radical (hZrad y hy)
    simpa only [hP0, zero_add] using L.eq_screenProj_add_transversalOneForm_smul hrig hy (Z y)
  let αY : M → ℝ := fun y ↦ α y (Y y)
  let αX : M → ℝ := fun y ↦ α y (X y)
  have hαY : ContMDiffOn I 𝓘(ℝ) ∞ αY U := contMDiffOn_oneForm_apply hα hY
  have hαX : ContMDiffOn I 𝓘(ℝ) ∞ αX U := contMDiffOn_oneForm_apply hα hX
  let dfY : M → ℝ := fun y ↦ mvfderiv I f y (Y y)
  let dfX : M → ℝ := fun y ↦ mvfderiv I f y (X y)
  have hdfY : ContMDiffOn I 𝓘(ℝ) ∞ dfY U := hf.contMDiffOn_mvfderiv_apply hU hY (by simp)
  have hdfX : ContMDiffOn I 𝓘(ℝ) ∞ dfX U := hf.contMDiffOn_mvfderiv_apply hU hX (by simp)
  let gY : M → ℝ := dfY - f * αY
  let gX : M → ℝ := dfX - f * αX
  have hmul_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    contMDiff_iff_contDiff.mpr contDiff_mul
  have hgY : ContMDiffOn I 𝓘(ℝ) ∞ gY U :=
    hdfY.sub (hmul_smooth.comp_contMDiffOn (hf.prodMk_space hαY))
  have hgX : ContMDiffOn I 𝓘(ℝ) ∞ gX U :=
    hdfX.sub (hmul_smooth.comp_contMDiffOn (hf.prodMk_space hαX))
  have hgYd : MDifferentiableAt I 𝓘(ℝ) gY x :=
    ((hgY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hgXd : MDifferentiableAt I 𝓘(ℝ) gX x :=
    ((hgX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcZ_eq : ∀ y ∈ U, ∀ v : TangentSpace I y,
      c Z y v = (mvfderiv I f y v - f y * α y v) • ξ y := by
    intro y hy v
    have hev : Z =ᶠ[𝓝 y] f • ξ := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hZ_eq z hz
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hZd y hy)
        ((hfd y hy).smul_section (hξd y hy)) Filter.univ_mem hev,
      c.covariantDerivative_smul_section_apply (hfd y hy) (hξd y hy) v,
      hcξ y hy v]
    module
  have hev_cZY : (fun y ↦ c Z y (Y y)) =ᶠ[𝓝 x] gY • ξ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hcZ_eq y hy (Y y)
  have hev_cZX : (fun y ↦ c Z y (X y)) =ᶠ[𝓝 x] gX • ξ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hcZ_eq y hy (X y)
  have hY_at : MDiffAt (T% (fun y ↦ c Z y (Y y))) x :=
    (hgYd.smul_section (hξd x hx)).congr_of_eventuallyEq
      (hev_cZY.symm.mono fun z hz ↦ by simp [hz])
  have hX_at : MDiffAt (T% (fun y ↦ c Z y (X y))) x :=
    (hgXd.smul_section (hξd x hx)).congr_of_eventuallyEq
      (hev_cZX.symm.mono fun z hz ↦ by simp [hz])
  have hterm1 : c (fun y ↦ c Z y (Y y)) x (X x) =
      (mvfderiv I gY x (X x) - gY x * αX x) • ξ x := by
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY_at
        (hgYd.smul_section (hξd x hx)) Filter.univ_mem hev_cZY,
      c.covariantDerivative_smul_section_apply hgYd (hξd x hx) (X x),
      hcξ x hx (X x)]
    module
  have hterm2 : c (fun y ↦ c Z y (X y)) x (Y x) =
      (mvfderiv I gX x (Y x) - gX x * αY x) • ξ x := by
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hX_at
        (hgXd.smul_section (hξd x hx)) Filter.univ_mem hev_cZX,
      c.covariantDerivative_smul_section_apply hgXd (hξd x hx) (Y x),
      hcξ x hx (Y x)]
    module
  have hterm3 : c Z x (mlieBracket I X Y x) =
      (mvfderiv I f x (mlieBracket I X Y x) - f x * α x (mlieBracket I X Y x)) • ξ x :=
    hcZ_eq x hx (mlieBracket I X Y x)
  have hdfY_d : MDifferentiableAt I 𝓘(ℝ) dfY x :=
    ((hdfY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdfX_d : MDifferentiableAt I 𝓘(ℝ) dfX x :=
    ((hdfX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hαY_d : MDifferentiableAt I 𝓘(ℝ) αY x :=
    ((hαY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hαX_d : MDifferentiableAt I 𝓘(ℝ) αX x :=
    ((hαX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdgY : mvfderiv I gY x (X x) =
      mvfderiv I dfY x (X x) - (f x * mvfderiv I αY x (X x) + αY x * dfX x) := by
    dsimp only [gY]
    rw [mvfderiv_sub hdfY_d ((hfd x hx).mul hαY_d), mvfderiv_mul (hfd x hx) hαY_d]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dfX]
  have hdgX : mvfderiv I gX x (Y x) =
      mvfderiv I dfX x (Y x) - (f x * mvfderiv I αX x (Y x) + αX x * dfY x) := by
    dsimp only [gX]
    rw [mvfderiv_sub hdfX_d ((hfd x hx).mul hαX_d), mvfderiv_mul (hfd x hx) hαX_d]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dfY]
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hcomm : mvfderiv I f x (mlieBracket I X Y x) =
      mvfderiv I dfY x (X x) - mvfderiv I dfX x (Y x) :=
    mvfderiv_mlieBracket ((hf x hx).contMDiffAt (hU.mem_nhds hx)) (by simp) hXd hYd
  have hα_at : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x :=
    ((hα x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdtau_eq : mvfderiv I (fun y ↦ α y (Y y)) x (X x) =
      2 * halfExtDerivOneForm α x ![X x, Y x] +
        mvfderiv I (fun y ↦ α y (X y)) x (Y x) +
        α x (mlieBracket I X Y x) := by
    linarith [two_mul_halfExtDerivOneForm_apply hα_at hXd hYd]
  rw [CovariantDerivative.curvatureOperator_apply, hterm1, hterm2, hterm3, hZ_eq x hx,
    hdgY, hdgX, hcomm]
  dsimp only [gY, gX, αY, αX, dfY, dfX, Pi.sub_apply, Pi.mul_apply]
  rw [← sub_smul, ← sub_smul, smul_smul, hdtau_eq]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffCovariantDerivative_of_isStatisticalManifold
    [T2Space Mbar]
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    (hstat : IsStatisticalManifold gbar covBar covBarStar) :
    covBarStar.ContMDiffCovariantDerivative ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup (Ebar →L[ℝ] Ebar) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (Ebar →L[ℝ] Ebar) := ContinuousLinearMap.toNormedSpace
    have hZ' : CMDiff ∞ (T% Z) := contMDiffOn_univ.mp hZ
    have heq : covBarStar Z = (gbar.conjugateConnection covBar) Z := by
      funext y
      ext v
      exact hstat.areConjugate.apply_eq_conjugateConnection (hZ'.mdifferentiable (by simp) y) v
    have hconj := (inferInstance :
      (gbar.conjugateConnection covBar).ContMDiffCovariantDerivative ∞).contMDiff.contMDiff hZ
    simpa only [heq] using hconj

private theorem curvatureOperator_radical_triple
    [T2Space Mbar]
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (hZR : ∀ y ∈ U, Z y ∈ L.radicalSubspace y)
    {x : M} (hx : x ∈ U) :
    (L.inducedCovDeriv covBar hrig).curvatureOperator X Y Z x =
        -(2 * halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x ![X x, Y x]) •
          Z x ∧
      (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y Z x =
        -(2 * halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x ![X x, Y x]) •
          Z x ∧
      (meanInducedCovDeriv L covBar covBarStar hrig).curvatureOperator X Y Z x =
        -(halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x ![X x, Y x] +
            halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x ![X x, Y x]) •
          Z x := by
  let _ : covBarStar.ContMDiffCovariantDerivative ∞ :=
    contMDiffCovariantDerivative_of_isStatisticalManifold hstat
  let τ := L.transversalConnectionOneForm covBarStar ξ N
  let τStar := L.transversalConnectionOneForm covBar ξ N
  let τMean : Π y : M, TangentSpace I y →L[ℝ] ℝ := (1 / 2 : ℝ) • (τ + τStar)
  have hξ_md : ∀ y ∈ U, MDiffAt (T% ξ) y := fun y hy ↦
    ((hξ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN_md : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y :=
    fun y hy ↦ ((hN y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hA0 := ((theorem_both_distributions L hstat hrig hU hξ_md hN_md).out 1 3 rfl rfl).mp
    hboth |>.1
  have hτ_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (τ y)) U :=
    L.contMDiffOn_transversalConnectionOneForm hU hξ hN
  have hτStar_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (τStar y)) U :=
    L.contMDiffOn_transversalConnectionOneForm hU hξ hN
  have hτMean_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (τMean y)) U :=
    contMDiffOn_const.smul_section (hτ_smooth.add_section hτStar_smooth)
  have hcov_ξ : ∀ y ∈ U, ∀ v : TangentSpace I y,
      L.inducedCovDeriv covBar hrig ξ y v = -(τ y v) • ξ y := by
    intro y hy v
    have hd := xi_derivative L hstat.areConjugate hrig hU hy (hξ_md y hy) (hN_md y hy) v
    rw [(hA0 y hy).1] at hd
    simpa [τ, neg_smul] using hd
  have hcovStar_ξ : ∀ y ∈ U, ∀ v : TangentSpace I y,
      L.inducedCovDeriv covBarStar hrig ξ y v = -(τStar y v) • ξ y := by
    intro y hy v
    have hd := xi_derivative_star L hstat.areConjugate hrig hU hy (hξ_md y hy) (hN_md y hy) v
    rw [(hA0 y hy).2] at hd
    simpa [τStar, neg_smul] using hd
  have hcov0_ξ : ∀ y ∈ U, ∀ v : TangentSpace I y,
      meanInducedCovDeriv L covBar covBarStar hrig ξ y v = -(τMean y v) • ξ y := by
    intro y hy v
    dsimp only [τMean]
    rw [meanInducedCovDeriv_apply, hcov_ξ y hy v, hcovStar_ξ y hy v]
    simp only [Pi.smul_apply, Pi.add_apply, smul_apply, add_apply, smul_eq_mul]
    module
  have h1 := curvatureOperator_radical_section_of_neg_oneForm_smul L hU hrig hξ hN
    hτ_smooth hcov_ξ hX hY hZ hZR hx
  have h2 := curvatureOperator_radical_section_of_neg_oneForm_smul L hU hrig hξ hN
    hτStar_smooth hcovStar_ξ hX hY hZ hZR hx
  have h3 := curvatureOperator_radical_section_of_neg_oneForm_smul L hU hrig hξ hN
    hτMean_smooth hcov0_ξ hX hY hZ hZR hx
  have hXd : MDiffAt (T% X) x :=
    ((hX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x :=
    ((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hτ_at : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (τ y)) x :=
    ((hτ_smooth x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hτStar_at : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (τStar y)) x :=
    ((hτStar_smooth x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hτMean_at : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (τMean y)) x :=
    ((hτMean_smooth x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd_mean : 2 * halfExtDerivOneForm τMean x ![X x, Y x] =
      halfExtDerivOneForm τ x ![X x, Y x] + halfExtDerivOneForm τStar x ![X x, Y x] := by
    have hm := two_mul_halfExtDerivOneForm_apply hτMean_at hXd hYd
    have hd1 := two_mul_halfExtDerivOneForm_apply hτ_at hXd hYd
    have hd2 := two_mul_halfExtDerivOneForm_apply hτStar_at hXd hYd
    have hτY : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ τ y (Y y)) x :=
      (((contMDiffOn_oneForm_apply hτ_smooth hY) x hx).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hτStarY : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ τStar y (Y y)) x :=
      (((contMDiffOn_oneForm_apply hτStar_smooth hY) x hx).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hτX : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ τ y (X y)) x :=
      (((contMDiffOn_oneForm_apply hτ_smooth hX) x hx).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hτStarX : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ τStar y (X y)) x :=
      (((contMDiffOn_oneForm_apply hτStar_smooth hX) x hx).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have heqY : (fun y ↦ τMean y (Y y)) =
        (fun _ : M ↦ (1 / 2 : ℝ)) * ((fun y ↦ τ y (Y y)) + fun y ↦ τStar y (Y y)) := rfl
    have heqX : (fun y ↦ τMean y (X y)) =
        (fun _ : M ↦ (1 / 2 : ℝ)) * ((fun y ↦ τ y (X y)) + fun y ↦ τStar y (X y)) := rfl
    rw [hm, heqY, heqX, mvfderiv_mul mdifferentiableAt_const (hτY.add hτStarY),
      mvfderiv_const, mvfderiv_add hτY hτStarY,
      mvfderiv_mul mdifferentiableAt_const (hτX.add hτStarX),
      mvfderiv_const, mvfderiv_add hτX hτStarX]
    dsimp only [τMean, Pi.smul_apply, Pi.add_apply]
    simp only [smul_apply, add_apply, smul_zero, add_zero, smul_eq_mul]
    linarith
  rw [hd_mean] at h3
  exact ⟨h1, h2, h3⟩

/-- Suppose that both `Rad(TM)` and `S(TM)` are parallel on an open set `U` with respect to both
induced connections `∇` and `∇*`. Then for all `C^∞` vector fields `X, Y, Z` on `U` and all
`x ∈ U`:
1. `R`, `R*`, and `R^0` commute with the screen projection `P`:
   `R(X, Y)(P Z) = P(R(X, Y) Z)`, `R*(X, Y)(P Z) = P(R*(X, Y) Z)`, and
   `R^0(X, Y)(P Z) = P(R^0(X, Y) Z)`.
2. On the radical rigging field `ξ`,
   `R(X, Y) ξ = -2 dτ(X, Y) ξ`, `R*(X, Y) ξ = -2 dτ*(X, Y) ξ`, and
   `R^0(X, Y) ξ = -(dτ(X, Y) + dτ*(X, Y)) ξ`.
3. All three curvature operators `R`, `R*`, and `R^0` preserve both `S(TM)` and `Rad(TM)`. -/
theorem theorem_curvature_preservation
    [T2Space Mbar]
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U)) :
    let cov := L.inducedCovDeriv covBar hrig
    let covStar := L.inducedCovDeriv covBarStar hrig
    let cov0 := meanInducedCovDeriv L covBar covBarStar hrig
    let τ := L.transversalConnectionOneForm covBarStar ξ N
    let τStar := L.transversalConnectionOneForm covBar ξ N
    (∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
      cov.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
        L.screenProj x (cov.curvatureOperator X Y Z x) ∧
      covStar.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
        L.screenProj x (covStar.curvatureOperator X Y Z x) ∧
      cov0.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
        L.screenProj x (cov0.curvatureOperator X Y Z x)) ∧
    (∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) →
      cov.curvatureOperator X Y ξ x = -(2 * halfExtDerivOneForm τ x ![X x, Y x]) • ξ x ∧
      covStar.curvatureOperator X Y ξ x = -(2 * halfExtDerivOneForm τStar x ![X x, Y x]) • ξ x ∧
      cov0.curvatureOperator X Y ξ x =
        -(halfExtDerivOneForm τ x ![X x, Y x] + halfExtDerivOneForm τStar x ![X x, Y x]) • ξ x) ∧
    (∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
      ((∀ y ∈ U, Z y ∈ L.screen y) →
        cov.curvatureOperator X Y Z x ∈ L.screen x ∧
        covStar.curvatureOperator X Y Z x ∈ L.screen x ∧
        cov0.curvatureOperator X Y Z x ∈ L.screen x) ∧
      ((∀ y ∈ U, Z y ∈ L.radicalSubspace y) →
        cov.curvatureOperator X Y Z x ∈ L.radicalSubspace x ∧
        covStar.curvatureOperator X Y Z x ∈ L.radicalSubspace x ∧
        cov0.curvatureOperator X Y Z x ∈ L.radicalSubspace x)) := by
  let _ : covBarStar.ContMDiffCovariantDerivative ∞ :=
    contMDiffCovariantDerivative_of_isStatisticalManifold hstat
  intro cov covStar cov0 _ _
  have hξ_md : ∀ y ∈ U, MDiffAt (T% ξ) y := fun y hy ↦
    ((hξ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN_md : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y :=
    fun y hy ↦ ((hN y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hboth_tfae := theorem_both_distributions L hstat hrig hU hξ_md hN_md
  have hP_both := (hboth_tfae.out 1 2 rfl rfl).mp hboth
  have hP0 := ((hboth_tfae.out 1 4 rfl rfl).mp hboth).1
  have hcov_reg : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ cov B y (A y))) :=
    fun hA hB ↦ L.contMDiffOn_inducedCovDeriv hU hrig hξ hN hA hB
  have hcovStar_reg : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ covStar B y (A y))) :=
    fun hA hB ↦ L.contMDiffOn_inducedCovDeriv hU hrig hξ hN hA hB
  have hcov0_reg : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ cov0 B y (A y))) :=
    fun hA hB ↦ contMDiffOn_meanInducedCovDeriv L hrig (hcov_reg hA hB) (hcovStar_reg hA hB)
  have hcomm : ∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
      cov.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
        L.screenProj x (cov.curvatureOperator X Y Z x) ∧
      covStar.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
        L.screenProj x (covStar.curvatureOperator X Y Z x) ∧
      cov0.curvatureOperator X Y (fun y ↦ L.screenProj y (Z y)) x =
        L.screenProj x (cov0.curvatureOperator X Y Z x) := fun x hx X Y Z hX hY hZ ↦
    ⟨curvatureOperator_comm_parallel_projection L hU hrig hξ hN hP_both.1 hcov_reg hX hY hZ hx,
      curvatureOperator_comm_parallel_projection L hU hrig hξ hN hP_both.2 hcovStar_reg hX hY hZ hx,
      curvatureOperator_comm_parallel_projection L hU hrig hξ hN hP0 hcov0_reg hX hY hZ hx⟩
  refine ⟨hcomm,
    fun x hx _ _ hX hY ↦
      curvatureOperator_radical_triple L hstat hU hrig hξ hN hboth hX hY hξ
        (fun y hy ↦ hrig.radical_mem hy) hx,
    fun x hx X Y Z hX hY hZ ↦ ⟨?_, ?_⟩⟩
  · intro hZS
    have hZd : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ((hZ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hev : (fun y ↦ L.screenProj y (Z y)) =ᶠ[𝓝 x] Z := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.screenProj_apply_of_mem_screen (hZS y hy)
    have hc := hcomm x hx hX hY hZ
    have h1 := CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
      (cov := cov) hZd
      (((hcov_reg hY hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hcov_reg hX hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      EventuallyEq.rfl EventuallyEq.rfl hev
    have h2 := CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
      (cov := covStar) hZd
      (((hcovStar_reg hY hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hcovStar_reg hX hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      EventuallyEq.rfl EventuallyEq.rfl hev
    have h3 := CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
      (cov := cov0) hZd
      (((hcov0_reg hY hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hcov0_reg hX hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      EventuallyEq.rfl EventuallyEq.rfl hev
    rw [← h1, ← h2, ← h3, hc.1, hc.2.1, hc.2.2]
    exact ⟨L.screenProj_mem_screen x _, L.screenProj_mem_screen x _, L.screenProj_mem_screen x _⟩
  · intro hZR
    obtain ⟨h1, h2, h3⟩ :=
      curvatureOperator_radical_triple L hstat hU hrig hξ hN hboth hX hY hZ hZR hx
    rw [h1, h2, h3]
    exact ⟨Submodule.smul_mem _ _ (hZR x hx),
      Submodule.smul_mem _ _ (hZR x hx),
      Submodule.smul_mem _ _ (hZR x hx)⟩

omit [FiniteDimensional ℝ Ebar] in
private theorem radical_curvature_eq_zero_iff_alternating_eq_zero
    [T2Space M]
    (L : LightlikeHypersurface I Ibar gbar M)
    {c : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    {β : Π x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x}
    {k : ℝ} (hk : k ≠ 0)
    (hformula : ∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
      (∀ y ∈ U, Z y ∈ L.radicalSubspace y) →
      c.curvatureOperator X Y Z x = -(k * β x ![X x, Y x]) • Z x) :
    (∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
      (∀ y ∈ U, Z y ∈ L.radicalSubspace y) → c.curvatureOperator X Y Z x = 0) ↔
    (∀ x ∈ U, β x = 0) := by
  constructor
  · intro hR x hx
    ext w
    obtain ⟨X, hX, hXx⟩ := exists_contMDiff_vectorField_apply_eq hU hx (w 0)
    obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_vectorField_apply_eq hU hx (w 1)
    have h0 := hR x hx hX hY hξ fun y hy ↦ hrig.radical_mem hy
    rw [hformula x hx hX hY hξ (fun y hy ↦ hrig.radical_mem hy), smul_eq_zero] at h0
    rcases h0 with hsc | hξ0
    · have htuple : ![X x, Y x] = w := by
        rw [hXx, hYx]
        ext i
        fin_cases i <;> rfl
      rw [htuple, neg_eq_zero, mul_eq_zero] at hsc
      exact hsc.resolve_left hk
    · exact False.elim (hrig.radical_ne_zero hx hξ0)
  · intro hd x hx X Y Z hX hY hZ hZR
    rw [hformula x hx hX hY hZ hZR, hd x hx]
    have h0w : (0 : TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) ![X x, Y x] = (0 : ℝ) := rfl
    rw [h0w, mul_zero, neg_zero, zero_smul]

/-- When both `Rad(TM)` and `S(TM)` are parallel on an open set `U` with respect to both induced
connections `∇` and `∇*`:
1. `R(X, Y)` vanishes on `Rad(TM)` for all `C^∞` vector fields `X, Y` on `U` if and only if
   `dτ = 0` on `U`;
2. `R*(X, Y)` vanishes on `Rad(TM)` for all `C^∞` vector fields `X, Y` on `U` if and only if
   `dτ* = 0` on `U`;
3. `R^0(X, Y)` vanishes on `Rad(TM)` for all `C^∞` vector fields `X, Y` on `U` if and only if
   `dτ + dτ* = 0` on `U`. -/
theorem corollary_radical_curvature
    [T2Space M] [T2Space Mbar]
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U)) :
    ((∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
        CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        (∀ y ∈ U, Z y ∈ L.radicalSubspace y) →
        (L.inducedCovDeriv covBar hrig).curvatureOperator X Y Z x = 0) ↔
      (∀ x ∈ U, halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x = 0)) ∧
    ((∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
        CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        (∀ y ∈ U, Z y ∈ L.radicalSubspace y) →
        (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y Z x = 0) ↔
      (∀ x ∈ U, halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x = 0)) ∧
    ((∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
        CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        (∀ y ∈ U, Z y ∈ L.radicalSubspace y) →
        (meanInducedCovDeriv L covBar covBarStar hrig).curvatureOperator X Y Z x = 0) ↔
      (∀ x ∈ U,
        halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x +
          halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x = 0)) := by
  refine ⟨radical_curvature_eq_zero_iff_alternating_eq_zero L hU hrig hξ (k := 2) two_ne_zero
      (fun x hx _ _ _ hX hY hZ hZR ↦
        (curvatureOperator_radical_triple L hstat hU hrig hξ hN hboth hX hY hZ hZR hx).1),
    radical_curvature_eq_zero_iff_alternating_eq_zero L hU hrig hξ (k := 2) two_ne_zero
      (fun x hx _ _ _ hX hY hZ hZR ↦
        (curvatureOperator_radical_triple L hstat hU hrig hξ hN hboth hX hY hZ hZR hx).2.1),
    radical_curvature_eq_zero_iff_alternating_eq_zero L hU hrig hξ (k := 1) one_ne_zero
      (fun x hx X Y Z hX hY hZ hZR ↦ ?_)⟩
  rw [(curvatureOperator_radical_triple L hstat hU hrig hξ hN hboth hX hY hZ hZR hx).2.2, one_mul]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] [IsManifold Ibar ∞ Mbar] in
private theorem curvatureOperator_add_section_on
    {c : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {U : Set M} (hU : IsOpen U)
    (hc : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ c B y (A y))))
    {X Y σ₁ σ₂ : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hσ₁ : CMDiff[U] ∞ (T% σ₁)) (hσ₂ : CMDiff[U] ∞ (T% σ₂))
    {x : M} (hx : x ∈ U) :
    c.curvatureOperator X Y (σ₁ + σ₂) x =
      c.curvatureOperator X Y σ₁ x + c.curvatureOperator X Y σ₂ x := by
  have hσ₁d : ∀ y ∈ U, MDiffAt (T% σ₁) y := fun y hy ↦
    ((hσ₁ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hσ₂d : ∀ y ∈ U, MDiffAt (T% σ₂) y := fun y hy ↦
    ((hσ₂ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hY₁ := hc hY hσ₁
  have hY₂ := hc hY hσ₂
  have hX₁ := hc hX hσ₁
  have hX₂ := hc hX hσ₂
  have hYsum := hc hY (hσ₁.add_section hσ₂)
  have hXsum := hc hX (hσ₁.add_section hσ₂)
  have hevY : (fun y ↦ c (σ₁ + σ₂) y (Y y)) =ᶠ[𝓝 x]
      (fun y ↦ c σ₁ y (Y y)) + fun y ↦ c σ₂ y (Y y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [c.isCovariantDerivativeOnUniv.add (hσ₁d y hy) (hσ₂d y hy)]
    rfl
  have hevX : (fun y ↦ c (σ₁ + σ₂) y (X y)) =ᶠ[𝓝 x]
      (fun y ↦ c σ₁ y (X y)) + fun y ↦ c σ₂ y (X y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [c.isCovariantDerivativeOnUniv.add (hσ₁d y hy) (hσ₂d y hy)]
    rfl
  have hY₁_at := ((hY₁ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hY₂_at := ((hY₂ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hX₁_at := ((hX₁ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hX₂_at := ((hX₂ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hterm1 : c (fun y ↦ c (σ₁ + σ₂) y (Y y)) x (X x) =
      c (fun y ↦ c σ₁ y (Y y)) x (X x) + c (fun y ↦ c σ₂ y (Y y)) x (X x) := by
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((hYsum x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (mdifferentiableAt_add_section hY₁_at hY₂_at) Filter.univ_mem hevY,
      c.isCovariantDerivativeOnUniv.add hY₁_at hY₂_at]
    rfl
  have hterm2 : c (fun y ↦ c (σ₁ + σ₂) y (X y)) x (Y x) =
      c (fun y ↦ c σ₁ y (X y)) x (Y x) + c (fun y ↦ c σ₂ y (X y)) x (Y x) := by
    rw [c.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((hXsum x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (mdifferentiableAt_add_section hX₁_at hX₂_at) Filter.univ_mem hevX,
      c.isCovariantDerivativeOnUniv.add hX₁_at hX₂_at]
    rfl
  have hterm3 : c (σ₁ + σ₂) x (mlieBracket I X Y x) =
      c σ₁ x (mlieBracket I X Y x) + c σ₂ x (mlieBracket I X Y x) := by
    rw [c.isCovariantDerivativeOnUniv.add (hσ₁d x hx) (hσ₂d x hx)]
    rfl
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    CovariantDerivative.curvatureOperator_apply, hterm1, hterm2, hterm3]
  abel

/-- Suppose that both `Rad(TM)` and `S(TM)` are parallel on an open set `U` with respect to both
induced connections `∇` and `∇*`, and that `∇` is a metric connection on `U`. Then:
1. On all `C^∞` vector fields `X, Y` on `U` and `C^∞` screen sections `W` on `U`,
   `R(X, Y) W = R*(X, Y) W = R^0(X, Y) W`.
2. `R = R*` on all `C^∞` vector fields `X, Y, Z` on `U` if and only if `dτ = dτ*` on `U`, and
   whenever these equivalent conditions hold, `R = R* = R^0` on all `C^∞` vector fields `X, Y, Z` on
   `U`. -/
theorem corollary_metric_curvature_coincidence
    [T2Space M] [T2Space Mbar]
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    (hmet : IsMetricHypersurfaceConnection L (L.inducedCovDeriv covBar hrig) U) :
    (∀ x ∈ U, ∀ {X Y W : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% W) →
      (∀ y ∈ U, W y ∈ L.screen y) →
      (L.inducedCovDeriv covBar hrig).curvatureOperator X Y W x =
          (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y W x ∧
        (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y W x =
          (meanInducedCovDeriv L covBar covBarStar hrig).curvatureOperator X Y W x) ∧
    (((∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
        CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        (L.inducedCovDeriv covBar hrig).curvatureOperator X Y Z x =
          (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y Z x) ↔
      (∀ x ∈ U,
        halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x =
          halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x)) ∧
     ((∀ x ∈ U,
        halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x =
          halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x) →
      ∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
        CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        (L.inducedCovDeriv covBar hrig).curvatureOperator X Y Z x =
            (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y Z x ∧
          (L.inducedCovDeriv covBarStar hrig).curvatureOperator X Y Z x =
            (meanInducedCovDeriv L covBar covBarStar hrig).curvatureOperator X Y Z x)) := by
  let _ : covBarStar.ContMDiffCovariantDerivative ∞ :=
    contMDiffCovariantDerivative_of_isStatisticalManifold hstat
  let cov := L.inducedCovDeriv covBar hrig
  let covStar := L.inducedCovDeriv covBarStar hrig
  let cov0 := meanInducedCovDeriv L covBar covBarStar hrig
  let τ := L.transversalConnectionOneForm covBarStar ξ N
  let τStar := L.transversalConnectionOneForm covBar ξ N
  have hξ_md : ∀ y ∈ U, MDiffAt (T% ξ) y := fun y hy ↦
    ((hξ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN_md : ∀ y ∈ U, MDiffAt (fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z)) y :=
    fun y hy ↦ ((hN y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hscr_eq :=
    ((theorem_metric_connections L hstat hrig hU hξ_md hN_md hboth).out 1 4 rfl rfl).mp hmet
  have hC0 :=
    (((theorem_both_distributions L hstat hrig hU hξ_md hN_md).out 1 3 rfl rfl).mp hboth).2
  have hcov_reg : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ cov B y (A y))) :=
    fun hA hB ↦ L.contMDiffOn_inducedCovDeriv hU hrig hξ hN hA hB
  have hcovStar_reg : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ covStar B y (A y))) :=
    fun hA hB ↦ L.contMDiffOn_inducedCovDeriv hU hrig hξ hN hA hB
  have hcov0_reg : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) → CMDiff[U] ∞ (T% (fun y ↦ cov0 B y (A y))) :=
    fun hA hB ↦ contMDiffOn_meanInducedCovDeriv L hrig (hcov_reg hA hB) (hcovStar_reg hA hB)
  have hconn_screen : ∀ y ∈ U, ∀ {W : Π z : M, TangentSpace I z},
      MDiffAt (T% W) y → (∀ z ∈ U, W z ∈ L.screen z) → ∀ v : TangentSpace I y,
      cov W y v = covStar W y v ∧ cov0 W y v = cov W y v := by
    intro y hy W hWd hWS v
    have hg1 := screen_gauss_formula L hstat.areConjugate hrig hU hy hWd (hN_md y hy) hWS v
    have hg2 := screen_gauss_formula_star L hstat.areConjugate hrig hU hy hWd (hN_md y hy) hWS v
    rw [(hC0 y hy v (hWS y hy)).1, zero_smul, add_zero] at hg1
    rw [(hC0 y hy v (hWS y hy)).2, zero_smul, add_zero] at hg2
    have h12 : cov W y v = covStar W y v := by
      calc cov W y v = L.screenCovDeriv covBar hrig W y v := hg1
        _ = L.screenCovDeriv covBarStar hrig W y v := hscr_eq y hy W hWd hWS v
        _ = covStar W y v := hg2.symm
    refine ⟨h12, ?_⟩
    dsimp only [cov0]
    rw [meanInducedCovDeriv_apply, ← h12]
    module
  have hscreen_curv : ∀ x ∈ U, ∀ {X Y W : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% W) →
      (∀ y ∈ U, W y ∈ L.screen y) →
      cov.curvatureOperator X Y W x = covStar.curvatureOperator X Y W x ∧
      covStar.curvatureOperator X Y W x = cov0.curvatureOperator X Y W x := by
    intro x hx X Y W hX hY hW hWS
    have hWd : ∀ y ∈ U, MDiffAt (T% W) y := fun y hy ↦
      ((hW y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hYW_S : ∀ y ∈ U, cov W y (Y y) ∈ L.screen y :=
      fun y hy ↦ hboth.2.1 hy (hWd y hy) hWS (Y y)
    have hXW_S : ∀ y ∈ U, cov W y (X y) ∈ L.screen y :=
      fun y hy ↦ hboth.2.1 hy (hWd y hy) hWS (X y)
    have hYW_d := ((hcov_reg hY hW x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hXW_d := ((hcov_reg hX hW x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hYWStar_d := ((hcovStar_reg hY hW x hx).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hXWStar_d := ((hcovStar_reg hX hW x hx).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hYW0_d := ((hcov0_reg hY hW x hx).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hXW0_d := ((hcov0_reg hX hW x hx).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hev_sY : (fun y ↦ covStar W y (Y y)) =ᶠ[𝓝 x] fun y ↦ cov W y (Y y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hconn_screen y hy (hWd y hy) hWS (Y y)).1.symm
    have hev_sX : (fun y ↦ covStar W y (X y)) =ᶠ[𝓝 x] fun y ↦ cov W y (X y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hconn_screen y hy (hWd y hy) hWS (X y)).1.symm
    have hev_0Y : (fun y ↦ cov0 W y (Y y)) =ᶠ[𝓝 x] fun y ↦ cov W y (Y y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hconn_screen y hy (hWd y hy) hWS (Y y)).2
    have hev_0X : (fun y ↦ cov0 W y (X y)) =ᶠ[𝓝 x] fun y ↦ cov W y (X y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hconn_screen y hy (hWd y hy) hWS (X y)).2
    have h12 : cov.curvatureOperator X Y W x = covStar.curvatureOperator X Y W x := by
      rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
        covStar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYWStar_d hYW_d
          Filter.univ_mem hev_sY,
        covStar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hXWStar_d hXW_d
          Filter.univ_mem hev_sX,
        ← (hconn_screen x hx hYW_d hYW_S (X x)).1,
        ← (hconn_screen x hx hXW_d hXW_S (Y x)).1,
        ← (hconn_screen x hx (hWd x hx) hWS (mlieBracket I X Y x)).1]
    have h10 : cov.curvatureOperator X Y W x = cov0.curvatureOperator X Y W x := by
      rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
        cov0.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYW0_d hYW_d
          Filter.univ_mem hev_0Y,
        cov0.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hXW0_d hXW_d
          Filter.univ_mem hev_0X,
        (hconn_screen x hx hYW_d hYW_S (X x)).2,
        (hconn_screen x hx hXW_d hXW_S (Y x)).2,
        (hconn_screen x hx (hWd x hx) hWS (mlieBracket I X Y x)).2]
    exact ⟨h12, h12.symm.trans h10⟩
  have hthm := theorem_curvature_preservation L hstat hU hrig hξ hN hboth
  have hall_coincide : (∀ x ∈ U, halfExtDerivOneForm τ x = halfExtDerivOneForm τStar x) →
      ∀ x ∈ U, ∀ {X Y Z : Π y : M, TangentSpace I y},
        CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        cov.curvatureOperator X Y Z x = covStar.curvatureOperator X Y Z x ∧
        covStar.curvatureOperator X Y Z x = cov0.curvatureOperator X Y Z x := by
    intro hd_eq x hx X Y Z hX hY hZ
    let PZ : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Z y)
    let RZ : Π y : M, TangentSpace I y := (fun y ↦ L.transversalOneForm N y (Z y)) • ξ
    have hPZ : CMDiff[U] ∞ (T% PZ) := L.contMDiffOn_screenProj hrig hξ hN hZ
    have hRZ : CMDiff[U] ∞ (T% RZ) :=
      (L.contMDiffOn_transversalOneForm_apply hN hZ).smul_section hξ
    have hRZR : ∀ y ∈ U, RZ y ∈ L.radicalSubspace y :=
      fun y hy ↦ Submodule.smul_mem _ _ (hrig.radical_mem hy)
    have hevZ : Z =ᶠ[𝓝 x] PZ + RZ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (Z y)
    have hsum_d : ∀ᶠ y in 𝓝 x, MDiffAt (T% (PZ + RZ)) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (((hPZ.add_section hRZ) y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hcongr_cov :=
      CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
        (cov := cov) hsum_d
        (((hcov_reg hY (hPZ.add_section hRZ) x hx).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (((hcov_reg hX (hPZ.add_section hRZ) x hx).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        EventuallyEq.rfl EventuallyEq.rfl hevZ
    have hcongr_star :=
      CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
        (cov := covStar) hsum_d
        (((hcovStar_reg hY (hPZ.add_section hRZ) x hx).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (((hcovStar_reg hX (hPZ.add_section hRZ) x hx).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        EventuallyEq.rfl EventuallyEq.rfl hevZ
    have hcongr_0 :=
      CovariantDerivative.curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
        (cov := cov0) hsum_d
        (((hcov0_reg hY (hPZ.add_section hRZ) x hx).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (((hcov0_reg hX (hPZ.add_section hRZ) x hx).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        EventuallyEq.rfl EventuallyEq.rfl hevZ
    have hS := hscreen_curv x hx hX hY hPZ (fun y _ ↦ L.screenProj_mem_screen y _)
    obtain ⟨hR1, hR2, hR0⟩ :=
      curvatureOperator_radical_triple L hstat hU hrig hξ hN hboth hX hY hRZ hRZR hx
    dsimp only [τ, τStar] at hd_eq
    have hcoef :
        -(halfExtDerivOneForm (L.transversalConnectionOneForm covBarStar ξ N) x ![X x, Y x] +
            halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x ![X x, Y x]) =
          -(2 * halfExtDerivOneForm (L.transversalConnectionOneForm covBar ξ N) x ![X x, Y x]) := by
      rw [hd_eq x hx]
      ring
    rw [hcongr_cov, hcongr_star, hcongr_0,
      curvatureOperator_add_section_on hU hcov_reg hX hY hPZ hRZ hx,
      curvatureOperator_add_section_on hU hcovStar_reg hX hY hPZ hRZ hx,
      curvatureOperator_add_section_on hU hcov0_reg hX hY hPZ hRZ hx,
      hS.1, hS.2, hR1, hR2, hR0, hcoef, hd_eq x hx]
    exact ⟨rfl, rfl⟩
  refine ⟨hscreen_curv, ⟨?_, fun hd x hx X Y Z hX hY hZ ↦ (hall_coincide hd x hx hX hY hZ).1⟩,
    hall_coincide⟩
  intro hR_eq x hx
  ext w
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_vectorField_apply_eq hU hx (w 0)
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_vectorField_apply_eq hU hx (w 1)
  have heq := hR_eq x hx hX hY hξ
  rw [(hthm.2.1 x hx hX hY).1, (hthm.2.1 x hx hX hY).2.1] at heq
  have hsub : (-(2 * halfExtDerivOneForm τ x ![X x, Y x]) -
      -(2 * halfExtDerivOneForm τStar x ![X x, Y x])) • ξ x = 0 := by
    rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hsc | hξ0
  · have htuple : ![X x, Y x] = w := by
      rw [hXx, hYx]
      ext i
      fin_cases i <;> rfl
    rw [htuple] at hsc
    linarith
  · exact False.elim (hrig.radical_ne_zero hx hξ0)

end CurvaturePreservation

end Papers.arxiv_2609_17931

end
