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

public import Papers.arxiv_2609_17931.CurvaturePreservation
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Explicit Non-Metric Parallel Example on a Lightlike Hypersurface

This module formalizes the explicit non-metric example (`\label{ex:nonmetric-parallel}`,
`\label{eq:example-K}`) from Burçin Doğan, *Parallel Radical and Screen Distributions on Lightlike
Hypersurfaces of Indefinite Statistical Manifolds* (`arXiv:2609.17931v1`):
- On `ℝ^4` (`Fin 4 → ℝ`) equipped with the Minkowski metric
  `gbar = -dx_0^2 + dx_1^2 + dx_2^2 + dx_3^2` (`exampleMetric`) and its flat Levi–Civita
  connection `flatCovDeriv (Fin 4 → ℝ)`, the cubic perturbation
  `Kbar_x(u, v) = x_2 u_1 v_1 E` (`exampleDiffForm`) defines dual statistical connections
  `exampleCovBar = ∇̄^0 + Kbar` and `exampleCovBarStar = ∇̄^0 - Kbar`
  (`example_isStatisticalManifold`), while `(flatCovDeriv (Fin 4 → ℝ), flatCovDeriv (Fin 4 → ℝ))`
  also forms a statistical manifold (`flat_isStatisticalManifold`).
- The hyperplane `M = {x_0 = x_3}` parametrized by `ι(t, x_1, x_2) = (t, x_1, x_2, t)`
  (`exampleImmersion`) is a smooth `LightlikeHypersurface` (`exampleLightlikeHypersurface`) with
  screen distribution `S(TM) = span {E, F}` and global null transversal rigging
  `ξ = ∂_0 + ∂_3`, `N = (1 / 2) (-∂_0 + ∂_3)` (`exampleXi`, `exampleN`,
  `example_isNullTransversalRigging`).
- For `(exampleCovBar, exampleCovBarStar)`, `A_ξ = A*_ξ = 0` (`example_screenWeingarten_eq_zero`),
  `C = C* = 0` on `TM × S(TM)` (`example_screenSecondFundamentalForm_eq_zero`), and `τ = τ* = 0`
  (`example_transversalConnectionOneForm_eq_zero`), so both `Rad(TM)` and `S(TM)` are parallel on
  `Set.univ` for both `∇` and `∇*` (`example_both_distributions_parallel`).
- Nevertheless, `K(E, E)_p = p 2 • E` (`example_tangentialDifferenceTensor_EE`),
  `(∇_E g)(E, E) = -2 p 2` and `(∇*_E g)(E, E) = 2 p 2` (`example_metric_deriv_EE`), so neither
  `∇` nor `∇*` is a metric connection on any subset containing a point with `p 2 ≠ 0`
  (`example_not_metric_connections`). Moreover, `∇_E E = p 2 • E`, `∇_F E = 0`,
  `∇*_E E = -(p 2) • E`, `∇*_F E = 0` (`example_inducedCovDeriv_E`), giving `R(F, E) E = E` and
  `R*(F, E) E = -E` (`example_curvature_FEE`) while `R(X, Y) ξ = R*(X, Y) ξ = R^0(X, Y) ξ = 0`
  (`example_curvature_radical_eq_zero`).

## Main declarations

- `exampleMetric`, `flatCovDeriv`, `exampleDiffForm`, `exampleCovBar`, `exampleCovBarStar`,
  `example_isLeviCivitaConnection_flat`, `flat_isStatisticalManifold`,
  `example_isStatisticalManifold`.
- `exampleImmersion`, `exampleImmersion_range`, `exampleXi`, `exampleE`, `exampleE_ne_zero`,
  `exampleF`, `exampleLightlikeHypersurface`, `exampleScreen_eq_span`, `exampleN`,
  `example_isNullTransversalRigging`.
- `example_screenWeingarten_eq_zero`, `example_screenSecondFundamentalForm_eq_zero`,
  `example_transversalConnectionOneForm_eq_zero`, `example_both_distributions_parallel`,
  `example_inducedCovDeriv_E`, `example_tangentialDifferenceTensor_EE`, `example_metric_deriv_EE`,
  `example_not_metric_connections`, `example_curvature_FEE`, `example_curvature_FEE_ne_zero`,
  `example_curvature_radical_eq_zero`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`:
  - `\label{ex:nonmetric-parallel}`, `\label{eq:example-K}`: `exampleMetric`, `flatCovDeriv`,
    `exampleDiffForm`, `exampleCovBar`, `exampleCovBarStar`, `example_isStatisticalManifold`,
    `exampleImmersion`, `exampleImmersion_range`, `exampleXi`, `exampleE`, `exampleE_ne_zero`,
    `exampleF`, `exampleLightlikeHypersurface`, `exampleScreen_eq_span`, `exampleN`,
    `example_isNullTransversalRigging`, `example_screenWeingarten_eq_zero`,
    `example_screenSecondFundamentalForm_eq_zero`, `example_transversalConnectionOneForm_eq_zero`,
    `example_both_distributions_parallel`, `example_inducedCovDeriv_E`,
    `example_tangentialDifferenceTensor_EE`, `example_metric_deriv_EE`,
    `example_not_metric_connections`, `example_curvature_FEE`, `example_curvature_FEE_ne_zero`,
    `example_curvature_radical_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

/-! ### Ambient Minkowski statistical manifold `(ℝ^4, gbar, ∇̄, ∇̄*)` -/

private def proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

private def proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

private abbrev toR4 (x : Fin 4 → ℝ) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) x

private abbrev toR3 (p : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p ≃L[ℝ] (Fin 3 → ℝ) :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) p

private def minkowskiBilin : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  -((proj4 0).smulRight (proj4 0)) +
    (proj4 1).smulRight (proj4 1) +
    (proj4 2).smulRight (proj4 2) +
    (proj4 3).smulRight (proj4 3)

private theorem minkowskiBilin_apply (u v : Fin 4 → ℝ) :
    minkowskiBilin u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkowskiBilin, proj4, add_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem isSymm_minkowskiBilin : minkowskiBilin.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiBilin_apply]; ring⟩

private theorem nondegenerate_minkowskiBilin : minkowskiBilin.toBilinForm.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft isSymm_minkowskiBilin.isRefl).2 ?_
  intro u hu
  have h0 := hu ![1, 0, 0, 0]
  have h1 := hu ![0, 1, 0, 0]
  have h2 := hu ![0, 0, 1, 0]
  have h3 := hu ![0, 0, 0, 1]
  simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiBilin_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> linarith

private def minkowskiSection (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
  minkowskiBilin

private theorem contMDiff_minkowskiSection :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun x : Fin 4 → ℝ ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
        (E := fun y : Fin 4 → ℝ ↦
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ)
        x (minkowskiSection x)) := by
  intro x
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := minkowskiBilin)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  ext u v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, hom_trivializationAt_baseSet,
    TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Std.le_refl,
    inf_of_le_left, mem_univ, Trivialization.coe_linearMapAt_of_mem,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

/-- The four-dimensional Minkowski metric `gbar = -dx_0^2 + dx_1^2 + dx_2^2 + dx_3^2` on `ℝ^4`
as a smooth nondegenerate semi-Riemannian metric. -/
def exampleMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection := ⟨minkowskiSection, contMDiff_minkowskiSection⟩
  symm _ := isSymm_minkowskiBilin
  nondegenerate _ := nondegenerate_minkowskiBilin

theorem exampleMetric_apply (x : Fin 4 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exampleMetric x u v =
      -(NormedSpace.fromTangentSpace (𝕜 := ℝ) x u 0) *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 0) +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u 1) *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 1) +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u 2) *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 2) +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u 3) *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 3) :=
  minkowskiBilin_apply (toR4 x u) (toR4 x v)

/-- The flat directional covariant derivative on a real normed space `F`, sending a vector field
`Y : F → F` to its Fréchet derivative `x ↦ fderiv ℝ Y x`. -/
def flatCovDeriv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    CovariantDerivative 𝓘(ℝ, F) F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) where
  toFun Y x :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun y : F ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (Y y)) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ'} {x} hσ hσ' _ ↦ by
        let s₁ : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (σ y)
        let s₂ : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (σ' y)
        have hs₁ : s₁ = σ := funext fun y ↦ NormedSpace.fromTangentSpace_apply y (σ y)
        have hs₂ : s₂ = σ' := funext fun y ↦ NormedSpace.fromTangentSpace_apply y (σ' y)
        have h1 : DifferentiableAt ℝ s₁ x :=
          hs₁ ▸ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ
        have h2 : DifferentiableAt ℝ s₂ x :=
          hs₂ ▸ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ'
        have hsum : (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y ((σ + σ') y)) = s₁ + s₂ := by
          funext y; exact map_add (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (σ y) (σ' y)
        ext v
        have hadd := congrArg (fun L : F →L[ℝ] F ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (L (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v))) (fderiv_add h1 h2)
        simp only [add_apply, map_add] at hadd
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y ((σ + σ') y)) x
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (fderiv ℝ s₁ x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (fderiv ℝ s₂ x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v))
        rw [hsum, hadd]
      leibniz := fun {σ g} {x} hσ hg _ ↦ by
        let s : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (σ y)
        have hs : s = σ := funext fun y ↦ NormedSpace.fromTangentSpace_apply y (σ y)
        have hσ' : DifferentiableAt ℝ s x :=
          hs ▸ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ
        have hg' : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp hg
        have hprod : (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y ((g • σ) y)) = g • s := by
          funext y; exact map_smul (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (g y) (σ y)
        ext v
        have hsmul := congrArg (fun L : F →L[ℝ] F ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (L (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v))) (fderiv_smul hg' hσ')
        simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          map_add, map_smul] at hsmul
        have hs_symm : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (s x) = σ x :=
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm_apply_apply (σ x)
        have hmv : mvfderiv 𝓘(ℝ, F) g x v =
            fderiv ℝ g x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) := by
          rw [TauCeti.mvfderiv_eq_fderiv_apply]
          rfl
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y ((g • σ) y)) x
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) =
          g x • (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (fderiv ℝ s x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) +
          mvfderiv 𝓘(ℝ, F) g x v • σ x
        rw [hprod, hsmul, hs_symm, hmv] }

@[simp]
theorem flatCovDeriv_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : Π x : F, TangentSpace 𝓘(ℝ, F) x) (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    flatCovDeriv F Y x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (fderiv ℝ (fun y : F ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)) x
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) := by
  rfl

/-- The flat directional covariant derivative on any real normed space is torsion-free. -/
theorem flatCovDeriv_isTorsionFree (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (flatCovDeriv F).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x _ _
  rw [flatCovDeriv_apply, flatCovDeriv_apply, VectorField.mlieBracket_eq_lieBracket]
  rfl

/-- The flat directional covariant derivative on `ℝ^4` is the Levi–Civita connection of the
Minkowski metric `exampleMetric`. -/
theorem example_isLeviCivitaConnection_flat :
    exampleMetric.IsLeviCivitaConnection (flatCovDeriv (Fin 4 → ℝ)) := by
  refine ⟨?_, (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
    (flatCovDeriv_isTorsionFree (Fin 4 → ℝ))⟩
  rw [exampleMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  let Y₀ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ toR4 y (Y y)
  let Z₀ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ toR4 y (Z y)
  have hY₀ : Y₀ = Y := funext fun y ↦ NormedSpace.fromTangentSpace_apply y (Y y)
  have hZ₀ : Z₀ = Z := funext fun y ↦ NormedSpace.fromTangentSpace_apply y (Z y)
  have hY' : DifferentiableAt ℝ Y₀ x :=
    hY₀ ▸ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hZ' : DifferentiableAt ℝ Z₀ x :=
    hZ₀ ▸ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
  have hhd := ((hasFDerivAt_const minkowskiBilin x).clm_apply hY'.hasFDerivAt).clm_apply
    hZ'.hasFDerivAt
  have heq : (fun y : Fin 4 → ℝ ↦ exampleMetric y (Y y) (Z y)) =
      fun y : Fin 4 → ℝ ↦ minkowskiBilin (Y₀ y) (Z₀ y) := rfl
  have hmv : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : Fin 4 → ℝ ↦ minkowskiBilin (Y₀ y) (Z₀ y)) x v =
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ minkowskiBilin (Y₀ y) (Z₀ y)) x (toR4 x v) := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  have hmet_bilin (A B : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
      exampleMetric x A B = minkowskiBilin (toR4 x A) (toR4 x B) := rfl
  rw [heq, hmv, hhd.fderiv, hmet_bilin, hmet_bilin, flatCovDeriv_apply, flatCovDeriv_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, add_zero]
  exact add_comm _ _

/-- The flat Minkowski manifold `(ℝ^4, gbar, ∇̄^0, ∇̄^0)` is an indefinite statistical manifold. -/
theorem flat_isStatisticalManifold :
    IsStatisticalManifold exampleMetric (flatCovDeriv (Fin 4 → ℝ)) (flatCovDeriv (Fin 4 → ℝ)) := by
  have hlc := example_isLeviCivitaConnection_flat
  refine ⟨(exampleMetric.isStatisticalConnection_iff _).mpr
    ⟨flatCovDeriv_isTorsionFree (Fin 4 → ℝ), ?_⟩,
    (exampleMetric.areConjugateConnections_self_iff_isMetricCompatible _).mpr
      hlc.isMetricCompatible⟩
  rw [exampleMetric.isCodazziPair_iff]
  intro x u v w
  rw [hlc.derivBilinearTensor_eq_zero x]
  rfl

private def exampleDiffFormModel (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (x 2) • ((proj4 1).smulRight ((proj4 1).smulRight (Pi.single (1 : Fin 4) (1 : ℝ))))

private theorem exampleDiffFormModel_apply (x u v : Fin 4 → ℝ) :
    exampleDiffFormModel x u v =
      (x 2 * u 1 * v 1) • (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) := by
  simp only [exampleDiffFormModel, proj4, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_smul]

/-- The ambient cubic difference `1`-form `Kbar_x(u, v) = (x 2 * u 1 * v 1) • E`, where
`E = ∂_1 = Pi.single 1 1`. -/
def exampleDiffForm (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  exampleDiffFormModel x

@[simp]
theorem exampleDiffForm_apply (x : Fin 4 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exampleDiffForm x u v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        ((x 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u 1) *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 1)) •
          (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) := by
  change (toR4 x).symm (exampleDiffFormModel x (toR4 x u) (toR4 x v)) = _
  rw [exampleDiffFormModel_apply]

/-- The perturbed ambient connection `∇̄ = ∇̄^0 + Kbar` on `ℝ^4`. -/
def exampleCovBar :
    CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
      (fun x : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (flatCovDeriv (Fin 4 → ℝ)).addOneForm exampleDiffForm

/-- The dual perturbed ambient connection `∇̄* = ∇̄^0 - Kbar` on `ℝ^4`. -/
def exampleCovBarStar :
    CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
      (fun x : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (flatCovDeriv (Fin 4 → ℝ)).addOneForm (-exampleDiffForm)

@[simp]
theorem exampleCovBar_apply (Y : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (x : Fin 4 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exampleCovBar Y x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (fderiv ℝ (fun y : Fin 4 → ℝ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)) x
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) +
          (x 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (Y x) 1) *
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 1)) •
            (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) := by
  rw [exampleCovBar, CovariantDerivative.addOneForm_apply, add_apply,
    flatCovDeriv_apply, exampleDiffForm_apply, ← map_add]

@[simp]
theorem exampleCovBarStar_apply (Y : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (x : Fin 4 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exampleCovBarStar Y x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (fderiv ℝ (fun y : Fin 4 → ℝ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)) x
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) -
          (x 2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (Y x) 1) *
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v 1)) •
            (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) := by
  rw [exampleCovBarStar, CovariantDerivative.addOneForm_apply, add_apply,
    Pi.neg_apply, neg_apply, neg_apply, flatCovDeriv_apply, exampleDiffForm_apply,
    ← sub_eq_add_neg, ← map_sub]

private theorem exampleMetric_apply_exampleDiffForm (x : Fin 4 → ℝ)
    (u v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exampleMetric x (exampleDiffForm x u v) w =
      x 2 * (toR4 x u 1) * (toR4 x v 1) * (toR4 x w 1) := by
  rw [exampleDiffForm_apply, exampleMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [Pi.smul_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
    mul_zero, neg_zero, zero_mul, mul_one, zero_add, add_zero]

/-- The ambient quadruple `(ℝ^4, gbar, ∇̄, ∇̄*)` is an indefinite statistical manifold. -/
theorem example_isStatisticalManifold :
    IsStatisticalManifold exampleMetric exampleCovBar exampleCovBarStar := by
  have hlc := example_isLeviCivitaConnection_flat
  have htf : exampleCovBar.IsTorsionFree :=
    CovariantDerivative.isTorsionFree_addOneForm (flatCovDeriv_isTorsionFree (Fin 4 → ℝ))
      fun x u v ↦ by
        rw [exampleDiffForm_apply, exampleDiffForm_apply]
        congr 2
        ring
  have hconj : exampleMetric.AreConjugateConnections exampleCovBar exampleCovBarStar := by
    rw [exampleMetric.areConjugateConnections_iff]
    intro x Y Z hY hZ v
    have hmet := hlc.isMetricCompatible.mvfderiv_eq hY hZ v
    rw [hmet]
    have hadd : exampleMetric x (exampleCovBar Y x v) (Z x) =
        exampleMetric x (flatCovDeriv (Fin 4 → ℝ) Y x v) (Z x) +
          exampleMetric x (exampleDiffForm x (Y x) v) (Z x) := by
      rw [exampleCovBar, CovariantDerivative.addOneForm_apply, add_apply, map_add, add_apply]
    have hsub : exampleMetric x (Y x) (exampleCovBarStar Z x v) =
        exampleMetric x (Y x) (flatCovDeriv (Fin 4 → ℝ) Z x v) -
          exampleMetric x (Y x) (exampleDiffForm x (Z x) v) := by
      rw [exampleCovBarStar, CovariantDerivative.addOneForm_apply, add_apply,
        Pi.neg_apply, neg_apply, neg_apply, map_add, map_neg, sub_eq_add_neg]
    rw [hadd, hsub, exampleMetric_apply_exampleDiffForm,
      exampleMetric.apply_comm x (Y x) (exampleDiffForm x (Z x) v),
      exampleMetric_apply_exampleDiffForm]
    ring
  have hcod : exampleMetric.IsCodazziPair exampleCovBar := by
    rw [exampleMetric.isCodazziPair_iff]
    intro x u v w
    have hcalc (a b c : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        exampleCovBar.derivBilinearTensor exampleMetric x a b c =
          -2 * (x 2 * (toR4 x a 1) * (toR4 x b 1) * (toR4 x c 1)) := by
      let a₀ : Fin 4 → ℝ := toR4 x a
      let b₀ : Fin 4 → ℝ := toR4 x b
      let ca : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ (toR4 y).symm a₀
      let cb : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ (toR4 y).symm b₀
      have hca : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% ca) x :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
          (differentiableAt_const a₀)
      have hcb : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% cb) x :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
          (differentiableAt_const b₀)
      have hda := exampleCovBar.derivBilinearTensor_apply
        (fun _ _ ↦ exampleMetric.mdifferentiableAt_apply) hca hcb c
      have hca_x : ca x = a := (toR4 x).symm_apply_apply a
      have hcb_x : cb x = b := (toR4 x).symm_apply_apply b
      rw [hca_x, hcb_x] at hda
      have hconst : (fun y : Fin 4 → ℝ ↦ exampleMetric y (ca y) (cb y)) =
          fun _ ↦ minkowskiBilin a₀ b₀ := by
        funext y
        change minkowskiBilin (toR4 y ((toR4 y).symm a₀)) (toR4 y ((toR4 y).symm b₀)) =
          minkowskiBilin a₀ b₀
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      have hflat_a : flatCovDeriv (Fin 4 → ℝ) ca x c = 0 := by
        rw [flatCovDeriv_apply]
        have hc_eq : (fun y : Fin 4 → ℝ ↦ toR4 y (ca y)) = fun _ ↦ a₀ :=
          funext fun y ↦ (toR4 y).apply_symm_apply a₀
        rw [hc_eq]
        simp
      have hflat_b : flatCovDeriv (Fin 4 → ℝ) cb x c = 0 := by
        rw [flatCovDeriv_apply]
        have hc_eq : (fun y : Fin 4 → ℝ ↦ toR4 y (cb y)) = fun _ ↦ b₀ :=
          funext fun y ↦ (toR4 y).apply_symm_apply b₀
        rw [hc_eq]
        simp
      have hca_cov : exampleCovBar ca x c = exampleDiffForm x a c := by
        rw [exampleCovBar, CovariantDerivative.addOneForm_apply, add_apply,
          hflat_a, zero_add, hca_x]
      have hcb_cov : exampleCovBar cb x c = exampleDiffForm x b c := by
        rw [exampleCovBar, CovariantDerivative.addOneForm_apply, add_apply,
          hflat_b, zero_add, hcb_x]
      rw [hda, hconst, mvfderiv_const, zero_apply, hca_cov, hcb_cov,
        exampleMetric_apply_exampleDiffForm,
        exampleMetric.apply_comm x a (exampleDiffForm x b c),
        exampleMetric_apply_exampleDiffForm]
      ring
    rw [hcalc v w u, hcalc u w v]
    ring
  exact ⟨(exampleMetric.isStatisticalConnection_iff _).mpr ⟨htf, hcod⟩, hconj⟩

/-! ### Lightlike hypersurface `M = {x_0 = x_3}`, screen distribution, and null rigging -/

/-- The linear immersion `ι(t, x_1, x_2) = (t, x_1, x_2, t)` parametrizing the null hyperplane
`M = {x_0 = x_3} ⊂ ℝ^4`. -/
def exampleImmersionCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![proj3 0, proj3 1, proj3 2, proj3 0]

/-- The immersion `ι : ℝ^3 → ℝ^4` given by `ι(t, x_1, x_2) = (t, x_1, x_2, t)`. -/
def exampleImmersion : (Fin 3 → ℝ) → (Fin 4 → ℝ) :=
  exampleImmersionCLM

@[simp]
theorem exampleImmersion_apply (p : Fin 3 → ℝ) :
    exampleImmersion p = ![p 0, p 1, p 2, p 0] := by
  ext i
  fin_cases i <;> rfl

theorem exampleImmersionCLM_apply (p : Fin 3 → ℝ) :
    exampleImmersionCLM p = ![p 0, p 1, p 2, p 0] := by
  exact exampleImmersion_apply p

/-- The range of `exampleImmersion` is the hyperplane `{x : Fin 4 → ℝ | x 0 = x 3}`. -/
theorem exampleImmersion_range :
    Set.range exampleImmersion = {x : Fin 4 → ℝ | x 0 = x 3} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    simp [exampleImmersion_apply]
  · intro hx
    refine ⟨![x 0, x 1, x 2], ?_⟩
    rw [exampleImmersion_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hx

/-- The immersion `exampleImmersion` is smooth (`C^∞`). -/
theorem contMDiff_exampleImmersion :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ exampleImmersion :=
  contMDiff_iff_contDiff.mpr exampleImmersionCLM.contDiff

theorem mfderiv_exampleImmersion_apply (p : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleImmersion p)).symm
        ![NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 0,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 1,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 2,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 0] := by
  rw [mfderiv_eq_fderiv]
  change (toR4 (exampleImmersion p)).symm (fderiv ℝ exampleImmersionCLM p (toR3 p v)) =
    (toR4 (exampleImmersion p)).symm
      ![toR3 p v 0, toR3 p v 1, toR3 p v 2, toR3 p v 0]
  rw [exampleImmersionCLM.fderiv]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The constant radical tangent vector field `ξ = (1, 0, 0)` on `ℝ^3`, pushing forward to
`∂_0 + ∂_3` in `ℝ^4`. -/
def exampleXi : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  fun p ↦ (toR3 p).symm ![1, 0, 0]

theorem exampleXi_apply (p : Fin 3 → ℝ) :
    exampleXi p = (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm ![1, 0, 0] := by
  rfl

/-- The constant screen basis vector field `E = (0, 1, 0)` on `ℝ^3`, pushing forward to `∂_1`. -/
def exampleE : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  fun p ↦ (toR3 p).symm ![0, 1, 0]

theorem exampleE_apply (p : Fin 3 → ℝ) :
    exampleE p = (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm ![0, 1, 0] := by
  rfl

/-- The screen basis vector `exampleE p` is nonzero at every point `p`. -/
theorem exampleE_ne_zero (p : Fin 3 → ℝ) : exampleE p ≠ 0 := by
  intro h0
  have h1 : toR3 p (exampleE p) 1 = toR3 p 0 1 := by rw [h0]
  rw [exampleE, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
  norm_num at h1

/-- The constant screen basis vector field `F = (0, 0, 1)` on `ℝ^3`, pushing forward to `∂_2`. -/
def exampleF : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  fun p ↦ (toR3 p).symm ![0, 0, 1]

theorem exampleF_apply (p : Fin 3 → ℝ) :
    exampleF p = (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm ![0, 0, 1] := by
  rfl

private def exampleScreenSubmodule : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (proj3 0).toLinearMap

private def exampleScreenEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] exampleScreenSubmodule where
  toFun u := ⟨![0, u 0, u 1], rfl⟩
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp
  invFun w := ![w.1 1, w.1 2]
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv w := by
    have hw0 : w.1 0 = 0 := w.2
    ext i
    fin_cases i <;> simp [hw0]

private theorem finrank_exampleScreenSubmodule :
    Module.finrank ℝ exampleScreenSubmodule = 2 := by
  rw [exampleScreenEquiv.symm.finrank_eq, Module.finrank_fin_fun]

private theorem injective_exampleImmersionCLM : Function.Injective exampleImmersionCLM := by
  intro u v huv
  ext i
  fin_cases i
  · exact congrFun huv 0
  · exact congrFun huv 1
  · exact congrFun huv 2

/-- The null hyperplane `M = {x_0 = x_3} ⊂ ℝ^4` parametrized by `exampleImmersion` with screen
distribution `S(TM) = {v ∈ ℝ^3 | v 0 = 0} = span {E, F}` as a smooth `LightlikeHypersurface` of
`(ℝ^4, exampleMetric)`. -/
def exampleLightlikeHypersurface :
    LightlikeHypersurface 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleMetric (Fin 3 → ℝ) where
  immersion := exampleImmersion
  isImmersion :=
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      injective_exampleImmersionCLM).isImmersion
  codim_one := by simp
  normal_le_tangent p := by
    intro w hw
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hw
    have hE := hw (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p (exampleE p))
      (LinearMap.mem_range_self _ _)
    have hF := hw (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p (exampleF p))
      (LinearMap.mem_range_self _ _)
    have hXi := hw (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p (exampleXi p))
      (LinearMap.mem_range_self _ _)
    simp only [ContinuousLinearMap.toBilinForm_apply, mfderiv_exampleImmersion_apply,
      exampleMetric_apply, exampleE, exampleF, exampleXi,
      ContinuousLinearEquiv.apply_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hE hF hXi
    have hw1 : toR4 (exampleImmersion p) w 1 = 0 := by linarith
    have hw2 : toR4 (exampleImmersion p) w 2 = 0 := by linarith
    have hw3 : toR4 (exampleImmersion p) w 3 = toR4 (exampleImmersion p) w 0 := by linarith
    refine ⟨(toR3 p).symm ![toR4 (exampleImmersion p) w 0, 0, 0], ?_⟩
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p
      ((toR3 p).symm ![toR4 (exampleImmersion p) w 0, 0, 0]) = w
    rw [mfderiv_exampleImmersion_apply]
    apply (toR4 (exampleImmersion p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [hw1, hw2, hw3]
  screen _ := exampleScreenSubmodule
  isContMDiffDistribution_screen := by
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) - 1 = Module.finrank ℝ exampleScreenSubmodule := by
      rw [finrank_exampleScreenSubmodule, Module.finrank_fin_fun]
    rw [hrank]
    exact TauCeti.isContMDiffDistribution_const exampleScreenSubmodule
  isCompl_screen_radical p := by
    let S_p : Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :=
      exampleScreenSubmodule.comap (toR3 p).toLinearMap
    let rad := LinearMap.ker
      ((exampleMetric (exampleImmersion p)).toBilinForm.comp
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p).toLinearMap
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleImmersion p).toLinearMap)
    have hrad_iff : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p,
        v ∈ rad ↔ toR3 p v 1 = 0 ∧ toR3 p v 2 = 0 := by
      intro v
      rw [LinearMap.mem_ker]
      constructor
      · intro hv
        have h1 := LinearMap.congr_fun hv (exampleE p)
        have h2 := LinearMap.congr_fun hv (exampleF p)
        simp only [LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply,
          LinearMap.zero_apply, ContinuousLinearMap.coe_coe,
          mfderiv_exampleImmersion_apply, exampleMetric_apply, exampleE, exampleF,
          ContinuousLinearEquiv.apply_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        ext w
        simp only [LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply,
          LinearMap.zero_apply, ContinuousLinearMap.coe_coe,
          mfderiv_exampleImmersion_apply, exampleMetric_apply,
          ContinuousLinearEquiv.apply_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2]
        ring
    change IsCompl S_p rad
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro v ⟨hS, hR⟩
      have h0 : toR3 p v 0 = 0 := hS
      obtain ⟨h1, h2⟩ := (hrad_iff v).mp hR
      apply (toR3 p).injective
      rw [map_zero]
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rw [Submodule.eq_top_iff']
      intro v
      rw [Submodule.mem_sup]
      refine ⟨(toR3 p).symm ![0, toR3 p v 1, toR3 p v 2], ?_,
        (toR3 p).symm ![toR3 p v 0, 0, 0], ?_, ?_⟩
      · change proj3 0 (toR3 p ((toR3 p).symm ![0, toR3 p v 1, toR3 p v 2])) = 0
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      · rw [hrad_iff, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨rfl, rfl⟩
      · apply (toR3 p).injective
        rw [map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
        ext i
        fin_cases i <;> simp

theorem exampleLightlikeHypersurface_immersion :
    exampleLightlikeHypersurface.immersion = exampleImmersion := by
  rfl

theorem mfderiv_exampleLightlikeImmersion_apply (p : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion p)).symm
        ![NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 0,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 1,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 2,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 0] := by
  exact mfderiv_exampleImmersion_apply p v

theorem mem_exampleLightlikeScreen_iff (p : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    v ∈ exampleLightlikeHypersurface.screen p ↔
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 0 = 0 := by
  rfl

/-- At every point `p`, the screen distribution `exampleLightlikeHypersurface.screen p` is the
`ℝ`-linear span of `{exampleE p, exampleF p}`. -/
theorem exampleScreen_eq_span (p : Fin 3 → ℝ) :
    exampleLightlikeHypersurface.screen p = Submodule.span ℝ {exampleE p, exampleF p} := by
  ext v
  rw [mem_exampleLightlikeScreen_iff, Submodule.mem_span_pair]
  constructor
  · intro hv0
    refine ⟨toR3 p v 1, toR3 p v 2, ?_⟩
    apply (toR3 p).injective
    rw [map_add, map_smul, map_smul, exampleE, exampleF,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [hv0]
  · rintro ⟨a, b, rfl⟩
    rw [map_add, map_smul, map_smul, exampleE, exampleF,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp

/-- The constant null transversal rigging field `N = (1 / 2) (-∂_0 + ∂_3)` along
`exampleLightlikeHypersurface.immersion`. -/
def exampleN :
    Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion p) :=
  fun p ↦ (toR4 (exampleLightlikeHypersurface.immersion p)).symm ![-(1 / 2), 0, 0, 1 / 2]

theorem exampleN_apply (p : Fin 3 → ℝ) :
    exampleN p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion p)).symm
        ![-(1 / 2), 0, 0, 1 / 2] := by
  rfl

theorem exampleLightlike_inducedMetric_apply (p : Fin 3 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    exampleLightlikeHypersurface.inducedMetric p u v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p u 1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 1 +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p u 2 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 2 := by
  rw [exampleLightlikeHypersurface.inducedMetric_apply,
    mfderiv_exampleLightlikeImmersion_apply, mfderiv_exampleLightlikeImmersion_apply,
    exampleMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem mem_exampleLightlikeRadical_iff (p : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    v ∈ exampleLightlikeHypersurface.radicalSubspace p ↔
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 1 = 0 ∧
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p v 2 = 0 := by
  rw [exampleLightlikeHypersurface.mem_radicalSubspace_iff]
  constructor
  · intro h
    have h1 := h (exampleE p)
    have h2 := h (exampleF p)
    simp only [exampleLightlike_inducedMetric_apply, exampleE, exampleF,
      ContinuousLinearEquiv.apply_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ w
    rw [exampleLightlike_inducedMetric_apply, h1, h2]
    ring

/-- `(exampleXi, exampleN)` is a global null transversal rigging of `exampleLightlikeHypersurface`
on `Set.univ`. -/
theorem example_isNullTransversalRigging :
    exampleLightlikeHypersurface.IsNullTransversalRigging Set.univ exampleXi exampleN where
  radical_mem _ := by
    rw [mem_exampleLightlikeRadical_iff, exampleXi, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  radical_ne_zero := @fun p _ h0 ↦ by
    have h1 : toR3 p (exampleXi p) 0 = toR3 p 0 0 := by rw [h0]
    rw [exampleXi, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    norm_num at h1
  null_transversal _ := by
    rw [exampleMetric_apply, exampleN, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  pairing_radical _ := by
    rw [mfderiv_exampleLightlikeImmersion_apply, exampleMetric_apply,
      exampleN, exampleXi, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  orthogonal_screen := @fun p _ w hw ↦ by
    rw [mem_exampleLightlikeScreen_iff] at hw
    rw [mfderiv_exampleLightlikeImmersion_apply, exampleMetric_apply,
      exampleN, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw]
    ring

/-- Global differentiability of the null transversal rigging `(exampleXi, exampleN)`. -/
theorem example_rigging_mdifferentiable :
    (∀ p ∈ (Set.univ : Set (Fin 3 → ℝ)),
      MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent (T% exampleXi) p) ∧
    (∀ p ∈ (Set.univ : Set (Fin 3 → ℝ)),
      MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
        (fun y : Fin 3 → ℝ ↦
          TotalSpace.mk' (Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion y) (exampleN y))
        p) := by
  have hξ_eq : (exampleXi : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) =
      fun _ ↦ (![1, 0, 0] : Fin 3 → ℝ) :=
    funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y _
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt, hξ_eq]
    exact differentiableAt_const _
  · let cN : Π z : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z :=
      fun _ ↦ (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ)
    have hcN : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) (T% cN)
        (exampleLightlikeHypersurface.immersion p) :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
        (differentiableAt_const (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ))
    have hN_eq : (fun y : Fin 3 → ℝ ↦
        TotalSpace.mk' (Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion y) (exampleN y)) =
        (fun z : Fin 4 → ℝ ↦ TotalSpace.mk' (Fin 4 → ℝ) z (cN z)) ∘
          exampleLightlikeHypersurface.immersion := by
      funext y
      simp only [Function.comp_apply, exampleN, cN, toR4,
        NormedSpace.fromTangentSpace_symm_apply]
    rw [hN_eq]
    exact hcN.comp p
      ((exampleLightlikeHypersurface.contMDiff_immersion p).mdifferentiableAt (by simp))

/-! ### Pullback covariant derivatives and induced hypersurface connections -/

/-- Coordinate formula for `pullbackCovDeriv` along `exampleLightlikeHypersurface.immersion` for
any perturbed flat connection `(flatCovDeriv (Fin 4 → ℝ)).addOneForm K`. -/
theorem pullbackCovDeriv_addOneForm_model_apply
    (K : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (Z : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion p))
    (p : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    pullbackCovDeriv ((flatCovDeriv (Fin 4 → ℝ)).addOneForm K)
        exampleLightlikeHypersurface.immersion Z p v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion p)).symm
        (fderiv ℝ
          (fun y : Fin 3 → ℝ ↦
            NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion y) (Z y))
          p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v)) +
        K (exampleLightlikeHypersurface.immersion p) (Z p)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p v) := by
  let ι := exampleLightlikeHypersurface.immersion
  let Z₀ : (Fin 3 → ℝ) → (Fin 4 → ℝ) := fun y ↦ toR4 (ι y) (Z y)
  let C : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun x ↦ (toR4 x).symm (Z₀ p)
  let covK := (flatCovDeriv (Fin 4 → ℝ)).addOneForm K
  rw [pullbackCovDeriv_def]
  have hsymm :
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (ι p)).symmL ℝ (ι p) =
        (1 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :=
    TangentBundle.symmL_model_space _ _
  have hclm : ∀ y : Fin 3 → ℝ,
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (ι p)).continuousLinearMapAt ℝ
          (ι y) = (1 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :=
    fun y ↦ TangentBundle.continuousLinearMapAt_model_space _ _
  have hZ : (fun y : Fin 3 → ℝ ↦
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (ι p)).continuousLinearMapAt ℝ
          (ι y) (Z y)) = Z₀ := by
    funext y; rw [hclm y]; rfl
  have hcomp : extChartAt 𝓘(ℝ, Fin 4 → ℝ) (ι p) ∘ ι = ι := rfl
  have hmvf : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) ι p v =
      toR4 (ι p) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ι p v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    rfl
  have hchris : christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
      (covK.isCovariantDerivativeOn
        (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (ι p)).baseSet))
      (ι p) (Z₀ p) (mvfderiv 𝓘(ℝ, Fin 3 → ℝ) ι p v) =
      toR4 (ι p) (covK C (ι p) ((toR4 (ι p)).symm (mvfderiv 𝓘(ℝ, Fin 3 → ℝ) ι p v))) :=
    christoffelMap_model_space (Module.finBasis ℝ (Fin 4 → ℝ)) _ (Z₀ p) _
  rw [hZ, hclm p, hcomp]
  have hsymm_apply : ∀ w : Fin 4 → ℝ,
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (ι p)).symmL ℝ (ι p) w =
        (toR4 (ι p)).symm w := fun w ↦ by
    rw [hsymm]; rfl
  rw [hsymm_apply]
  change (toR4 (ι p)).symm
      (mvfderiv 𝓘(ℝ, Fin 3 → ℝ) Z₀ p v +
        christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
          (covK.isCovariantDerivativeOn
            (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (ι p)).baseSet))
          (ι p) (Z₀ p) (mvfderiv 𝓘(ℝ, Fin 3 → ℝ) ι p v)) = _
  have hmvZ : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) Z₀ p v = fderiv ℝ Z₀ p (toR3 p v) := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  rw [map_add, hmvZ, hchris, ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  rw [hmvf, ContinuousLinearEquiv.symm_apply_apply]
  dsimp only [covK]
  rw [CovariantDerivative.addOneForm_apply, add_apply, flatCovDeriv_apply]
  have hC_const : (fun y : Fin 4 → ℝ ↦ toR4 y (C y)) = fun _ ↦ Z₀ p :=
    funext fun y ↦ (toR4 y).apply_symm_apply (Z₀ p)
  have hCp : C (ι p) = Z p := (toR4 (ι p)).symm_apply_apply (Z p)
  rw [hC_const, hCp]
  simp [ι]

private theorem pullbackCovDeriv_exampleCovBar_apply
    (Z : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion p))
    (p : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    pullbackCovDeriv exampleCovBar exampleLightlikeHypersurface.immersion Z p v =
      (toR4 (exampleLightlikeHypersurface.immersion p)).symm
        (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR4 (exampleLightlikeHypersurface.immersion y) (Z y))
            p (toR3 p v) +
          (p 2 * (toR4 (exampleLightlikeHypersurface.immersion p) (Z p) 1) * (toR3 p v 1)) •
            (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) := by
  rw [exampleCovBar, pullbackCovDeriv_addOneForm_model_apply, exampleDiffForm_apply,
    ← map_add]
  congr 2
  rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h2 : exampleLightlikeHypersurface.immersion p 2 = p 2 := rfl
  rw [h2]
  simp only [Matrix.cons_val_one, Matrix.cons_val]

private theorem pullbackCovDeriv_exampleCovBarStar_apply
    (Z : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion p))
    (p : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    pullbackCovDeriv exampleCovBarStar exampleLightlikeHypersurface.immersion Z p v =
      (toR4 (exampleLightlikeHypersurface.immersion p)).symm
        (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR4 (exampleLightlikeHypersurface.immersion y) (Z y))
            p (toR3 p v) -
          (p 2 * (toR4 (exampleLightlikeHypersurface.immersion p) (Z p) 1) * (toR3 p v 1)) •
            (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) := by
  rw [exampleCovBarStar, pullbackCovDeriv_addOneForm_model_apply, Pi.neg_apply,
    neg_apply, neg_apply, exampleDiffForm_apply,
    ← sub_eq_add_neg, ← map_sub]
  congr 2
  rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h2 : exampleLightlikeHypersurface.immersion p 2 = p 2 := rfl
  rw [h2]
  simp only [Matrix.cons_val_one, Matrix.cons_val]

private theorem pullbackCovDeriv_exampleN_eq_zero (p : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    pullbackCovDeriv exampleCovBar exampleLightlikeHypersurface.immersion exampleN p v = 0 ∧
      pullbackCovDeriv exampleCovBarStar exampleLightlikeHypersurface.immersion exampleN p v =
        0 := by
  have hconst : (fun y : Fin 3 → ℝ ↦ toR4 (exampleLightlikeHypersurface.immersion y) (exampleN y)) =
      fun _ : Fin 3 → ℝ ↦ (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ) :=
    funext fun y ↦ (toR4 (exampleLightlikeHypersurface.immersion y)).apply_symm_apply _
  have hN1 : toR4 (exampleLightlikeHypersurface.immersion p) (exampleN p) 1 = 0 := by
    rw [exampleN, ContinuousLinearEquiv.apply_symm_apply]; rfl
  constructor
  · rw [pullbackCovDeriv_exampleCovBar_apply, hconst, hN1]
    simp
  · rw [pullbackCovDeriv_exampleCovBarStar_apply, hconst, hN1]
    simp

private theorem example_inducedCovDeriv_apply
    {Y : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p} {p : Fin 3 → ℝ}
    (hY : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging Y p v =
      (toR3 p).symm (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p (toR3 p v)) +
        (p 2 * (toR3 p (Y p) 1) * (toR3 p v 1)) • exampleE p := by
  let Y₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ toR3 y (Y y)
  rw [exampleLightlikeHypersurface.inducedCovDeriv_apply, pullbackCovDeriv_exampleCovBar_apply]
  have hcomp : (fun y : Fin 3 → ℝ ↦
      toR4 (exampleLightlikeHypersurface.immersion y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          exampleLightlikeHypersurface.immersion y (Y y))) = exampleImmersionCLM ∘ Y₀ := by
    funext y
    rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> rfl
  have hf : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      toR4 (exampleLightlikeHypersurface.immersion y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          exampleLightlikeHypersurface.immersion y (Y y))) p (toR3 p v) =
      exampleImmersionCLM (fderiv ℝ Y₀ p (toR3 p v)) := by
    rw [hcomp, (exampleImmersionCLM.hasFDerivAt.comp p hY.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hY1 : toR4 (exampleLightlikeHypersurface.immersion p)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        exampleLightlikeHypersurface.immersion p (Y p)) 1 = toR3 p (Y p) 1 := by
    rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hval : (toR4 (exampleLightlikeHypersurface.immersion p)).symm
      (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR4 (exampleLightlikeHypersurface.immersion y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
            exampleLightlikeHypersurface.immersion y (Y y))) p (toR3 p v) +
        (p 2 * (toR4 (exampleLightlikeHypersurface.immersion p)
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
              exampleLightlikeHypersurface.immersion p (Y p)) 1) * (toR3 p v 1)) •
          (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p
        ((toR3 p).symm (fderiv ℝ Y₀ p (toR3 p v)) +
          (p 2 * (toR3 p (Y p) 1) * (toR3 p v 1)) • exampleE p) := by
    rw [hf, hY1]
    apply (toR4 (exampleLightlikeHypersurface.immersion p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_exampleLightlikeImmersion_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, exampleE,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [exampleImmersionCLM, proj3]
  rw [hval,
    exampleLightlikeHypersurface.tangentialRiggingProj_mfderiv example_isNullTransversalRigging p]

private theorem example_inducedCovDerivStar_apply
    {Y : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p} {p : Fin 3 → ℝ}
    (hY : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging Y p v =
      (toR3 p).symm (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p (toR3 p v)) -
        (p 2 * (toR3 p (Y p) 1) * (toR3 p v 1)) • exampleE p := by
  let Y₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ toR3 y (Y y)
  rw [exampleLightlikeHypersurface.inducedCovDeriv_apply, pullbackCovDeriv_exampleCovBarStar_apply]
  have hcomp : (fun y : Fin 3 → ℝ ↦
      toR4 (exampleLightlikeHypersurface.immersion y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          exampleLightlikeHypersurface.immersion y (Y y))) = exampleImmersionCLM ∘ Y₀ := by
    funext y
    rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> rfl
  have hf : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      toR4 (exampleLightlikeHypersurface.immersion y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          exampleLightlikeHypersurface.immersion y (Y y))) p (toR3 p v) =
      exampleImmersionCLM (fderiv ℝ Y₀ p (toR3 p v)) := by
    rw [hcomp, (exampleImmersionCLM.hasFDerivAt.comp p hY.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hY1 : toR4 (exampleLightlikeHypersurface.immersion p)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        exampleLightlikeHypersurface.immersion p (Y p)) 1 = toR3 p (Y p) 1 := by
    rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hval : (toR4 (exampleLightlikeHypersurface.immersion p)).symm
      (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR4 (exampleLightlikeHypersurface.immersion y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
            exampleLightlikeHypersurface.immersion y (Y y))) p (toR3 p v) -
        (p 2 * (toR4 (exampleLightlikeHypersurface.immersion p)
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
              exampleLightlikeHypersurface.immersion p (Y p)) 1) * (toR3 p v 1)) •
          (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p
        ((toR3 p).symm (fderiv ℝ Y₀ p (toR3 p v)) -
          (p 2 * (toR3 p (Y p) 1) * (toR3 p v 1)) • exampleE p) := by
    rw [hf, hY1]
    apply (toR4 (exampleLightlikeHypersurface.immersion p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_exampleLightlikeImmersion_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_sub, map_smul, exampleE,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [exampleImmersionCLM, proj3]
  rw [hval,
    exampleLightlikeHypersurface.tangentialRiggingProj_mfderiv example_isNullTransversalRigging p]

private theorem example_inducedCovDeriv_xi_eq_zero (p : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging exampleXi p v = 0 ∧
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging exampleXi p v = 0 := by
  have hconst : (fun y : Fin 3 → ℝ ↦ toR3 y (exampleXi y)) =
      fun _ : Fin 3 → ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ) :=
    funext fun y ↦ (toR3 y).apply_symm_apply _
  have hdiff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (exampleXi y)) p := by
    rw [hconst]; exact differentiableAt_const _
  have hxi1 : toR3 p (exampleXi p) 1 = 0 := by
    rw [exampleXi, ContinuousLinearEquiv.apply_symm_apply]; rfl
  constructor
  · rw [example_inducedCovDeriv_apply hdiff, hconst, hxi1]; simp
  · rw [example_inducedCovDerivStar_apply hdiff, hconst, hxi1]; simp

/-! ### Vanishing of `A_ξ, A*_ξ, C, C*, τ, τ*` and simultaneous parallelism -/

/-- Both screen Weingarten operators vanish identically on `exampleLightlikeHypersurface`:
`A_ξ = 0` and `A*_ξ = 0`. -/
theorem example_screenWeingarten_eq_zero (p : Fin 3 → ℝ) :
    exampleLightlikeHypersurface.screenWeingartenOperator exampleCovBar
        example_isNullTransversalRigging p = 0 ∧
      exampleLightlikeHypersurface.screenWeingartenOperator exampleCovBarStar
        example_isNullTransversalRigging p = 0 := by
  constructor <;> ext v
  · rw [exampleLightlikeHypersurface.screenWeingartenOperator_apply,
      (example_inducedCovDeriv_xi_eq_zero p v).1, map_zero, neg_zero, zero_apply]
  · rw [exampleLightlikeHypersurface.screenWeingartenOperator_apply,
      (example_inducedCovDeriv_xi_eq_zero p v).2, map_zero, neg_zero, zero_apply]

/-- Both screen second fundamental forms vanish identically on `TM × S(TM)`: `C = 0` and
`C* = 0`. -/
theorem example_screenSecondFundamentalForm_eq_zero (p : Fin 3 → ℝ)
    (u w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    exampleLightlikeHypersurface.screenSecondFundamentalForm exampleCovBarStar exampleN p u w =
        0 ∧
      exampleLightlikeHypersurface.screenSecondFundamentalForm exampleCovBar exampleN p u w =
        0 := by
  constructor
  · rw [exampleLightlikeHypersurface.screenSecondFundamentalForm_apply,
      (pullbackCovDeriv_exampleN_eq_zero p u).2, map_zero, neg_zero]
  · rw [exampleLightlikeHypersurface.screenSecondFundamentalForm_apply,
      (pullbackCovDeriv_exampleN_eq_zero p u).1, map_zero, neg_zero]

/-- Both transversal connection `1`-forms vanish identically: `τ = 0` and `τ* = 0`. -/
theorem example_transversalConnectionOneForm_eq_zero (p : Fin 3 → ℝ) :
    exampleLightlikeHypersurface.transversalConnectionOneForm exampleCovBarStar exampleXi
        exampleN p = 0 ∧
      exampleLightlikeHypersurface.transversalConnectionOneForm exampleCovBar exampleXi
        exampleN p = 0 := by
  constructor <;> ext v
  · rw [exampleLightlikeHypersurface.transversalConnectionOneForm_apply,
      (pullbackCovDeriv_exampleN_eq_zero p v).2, map_zero, zero_apply, zero_apply]
  · rw [exampleLightlikeHypersurface.transversalConnectionOneForm_apply,
      (pullbackCovDeriv_exampleN_eq_zero p v).1, map_zero, zero_apply, zero_apply]

/-- Both the radical distribution `Rad(TM)` and the screen distribution `S(TM)` of
`exampleLightlikeHypersurface` are parallel on `Set.univ` with respect to both induced connections
`∇` and `∇*`. -/
theorem example_both_distributions_parallel :
    (IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.radicalSubspace Set.univ ∧
      IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.radicalSubspace Set.univ) ∧
    (IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.screen Set.univ ∧
      IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.screen Set.univ) := by
  have hmd := example_rigging_mdifferentiable
  have htfae := theorem_both_distributions exampleLightlikeHypersurface
    example_isStatisticalManifold example_isNullTransversalRigging isOpen_univ hmd.1 hmd.2
  exact (htfae.out 1 3 rfl rfl).mpr
    ⟨fun p _ ↦ example_screenWeingarten_eq_zero p,
     fun p _ u w _ ↦ example_screenSecondFundamentalForm_eq_zero p u w⟩

/-! ### Non-vanishing difference tensor, non-metricity, and nonzero curvature -/

/-- Explicit evaluation of the induced covariant derivatives of `E`:
`∇_E E = p 2 • E`, `∇_F E = 0`, `∇*_E E = -(p 2) • E`, and `∇*_F E = 0`. -/
theorem example_inducedCovDeriv_E (p : Fin 3 → ℝ) :
    exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging exampleE p (exampleE p) = p 2 • exampleE p ∧
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging exampleE p (exampleF p) = 0 ∧
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging exampleE p (exampleE p) = -(p 2) • exampleE p ∧
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging exampleE p (exampleF p) = 0 := by
  have hconst : (fun y : Fin 3 → ℝ ↦ toR3 y (exampleE y)) =
      fun _ : Fin 3 → ℝ ↦ (![0, 1, 0] : Fin 3 → ℝ) :=
    funext fun y ↦ (toR3 y).apply_symm_apply _
  have hdiff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (exampleE y)) p := by
    rw [hconst]; exact differentiableAt_const _
  have hE1 : toR3 p (exampleE p) 1 = 1 := by
    rw [exampleE, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hF1 : toR3 p (exampleF p) 1 = 0 := by
    rw [exampleF, ContinuousLinearEquiv.apply_symm_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [example_inducedCovDeriv_apply hdiff, hconst, hE1]; simp
  · rw [example_inducedCovDeriv_apply hdiff, hconst, hE1, hF1]; simp
  · rw [example_inducedCovDerivStar_apply hdiff, hconst, hE1]; simp [neg_smul]
  · rw [example_inducedCovDerivStar_apply hdiff, hconst, hE1, hF1]; simp

/-- The tangential difference tensor satisfies `K(E, E)_p = p 2 • E` at every point `p`. -/
theorem example_tangentialDifferenceTensor_EE (p : Fin 3 → ℝ) :
    tangentialDifferenceTensor exampleLightlikeHypersurface exampleCovBar exampleCovBarStar
        example_isNullTransversalRigging exampleE exampleE p = p 2 • exampleE p := by
  have hE := example_inducedCovDeriv_E p
  rw [tangentialDifferenceTensor_apply, hE.1, hE.2.2.1]
  module

/-- Metric derivatives along `E`: `(∇_E g)(E, E) = -2 * p 2` and `(∇*_E g)(E, E) = 2 * p 2`. -/
theorem example_metric_deriv_EE (p : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
        (fun y ↦ exampleLightlikeHypersurface.inducedMetric y (exampleE y) (exampleE y))
        p (exampleE p) -
      exampleLightlikeHypersurface.inducedMetric p
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging exampleE p (exampleE p)) (exampleE p) -
      exampleLightlikeHypersurface.inducedMetric p (exampleE p)
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging exampleE p (exampleE p)) = -2 * p 2 ∧
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
        (fun y ↦ exampleLightlikeHypersurface.inducedMetric y (exampleE y) (exampleE y))
        p (exampleE p) -
      exampleLightlikeHypersurface.inducedMetric p
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging exampleE p (exampleE p)) (exampleE p) -
      exampleLightlikeHypersurface.inducedMetric p (exampleE p)
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging exampleE p (exampleE p)) = 2 * p 2 := by
  have hconst : (fun y : Fin 3 → ℝ ↦
      exampleLightlikeHypersurface.inducedMetric y (exampleE y) (exampleE y)) =
      fun _ ↦ (1 : ℝ) := by
    funext y
    rw [exampleLightlike_inducedMetric_apply, exampleE, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hE := example_inducedCovDeriv_E p
  have hgEE : exampleLightlikeHypersurface.inducedMetric p (exampleE p) (exampleE p) = 1 :=
    congrFun hconst p
  constructor
  · rw [hconst, mvfderiv_const, zero_apply, hE.1]
    simp only [map_smul, smul_apply, smul_eq_mul, hgEE]
    ring
  · rw [hconst, mvfderiv_const, zero_apply, hE.2.2.1]
    simp only [map_smul, smul_apply, smul_eq_mul, hgEE]
    ring

/-- On any subset `V` containing a point `p` with `p 2 ≠ 0`, neither induced connection `∇` nor
`∇*` is a metric connection with respect to the induced metric `g`. -/
theorem example_not_metric_connections {V : Set (Fin 3 → ℝ)}
    {p : Fin 3 → ℝ} (hpV : p ∈ V) (hp2 : p 2 ≠ 0) :
    ¬ IsMetricHypersurfaceConnection exampleLightlikeHypersurface
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging) V ∧
      ¬ IsMetricHypersurfaceConnection exampleLightlikeHypersurface
        (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging) V := by
  have hE_eq : (exampleE : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) =
      fun _ ↦ (![0, 1, 0] : Fin 3 → ℝ) :=
    funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y _
  have hE_diff : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent (T% exampleE) p := by
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt, hE_eq]
    exact differentiableAt_const _
  have hderiv := example_metric_deriv_EE p
  constructor
  · intro hmet
    have heq := hmet hpV hE_diff hE_diff (exampleE p)
    apply hp2
    linarith [hderiv.1]
  · intro hmet
    have heq := hmet hpV hE_diff hE_diff (exampleE p)
    apply hp2
    linarith [hderiv.2]

/-- Explicit curvature computation on `(F, E, E)`: `R(F, E) E = E` and `R*(F, E) E = -E`. -/
theorem example_curvature_FEE (p : Fin 3 → ℝ) :
    (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging).curvatureOperator
        exampleF exampleE exampleE p = exampleE p ∧
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging).curvatureOperator
        exampleF exampleE exampleE p = -exampleE p := by
  let L0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (proj3 2).smulRight (![0, 1, 0] : Fin 3 → ℝ)
  have hbr : mlieBracket 𝓘(ℝ, Fin 3 → ℝ) exampleF exampleE p = 0 :=
    VectorField.mlieBracket_const_model_space (![0, 0, 1] : Fin 3 → ℝ) (![0, 1, 0] : Fin 3 → ℝ) p
  have hEE : (fun y : Fin 3 → ℝ ↦
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging exampleE y (exampleE y)) =
      fun y : Fin 3 → ℝ ↦ (toR3 y).symm (L0 y) := by
    funext y
    rw [(example_inducedCovDeriv_E y).1]
    apply (toR3 y).injective
    rw [map_smul, exampleE, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hFE : (fun y : Fin 3 → ℝ ↦
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging exampleE y (exampleF y)) = 0 :=
    funext fun y ↦ (example_inducedCovDeriv_E y).2.1
  have hEEstar : (fun y : Fin 3 → ℝ ↦
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging exampleE y (exampleE y)) =
      fun y : Fin 3 → ℝ ↦ (toR3 y).symm ((-L0) y) := by
    funext y
    rw [(example_inducedCovDeriv_E y).2.2.1]
    apply (toR3 y).injective
    rw [neg_smul, map_neg, map_smul, exampleE, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hFEstar : (fun y : Fin 3 → ℝ ↦
      exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging exampleE y (exampleF y)) = 0 :=
    funext fun y ↦ (example_inducedCovDeriv_E y).2.2.2
  have hL_comp : (fun y : Fin 3 → ℝ ↦ toR3 y ((toR3 y).symm (L0 y))) = L0 :=
    funext fun y ↦ (toR3 y).apply_symm_apply (L0 y)
  have hnegL_comp : (fun y : Fin 3 → ℝ ↦ toR3 y ((toR3 y).symm ((-L0) y))) = (-L0 : _ →L[ℝ] _) :=
    funext fun y ↦ (toR3 y).apply_symm_apply ((-L0) y)
  have hF1 : toR3 p (exampleF p) 1 = 0 := by
    rw [exampleF, ContinuousLinearEquiv.apply_symm_apply]; rfl
  constructor
  · rw [CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, hEE, hFE,
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging).isCovariantDerivativeOnUniv.zero,
      zero_apply, sub_zero,
      example_inducedCovDeriv_apply (by rw [hL_comp]; exact L0.differentiableAt),
      hL_comp, ContinuousLinearMap.fderiv, hF1, mul_zero, zero_smul, add_zero]
    apply (toR3 p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, exampleE, ContinuousLinearEquiv.apply_symm_apply,
      exampleF, ContinuousLinearEquiv.apply_symm_apply]
    simp [L0, proj3]
  · rw [CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, hEEstar, hFEstar,
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging).isCovariantDerivativeOnUniv.zero,
      zero_apply, sub_zero,
      example_inducedCovDerivStar_apply (by rw [hnegL_comp]; exact (-L0).differentiableAt),
      hnegL_comp, ContinuousLinearMap.fderiv, hF1, mul_zero, zero_smul, sub_zero]
    apply (toR3 p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_neg, exampleE,
      ContinuousLinearEquiv.apply_symm_apply, exampleF, ContinuousLinearEquiv.apply_symm_apply]
    simp [L0, proj3]

/-- At every point `p`, `R(F, E) E` and `R*(F, E) E` are nonzero and belong to the screen
distribution `exampleLightlikeHypersurface.screen p`. -/
theorem example_curvature_FEE_ne_zero (p : Fin 3 → ℝ) :
    (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging).curvatureOperator
        exampleF exampleE exampleE p ≠ 0 ∧
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging).curvatureOperator
          exampleF exampleE exampleE p ≠ 0 ∧
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging).curvatureOperator
          exampleF exampleE exampleE p ∈ exampleLightlikeHypersurface.screen p ∧
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging).curvatureOperator
          exampleF exampleE exampleE p ∈ exampleLightlikeHypersurface.screen p := by
  obtain ⟨hR, hRstar⟩ := example_curvature_FEE p
  have hE_screen : exampleE p ∈ exampleLightlikeHypersurface.screen p := by
    rw [mem_exampleLightlikeScreen_iff, exampleE, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR]
    exact exampleE_ne_zero p
  · rw [hRstar]
    exact neg_ne_zero.mpr (exampleE_ne_zero p)
  · rw [hR]
    exact hE_screen
  · rw [hRstar]
    exact Submodule.neg_mem _ hE_screen

/-- All three induced curvature operators annihilate the radical section `ξ`:
`R(X, Y) ξ = 0`, `R*(X, Y) ξ = 0`, and `R^0(X, Y) ξ = 0`. -/
theorem example_curvature_radical_eq_zero
    (X Y : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) (p : Fin 3 → ℝ) :
    (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging).curvatureOperator X Y exampleXi p = 0 ∧
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging).curvatureOperator X Y exampleXi p = 0 ∧
      (meanInducedCovDeriv exampleLightlikeHypersurface exampleCovBar exampleCovBarStar
        example_isNullTransversalRigging).curvatureOperator X Y exampleXi p = 0 := by
  have h1 : ∀ Z : Π q : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q,
      (fun y : Fin 3 → ℝ ↦
        exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
          example_isNullTransversalRigging exampleXi y (Z y)) = 0 :=
    fun Z ↦ funext fun y ↦ (example_inducedCovDeriv_xi_eq_zero y (Z y)).1
  have h2 : ∀ Z : Π q : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q,
      (fun y : Fin 3 → ℝ ↦
        exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
          example_isNullTransversalRigging exampleXi y (Z y)) = 0 :=
    fun Z ↦ funext fun y ↦ (example_inducedCovDeriv_xi_eq_zero y (Z y)).2
  have h0_apply : ∀ (q : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q),
      meanInducedCovDeriv exampleLightlikeHypersurface exampleCovBar exampleCovBarStar
        example_isNullTransversalRigging exampleXi q v = 0 := fun q v ↦ by
    rw [meanInducedCovDeriv_apply, (example_inducedCovDeriv_xi_eq_zero q v).1,
      (example_inducedCovDeriv_xi_eq_zero q v).2, add_zero, smul_zero]
  have h3 : ∀ Z : Π q : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q,
      (fun y : Fin 3 → ℝ ↦
        meanInducedCovDeriv exampleLightlikeHypersurface exampleCovBar exampleCovBarStar
          example_isNullTransversalRigging exampleXi y (Z y)) = 0 :=
    fun Z ↦ funext fun y ↦ h0_apply y (Z y)
  refine ⟨?_, ?_, ?_⟩
  · rw [CovariantDerivative.curvatureOperator_apply, h1 Y, h1 X,
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBar
        example_isNullTransversalRigging).isCovariantDerivativeOnUniv.zero,
      (example_inducedCovDeriv_xi_eq_zero p _).1,
      zero_apply, zero_apply, sub_zero, sub_zero]
  · rw [CovariantDerivative.curvatureOperator_apply, h2 Y, h2 X,
      (exampleLightlikeHypersurface.inducedCovDeriv exampleCovBarStar
        example_isNullTransversalRigging).isCovariantDerivativeOnUniv.zero,
      (example_inducedCovDeriv_xi_eq_zero p _).2,
      zero_apply, zero_apply, sub_zero, sub_zero]
  · rw [CovariantDerivative.curvatureOperator_apply, h3 Y, h3 X,
      (meanInducedCovDeriv exampleLightlikeHypersurface exampleCovBar exampleCovBarStar
        example_isNullTransversalRigging).isCovariantDerivativeOnUniv.zero,
      h0_apply p _,
      zero_apply, zero_apply, sub_zero, sub_zero]

end Papers.arxiv_2609_17931

end
