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

public import Papers.arxiv_2609_17931.NonmetricExample
public import Papers.arxiv_2609_17931.ScreenLeaves
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Metric Parallel Example with Distinct Dual Induced Connections

This module constructs an explicit non-trivial metric statistical example on the Minkowski null
hypersurface `exampleLightlikeHypersurface` (`M = {x_0 = x_3} ⊂ ℝ^4`), instantiating the joint
hypotheses of `\label{thm:metric-connections}`, `\label{cor:metric-rigidity}`,
`\label{cor:screen-leaves}`, and `\label{cor:metric-curvature-coincidence}` in Burçin Doğan,
*Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of Indefinite Statistical
Manifolds* (`arXiv:2609.17931v1`) with genuinely distinct dual induced connections `∇ ≠ ∇*`:
- `metricExampleDiffForm` defines a constant symmetric cubic perturbation along the null pair
  `(∂_0 + ∂_3, (1 / 2)(-∂_0 + ∂_3))`, giving smooth dual statistical connections
  `metricExampleCovBar` and `metricExampleCovBarStar` (`metricExample_isStatisticalManifold`).
- On `exampleLightlikeHypersurface`, both `Rad(TM)` and `S(TM)` are parallel on `Set.univ` for both
  `∇` and `∇*` (`metricExample_both_distributions_parallel`), and both `∇` and `∇*` are metric
  connections on `Set.univ` (`metricExample_isMetric`).
- Nevertheless, `K(ξ, ξ)_p = ξ_p ≠ 0`, `τ(ξ)_p = -1`, and `τ*(ξ)_p = 1`
  (`metricExample_difference_xi_ne_zero`), so `∇` and `∇*` are distinct metric connections
  differing along the radical–radical block while inducing the flat Levi–Civita connection on the
  integral screen leaves (`metricExample_screen_leaves_exists`) and satisfying `R = R* = R^0`
  (`metricExample_curvature_coincidence`).

## Main declarations

- `metricExampleDiffForm`, `metricExampleCovBar`, `metricExampleCovBarStar`,
  `metricExample_isStatisticalManifold`.
- `metricExample_both_distributions_parallel`, `metricExample_isMetric`,
  `metricExample_difference_xi_ne_zero`, `metricExample_screen_leaves_exists`,
  `metricExample_curvature_coincidence`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`:
  - `\label{thm:metric-connections}`, `\label{cor:metric-rigidity}`, `\label{cor:screen-leaves}`,
    `\label{cor:metric-curvature-coincidence}`: concrete non-vacuity instantiation via
    `metricExample_isStatisticalManifold`, `metricExample_both_distributions_parallel`,
    `metricExample_isMetric`, `metricExample_difference_xi_ne_zero`,
    `metricExample_screen_leaves_exists`, and `metricExample_curvature_coincidence`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

private def proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

private def proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

private abbrev toR4 (x : Fin 4 → ℝ) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) x

private abbrev toR3 (p : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p ≃L[ℝ] (Fin 3 → ℝ) :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) p

private def alphaForm : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (proj4 0 + proj4 3)

private def betaForm : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  proj4 0 - proj4 3

private def metricExampleDiffFormModel : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  alphaForm.smulRight (alphaForm.smulRight (![1, 0, 0, 1] : Fin 4 → ℝ)) -
    alphaForm.smulRight (betaForm.smulRight (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ)) -
    betaForm.smulRight (alphaForm.smulRight (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ))

private theorem metricExampleDiffFormModel_apply (u v : Fin 4 → ℝ) :
    metricExampleDiffFormModel u v =
      (((1 / 2 : ℝ) * (u 0 + u 3) * ((1 / 2 : ℝ) * (v 0 + v 3))) • (![1, 0, 0, 1] : Fin 4 → ℝ) -
        ((1 / 2 : ℝ) * (u 0 + u 3) * (v 0 - v 3) +
          (u 0 - u 3) * ((1 / 2 : ℝ) * (v 0 + v 3))) •
          (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ)) := by
  simp only [metricExampleDiffFormModel, alphaForm, betaForm, proj4,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, smul_smul, sub_smul, add_smul]
  ext i
  fin_cases i
  · simp; ring
  · simp
  · simp
  · simp; ring

/-- Constant symmetric cubic difference `1`-form on `ℝ^4` along the null pair
`(∂_0 + ∂_3, (1 / 2)(-∂_0 + ∂_3))` giving distinct dual metric induced connections on
`exampleLightlikeHypersurface`. -/
def metricExampleDiffForm (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  metricExampleDiffFormModel

private theorem metricExampleDiffForm_apply (x : Fin 4 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    metricExampleDiffForm x u v =
      (toR4 x).symm
        (((1 / 2 : ℝ) * (toR4 x u 0 + toR4 x u 3) *
            ((1 / 2 : ℝ) * (toR4 x v 0 + toR4 x v 3))) • (![1, 0, 0, 1] : Fin 4 → ℝ) -
          ((1 / 2 : ℝ) * (toR4 x u 0 + toR4 x u 3) * (toR4 x v 0 - toR4 x v 3) +
            (toR4 x u 0 - toR4 x u 3) * ((1 / 2 : ℝ) * (toR4 x v 0 + toR4 x v 3))) •
            (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ)) := by
  change (toR4 x).symm (metricExampleDiffFormModel (toR4 x u) (toR4 x v)) = _
  rw [metricExampleDiffFormModel_apply]

/-- Primary statistical connection `∇̄^m = ∇̄^0 + metricExampleDiffForm` for the metric example. -/
def metricExampleCovBar :
    CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
      (fun x : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (flatCovDeriv (Fin 4 → ℝ)).addOneForm metricExampleDiffForm

/-- Dual statistical connection `∇̄^{*m} = ∇̄^0 - metricExampleDiffForm` for the metric example. -/
def metricExampleCovBarStar :
    CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
      (fun x : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (flatCovDeriv (Fin 4 → ℝ)).addOneForm (-metricExampleDiffForm)

private theorem exampleMetric_apply_metricExampleDiffForm (x : Fin 4 → ℝ)
    (u v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exampleMetric x (metricExampleDiffForm x u v) w =
      -(((1 / 2 : ℝ) * (toR4 x u 0 + toR4 x u 3)) *
          ((1 / 2 : ℝ) * (toR4 x v 0 + toR4 x v 3)) * (toR4 x w 0 - toR4 x w 3) +
        ((1 / 2 : ℝ) * (toR4 x u 0 + toR4 x u 3)) *
          (toR4 x v 0 - toR4 x v 3) * ((1 / 2 : ℝ) * (toR4 x w 0 + toR4 x w 3)) +
        (toR4 x u 0 - toR4 x u 3) *
          ((1 / 2 : ℝ) * (toR4 x v 0 + toR4 x v 3)) *
          ((1 / 2 : ℝ) * (toR4 x w 0 + toR4 x w 3))) := by
  rw [metricExampleDiffForm_apply, exampleMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [Pi.sub_apply, Pi.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  ring

/-- Smoothness of `flatCovDeriv (Fin 4 → ℝ)` as a `C^∞` covariant derivative on `ℝ^4`. -/
local instance instContMDiffFlatCovDeriv :
    (flatCovDeriv (Fin 4 → ℝ)).ContMDiffCovariantDerivative ∞ :=
  example_isLeviCivitaConnection_flat.contMDiffCovariantDerivative le_rfl

private theorem contMDiffCovariantDerivative_constOneForm
    (K₀ : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :
    ((flatCovDeriv (Fin 4 → ℝ)).addOneForm
      (fun x : Fin 4 → ℝ ↦ (K₀ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x))).ContMDiffCovariantDerivative ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :=
      ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞ (T% Z) := by simpa using hZ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, Fin 4 → ℝ)) (F := Fin 4 → ℝ)
      (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (G := Fin 4 → ℝ) (W := TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
      (fun y : Fin 4 → ℝ ↦
        ((flatCovDeriv (Fin 4 → ℝ)).addOneForm (fun _ : Fin 4 → ℝ ↦ K₀)) Z y)).2 fun X hX ↦ ?_
    have hZ_cd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ toR4 x (Z x)) :=
      contMDiff_vectorSpace_iff_contDiff.mp hZ'
    have hX_cd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ toR4 x (X x)) :=
      contMDiff_vectorSpace_iff_contDiff.mp hX
    exact ((flatCovDeriv (Fin 4 → ℝ)).contMDiff_apply hX (by simpa using hZ')).add_section
      (contMDiff_vectorSpace_iff_contDiff.mpr ((K₀.contDiff.comp hZ_cd).clm_apply hX_cd))

/-- Smoothness of `metricExampleCovBar` as a `C^∞` covariant derivative on `ℝ^4`. -/
local instance instContMDiffMetricExampleCovBar :
    metricExampleCovBar.ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_constOneForm metricExampleDiffFormModel

/-- Smoothness of `metricExampleCovBarStar` as a `C^∞` covariant derivative on `ℝ^4`. -/
local instance instContMDiffMetricExampleCovBarStar :
    metricExampleCovBarStar.ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_constOneForm (-metricExampleDiffFormModel)

/-- `(ℝ^4, exampleMetric, metricExampleCovBar, metricExampleCovBarStar)` is an indefinite
statistical manifold. -/
theorem metricExample_isStatisticalManifold :
    IsStatisticalManifold exampleMetric metricExampleCovBar metricExampleCovBarStar := by
  have hlc := example_isLeviCivitaConnection_flat
  have htf : metricExampleCovBar.IsTorsionFree :=
    CovariantDerivative.isTorsionFree_addOneForm (flatCovDeriv_isTorsionFree (Fin 4 → ℝ))
      fun x u v ↦ by
        rw [metricExampleDiffForm_apply, metricExampleDiffForm_apply]
        congr 1
        ext i
        fin_cases i
        · simp; ring
        · simp
        · simp
        · simp; ring
  have hconj : exampleMetric.AreConjugateConnections
      metricExampleCovBar metricExampleCovBarStar := by
    rw [exampleMetric.areConjugateConnections_iff]
    intro x Y Z hY hZ v
    rw [hlc.isMetricCompatible.mvfderiv_eq hY hZ v]
    have hadd : exampleMetric x (metricExampleCovBar Y x v) (Z x) =
        exampleMetric x (flatCovDeriv (Fin 4 → ℝ) Y x v) (Z x) +
          exampleMetric x (metricExampleDiffForm x (Y x) v) (Z x) := by
      rw [metricExampleCovBar, CovariantDerivative.addOneForm_apply,
        add_apply, map_add, add_apply]
    have hsub : exampleMetric x (Y x) (metricExampleCovBarStar Z x v) =
        exampleMetric x (Y x) (flatCovDeriv (Fin 4 → ℝ) Z x v) -
          exampleMetric x (Y x) (metricExampleDiffForm x (Z x) v) := by
      rw [metricExampleCovBarStar, CovariantDerivative.addOneForm_apply,
        add_apply, Pi.neg_apply, neg_apply, neg_apply, map_add, map_neg, sub_eq_add_neg]
    rw [hadd, hsub, exampleMetric_apply_metricExampleDiffForm,
      exampleMetric.apply_comm x (Y x) (metricExampleDiffForm x (Z x) v),
      exampleMetric_apply_metricExampleDiffForm]
    ring
  have hcod : exampleMetric.IsCodazziPair metricExampleCovBar := by
    rw [exampleMetric.isCodazziPair_iff]
    intro x u v w
    have hcalc (a b c : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        metricExampleCovBar.derivBilinearTensor exampleMetric x a b c =
          -exampleMetric x (metricExampleDiffForm x a c) b -
            exampleMetric x a (metricExampleDiffForm x b c) := by
      let a₀ : Fin 4 → ℝ := toR4 x a
      let b₀ : Fin 4 → ℝ := toR4 x b
      let ca : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ (toR4 y).symm a₀
      let cb : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ (toR4 y).symm b₀
      have hca : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% ca) x :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const a₀)
      have hcb : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% cb) x :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const b₀)
      have hda := metricExampleCovBar.derivBilinearTensor_apply
        (fun _ _ ↦ exampleMetric.mdifferentiableAt_apply) hca hcb c
      have hca_x : ca x = a := (toR4 x).symm_apply_apply a
      have hcb_x : cb x = b := (toR4 x).symm_apply_apply b
      rw [hca_x, hcb_x] at hda
      have hconst : (fun y : Fin 4 → ℝ ↦ exampleMetric y (ca y) (cb y)) =
          fun _ ↦ exampleMetric x a b := by
        funext y
        simp only [exampleMetric_apply, ca, cb, a₀, b₀, ContinuousLinearEquiv.apply_symm_apply]
      have hfa : flatCovDeriv (Fin 4 → ℝ) ca x c = 0 := by
        rw [flatCovDeriv_apply]
        have hc_eq : (fun y : Fin 4 → ℝ ↦ toR4 y (ca y)) = fun _ ↦ a₀ :=
          funext fun y ↦ (toR4 y).apply_symm_apply a₀
        rw [hc_eq]; simp
      have hfb : flatCovDeriv (Fin 4 → ℝ) cb x c = 0 := by
        rw [flatCovDeriv_apply]
        have hc_eq : (fun y : Fin 4 → ℝ ↦ toR4 y (cb y)) = fun _ ↦ b₀ :=
          funext fun y ↦ (toR4 y).apply_symm_apply b₀
        rw [hc_eq]; simp
      have hca_cov : metricExampleCovBar ca x c = metricExampleDiffForm x a c := by
        rw [metricExampleCovBar, CovariantDerivative.addOneForm_apply,
          add_apply, hfa, zero_add, hca_x]
      have hcb_cov : metricExampleCovBar cb x c = metricExampleDiffForm x b c := by
        rw [metricExampleCovBar, CovariantDerivative.addOneForm_apply,
          add_apply, hfb, zero_add, hcb_x]
      rw [hda, hconst, mvfderiv_const, zero_apply, hca_cov, hcb_cov]
      ring
    rw [hcalc v w u, hcalc u w v,
      exampleMetric_apply_metricExampleDiffForm,
      exampleMetric.apply_comm x v (metricExampleDiffForm x w u),
      exampleMetric_apply_metricExampleDiffForm,
      exampleMetric_apply_metricExampleDiffForm,
      exampleMetric.apply_comm x u (metricExampleDiffForm x w v),
      exampleMetric_apply_metricExampleDiffForm]
    ring
  exact ⟨(exampleMetric.isStatisticalConnection_iff _).mpr ⟨htf, hcod⟩, hconj⟩

private theorem pullbackCovDeriv_metricExampleN (p : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    pullbackCovDeriv metricExampleCovBar exampleLightlikeHypersurface.immersion exampleN p v =
        (toR3 p v 0) • exampleN p ∧
      pullbackCovDeriv metricExampleCovBarStar exampleLightlikeHypersurface.immersion exampleN p v =
        -(toR3 p v 0) • exampleN p := by
  have hconst : (fun y : Fin 3 → ℝ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion y)
        (exampleN y)) =
      fun _ : Fin 3 → ℝ ↦ (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ) :=
    funext fun y ↦ by rw [exampleN_apply]; exact (toR4 _).apply_symm_apply _
  have hf0 : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion y)
        (exampleN y)) p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v) = 0 := by
    rw [hconst]; simp
  have hKN : metricExampleDiffForm (exampleLightlikeHypersurface.immersion p) (exampleN p)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p v) =
      (toR3 p v 0) • exampleN p := by
    rw [metricExampleDiffForm_apply]
    apply (toR4 (exampleLightlikeHypersurface.immersion p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, exampleN_apply,
      ContinuousLinearEquiv.apply_symm_apply,
      mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i
    · simp; ring
    · simp
    · simp
    · simp; ring
  constructor
  · rw [metricExampleCovBar, pullbackCovDeriv_addOneForm_model_apply, hf0, map_zero, zero_add, hKN]
  · rw [metricExampleCovBarStar, pullbackCovDeriv_addOneForm_model_apply, hf0, map_zero, zero_add,
      Pi.neg_apply, neg_apply, neg_apply, hKN, neg_smul]

private theorem metricExample_inducedCovDeriv_apply
    {Y : Π p : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p} {p : Fin 3 → ℝ}
    (hY : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :
    exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBar
        example_isNullTransversalRigging Y p v =
      (toR3 p).symm (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p (toR3 p v)) +
        ((toR3 p (Y p) 0) * (toR3 p v 0)) • exampleXi p ∧
    exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBarStar
        example_isNullTransversalRigging Y p v =
      (toR3 p).symm (fderiv ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (Y y)) p (toR3 p v)) -
        ((toR3 p (Y p) 0) * (toR3 p v 0)) • exampleXi p := by
  let Y₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ toR3 y (Y y)
  have hcomp : (fun y : Fin 3 → ℝ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          exampleLightlikeHypersurface.immersion y (Y y))) = exampleImmersionCLM ∘ Y₀ := by
    funext y
    rw [mfderiv_exampleLightlikeImmersion_apply, ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_apply, exampleImmersionCLM_apply]
  have hf : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          exampleLightlikeHypersurface.immersion y (Y y))) p
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v) =
      exampleImmersionCLM (fderiv ℝ Y₀ p (toR3 p v)) := by
    rw [hcomp, (exampleImmersionCLM.hasFDerivAt.comp p hY.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hK_tan : metricExampleDiffForm (exampleLightlikeHypersurface.immersion p)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p (Y p))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p v) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p
        (((toR3 p (Y p) 0) * (toR3 p v 0)) • exampleXi p) := by
    rw [metricExampleDiffForm_apply, map_smul]
    apply (toR4 (exampleLightlikeHypersurface.immersion p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul,
      mfderiv_exampleLightlikeImmersion_apply, mfderiv_exampleLightlikeImmersion_apply,
      mfderiv_exampleLightlikeImmersion_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, exampleXi_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    ext i
    fin_cases i
    · simp; ring
    · simp
    · simp
    · simp; ring
  have hdf_tan :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleLightlikeHypersurface.immersion p)).symm
          (exampleImmersionCLM (fderiv ℝ Y₀ p (toR3 p v))) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) exampleLightlikeHypersurface.immersion p
          ((toR3 p).symm (fderiv ℝ Y₀ p (toR3 p v))) := by
    apply (toR4 (exampleLightlikeHypersurface.immersion p)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_exampleLightlikeImmersion_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      exampleImmersionCLM_apply]
  constructor
  · rw [exampleLightlikeHypersurface.inducedCovDeriv_apply,
      metricExampleCovBar, pullbackCovDeriv_addOneForm_model_apply, hf, hdf_tan, hK_tan, ← map_add,
      exampleLightlikeHypersurface.tangentialRiggingProj_mfderiv example_isNullTransversalRigging p]
  · rw [exampleLightlikeHypersurface.inducedCovDeriv_apply,
      metricExampleCovBarStar, pullbackCovDeriv_addOneForm_model_apply, hf, hdf_tan, Pi.neg_apply,
      neg_apply, neg_apply, hK_tan, ← sub_eq_add_neg, ← map_sub,
      exampleLightlikeHypersurface.tangentialRiggingProj_mfderiv example_isNullTransversalRigging p]

/-- For `(metricExampleCovBar, metricExampleCovBarStar)` on `exampleLightlikeHypersurface`, both
`Rad(TM)` and `S(TM)` are parallel on `Set.univ` with respect to both induced connections `∇` and
`∇*`. -/
theorem metricExample_both_distributions_parallel :
    (IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.radicalSubspace Set.univ ∧
      IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBarStar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.radicalSubspace Set.univ) ∧
    (IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.screen Set.univ ∧
      IsParallelDistribution
        (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBarStar
          example_isNullTransversalRigging)
        exampleLightlikeHypersurface.screen Set.univ) := by
  have hmd := example_rigging_mdifferentiable
  have htfae := theorem_both_distributions exampleLightlikeHypersurface
    metricExample_isStatisticalManifold example_isNullTransversalRigging isOpen_univ hmd.1 hmd.2
  refine (htfae.out 1 3 rfl rfl).mpr ⟨fun p _ ↦ ?_, fun p _ u w hw ↦ ?_⟩
  · have hconst : (fun y : Fin 3 → ℝ ↦ toR3 y (exampleXi y)) =
        fun _ : Fin 3 → ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ) :=
      funext fun y ↦ by rw [exampleXi_apply]; exact (toR3 y).apply_symm_apply _
    have hdiff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (exampleXi y)) p := by
      rw [hconst]; exact differentiableAt_const _
    have hxi_rad : exampleXi p ∈ exampleLightlikeHypersurface.radicalSubspace p :=
      example_isNullTransversalRigging.radical_mem (mem_univ p)
    constructor <;> ext v
    · have hf0 : fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ)) p (toR3 p v) = 0 := by
        simp
      rw [exampleLightlikeHypersurface.screenWeingartenOperator_apply,
        (metricExample_inducedCovDeriv_apply hdiff v).1, hconst, hf0, map_zero, zero_add,
        map_smul, exampleLightlikeHypersurface.screenProj_apply_of_mem_radical hxi_rad,
        smul_zero, neg_zero, zero_apply]
    · have hf0 : fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ)) p (toR3 p v) = 0 := by
        simp
      rw [exampleLightlikeHypersurface.screenWeingartenOperator_apply,
        (metricExample_inducedCovDeriv_apply hdiff v).2, hconst, hf0, map_zero, zero_sub,
        map_neg, map_smul, exampleLightlikeHypersurface.screenProj_apply_of_mem_radical hxi_rad,
        smul_zero, neg_zero, neg_zero, zero_apply]
  · have hpb := pullbackCovDeriv_metricExampleN p u
    have horth := example_isNullTransversalRigging.orthogonal_screen (mem_univ p) hw
    constructor
    · rw [exampleLightlikeHypersurface.screenSecondFundamentalForm_apply,
        exampleMetric.apply_comm, hpb.2, neg_smul, map_neg, map_smul, neg_apply, smul_apply,
        smul_eq_mul, horth, mul_zero, neg_zero, neg_zero]
    · rw [exampleLightlikeHypersurface.screenSecondFundamentalForm_apply,
        exampleMetric.apply_comm, hpb.1, map_smul, smul_apply, smul_eq_mul, horth, mul_zero,
        neg_zero]

/-- Both induced connections of `(metricExampleCovBar, metricExampleCovBarStar)` on
`exampleLightlikeHypersurface` are metric connections on `Set.univ`. -/
theorem metricExample_isMetric :
    IsMetricHypersurfaceConnection exampleLightlikeHypersurface
        (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBar
          example_isNullTransversalRigging) Set.univ ∧
      IsMetricHypersurfaceConnection exampleLightlikeHypersurface
        (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBarStar
          example_isNullTransversalRigging) Set.univ := by
  have hmd := example_rigging_mdifferentiable
  have htfae := theorem_metric_connections exampleLightlikeHypersurface
    metricExample_isStatisticalManifold example_isNullTransversalRigging isOpen_univ
    hmd.1 hmd.2 metricExample_both_distributions_parallel
  have hK0 : ∀ p ∈ (Set.univ : Set (Fin 3 → ℝ)),
      ∀ (X W : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y),
      MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent (T% W) p →
      (∀ y ∈ (Set.univ : Set (Fin 3 → ℝ)), W y ∈ exampleLightlikeHypersurface.screen y) →
      tangentialDifferenceTensor exampleLightlikeHypersurface
        metricExampleCovBar metricExampleCovBarStar example_isNullTransversalRigging X W p = 0 := by
    intro p _ X W hW hWS
    have hW_diff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (W y)) p := by
      have heq : (fun y : Fin 3 → ℝ ↦ toR3 y (W y)) = W :=
        funext fun y ↦ NormedSpace.fromTangentSpace_apply y (W y)
      exact heq ▸ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hW
    have hWp0 : toR3 p (W p) 0 = 0 :=
      (mem_exampleLightlikeScreen_iff p (W p)).mp (hWS p (mem_univ p))
    have hind := metricExample_inducedCovDeriv_apply hW_diff (X p)
    rw [tangentialDifferenceTensor_apply, hind.1, hind.2, hWp0, zero_mul, zero_smul, add_zero,
      sub_zero, sub_self, smul_zero]
  exact ⟨(htfae.out 1 3 rfl rfl).mpr hK0, (htfae.out 2 3 rfl rfl).mpr hK0⟩

/-- Despite both distributions being parallel and both induced connections being metric on
`Set.univ`, `(metricExampleCovBar, metricExampleCovBarStar)` induces genuinely distinct connections
on `exampleLightlikeHypersurface`: `K(ξ, ξ)_p = ξ_p ≠ 0`, `τ(ξ)_p = -1`, and `τ*(ξ)_p = 1`. -/
theorem metricExample_difference_xi_ne_zero (p : Fin 3 → ℝ) :
    tangentialDifferenceTensor exampleLightlikeHypersurface
        metricExampleCovBar metricExampleCovBarStar example_isNullTransversalRigging
        exampleXi exampleXi p = exampleXi p ∧
      exampleXi p ≠ 0 ∧
      exampleLightlikeHypersurface.transversalConnectionOneForm metricExampleCovBarStar
        exampleXi exampleN p (exampleXi p) = -1 ∧
      exampleLightlikeHypersurface.transversalConnectionOneForm metricExampleCovBar
        exampleXi exampleN p (exampleXi p) = 1 := by
  have hconst : (fun y : Fin 3 → ℝ ↦ toR3 y (exampleXi y)) =
      fun _ : Fin 3 → ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ) :=
    funext fun y ↦ by rw [exampleXi_apply]; exact (toR3 y).apply_symm_apply _
  have hdiff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ toR3 y (exampleXi y)) p := by
    rw [hconst]; exact differentiableAt_const _
  have hind := metricExample_inducedCovDeriv_apply hdiff (exampleXi p)
  have hxi0 : toR3 p (exampleXi p) 0 = 1 := by
    rw [exampleXi_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hpb := pullbackCovDeriv_metricExampleN p (exampleXi p)
  have hpair := example_isNullTransversalRigging.pairing_radical (mem_univ p)
  refine ⟨?_, example_isNullTransversalRigging.radical_ne_zero (mem_univ p), ?_, ?_⟩
  · rw [tangentialDifferenceTensor_apply, hind.1, hind.2, hxi0, one_mul, one_smul]
    module
  · rw [exampleLightlikeHypersurface.transversalConnectionOneForm_apply, hpb.2, hxi0,
      neg_one_smul, map_neg, neg_apply, hpair]
  · rw [exampleLightlikeHypersurface.transversalConnectionOneForm_apply, hpb.1, hxi0,
      one_smul, hpair]

/-- Instantiation of `corollary_screen_leaves_exists_integralManifold` on the metric example:
every point `p : Fin 3 → ℝ` lies on an embedded two-dimensional smooth integral leaf of
`exampleLightlikeHypersurface.screen` whose restricted screen connections `∇^S` and `∇^{*S}` both
coincide with the Levi–Civita connection of the induced leaf metric. -/
theorem metricExample_screen_leaves_exists (p : Fin 3 → ℝ) :
    ∃ (W : Submodule ℝ (Fin 3 → ℝ)) (V : TopologicalSpace.Opens W) (u : V) (j : V → (Fin 3 → ℝ))
      (hj : TauCeti.IsIntegralManifold 𝓘(ℝ, W) ∞ exampleLightlikeHypersurface.screen j),
      Module.finrank ℝ W = 2 ∧
        j u = p ∧ Topology.IsEmbedding j ∧
        (inducedLeafMetric exampleLightlikeHypersurface hj).IsLeviCivitaConnection
          (inducedLeafScreenCovDeriv exampleLightlikeHypersurface metricExampleCovBar
            example_isNullTransversalRigging hj) ∧
        (inducedLeafMetric exampleLightlikeHypersurface hj).IsLeviCivitaConnection
          (inducedLeafScreenCovDeriv exampleLightlikeHypersurface metricExampleCovBarStar
            example_isNullTransversalRigging hj) := by
  have hmd := example_rigging_mdifferentiable
  obtain ⟨W, V, u, j, hj, hrank, hju, hemb, hlc, hlc_star, _⟩ :=
    corollary_screen_leaves_exists_integralManifold exampleLightlikeHypersurface
      metricExample_isStatisticalManifold example_isNullTransversalRigging
      (fun x ↦ hmd.1 x (mem_univ x)) (fun x ↦ hmd.2 x (mem_univ x))
      metricExample_both_distributions_parallel metricExample_isMetric.1 p
  rw [Module.finrank_fin_fun] at hrank
  exact ⟨W, V, u, j, hj, hrank, hju, hemb, hlc, hlc_star⟩

/-- Instantiation of `corollary_metric_curvature_coincidence` on the metric example: because both
`τ(u) = -u 0` and `τ*(u) = u 0` are closed (`dτ = dτ* = 0`), all three curvature operators `R`,
`R*`, and `R^0` coincide on `Set.univ` even though `∇ ≠ ∇*`. -/
theorem metricExample_curvature_coincidence
    {X Y Z : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
    (hX : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ (T% X) Set.univ)
    (hY : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ (T% Y) Set.univ)
    (hZ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ (T% Z) Set.univ)
    (p : Fin 3 → ℝ) :
    (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBar
        example_isNullTransversalRigging).curvatureOperator X Y Z p =
      (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBarStar
        example_isNullTransversalRigging).curvatureOperator X Y Z p ∧
    (exampleLightlikeHypersurface.inducedCovDeriv metricExampleCovBarStar
        example_isNullTransversalRigging).curvatureOperator X Y Z p =
      (meanInducedCovDeriv exampleLightlikeHypersurface
        metricExampleCovBar metricExampleCovBarStar
        example_isNullTransversalRigging).curvatureOperator X Y Z p := by
  have hξ_smooth : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ (T% exampleXi)
      Set.univ := by
    rw [contMDiffOn_univ]
    have heq : (exampleXi : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) =
        fun _ ↦ (![1, 0, 0] : Fin 3 → ℝ) :=
      funext fun y ↦ by rw [exampleXi_apply]; exact NormedSpace.fromTangentSpace_symm_apply y _
    exact contMDiff_vectorSpace_iff_contDiff.mpr (heq ▸ contDiff_const)
  have hN_smooth : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
      (fun y : Fin 3 → ℝ ↦
        TotalSpace.mk' (Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion y) (exampleN y))
      Set.univ := by
    rw [contMDiffOn_univ]
    let cN : Π z : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z :=
      fun _ ↦ (![-(1 / 2), 0, 0, 1 / 2] : Fin 4 → ℝ)
    have hcN : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞ (T% cN) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hN_eq : (fun y : Fin 3 → ℝ ↦
        TotalSpace.mk' (Fin 4 → ℝ) (exampleLightlikeHypersurface.immersion y) (exampleN y)) =
        (fun z : Fin 4 → ℝ ↦ TotalSpace.mk' (Fin 4 → ℝ) z (cN z)) ∘
          exampleLightlikeHypersurface.immersion := by
      funext y
      rw [Function.comp_apply, exampleN_apply]
      congr 1
    rw [hN_eq]
    exact hcN.comp exampleLightlikeHypersurface.contMDiff_immersion
  have hcor := corollary_metric_curvature_coincidence exampleLightlikeHypersurface
    metricExample_isStatisticalManifold isOpen_univ example_isNullTransversalRigging
    hξ_smooth hN_smooth metricExample_both_distributions_parallel metricExample_isMetric.1
  refine hcor.2.2 ?_ p (mem_univ p) hX hY hZ
  intro q _
  let τLin : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] ℝ :=
    fun y ↦ -((proj3 0).comp (toR3 y).toContinuousLinearMap)
  let τStarLin : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] ℝ :=
    fun y ↦ (proj3 0).comp (toR3 y).toContinuousLinearMap
  have hτ_eq : exampleLightlikeHypersurface.transversalConnectionOneForm metricExampleCovBarStar
      exampleXi exampleN = τLin := by
    funext y
    ext v
    have hpb := (pullbackCovDeriv_metricExampleN y v).2
    have hpair := example_isNullTransversalRigging.pairing_radical (mem_univ y)
    rw [exampleLightlikeHypersurface.transversalConnectionOneForm_apply, hpb, neg_smul,
      map_neg, map_smul, neg_apply, smul_apply, hpair, smul_eq_mul, mul_one]
    rfl
  have hτStar_eq : exampleLightlikeHypersurface.transversalConnectionOneForm metricExampleCovBar
      exampleXi exampleN = τStarLin := by
    funext y
    ext v
    have hpb := (pullbackCovDeriv_metricExampleN y v).1
    have hpair := example_isNullTransversalRigging.pairing_radical (mem_univ y)
    rw [exampleLightlikeHypersurface.transversalConnectionOneForm_apply, hpb,
      map_smul, smul_apply, hpair, smul_eq_mul, mul_one]
    rfl
  rw [hτ_eq, hτStar_eq]
  ext w
  let v0 : Fin 3 → ℝ := toR3 q (w 0)
  let v1 : Fin 3 → ℝ := toR3 q (w 1)
  let c0 : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := fun _ ↦ v0
  let c1 : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := fun _ ↦ v1
  have hc0 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent (T% c0) q :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const v0)
  have hc1 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent (T% c1) q :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const v1)
  have hbr : mlieBracket 𝓘(ℝ, Fin 3 → ℝ) c0 c1 q = 0 :=
    VectorField.mlieBracket_const_model_space v0 v1 q
  have hα1 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ)
      (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, (Fin 3 → ℝ) →L[ℝ] ℝ))
      (fun y : Fin 3 → ℝ ↦ TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] ℝ)
        (E := fun z : Fin 3 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z →L[ℝ] ℝ) y (τLin y)) q := by
    have hτ := (exampleLightlikeHypersurface.contMDiffOn_transversalConnectionOneForm
      (covBar := metricExampleCovBarStar) isOpen_univ hξ_smooth hN_smooth q (mem_univ q))
    rw [hτ_eq] at hτ
    exact (hτ.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hα2 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ)
      (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, (Fin 3 → ℝ) →L[ℝ] ℝ))
      (fun y : Fin 3 → ℝ ↦ TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] ℝ)
        (E := fun z : Fin 3 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z →L[ℝ] ℝ) y (τStarLin y)) q := by
    have hτ := (exampleLightlikeHypersurface.contMDiffOn_transversalConnectionOneForm
      (covBar := metricExampleCovBar) isOpen_univ hξ_smooth hN_smooth q (mem_univ q))
    rw [hτStar_eq] at hτ
    exact (hτ.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hd1 := two_mul_halfExtDerivOneForm_apply hα1 hc0 hc1
  have hd2 := two_mul_halfExtDerivOneForm_apply hα2 hc0 hc1
  have hconst1a : (fun y : Fin 3 → ℝ ↦ τLin y (c1 y)) = fun _ ↦ -(v1 0) := rfl
  have hconst1b : (fun y : Fin 3 → ℝ ↦ τLin y (c0 y)) = fun _ ↦ -(v0 0) := rfl
  have hconst2a : (fun y : Fin 3 → ℝ ↦ τStarLin y (c1 y)) = fun _ ↦ v1 0 := rfl
  have hconst2b : (fun y : Fin 3 → ℝ ↦ τStarLin y (c0 y)) = fun _ ↦ v0 0 := rfl
  rw [hconst1a, hconst1b, mvfderiv_const, mvfderiv_const, hbr, map_zero,
    zero_apply, zero_apply, sub_zero, sub_zero] at hd1
  rw [hconst2a, hconst2b, mvfderiv_const, mvfderiv_const, hbr, map_zero,
    zero_apply, zero_apply, sub_zero, sub_zero] at hd2
  have htuple : ![c0 q, c1 q] = w := by
    ext i
    fin_cases i
    · exact (toR3 q).symm_apply_apply (w 0)
    · exact (toR3 q).symm_apply_apply (w 1)
  rw [htuple] at hd1 hd2
  change halfExtDerivOneForm τLin q w = halfExtDerivOneForm τStarLin q w
  linarith

end Papers.arxiv_2609_17931

end
