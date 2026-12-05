module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TorseForming.Basic
public import PaperLib.Geometry.TorseForming.DiagonalMetric

import TauCeti.Geometry.Manifold.ContMDiff.Log

/-!
# Three-Dimensional Warped Diagonal Metric Example

This module formalizes the base warped metric part of Example 2.5 (`\label{EX1}`, lines 353–395)
of Beldjilali Gherici, Bayour Benaoumeur, and Bouzir Habib, *Torse-forming vector field with
certain deformations* (`arXiv:2602.00112v1`), together with verification of `\label{Eq260}` and a
counterexample to the literal `μ λ ≠ const` remark on line 394, under standard Lean axioms. (The
`𝒟`-isometric part of Example 2.5 and Example 2.8 are formalized in `WarpedDIsometricExample` and
`WarpedOmegaConformalExample`.)

On `ℝ³`, given smooth nowhere-vanishing `λ, h, μ : ℝ → ℝ` and `α, β : ℝ → ℝ → ℝ`, the metric
`g = λ(x₀)² dx₀² + h(x₀)² α(x₁, x₂)² dx₁² + h(x₀)² β(x₁, x₂)² dx₂²` has orthonormal frame
`(e₀, e₁, e₂) = (λ⁻¹ ∂_{x₀}, (h α)⁻¹ ∂_{x₁}, (h β)⁻¹ ∂_{x₂})`. The field `V = μ λ e₀` satisfies
`\label{NabV2}`, is proper torse-forming when `h'` is somewhere nonzero and `(μ λ / h)'` is nonzero
on a dense open set, and satisfies `\label{Eq260}` for `ρ(x) = (1 / 2) log ((μ(x₀) λ(x₀))²)`.

## Main declarations

- Coordinate helpers: `warped3D_contDiff_coord0`, `warped3D_contDiff_coord12`,
  `warped3D_contMDiff_of_coord0`, `warped3D_contMDiff_of_coord12`,
  `warped3D_differentiableAt_of_coord0`, `warped3D_differentiableAt_of_coord12`,
  `warped3D_coordPartial_of_coord0`, `warped3D_coordPartial_of_coord12`,
  `warped3D_coordPartial_mul_coord0_coord12`.
- Base metric, frame, and connection: `warped3DScale`, `contMDiff_warped3DScale`,
  `warped3DScale_ne_zero`, `warped3DMetric`, `warped3DMetric_inner`, `warped3DMetric_mgradient`,
  `warped3DFrame`, `warped3DMetric_inner_warped3DFrame`, `leviCivitaConnection_warped3DFrame_00` ..
  `_22`.
- Torse-forming field, and L394 counterexample: `warped3DVectorField`,
  `contMDiff_warped3DVectorField`, `warped3DMetric_inner_warped3DVectorField_self`,
  `warped3DConformalScalar`, `warped3DGeneratingForm`,
  `leviCivitaConnection_warped3DVectorField_0` .. `_2`, `isTorseFormingWith_warped3DVectorField`,
  `isProperTorseFormingWith_warped3DVectorField`, `warped3DLogNorm`, `contMDiff_warped3DLogNorm`,
  `flat_warped3DVectorField_self_eq_exp`, `coordPartial_warped3DLogNorm`,
  `mvfderiv_warped3DLogNorm_vectorField`, `warped3D_grad_eq_zero`,
  `exists_warped3D_not_isProperTorseForming_of_mul_ne_const`.

## Source correspondence

- `TorseForming_Deformation.tex` (`arXiv:2602.00112v1`):
  - Example 2.5 (`\label{EX1}`, lines 353–395): `warped3DMetric`, `warped3DFrame`,
    `leviCivitaConnection_warped3DFrame_00` .. `_22`, `\label{NabV2}`
    (`leviCivitaConnection_warped3DVectorField_0` .. `_2`),
    `isTorseFormingWith_warped3DVectorField`, `isProperTorseFormingWith_warped3DVectorField`,
    `exists_warped3D_not_isProperTorseForming_of_mul_ne_const`.
  - Condition `\label{Eq260}` (line 345, cited on line 408): `warped3DLogNorm`,
    `flat_warped3DVectorField_self_eq_exp`, `warped3D_grad_eq_zero`.

## Formalization notes

- Line 358 (`EX1`) refers to "`λ, α, β` and `h` are three functions on `M` non zero every where"
  (four functions, plus `μ` on line 381); we formalize them as smooth nowhere-vanishing coordinate
  functions `λ, h, μ : ℝ → ℝ` and `α, β : ℝ → ℝ → ℝ`.
- Line 379 prints `h' = \partial'/\partial x_1` (a typographical slip for
  `\partial h/\partial x_1`).
- Line 394 states properness for `h' ≠ 0` and `\mu\lambda ≠ \mathrm{const}`, whereas the generating
  form in line 393 is `(h / (\mu\lambda)) (\mu\lambda / h)' dx`, requiring `(\mu\lambda / h)' ≠ 0`
  on a dense open set (`exists_warped3D_not_isProperTorseForming_of_mul_ne_const`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

/-! ### 1. Calculus Helpers and Warped 3D Diagonal Metric (Example 2.5, Part 1) -/

/-- Smoothness of the first coordinate projection `x ↦ x 0` on `ℝ³`. -/
theorem warped3D_contDiff_coord0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- Smoothness of the `(x₁, x₂)` coordinate projection `x ↦ (x 1, x 2)` on `ℝ³`. -/
theorem warped3D_contDiff_coord12 :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 1, x 2)) :=
  (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.prodMk
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- Smoothness of `x ↦ φ (x 0)` on `ℝ³` when `φ : ℝ → ℝ` is smooth. -/
theorem warped3D_contMDiff_of_coord0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ (x 0)) :=
  (hφ.comp warped3D_contDiff_coord0).contMDiff

/-- Smoothness of `x ↦ α (x 1) (x 2)` on `ℝ³` when `α : ℝ → ℝ → ℝ` is smooth. -/
theorem warped3D_contMDiff_of_coord12 {α : ℝ → ℝ → ℝ}
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ α (x 1) (x 2)) :=
  (hα.comp warped3D_contDiff_coord12).contMDiff

/-- Pointwise differentiability of `y ↦ φ (y 0)` on `ℝ³` for smooth `φ : ℝ → ℝ`. -/
theorem warped3D_differentiableAt_of_coord0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ (y 0)) x :=
  (warped3D_contMDiff_of_coord0 hφ).contDiff.differentiable (by simp) x

/-- Pointwise differentiability of `y ↦ α (y 1) (y 2)` on `ℝ³` for smooth `α : ℝ → ℝ → ℝ`. -/
theorem warped3D_differentiableAt_of_coord12 {α : ℝ → ℝ → ℝ}
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ α (y 1) (y 2)) x :=
  (warped3D_contMDiff_of_coord12 hα).contDiff.differentiable (by simp) x

/-- Coordinate partial derivative of `y ↦ φ (y 0)` on `ℝ³`. -/
theorem warped3D_coordPartial_of_coord0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ (y 0)) x =
      if i = 0 then deriv φ (x 0) else 0 :=
  coordPartial_comp_coord_eq ((hφ.differentiable (by simp)) (x 0))

/-- Coordinate partial derivative of `y ↦ α (y 1) (y 2)` on `ℝ³`. -/
theorem warped3D_coordPartial_of_coord12 {α : ℝ → ℝ → ℝ}
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun y : EuclideanSpace ℝ (Fin 3) ↦ α (y 1) (y 2)) x =
      if i = 1 then deriv (fun t ↦ α t (x 2)) (x 1)
      else if i = 2 then deriv (fun s ↦ α (x 1) s) (x 2) else 0 := by
  have hdiff := (hα.differentiable (by simp)) (x 1, x 2)
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1, y 2)) _ x :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  rw [coordPartial_def]
  change fderiv ℝ ((Function.uncurry α) ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1, y 2)) x
    (EuclideanSpace.single i 1) = _
  rw [(hdiff.hasFDerivAt.comp x hp1).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
    one_ne_zero, zero_ne_one, EuclideanSpace.coe_proj, PiLp.single_apply, Fin.isValue]
  · exact map_zero _
  · have hp_t : HasDerivAt (fun t : ℝ ↦ (t, x 2)) (1, 0) (x 1) := by
      simpa using ((hasDerivAt_id (x 1)).hasFDerivAt.prodMk
        (hasDerivAt_const (x 1) (x 2)).hasFDerivAt).hasDerivAt
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (x 1) hp_t).deriv.symm
  · have hp_s : HasDerivAt (fun s : ℝ ↦ (x 1, s)) (0, 1) (x 2) := by
      simpa using ((hasDerivAt_const (x 2) (x 1)).hasFDerivAt.prodMk
        (hasDerivAt_id (x 2)).hasFDerivAt).hasDerivAt
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (x 2) hp_s).deriv.symm

/-- Coordinate partial derivative of `y ↦ h (y 0) * α (y 1) (y 2)` on `ℝ³`. -/
theorem warped3D_coordPartial_mul_coord0_coord12 {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {α : ℝ → ℝ → ℝ} (hα : ContDiff ℝ ∞ (Function.uncurry α))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun y : EuclideanSpace ℝ (Fin 3) ↦ h (y 0) * α (y 1) (y 2)) x =
      (if i = 0 then deriv h (x 0) else 0) * α (x 1) (x 2) +
        h (x 0) * (if i = 1 then deriv (fun t ↦ α t (x 2)) (x 1)
          else if i = 2 then deriv (fun s ↦ α (x 1) s) (x 2) else 0) := by
  rw [coordPartial_mul (warped3D_differentiableAt_of_coord0 hh x)
      (warped3D_differentiableAt_of_coord12 hα x),
    warped3D_coordPartial_of_coord0 hh, warped3D_coordPartial_of_coord12 hα]

/-- Scale functions `(λ(x₀), h(x₀) α(x₁, x₂), h(x₀) β(x₁, x₂))` of the 3D warped diagonal
metric in Example 2.5. -/
def warped3DScale (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun x ↦ lam (x 0)
  | 1 => fun x ↦ h (x 0) * α (x 1) (x 2)
  | 2 => fun x ↦ h (x 0) * β (x 1) (x 2)

/-- Zeroth coordinate scale `warped3DScale lam h α β 0 x = lam (x 0)`. -/
@[simp] theorem warped3DScale_zero (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : warped3DScale lam h α β 0 x = lam (x 0) := by rfl

/-- First coordinate scale `warped3DScale lam h α β 1 x = h (x 0) * α (x 1) (x 2)`. -/
@[simp] theorem warped3DScale_one (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : warped3DScale lam h α β 1 x = h (x 0) * α (x 1) (x 2) := by rfl

/-- Second coordinate scale `warped3DScale lam h α β 2 x = h (x 0) * β (x 1) (x 2)`. -/
@[simp] theorem warped3DScale_two (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : warped3DScale lam h α β 2 x = h (x 0) * β (x 1) (x 2) := by rfl

/-- Smoothness of `warped3DScale`. -/
theorem contMDiff_warped3DScale {lam h : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (warped3DScale lam h α β i) := by
  fin_cases i
  · exact warped3D_contMDiff_of_coord0 hlam
  · exact (warped3D_contMDiff_of_coord0 hh).mul (warped3D_contMDiff_of_coord12 hα)
  · exact (warped3D_contMDiff_of_coord0 hh).mul (warped3D_contMDiff_of_coord12 hβ)

/-- Nowhere-vanishing of `warped3DScale`. -/
theorem warped3DScale_ne_zero {lam h : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : warped3DScale lam h α β i x ≠ 0 := by
  fin_cases i
  · exact hlam_ne _
  · exact mul_ne_zero (hh_ne _) (hα_ne _ _)
  · exact mul_ne_zero (hh_ne _) (hβ_ne _ _)

/-- Warped 3D diagonal Riemannian metric
`g = λ(x₀)² dx₀² + h(x₀)² α(x₁, x₂)² dx₁² + h(x₀)² β(x₁, x₂)² dx₂²` on `ℝ³`. -/
def warped3DMetric (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  diagonalRiemannianMetric (warped3DScale lam h α β)
    (contMDiff_warped3DScale hlam hh hα hβ)
    (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)

/-- Orthonormal frame `(e₀, e₁, e₂) = (λ⁻¹ ∂_{x₀}, (h α)⁻¹ ∂_{x₁}, (h β)⁻¹ ∂_{x₂})` on `ℝ³`. -/
def warped3DFrame (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x :=
  diagonalFrame (warped3DScale lam h α β) i x

/-- Unfolding identity for `warped3DFrame`. -/
theorem warped3DFrame_def (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DFrame lam h α β i x = diagonalFrame (warped3DScale lam h α β) i x := by rfl

section WarpedMetricProps

variable (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne

/-- Unfolding identity for `warped3DMetric`. -/
theorem warped3DMetric_def :
    warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne =
      diagonalRiemannianMetric (warped3DScale lam h α β) (contMDiff_warped3DScale hlam hh hα hβ)
        (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) := by rfl

/-- Explicit coordinate inner product
`g = λ(x₀)² dx₀² + h(x₀)² α(x₁, x₂)² dx₁² + h(x₀)² β(x₁, x₂)² dx₂²` of `warped3DMetric`. -/
theorem warped3DMetric_inner (x : EuclideanSpace ℝ (Fin 3)) (u w : TangentSpace (𝓡 3) x) :
    (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).inner x u w =
      lam (x 0) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 0 * (tangentSpaceCastModel (𝓡 3) x w) 0) +
        (h (x 0) * α (x 1) (x 2)) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 1 * (tangentSpaceCastModel (𝓡 3) x w) 1) +
        (h (x 0) * β (x 1) (x 2)) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 2 * (tangentSpaceCastModel (𝓡 3) x w) 2) := by
  dsimp only [warped3DMetric]; rw [diagonalRiemannianMetric_inner, Fin.sum_univ_three]; rfl

/-- Orthonormal expansion of the Riemannian gradient of `φ` with respect to `warped3DMetric`. -/
theorem warped3DMetric_mgradient (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).mgradient φ x =
      ∑ i : Fin 3,
        (coordPartial i φ x / warped3DScale lam h α β i x) • warped3DFrame lam h α β i x := by
  dsimp only [warped3DMetric]; rw [ContMDiffRiemannianMetric.mgradient_def]
  exact mgradient_diagonalRiemannianMetric
    (contMDiff_warped3DScale hlam hh hα hβ) (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) φ x

/-- Orthonormality `g(e_i, e_j) = δ_{ij}` of `warped3DFrame` under `warped3DMetric`. -/
theorem warped3DMetric_inner_warped3DFrame (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).inner x
      (warped3DFrame lam h α β i x) (warped3DFrame lam h α β j x) = if i = j then 1 else 0 :=
  diagonalRiemannianMetric_inner_diagonalFrame _ _ _ x i j

end WarpedMetricProps

/-! ### 2. Levi-Civita Connection of `warped3DMetric` (Example 2.5, Lines 374–376) -/

private lemma warped3DScale_eq0 (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    warped3DScale lam h α β 0 = fun y ↦ lam (y 0) := rfl

private lemma warped3DScale_eq1 (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    warped3DScale lam h α β 1 = fun y ↦ h (y 0) * α (y 1) (y 2) := rfl

private lemma warped3DScale_eq2 (lam h : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    warped3DScale lam h α β 2 = fun y ↦ h (y 0) * β (y 1) (y 2) := rfl

section WarpedConnection

variable {lam h : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne

local notation "gW" => warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "eW" => warped3DFrame lam h α β

private lemma warped3D_lc_eq (Y : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y)
    (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x) :
    (gW).leviCivitaConnection Y x u =
      (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) y) :=
        ⟨(diagonalRiemannianMetric (warped3DScale lam h α β) (contMDiff_warped3DScale hlam hh hα hβ)
          (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)).toRiemannianMetric⟩;
       CovariantDerivative.leviCivitaConnection (𝓡 3) _ Y x u) := by
  dsimp only [warped3DMetric]; rw [ContMDiffRiemannianMetric.leviCivitaConnection_def]

private lemma warped3D_lc_frame (j i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW j) x (eW i x) =
      (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) y) :=
        ⟨(diagonalRiemannianMetric (warped3DScale lam h α β) (contMDiff_warped3DScale hlam hh hα hβ)
          (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)).toRiemannianMetric⟩;
       CovariantDerivative.leviCivitaConnection (𝓡 3) _
         (diagonalFrame (warped3DScale lam h α β) j) x
         (diagonalFrame (warped3DScale lam h α β) i x)) :=
  warped3D_lc_eq hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne _ x _

private lemma warped3D_lc_ne {j i : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW j) x (eW i x) =
      (coordPartial j (warped3DScale lam h α β i) x /
        (warped3DScale lam h α β i x * warped3DScale lam h α β j x)) • eW i x := by
  rw [warped3D_lc_frame hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_of_ne (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) hij x]; rfl

/-- Covariant derivative `∇_{e₀} e₀ = 0` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_00 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 0) x (eW 0 x) = 0 := by
  rw [warped3D_lc_frame hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_zero_zero (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) x, warped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 hlam]

/-- Covariant derivative `∇_{e₀} e₁ = 0` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_01 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 1) x (eW 0 x) = 0 := by
  rw [warped3D_lc_ne hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide), warped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 hlam]

/-- Covariant derivative `∇_{e₀} e₂ = 0` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_02 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 2) x (eW 0 x) = 0 := by
  rw [warped3D_lc_ne hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide), warped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 hlam]

/-- Covariant derivative `∇_{e₁} e₀ = (h' / (λ h)) • e₁` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_10 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 0) x (eW 1 x) =
      (deriv h (x 0) / (lam (x 0) * h (x 0))) • eW 1 x := by
  rw [warped3D_lc_ne hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    warped3DScale_eq0, warped3DScale_eq1, warped3D_coordPartial_mul_coord0_coord12 hh hα]
  have hαx := hα_ne (x 1) (x 2); simp only [↓reduceIte, zero_ne_one,
    show (0 : Fin 3) ≠ 2 by decide, mul_zero, add_zero]; congr 1; field_simp

/-- Covariant derivative `∇_{e₁} e₁ = -(h' / (λ h)) • e₀ - (α₂ / (α β h)) • e₂`
for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_11 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 1) x (eW 1 x) =
      -((deriv h (x 0) / (lam (x 0) * h (x 0))) • eW 0 x) -
        (deriv (fun s ↦ α (x 1) s) (x 2) /
          (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eW 2 x := by
  rw [warped3D_lc_frame hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_one_one (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) x,
    warped3DScale_eq0, warped3DScale_eq1, warped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hα,
    warped3D_coordPartial_mul_coord0_coord12 hh hα]
  have hhx := hh_ne (x 0); have hαx := hα_ne (x 1) (x 2)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    mul_zero, zero_mul, add_zero, zero_add, warped3DFrame_def]
  congr 1
  · congr 2; field_simp
  · congr 1; field_simp

/-- Covariant derivative `∇_{e₁} e₂ = (α₂ / (α β h)) • e₁` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_12 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 2) x (eW 1 x) =
      (deriv (fun s ↦ α (x 1) s) (x 2) /
        (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eW 1 x := by
  rw [warped3D_lc_ne hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    warped3DScale_eq1, warped3DScale_eq2, warped3D_coordPartial_mul_coord0_coord12 hh hα]
  have hhx := hh_ne (x 0); simp only [show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, zero_mul, zero_add]; congr 1; field_simp

/-- Covariant derivative `∇_{e₂} e₀ = (h' / (λ h)) • e₂` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_20 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 0) x (eW 2 x) =
      (deriv h (x 0) / (lam (x 0) * h (x 0))) • eW 2 x := by
  rw [warped3D_lc_ne hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    warped3DScale_eq0, warped3DScale_eq2, warped3D_coordPartial_mul_coord0_coord12 hh hβ]
  have hβx := hβ_ne (x 1) (x 2); simp only [↓reduceIte, zero_ne_one,
    show (0 : Fin 3) ≠ 2 by decide, mul_zero, add_zero]; congr 1; field_simp

/-- Covariant derivative `∇_{e₂} e₁ = (β₁ / (α β h)) • e₂` for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_21 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 1) x (eW 2 x) =
      (deriv (fun t ↦ β t (x 2)) (x 1) /
        (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eW 2 x := by
  rw [warped3D_lc_ne hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    warped3DScale_eq1, warped3DScale_eq2, warped3D_coordPartial_mul_coord0_coord12 hh hβ]
  have hhx := hh_ne (x 0)
  simp only [one_ne_zero, ↓reduceIte, zero_mul, zero_add]; congr 1; field_simp

/-- Covariant derivative `∇_{e₂} e₂ = -(h' / (λ h)) • e₀ - (β₁ / (α β h)) • e₁`
for `warped3DMetric`. -/
theorem leviCivitaConnection_warped3DFrame_22 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection (eW 2) x (eW 2 x) =
      -((deriv h (x 0) / (lam (x 0) * h (x 0))) • eW 0 x) -
        (deriv (fun t ↦ β t (x 2)) (x 1) /
          (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eW 1 x := by
  rw [warped3D_lc_frame hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_two_two (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) x,
    warped3DScale_eq0, warped3DScale_eq1, warped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ]
  have hhx := hh_ne (x 0); have hβx := hβ_ne (x 1) (x 2)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, one_ne_zero,
    mul_zero, zero_mul, add_zero, zero_add, warped3DFrame_def]
  congr 1
  · congr 2; field_simp
  · congr 1; field_simp

end WarpedConnection

/-! ### 3. Proper Torse-Forming Vector Field `V = μ λ e₀` (Example 2.5, Lines 381–394) -/

/-- The vector field `V(x) = μ(x₀) λ(x₀) e₀(x)` on `ℝ³` in Example 2.5. -/
def warped3DVectorField (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x :=
  (μ (x 0) * lam (x 0)) • warped3DFrame lam h α β 0 x

/-- Unapplied unfolding identity for `warped3DVectorField`. -/
theorem warped3DVectorField_def (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    warped3DVectorField lam h μ α β =
      fun x ↦ (μ (x 0) * lam (x 0)) • warped3DFrame lam h α β 0 x := by rfl

/-- Pointwise evaluation of `warped3DVectorField`. -/
@[simp] theorem warped3DVectorField_apply (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DVectorField lam h μ α β x =
      (μ (x 0) * lam (x 0)) • warped3DFrame lam h α β 0 x := by rfl

/-- Smoothness of `warped3DVectorField` as a tangent-bundle section on `ℝ³`. -/
theorem contMDiff_warped3DVectorField {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) :
    CMDiff ∞ (T% (warped3DVectorField lam h μ α β)) :=
  (warped3D_contMDiff_of_coord0 (hμ.mul hlam)).smul_section (contMDiff_diagonalFrame
    (contMDiff_warped3DScale hlam hh hα hβ) (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) 0)

/-- Squared norm `g(V, V) = (μ(x₀) λ(x₀))²` of `warped3DVectorField` under `warped3DMetric`. -/
theorem warped3DMetric_inner_warped3DVectorField_self (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).inner x
      (warped3DVectorField lam h μ α β x) (warped3DVectorField lam h μ α β x) =
      (μ (x 0) * lam (x 0)) ^ 2 := by
  simp only [warped3DVectorField, warped3DFrame_def, map_smul, smul_apply, smul_eq_mul,
    warped3DMetric, diagonalRiemannianMetric_inner_diagonalFrame, ↓reduceIte]
  ring

/-- Conformal scalar `f(x) = μ(x₀) h'(x₀) / h(x₀)` of `warped3DVectorField` on `(ℝ³, g)`. -/
def warped3DConformalScalar (h μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  μ (x 0) * deriv h (x 0) / h (x 0)

/-- Unapplied unfolding identity for `warped3DConformalScalar`. -/
theorem warped3DConformalScalar_def (h μ : ℝ → ℝ) :
    warped3DConformalScalar h μ = fun x ↦ μ (x 0) * deriv h (x 0) / h (x 0) := by rfl

/-- Pointwise evaluation of `warped3DConformalScalar`. -/
@[simp] theorem warped3DConformalScalar_apply (h μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DConformalScalar h μ x = μ (x 0) * deriv h (x 0) / h (x 0) := by rfl

/-- Generating one-form `θ_x = (h(x₀) / (μ(x₀) λ(x₀))) (μ λ / h)'(x₀) dx₀` of
`warped3DVectorField` on `(ℝ³, g)`. -/
def warped3DGeneratingForm (lam h μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  (h (x 0) / (μ (x 0) * lam (x 0)) * deriv (fun t ↦ μ t * lam t / h t) (x 0)) •
    mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x

/-- Pointwise unfolding identity for `warped3DGeneratingForm`. -/
theorem warped3DGeneratingForm_eq (lam h μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DGeneratingForm lam h μ x =
      (h (x 0) / (μ (x 0) * lam (x 0)) * deriv (fun t ↦ μ t * lam t / h t) (x 0)) •
        mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x := by rfl

/-- Evaluation of `warped3DGeneratingForm` on any tangent vector. -/
@[simp] theorem warped3DGeneratingForm_apply (lam h μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace (𝓡 3) x) :
    warped3DGeneratingForm lam h μ x u =
      (h (x 0) / (μ (x 0) * lam (x 0)) * deriv (fun t ↦ μ t * lam t / h t) (x 0)) *
        mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u := by rfl

/-- Evaluation of `warped3DGeneratingForm` on `warped3DFrame`. -/
theorem warped3DGeneratingForm_apply_warped3DFrame (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    warped3DGeneratingForm lam h μ x (warped3DFrame lam h α β i x) =
      if i = 0 then
        (h (x 0) / (μ (x 0) * lam (x 0)) * deriv (fun t ↦ μ t * lam t / h t) (x 0)) *
          (lam (x 0))⁻¹
      else 0 := by
  simp only [warped3DGeneratingForm, warped3DFrame_def, smul_apply, smul_eq_mul,
    mvfderiv_diagonalFrame, coordPartial_coord]
  fin_cases i <;> simp [warped3DScale]

section WarpedVectorFieldDeriv

variable {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne

local notation "gW" => warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "eW" => warped3DFrame lam h α β
local notation "VW" => warped3DVectorField lam h μ α β

omit hμ hμ_ne in
private lemma warped3D_lc_vec (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection VW x (eW i x) =
      (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) y) :=
        ⟨(diagonalRiemannianMetric (warped3DScale lam h α β) (contMDiff_warped3DScale hlam hh hα hβ)
          (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)).toRiemannianMetric⟩;
       CovariantDerivative.leviCivitaConnection (𝓡 3) _
         (fun y ↦ (μ (y 0) * lam (y 0)) • diagonalFrame (warped3DScale lam h α β) 0 y) x
         (diagonalFrame (warped3DScale lam h α β) i x)) :=
  warped3D_lc_eq hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne _ x _

omit hμ_ne in
/-- Eq. `\label{NabV2}` (line 385): `∇_{e₀} V = ((μ λ)' / λ) • e₀`. -/
theorem leviCivitaConnection_warped3DVectorField_0 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection VW x (eW 0 x) =
      (deriv (fun t ↦ μ t * lam t) (x 0) / lam (x 0)) • eW 0 x := by
  rw [warped3D_lc_vec hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_smul_diagonalFrame_zero (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)
      (warped3D_differentiableAt_of_coord0 (hμ.mul hlam) x) 0, warped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 (hμ.mul hlam), warped3D_coordPartial_of_coord0 hlam,
    warped3DFrame_def]

omit hμ_ne in
/-- Eq. `\label{NabV2}` (line 386): `∇_{e₁} V = (μ h' / h) • e₁`. -/
theorem leviCivitaConnection_warped3DVectorField_1 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection VW x (eW 1 x) =
      (μ (x 0) * deriv h (x 0) / h (x 0)) • eW 1 x := by
  rw [warped3D_lc_vec hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_smul_diagonalFrame_zero (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)
      (warped3D_differentiableAt_of_coord0 (hμ.mul hlam) x) 1, warped3DScale_eq0, warped3DScale_eq1]
  have hlamx := hlam_ne (x 0); have hαx := hα_ne (x 1) (x 2)
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
    warped3D_coordPartial_of_coord0 (hμ.mul hlam), zero_div, zero_smul, zero_add,
    warped3D_coordPartial_mul_coord0_coord12 hh hα, mul_zero, add_zero, warped3DFrame_def]
  congr 1; field_simp

omit hμ_ne in
/-- Eq. `\label{NabV2}` (line 387): `∇_{e₂} V = (μ h' / h) • e₂`. -/
theorem leviCivitaConnection_warped3DVectorField_2 (x : EuclideanSpace ℝ (Fin 3)) :
    (gW).leviCivitaConnection VW x (eW 2 x) =
      (μ (x 0) * deriv h (x 0) / h (x 0)) • eW 2 x := by
  rw [warped3D_lc_vec hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_smul_diagonalFrame_zero (contMDiff_warped3DScale hlam hh hα hβ)
      (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)
      (warped3D_differentiableAt_of_coord0 (hμ.mul hlam) x) 2, warped3DScale_eq0, warped3DScale_eq2]
  have hlamx := hlam_ne (x 0); have hβx := hβ_ne (x 1) (x 2)
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
    warped3D_coordPartial_of_coord0 (hμ.mul hlam), zero_div, zero_smul, zero_add,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ, mul_zero, add_zero, warped3DFrame_def]
  congr 1; field_simp

/-- `warped3DVectorField` is torse-forming on `(ℝ³, warped3DMetric)` with conformal scalar
`μ h' / h` and generating one-form `(h / (μ λ)) (μ λ / h)' dx₀`. -/
theorem isTorseFormingWith_warped3DVectorField :
    (gW).IsTorseFormingWith (warped3DConformalScalar h μ) (warped3DGeneratingForm lam h μ) VW := by
  rw [isTorseFormingWith_iff]
  have hderiv_h : ContDiff ℝ ∞ (deriv h) :=
    (ContDiff.fderiv_right hh (by simp)).clm_apply contDiff_const
  have hderiv_ratio : ContDiff ℝ ∞ (deriv (fun t ↦ μ t * lam t / h t)) :=
    (ContDiff.fderiv_right ((hμ.mul hlam).div hh hh_ne) (by simp)).clm_apply contDiff_const
  have hθ_coeff := warped3D_contMDiff_of_coord0
    ((hh.div (hμ.mul hlam) fun t ↦ mul_ne_zero (hμ_ne t) (hlam_ne t)).mul hderiv_ratio)
  refine ⟨contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    warped3D_contMDiff_of_coord0 ((hμ.mul hderiv_h).div hh hh_ne),
    hθ_coeff.smul_section
      ((gW).contMDiff_mvfderiv_section (warped3D_contMDiff_of_coord0 contDiff_id)), ?_⟩
  intro x u
  refine DFunLike.congr_fun (clm_ext_diagonalFrame (contMDiff_warped3DScale hlam hh hα hβ)
    (warped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) (L₁ := (gW).leviCivitaConnection VW x)
    (L₂ := warped3DConformalScalar h μ x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
      (warped3DGeneratingForm lam h μ x).smulRight (VW x)) fun i ↦ ?_) u
  have hlamx := hlam_ne (x 0); have hhx := hh_ne (x 0); have hμx := hμ_ne (x 0)
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [← warped3DFrame_def, leviCivitaConnection_warped3DVectorField_0 hlam hh hμ hα hβ
      hlam_ne hh_ne hα_ne hβ_ne x, warped3DGeneratingForm_apply_warped3DFrame]
    simp only [↓reduceIte, warped3DVectorField, warped3DConformalScalar, smul_smul, ← add_smul]
    congr 1; rw [deriv_fun_div ((hμ.mul hlam).differentiable (by simp) (x 0))
      (hh.differentiable (by simp) (x 0)) hhx]; field_simp; ring
  · rw [← warped3DFrame_def, leviCivitaConnection_warped3DVectorField_1 hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne x, warped3DGeneratingForm_apply_warped3DFrame]
    simp [warped3DConformalScalar]
  · rw [← warped3DFrame_def, leviCivitaConnection_warped3DVectorField_2 hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne x, warped3DGeneratingForm_apply_warped3DFrame]
    simp [warped3DConformalScalar]

/-- `warped3DVectorField` is **proper torse-forming** on `(ℝ³, warped3DMetric)` whenever `h'` is
nonzero somewhere and `(μ λ / h)'` is nonzero on a dense open subset of `ℝ`. -/
theorem isProperTorseFormingWith_warped3DVectorField
    (hh_deriv : ∃ t₀ : ℝ, deriv h t₀ ≠ 0)
    (hratio_deriv : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Dense U₀ ∧
      ∀ t ∈ U₀, deriv (fun s ↦ μ s * lam s / h s) t ≠ 0) :
    (gW).IsProperTorseFormingWith (warped3DConformalScalar h μ)
      (warped3DGeneratingForm lam h μ) VW := by
  rw [isProperTorseFormingWith_iff]
  refine ⟨isTorseFormingWith_warped3DVectorField hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne, ?_, ?_⟩
  · intro hf0; obtain ⟨t₀, ht₀⟩ := hh_deriv
    have hval := congrFun hf0 (EuclideanSpace.single 0 t₀)
    simp only [warped3DConformalScalar, PiLp.single_apply, ↓reduceIte, Pi.zero_apply,
      div_eq_zero_iff, mul_eq_zero] at hval
    exact hval.elim (fun h1 ↦ h1.elim (hμ_ne t₀) ht₀) (hh_ne t₀)
  · obtain ⟨U₀, hU₀_open, hU₀_dense, hU₀_ne⟩ := hratio_deriv
    have hopen_map : IsOpenMap (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).isOpenMap
        fun t ↦ ⟨EuclideanSpace.single 0 t, by simp⟩
    have hdense : Dense ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ⁻¹' U₀) := by
      rw [dense_iff_inter_open]; intro V hV hVne
      obtain ⟨_, ⟨y, hyV, rfl⟩, htV⟩ :=
        hU₀_dense.inter_open_nonempty _ (hopen_map V hV) (hVne.image _)
      exact ⟨y, hyV, htV⟩
    refine ⟨(fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ⁻¹' U₀,
      hU₀_open.preimage warped3D_contDiff_coord0.continuous, hdense, ?_⟩
    intro x hx hθ0
    have h0 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (eW 0 x)) hθ0
    rw [warped3DGeneratingForm_apply_warped3DFrame] at h0; simp only [↓reduceIte, zero_apply] at h0
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (hh_ne _)
      (mul_ne_zero (hμ_ne _) (hlam_ne _))) (hU₀_ne (x 0) hx)) (inv_ne_zero (hlam_ne _)) h0

end WarpedVectorFieldDeriv

/-! ### 4. Log-Norm Alignment and Properness Counterexample (L394) -/

/-- Log-norm scalar `ρ(x) = (1 / 2) log ((μ(x₀) λ(x₀))²)` satisfying `g(V, V) = e^{2ρ}`
for `V = μ λ e₀`. -/
def warped3DLogNorm (lam μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((μ (x 0) * lam (x 0)) ^ 2)

/-- Unapplied unfolding identity for `warped3DLogNorm`. -/
theorem warped3DLogNorm_def (lam μ : ℝ → ℝ) :
    warped3DLogNorm lam μ = fun x ↦ (1 / 2 : ℝ) * Real.log ((μ (x 0) * lam (x 0)) ^ 2) := by rfl

/-- Pointwise evaluation of `warped3DLogNorm`. -/
@[simp] theorem warped3DLogNorm_apply (lam μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DLogNorm lam μ x = (1 / 2 : ℝ) * Real.log ((μ (x 0) * lam (x 0)) ^ 2) := by rfl

/-- Smoothness of `warped3DLogNorm` when `λ` and `μ` are smooth and nowhere zero. -/
theorem contMDiff_warped3DLogNorm {lam μ : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hμ : ContDiff ℝ ∞ μ)
    (hlam_ne : ∀ t, lam t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (warped3DLogNorm lam μ) :=
  contMDiff_const.mul ((warped3D_contMDiff_of_coord0 ((hμ.mul hlam).pow 2)).log
    fun x ↦ pow_ne_zero 2 (mul_ne_zero (hμ_ne (x 0)) (hlam_ne (x 0))))

/-- Squared-norm identity `ω_x(V_x) = e^{2 ρ(x)}` for `V = warped3DVectorField` and
`ρ = warped3DLogNorm lam μ`. -/
theorem flat_warped3DVectorField_self_eq_exp (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).flat
      (warped3DVectorField lam h μ α β) x (warped3DVectorField lam h μ α β x) =
      Real.exp (2 * warped3DLogNorm lam μ x) := by
  rw [flat_apply, warped3DMetric_inner_warped3DVectorField_self, warped3DLogNorm,
    show 2 * ((1 / 2 : ℝ) * Real.log ((μ (x 0) * lam (x 0)) ^ 2)) =
      Real.log ((μ (x 0) * lam (x 0)) ^ 2) by ring,
    Real.exp_log (sq_pos_of_ne_zero (mul_ne_zero (hμ_ne (x 0)) (hlam_ne (x 0))))]

/-- Coordinate partial derivatives of `warped3DLogNorm lam μ`. -/
theorem coordPartial_warped3DLogNorm {lam μ : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hμ : ContDiff ℝ ∞ μ)
    (hlam_ne : ∀ t, lam t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (warped3DLogNorm lam μ) x =
      if i = 0 then deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) else 0 := by
  have hμx := hμ_ne (x 0); have hlamx := hlam_ne (x 0)
  have hd_sq : HasDerivAt (fun t ↦ (μ t * lam t) ^ 2)
      (2 * (μ (x 0) * lam (x 0)) * deriv (fun t ↦ μ t * lam t) (x 0)) (x 0) := by
    convert (((hμ.mul hlam).differentiable (by simp) (x 0)).hasDerivAt).pow 2 using 1; ring
  have hd_phi : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log ((μ t * lam t) ^ 2))
      (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) (x 0) := by
    convert (hd_sq.log (pow_ne_zero 2 (mul_ne_zero hμx hlamx))).const_mul (1 / 2 : ℝ) using 1
    field_simp
  rw [warped3DLogNorm_def, coordPartial_comp_coord_eq hd_phi.differentiableAt, hd_phi.deriv]

/-- Directional derivative `V(ρ) = (μ λ)' / λ` of `ρ = warped3DLogNorm lam μ` along
`V = warped3DVectorField lam h μ α β`. -/
theorem mvfderiv_warped3DLogNorm_vectorField (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hμ : ContDiff ℝ ∞ μ)
    (hlam_ne : ∀ t, lam t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (warped3DLogNorm lam μ) x (warped3DVectorField lam h μ α β x) =
      deriv (fun t ↦ μ t * lam t) (x 0) / lam (x 0) := by
  rw [warped3DVectorField, warped3DFrame_def, map_smul, smul_eq_mul, mvfderiv_diagonalFrame,
    coordPartial_warped3DLogNorm hlam hμ hlam_ne hμ_ne]
  have hlamx := hlam_ne (x 0); have hμx := hμ_ne (x 0)
  simp only [↓reduceIte, warped3DScale]; field_simp

/-- Verification of condition `\label{Eq260}` (`V(ρ) V - e^{2ρ} grad_g ρ = 0`) everywhere on
`ℝ³` for `V = warped3DVectorField` and `ρ = warped3DLogNorm lam μ` with respect to
`warped3DMetric`. -/
theorem warped3D_grad_eq_zero (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (warped3DLogNorm lam μ) x (warped3DVectorField lam h μ α β x) •
        warped3DVectorField lam h μ α β x -
      Real.exp (2 * warped3DLogNorm lam μ x) •
        (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).mgradient
          (warped3DLogNorm lam μ) x = 0 := by
  have hexp : Real.exp (2 * warped3DLogNorm lam μ x) = (μ (x 0) * lam (x 0)) ^ 2 := by
    rw [← flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ hlam_ne hh_ne hμ_ne
      hα_ne hβ_ne x, flat_apply, warped3DMetric_inner_warped3DVectorField_self]
  rw [mvfderiv_warped3DLogNorm_vectorField lam h μ α β hlam hμ hlam_ne hμ_ne x, hexp,
    warped3DMetric_mgradient, Fin.sum_univ_three]
  simp only [coordPartial_warped3DLogNorm hlam hμ hlam_ne hμ_ne, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, zero_div, zero_smul, add_zero, warped3DScale_zero,
    warped3DVectorField_apply, smul_smul]
  have hlamx := hlam_ne (x 0); have hμx := hμ_ne (x 0); rw [sub_eq_zero]; congr 1; field_simp

/-- Counterexample refuting the literal properness criterion `h' ≠ 0` and `μ λ ≠ const` in
Example 2.5 (`TorseForming_Deformation.tex:394`, `arXiv:2602.00112v1`): for `μ = 1`,
`λ = h = Real.exp`, and `α = β = 1`, both `h' ≠ 0` and `μ λ` is non-constant, yet
`(μ λ / h)' = 0`, so `warped3DGeneratingForm` vanishes identically and `warped3DVectorField`
is concircular rather than proper torse-forming on `(ℝ³, warped3DMetric)`. -/
theorem exists_warped3D_not_isProperTorseForming_of_mul_ne_const :
    ∃ (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
      (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
      (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
      (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
      (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0),
      ContDiff ℝ ∞ μ ∧
      (∀ t, μ t ≠ 0) ∧
      deriv h ≠ 0 ∧
      ¬ (∃ c : ℝ, ∀ t : ℝ, μ t * lam t = c) ∧
      warped3DGeneratingForm lam h μ = 0 ∧
      ¬ (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).IsProperTorseForming
          (warped3DVectorField lam h μ α β) := by
  have hθ0 : warped3DGeneratingForm Real.exp Real.exp (fun _ ↦ 1) = 0 := by
    ext x u; simp [warped3DGeneratingForm]
  refine ⟨Real.exp, Real.exp, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    Real.contDiff_exp, Real.contDiff_exp, contDiff_const, contDiff_const,
    Real.exp_ne_zero, Real.exp_ne_zero, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero,
    contDiff_const, fun _ ↦ one_ne_zero, ?_, ?_, hθ0, ?_⟩
  · exact fun h0 ↦ by simpa [Real.deriv_exp] using congrFun h0 0
  · rintro ⟨c, hc⟩; have h0 := hc 0; have h1 := hc 1
    simp only [one_mul, Real.exp_zero] at h0 h1; linarith [Real.one_lt_exp_iff.mpr one_pos]
  · let g := warped3DMetric Real.exp Real.exp (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      Real.contDiff_exp Real.contDiff_exp contDiff_const contDiff_const
      Real.exp_ne_zero Real.exp_ne_zero (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    let V := warped3DVectorField Real.exp Real.exp (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    have htf := isTorseFormingWith_warped3DVectorField Real.contDiff_exp Real.contDiff_exp
      (contDiff_const (c := (1 : ℝ))) contDiff_const contDiff_const Real.exp_ne_zero
      Real.exp_ne_zero (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    rw [hθ0] at htf
    have hconc : g.IsConcircular V :=
      (g.isConcircular_iff V).mpr ⟨_, (g.isConcircularWith_def _ V).mpr htf⟩
    have hVne : ∀ x : EuclideanSpace ℝ (Fin 3), V x ≠ 0 :=
      g.ne_zero_of_flat_self_eq_exp_two_mul
        (flat_warped3DVectorField_self_eq_exp Real.exp Real.exp (fun _ ↦ 1) (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) Real.contDiff_exp Real.contDiff_exp contDiff_const contDiff_const
          Real.exp_ne_zero Real.exp_ne_zero (fun _ ↦ one_ne_zero)
          (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero))
    exact fun hp ↦ hp.not_isConcircular (by rw [finrank_euclideanSpace_fin]; norm_num) hVne hconc

end Papers.arxiv_2602_00112
