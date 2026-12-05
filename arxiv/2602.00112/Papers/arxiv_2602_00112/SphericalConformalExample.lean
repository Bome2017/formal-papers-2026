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

public import Papers.arxiv_2602_00112.SphericalExample

import TauCeti.Geometry.Manifold.ContMDiff.Log

/-!
# Conformal Deformation of the Round 3-Sphere Example

This module formalizes the conformal deformation part of Example 2.2 of Beldjilali Gherici, Bayour
Benaoumeur, and Bouzir Habib, *Torse-forming vector field with certain deformations*
(`arXiv:2602.00112v1`), under standard Lean axioms, building on
`Papers.arxiv_2602_00112.SphericalExample`.

Under the conformal rescaling `g̃ = e^{2σ} g` of the round metric `g` on
`sphericalDomain = (0, π) × (0, π) × ℝ` with `σ(x) = log(c / sin x₀)` (`c > 0`), the Riemannian
gradient condition `grad_g σ = -f e^{-2ρ} V` holds for `V = h(x₂) sin x₀ e₀` and
`ρ(x) = (1 / 2) log((h(x₂) sin x₀)²)` (`h ≠ 0`), and `V` becomes recurrent with generating
one-form `θ = (h'(x₂) / h(x₂)) dx₂` on `(sphericalDomain, g̃)`, confirming Theorem 2.1 on `S³`.

## Main declarations

- `Papers.arxiv_2602_00112.sphericalConformalFactor`, `contMDiff_sphericalConformalFactor`,
  `mgradient_sphericalConformalFactor`, `mgradient_sphericalConformalFactor_eq_neg_mul_vectorField`:
  conformal factor `σ(x) = log(c / sin x₀)` and verification of `grad_g σ = -f e^{-2ρ} V`.
- `Papers.arxiv_2602_00112.deformedSphericalMetric`, `deformedSphericalMetric_inner`,
  `deformedSphericalFrame`, `deformedSphericalMetric_inner_deformedSphericalFrame`: conformally
  rescaled metric `g̃ = e^{2σ} g`, its explicit coordinate inner product, and its orthonormal frame
  `ẽ_i = (sin x₀ / c) e_i`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_deformedSphericalFrame_00` .. `_22`,
  `leviCivitaConnection_deformedSphericalFrame_sphericalVectorField`,
  `isRecurrentWith_deformedSphericalMetric`, `isRecurrent_deformedSphericalMetric`: deformed
  Levi-Civita connection coefficients and recurrence of `V` on `(sphericalDomain, g̃)`.
- `Papers.arxiv_2602_00112.sphericalExample_exp_witness`: concrete non-vacuity witness with
  `h = Real.exp` and `c = 1` exhibiting proper torse-forming behavior on `(sphericalDomain, g)`
  and recurrence on `(sphericalDomain, g̃)`.

## Source correspondence

- `TorseForming_Deformation.tex` (`arXiv:2602.00112v1`),
  Example 2.2:
  - Conformal factor `σ = log(c / sin x₀)`, deformed metric `g̃`, deformed connection coefficients,
    and recurrence of `V` confirming Theorem 2.1: `sphericalConformalFactor`,
    `mgradient_sphericalConformalFactor`, `deformedSphericalMetric`,
    `deformedSphericalMetric_inner`, `deformedSphericalFrame`,
    `leviCivitaConnection_deformedSphericalFrame_00` .. `_22`,
    `isRecurrentWith_deformedSphericalMetric`.

## Formalization notes

- In Example 2.2 of `arXiv:2602.00112v1`, the coordinate domain is written with closed endpoints
  `0 ≤ x₁, x₂ ≤ π` and unconstrained parameters `h(x₃)` and `c ∈ ℝ`. We work on the regular open
  coordinate chart `0 < x₀ < π, 0 < x₁ < π` with `h ≠ 0` and `c > 0` so that `θ = (h' / h) dx₃`
  and `σ = log(c / sin x₁)` are smooth and well-defined.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

/-! ### Conformal Deformation `g̃ = e^{2σ} g` and Recurrence of `V` -/

private lemma sin_coord0_pos (x : sphericalDomain) : 0 < Real.sin (x.1 0) :=
  Real.sin_pos_of_pos_of_lt_pi x.2.1 x.2.2.1

private lemma sin_coord0_ne_zero (x : sphericalDomain) : Real.sin (x.1 0) ≠ 0 :=
  (sin_coord0_pos x).ne'

private lemma sin_coord1_pos (x : sphericalDomain) : 0 < Real.sin (x.1 1) :=
  Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2

private lemma sin_coord1_ne_zero (x : sphericalDomain) : Real.sin (x.1 1) ≠ 0 :=
  (sin_coord1_pos x).ne'

private lemma contMDiff_coord (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun x : sphericalDomain ↦ x.1 i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
    contMDiff_subtype_val

private lemma mdiffAt_coord (i : Fin 3) (x : sphericalDomain) :
    MDiffAt (fun y : sphericalDomain ↦ y.1 i) x :=
  ((contMDiff_coord i) x).mdifferentiableAt (by simp)

private lemma mdiffAt_sin_coord (i : Fin 3) (x : sphericalDomain) :
    MDiffAt (fun y : sphericalDomain ↦ Real.sin (y.1 i)) x :=
  Real.differentiableAt_sin.mdifferentiableAt.comp x (mdiffAt_coord i x)

private lemma mdiffAt_h_coord2 {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) :
    MDiffAt (fun y : sphericalDomain ↦ h (y.1 2)) x :=
  hh.mdifferentiableAt.comp x (mdiffAt_coord 2 x)

private lemma openCoordPartial_sin_coord0 (i : Fin 3) (x : sphericalDomain) :
    openCoordPartial sphericalDomain i (fun y : sphericalDomain ↦ Real.sin (y.1 0)) x =
      if i = 0 then Real.cos (x.1 0) else 0 := by
  rw [openCoordPartial_comp_coord_eq sphericalDomain Real.differentiableAt_sin, Real.deriv_sin]

private lemma openCoordPartial_sin_coord1 (i : Fin 3) (x : sphericalDomain) :
    openCoordPartial sphericalDomain i (fun y : sphericalDomain ↦ Real.sin (y.1 1)) x =
      if i = 1 then Real.cos (x.1 1) else 0 := by
  rw [openCoordPartial_comp_coord_eq sphericalDomain Real.differentiableAt_sin, Real.deriv_sin]

/-- Conformal factor `σ(x) = log(c / sin x₀)` for `c > 0` on `sphericalDomain`. -/
def sphericalConformalFactor (c : ℝ) (x : sphericalDomain) : ℝ :=
  Real.log (c / Real.sin (x.1 0))

/-- Smoothness of `sphericalConformalFactor c` when `0 < c`. -/
theorem contMDiff_sphericalConformalFactor {c : ℝ} (hc : 0 < c) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (sphericalConformalFactor c) :=
  (contMDiff_const.mul
    ((Real.contDiff_sin.contMDiff.comp (contMDiff_coord 0)).inv₀ sin_coord0_ne_zero)).log
      fun x ↦ div_ne_zero hc.ne' (sin_coord0_ne_zero x)

private lemma openCoordPartial_div_sin_coord0 (c : ℝ) (i : Fin 3) (x : sphericalDomain) :
    openCoordPartial sphericalDomain i (fun y : sphericalDomain ↦ c / Real.sin (y.1 0)) x =
      if i = 0 then -c * Real.cos (x.1 0) / Real.sin (x.1 0) ^ 2 else 0 := by
  have hdiv_eq : (fun y : sphericalDomain ↦ c / Real.sin (y.1 0)) =
      fun y : sphericalDomain ↦ c * (Real.sin (y.1 0))⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [hdiv_eq, openCoordPartial_const_mul,
    openCoordPartial_inv sphericalDomain (mdiffAt_sin_coord 0 x) (sin_coord0_ne_zero x),
    openCoordPartial_sin_coord0]
  fin_cases i <;> simp
  ring

/-- Riemannian gradient `grad_g σ = -cot x₀ • e₀` of `σ(x) = log(c / sin x₀)` with respect to
`sphericalMetric`. -/
theorem mgradient_sphericalConformalFactor {c : ℝ} (hc : 0 < c) (x : sphericalDomain) :
    sphericalMetric.mgradient (sphericalConformalFactor c) x =
      -Real.cot (x.1 0) • sphericalFrame 0 x := by
  have hpart (i : Fin 3) :
      openCoordPartial sphericalDomain i (sphericalConformalFactor c) x =
        if i = 0 then -Real.cot (x.1 0) else 0 := by
    have hdiff_div : MDiffAt (fun y : sphericalDomain ↦ c / Real.sin (y.1 0)) x :=
      ((contMDiff_const.mul
        ((Real.contDiff_sin.contMDiff.comp (contMDiff_coord 0)).inv₀ sin_coord0_ne_zero))
          x).mdifferentiableAt (by simp)
    have hlog_diff : DifferentiableAt ℝ Real.log (c / Real.sin (x.1 0)) :=
      (Real.hasDerivAt_log (div_ne_zero hc.ne' (sin_coord0_ne_zero x))).differentiableAt
    rw [show sphericalConformalFactor c = fun y : sphericalDomain ↦ Real.log (c / Real.sin (y.1 0))
        from rfl,
      openCoordPartial_comp sphericalDomain hlog_diff hdiff_div, Real.deriv_log,
      openCoordPartial_div_sin_coord0]
    have hs0 := sin_coord0_ne_zero x
    have hc0 := hc.ne'
    fin_cases i <;> simp [Real.cot_eq_cos_div_sin]
    field_simp
  rw [sphericalMetric_mgradient, Fin.sum_univ_three]
  simp [hpart, sphericalScale_zero]

/-- Verification of the conformal gradient condition `grad_g σ = -f e^{-2ρ} V` on
`sphericalDomain`, where `ρ(x) = (1 / 2) log((h(x₂) sin x₀)²)` (`h ≠ 0`, `c > 0`). -/
theorem mgradient_sphericalConformalFactor_eq_neg_mul_vectorField {c : ℝ} (hc : 0 < c)
    {h : ℝ → ℝ} (hh_ne : ∀ t : ℝ, h t ≠ 0) (x : sphericalDomain) :
    let ρ : sphericalDomain → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * Real.log ((h (y.1 2) * Real.sin (y.1 0)) ^ 2)
    sphericalMetric.mgradient (sphericalConformalFactor c) x =
      -(sphericalConformalScalar h x * Real.exp (-2 * ρ x)) • sphericalVectorField h x := by
  intro ρ
  have hsq_pos : 0 < (h (x.1 2) * Real.sin (x.1 0)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (hh_ne _) (sin_coord0_ne_zero x))
  have hexp : Real.exp (-2 * ρ x) = ((h (x.1 2) * Real.sin (x.1 0)) ^ 2)⁻¹ := by
    rw [show -2 * ρ x = -Real.log ((h (x.1 2) * Real.sin (x.1 0)) ^ 2) by dsimp only [ρ]; ring,
      Real.exp_neg, Real.exp_log hsq_pos]
  rw [mgradient_sphericalConformalFactor hc x, sphericalVectorField_def,
    sphericalConformalScalar_def, hexp, smul_smul, Real.cot_eq_cos_div_sin]
  have hs0 := sin_coord0_ne_zero x
  have hhx := hh_ne (x.1 2)
  congr 1; field_simp

/-- Conformally deformed metric `g̃ = e^{2σ} g = c² (dx₀² / sin² x₀ + dx₁² + sin² x₁ dx₂²)` on
`sphericalDomain`. -/
def deformedSphericalMetric (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphericalDomain ↦ TangentSpace (𝓡 3) x) :=
  sphericalMetric.expRescale (sphericalConformalFactor c) (contMDiff_sphericalConformalFactor hc)

/-- Orthonormal frame `ẽ_i = (sin x₀ / c) e_i` for `deformedSphericalMetric c hc`. -/
def deformedSphericalFrame (c : ℝ) (i : Fin 3) (x : sphericalDomain) :
    TangentSpace (𝓡 3) x :=
  (Real.sin (x.1 0) / c) • sphericalFrame i x

private def deformedSphericalScale (c : ℝ) : Fin 3 → sphericalDomain → ℝ
  | 0 => fun x ↦ c / Real.sin (x.1 0)
  | 1 => fun _ ↦ c
  | 2 => fun x ↦ c * Real.sin (x.1 1)

private lemma contMDiff_deformedSphericalScale (c : ℝ) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (deformedSphericalScale c i) := by
  fin_cases i
  · exact contMDiff_const.mul
      ((Real.contDiff_sin.contMDiff.comp (contMDiff_coord 0)).inv₀ sin_coord0_ne_zero)
  · exact contMDiff_const
  · exact contMDiff_const.mul (Real.contDiff_sin.contMDiff.comp (contMDiff_coord 1))

private lemma deformedSphericalScale_ne_zero {c : ℝ} (hc : 0 < c) (i : Fin 3)
    (x : sphericalDomain) : deformedSphericalScale c i x ≠ 0 := by
  fin_cases i
  · exact div_ne_zero hc.ne' (sin_coord0_ne_zero x)
  · exact hc.ne'
  · exact mul_ne_zero hc.ne' (sin_coord1_ne_zero x)

private lemma deformedSphericalMetric_eq_openDiagonalRiemannianMetric {c : ℝ} (hc : 0 < c) :
    deformedSphericalMetric c hc =
      openDiagonalRiemannianMetric sphericalDomain (deformedSphericalScale c)
        (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) := by
  apply ContMDiffRiemannianMetric.ext
  intro x u w
  have hexp : Real.exp (2 * sphericalConformalFactor c x) = (c / Real.sin (x.1 0)) ^ 2 := by
    rw [sphericalConformalFactor,
      show 2 * Real.log (c / Real.sin (x.1 0)) =
        (2 : ℕ) * Real.log (c / Real.sin (x.1 0)) by ring,
      ← Real.log_pow, Real.exp_log (pow_pos (div_pos hc (sin_coord0_pos x)) 2)]
  simp only [deformedSphericalMetric, expRescale_inner, hexp, sphericalMetric_inner,
    openDiagonalRiemannianMetric_inner, Fin.sum_univ_three, deformedSphericalScale,
    sphericalScale_zero, sphericalScale_one, sphericalScale_two]
  have hs0 := sin_coord0_ne_zero x
  field_simp

/-- Explicit coordinate expression of the conformally deformed metric
`g̃ = c² (dx₀² / sin² x₀ + dx₁² + sin² x₁ dx₂²)` on `sphericalDomain`. -/
theorem deformedSphericalMetric_inner {c : ℝ} (hc : 0 < c) (x : sphericalDomain)
    (u w : TangentSpace (𝓡 3) x) :
    (deformedSphericalMetric c hc).inner x u w =
      c ^ 2 * ((Real.sin (x.1 0))⁻¹ ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 0 * (tangentSpaceCastModel (𝓡 3) x w) 0) +
        (tangentSpaceCastModel (𝓡 3) x u) 1 * (tangentSpaceCastModel (𝓡 3) x w) 1 +
        Real.sin (x.1 1) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 2 * (tangentSpaceCastModel (𝓡 3) x w) 2)) := by
  rw [deformedSphericalMetric_eq_openDiagonalRiemannianMetric hc,
    openDiagonalRiemannianMetric_inner, Fin.sum_univ_three]
  simp only [deformedSphericalScale, div_eq_mul_inv]
  ring

private lemma deformedSphericalFrame_eq_openDiagonalFrame {c : ℝ} (hc : 0 < c) (i : Fin 3)
    (x : sphericalDomain) :
    deformedSphericalFrame c i x =
      openDiagonalFrame sphericalDomain (deformedSphericalScale c) i x := by
  simp only [deformedSphericalFrame, sphericalFrame_def, openDiagonalFrame_def, ← map_smul,
    smul_smul]
  congr 1
  have hs0 := sin_coord0_ne_zero x
  have hs1 := sin_coord1_ne_zero x
  have hc0 := hc.ne'
  fin_cases i <;>
    simp [sphericalScale_zero, sphericalScale_one, sphericalScale_two, deformedSphericalScale] <;>
    field_simp

/-- Orthonormality of `deformedSphericalFrame c` under `deformedSphericalMetric c hc`. -/
theorem deformedSphericalMetric_inner_deformedSphericalFrame {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) (i j : Fin 3) :
    (deformedSphericalMetric c hc).inner x (deformedSphericalFrame c i x)
      (deformedSphericalFrame c j x) = if i = j then 1 else 0 := by
  rw [deformedSphericalMetric_eq_openDiagonalRiemannianMetric hc,
    deformedSphericalFrame_eq_openDiagonalFrame hc,
    deformedSphericalFrame_eq_openDiagonalFrame hc,
    openDiagonalRiemannianMetric_inner_openDiagonalFrame]

private lemma deformedSphericalMetric_leviCivitaConnection_frame {c : ℝ} (hc : 0 < c)
    (i j : Fin 3) (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c j) x
      (deformedSphericalFrame c i x) =
      (let _ : RiemannianBundle (fun y : sphericalDomain ↦ TangentSpace (𝓡 3) y) :=
        ⟨(openDiagonalRiemannianMetric sphericalDomain (deformedSphericalScale c)
          (contMDiff_deformedSphericalScale c)
          (deformedSphericalScale_ne_zero hc)).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection (𝓡 3) sphericalDomain
        (openDiagonalFrame sphericalDomain (deformedSphericalScale c) j) x
        (openDiagonalFrame sphericalDomain (deformedSphericalScale c) i x)) := by
  rw [deformedSphericalMetric_eq_openDiagonalRiemannianMetric hc,
    show deformedSphericalFrame c j =
      openDiagonalFrame sphericalDomain (deformedSphericalScale c) j from
      funext (deformedSphericalFrame_eq_openDiagonalFrame hc j),
    deformedSphericalFrame_eq_openDiagonalFrame hc i x,
    ContMDiffRiemannianMetric.leviCivitaConnection_def]

/-- Deformed covariant derivative `∇̃_{ẽ₀} ẽ₀ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_00 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 0) x
      (deformedSphericalFrame c 0 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_zero_zero sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale, openCoordPartial_div_sin_coord0]

/-- Deformed covariant derivative `∇̃_{ẽ₀} ẽ₁ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_01 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 1) x
      (deformedSphericalFrame c 0 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_one_zero sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale, openCoordPartial_div_sin_coord0]

/-- Deformed covariant derivative `∇̃_{ẽ₀} ẽ₂ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_02 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 2) x
      (deformedSphericalFrame c 0 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_two_zero sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale, openCoordPartial_div_sin_coord0]

/-- Deformed covariant derivative `∇̃_{ẽ₁} ẽ₀ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_10 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 0) x
      (deformedSphericalFrame c 1 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_zero_one sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale]

/-- Deformed covariant derivative `∇̃_{ẽ₁} ẽ₁ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_11 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 1) x
      (deformedSphericalFrame c 1 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_one_one sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale]

/-- Deformed covariant derivative `∇̃_{ẽ₁} ẽ₂ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_12 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 2) x
      (deformedSphericalFrame c 1 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_two_one sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale]

/-- Deformed covariant derivative `∇̃_{ẽ₂} ẽ₀ = 0` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_20 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 0) x
      (deformedSphericalFrame c 2 x) = 0 := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_zero_two sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x]
  simp [deformedSphericalScale, openCoordPartial_sin_coord1]

/-- Deformed covariant derivative `∇̃_{ẽ₂} ẽ₁ = (cot x₁ / c) • ẽ₂` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_21 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 1) x
      (deformedSphericalFrame c 2 x) =
      (Real.cot (x.1 1) / c) • deformedSphericalFrame c 2 x := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_one_two sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x,
    deformedSphericalFrame_eq_openDiagonalFrame hc 2 x]
  have hc0 := hc.ne'
  simp only [deformedSphericalScale, openCoordPartial_const_mul, openCoordPartial_sin_coord1,
    ↓reduceIte, Real.cot_eq_cos_div_sin]
  congr 1; field_simp

/-- Deformed covariant derivative `∇̃_{ẽ₂} ẽ₂ = -((cot x₁ / c) • ẽ₁)` on `sphericalDomain`. -/
theorem leviCivitaConnection_deformedSphericalFrame_22 {c : ℝ} (hc : 0 < c)
    (x : sphericalDomain) :
    (deformedSphericalMetric c hc).leviCivitaConnection (deformedSphericalFrame c 2) x
      (deformedSphericalFrame c 2 x) =
      -((Real.cot (x.1 1) / c) • deformedSphericalFrame c 1 x) := by
  rw [deformedSphericalMetric_leviCivitaConnection_frame hc,
    leviCivitaConnection_openDiagonalFrame_two_two sphericalDomain
      (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) x,
    deformedSphericalFrame_eq_openDiagonalFrame hc 1 x]
  have hc0 := hc.ne'
  simp only [deformedSphericalScale, openCoordPartial_const_mul, openCoordPartial_sin_coord1,
    zero_ne_one, ↓reduceIte, mul_zero, zero_div, zero_smul, neg_zero, zero_sub,
    Real.cot_eq_cos_div_sin]
  congr 2; field_simp

/-- Along every deformed orthonormal frame field `ẽ_i`, the deformed Levi-Civita connection
satisfies `∇̃_{ẽ_i} V = θ(ẽ_i) • V`. -/
theorem leviCivitaConnection_deformedSphericalFrame_sphericalVectorField {c : ℝ} (hc : 0 < c)
    {h : ℝ → ℝ} (hh_ne : ∀ t : ℝ, h t ≠ 0) {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) (i : Fin 3) :
    (deformedSphericalMetric c hc).leviCivitaConnection (sphericalVectorField h) x
      (deformedSphericalFrame c i x) =
      sphericalGeneratingForm h x (deformedSphericalFrame c i x) • sphericalVectorField h x := by
  have hV_eq : sphericalVectorField h =
      fun y : sphericalDomain ↦ (c * h (y.1 2)) •
        openDiagonalFrame sphericalDomain (deformedSphericalScale c) 0 y := by
    funext y
    rw [← deformedSphericalFrame_eq_openDiagonalFrame hc 0 y]
    simp only [sphericalVectorField_def, deformedSphericalFrame, smul_smul]
    congr 1
    have hc0 := hc.ne'
    field_simp
  rw [deformedSphericalMetric_eq_openDiagonalRiemannianMetric hc, hV_eq,
    deformedSphericalFrame_eq_openDiagonalFrame hc i x,
    ContMDiffRiemannianMetric.leviCivitaConnection_def]
  change (let _ : RiemannianBundle (fun y : sphericalDomain ↦ TangentSpace (𝓡 3) y) := _;
    CovariantDerivative.leviCivitaConnection (𝓡 3) sphericalDomain
      (fun y : sphericalDomain ↦ (c * h (y.1 2)) •
        openDiagonalFrame sphericalDomain (deformedSphericalScale c) 0 y) x
      (openDiagonalFrame sphericalDomain (deformedSphericalScale c) i x)) = _
  have hc_diff : MDiffAt (fun y : sphericalDomain ↦ c * h (y.1 2)) x :=
    (mdiffAt_h_coord2 hh).const_smul c
  rw [leviCivitaConnection_smul_openDiagonalFrame_zero sphericalDomain
    (contMDiff_deformedSphericalScale c) (deformedSphericalScale_ne_zero hc) hc_diff i]
  have hpart (j : Fin 3) :
      openCoordPartial sphericalDomain j (fun y : sphericalDomain ↦ c * h (y.1 2)) x =
        if j = 2 then c * deriv h (x.1 2) else 0 := by
    rw [openCoordPartial_const_mul, openCoordPartial_comp_coord_eq sphericalDomain hh]
    split_ifs <;> ring
  have hgen : sphericalGeneratingForm h x
      (openDiagonalFrame sphericalDomain (deformedSphericalScale c) i x) =
      if i = 2 then (deriv h (x.1 2) / h (x.1 2)) * (c * Real.sin (x.1 1))⁻¹ else 0 := by
    simp only [sphericalGeneratingForm_def, smul_apply, smul_eq_mul, mvfderiv_openDiagonalFrame,
      openCoordPartial_coord]
    fin_cases i <;> simp [deformedSphericalScale]
  rw [hgen]
  have hc0 := hc.ne'
  have hs0 := sin_coord0_ne_zero x
  have hs1 := sin_coord1_ne_zero x
  have hhx := hh_ne (x.1 2)
  fin_cases i
  · simp [hpart, deformedSphericalScale, openCoordPartial_div_sin_coord0]
  · simp [hpart, deformedSphericalScale]
  · simp [hpart, deformedSphericalScale, openCoordPartial_sin_coord1, smul_smul]
    congr 1; field_simp

/-- Under the conformal deformation `g̃ = e^{2σ} g` with `σ(x) = log(c / sin x₀)` (`c > 0`), the
vector field `V(x) = h(x₂) sin x₀ e₀` is **recurrent** with generating one-form
`θ = (h'(x₂) / h(x₂)) dx₂`. -/
theorem isRecurrentWith_deformedSphericalMetric {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh_ne : ∀ t : ℝ, h t ≠ 0)
    (hh_deriv : ∃ t : ℝ, deriv h t ≠ 0) :
    (deformedSphericalMetric c hc).IsRecurrentWith (sphericalGeneratingForm h)
      (sphericalVectorField h) := by
  have htf := isTorseFormingWith_sphericalVectorField_of_ne_zero hh hh_ne
  rw [isRecurrentWith_iff]
  refine ⟨htf.contMDiff, htf.contMDiff_form, fun x u ↦ ?_, ?_⟩
  · have hhx : DifferentiableAt ℝ h (x.1 2) := (hh.differentiable (by simp)) (x.1 2)
    rw [deformedSphericalMetric_eq_openDiagonalRiemannianMetric hc]
    refine DFunLike.congr_fun
      (clm_ext_openDiagonalFrame sphericalDomain (contMDiff_deformedSphericalScale c)
        (deformedSphericalScale_ne_zero hc)
        (L₁ := (openDiagonalRiemannianMetric sphericalDomain (deformedSphericalScale c)
          (contMDiff_deformedSphericalScale c)
          (deformedSphericalScale_ne_zero hc)).leviCivitaConnection
          (sphericalVectorField h) x)
        (L₂ := (sphericalGeneratingForm h x).smulRight (sphericalVectorField h x)) fun i ↦ ?_) u
    rw [← deformedSphericalMetric_eq_openDiagonalRiemannianMetric hc,
      ← deformedSphericalFrame_eq_openDiagonalFrame hc i x,
      leviCivitaConnection_deformedSphericalFrame_sphericalVectorField hc hh_ne hhx i,
      ContinuousLinearMap.smulRight_apply]
  · obtain ⟨t, ht⟩ := hh_deriv
    intro hθ0
    let p₀ : EuclideanSpace ℝ (Fin 3) :=
      (Real.pi / 2) • EuclideanSpace.single 0 1 + (Real.pi / 2) • EuclideanSpace.single 1 1 +
        t • EuclideanSpace.single 2 1
    have hp₀ : p₀ ∈ sphericalDomain := by
      change 0 < p₀ 0 ∧ p₀ 0 < Real.pi ∧ 0 < p₀ 1 ∧ p₀ 1 < Real.pi
      simp [p₀, Real.pi_pos, half_lt_self Real.pi_pos]
    let x₀ : sphericalDomain := ⟨p₀, hp₀⟩
    have h2 := congrArg
      (fun θ : Π x : sphericalDomain, TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦
        θ x₀ (sphericalFrame 2 x₀)) hθ0
    rw [sphericalGeneratingForm_apply_sphericalFrame] at h2
    simp only [↓reduceIte, Pi.zero_apply, zero_apply] at h2
    have hx₀2 : x₀.1 2 = t := by simp [x₀, p₀]
    have hne : (deriv h (x₀.1 2) / h (x₀.1 2)) *
        (Real.sin (x₀.1 0) * Real.sin (x₀.1 1))⁻¹ ≠ 0 :=
      mul_ne_zero (div_ne_zero (hx₀2 ▸ ht) (hh_ne _))
        (inv_ne_zero (mul_ne_zero (sin_coord0_ne_zero x₀) (sin_coord1_ne_zero x₀)))
    exact hne h2

/-- Existential recurrence of `sphericalVectorField h` under `deformedSphericalMetric c hc`. -/
theorem isRecurrent_deformedSphericalMetric {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh_ne : ∀ t : ℝ, h t ≠ 0)
    (hh_deriv : ∃ t : ℝ, deriv h t ≠ 0) :
    (deformedSphericalMetric c hc).IsRecurrent (sphericalVectorField h) := by
  rw [isRecurrent_iff]
  exact ⟨_, isRecurrentWith_deformedSphericalMetric hc hh hh_ne hh_deriv⟩

/-- Concrete non-vacuity witness for Example 2.2 of `arXiv:2602.00112v1` with `h = Real.exp` and
`c = 1`: `sphericalVectorField Real.exp` is proper torse-forming on `(sphericalDomain,
sphericalMetric)` and recurrent on `(sphericalDomain, deformedSphericalMetric 1 zero_lt_one)`. -/
theorem sphericalExample_exp_witness :
    sphericalMetric.IsProperTorseFormingWith (sphericalConformalScalar Real.exp)
      (sphericalGeneratingForm Real.exp) (sphericalVectorField Real.exp) ∧
    (deformedSphericalMetric 1 zero_lt_one).IsRecurrentWith (sphericalGeneratingForm Real.exp)
      (sphericalVectorField Real.exp) :=
  ⟨isProperTorseFormingWith_sphericalVectorField_of_ne_zero Real.contDiff_exp Real.exp_ne_zero
      ⟨Set.univ, isOpen_univ, dense_univ, fun t _ ↦ by
        rw [Real.deriv_exp]
        exact Real.exp_ne_zero t⟩,
    isRecurrentWith_deformedSphericalMetric zero_lt_one Real.contDiff_exp Real.exp_ne_zero
      ⟨0, by
        rw [Real.deriv_exp]
        exact Real.exp_ne_zero 0⟩⟩

end Papers.arxiv_2602_00112
