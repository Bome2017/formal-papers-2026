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

/-!
# Hyperspherical Coordinate Example on the Round Unit 3-Sphere

This module formalizes the first part of Example 2.2 of Beldjilali Gherici, Bayour Benaoumeur, and
Bouzir Habib, *Torse-forming vector field with certain deformations* (`arXiv:2602.00112v1`), under
standard Lean axioms. (The conformal deformation `g̃ = e^{2σ} g` and recurrence of `V` are
formalized in `Papers.arxiv_2602_00112.SphericalConformalExample`.)

In hyperspherical coordinates `(x₀, x₁, x₂) ∈ (0, π) × (0, π) × ℝ` on the unit 3-sphere `S³`, the
round metric `g = dx₀² + sin² x₀ (dx₁² + sin² x₁ dx₂²)`—which coincides with the pullback of the
Euclidean metric on `ℝ⁴` along the unit-sphere parametrisation—admits the orthonormal frame
`(e₀, e₁, e₂) = (∂_{x₀}, (sin x₀)⁻¹ ∂_{x₁}, (sin x₀ sin x₁)⁻¹ ∂_{x₂})`. For a smooth
nowhere-vanishing function `h : ℝ → ℝ`, the vector field `V = h(x₂) sin x₀ e₀` is proper
torse-forming with conformal scalar `f = h(x₂) cos x₀` and generating one-form
`θ = (h'(x₂) / h(x₂)) dx₂`.

## Main declarations

- `Papers.arxiv_2602_00112.sphericalDomain`, `nonempty_sphericalDomain`,
  `sphericalParametrisation`, `sphericalParametrisation_norm_sq`: coordinate domain
  `(0, π) × (0, π) × ℝ` and embedding into `S³ ⊂ ℝ⁴`.
- `Papers.arxiv_2602_00112.sphericalScale`, `sphericalScale_zero`, `sphericalScale_one`,
  `sphericalScale_two`, `sphericalMetric`, `sphericalFrame`, `sphericalFrame_def`,
  `sphericalMetric_inner_sphericalFrame`, `sphericalMetric_inner_eq_pullback`: round metric,
  orthonormal frame, orthonormality, and pullback identity from `sphericalParametrisation`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_sphericalFrame_00` .. `_22`: all nine
  orthonormal-frame covariant derivatives of the round metric.
- `Papers.arxiv_2602_00112.sphericalVectorField`, `sphericalVectorField_def`,
  `sphericalConformalScalar`, `sphericalConformalScalar_def`, `sphericalGeneratingForm`,
  `sphericalGeneratingForm_def`, `sphericalMetric_inner_sphericalVectorField_self`,
  `leviCivitaConnection_sphericalVectorField_0` .. `_2`,
  `isTorseFormingWith_sphericalVectorField_of_ne_zero`, `isTorseFormingWith_sphericalVectorField`,
  `isProperTorseFormingWith_sphericalVectorField_of_ne_zero`,
  `isProperTorseFormingWith_sphericalVectorField`, `isProperTorseForming_sphericalVectorField`:
  proper torse-forming structure of `V = h(x₂) sin x₀ e₀`.

## Source correspondence

- `TorseForming_Deformation.tex` (`arXiv:2602.00112v1`),
  Example 2.2:
  - Hyperspherical parametrisation: `sphericalDomain`,
    `sphericalParametrisation`, `sphericalParametrisation_norm_sq`,
    `sphericalMetric_inner_eq_pullback`.
  - Round metric, orthonormal frame, and Levi-Civita connection coefficients: `sphericalMetric`,
    `sphericalFrame`, `sphericalMetric_inner_sphericalFrame`,
    `leviCivitaConnection_sphericalFrame_00` .. `_22`.
  - Covariant derivatives of `V` and proper torse-forming property:
    `sphericalVectorField`, `leviCivitaConnection_sphericalVectorField_0` .. `_2`,
    `isProperTorseFormingWith_sphericalVectorField`.

## Formalization notes

- In Example 2.2 of `arXiv:2602.00112v1`, the coordinate domain is written with closed endpoints
  `0 ≤ x₁, x₂ ≤ π` and unconstrained parameters `h(x₃)` and `c ∈ ℝ`. At the boundary values
  `x₁ ∈ {0, π}` or `x₂ ∈ {0, π}`, `sin x₁` or `sin x₂` vanishes so the coordinate chart and frame
  `(e₁, e₂, e₃)` degenerate; similarly `h(x₃) ≠ 0` (in particular `h(x₃) > 0`) and `c > 0` ensure
  that `θ = (h' / h) dx₃` and `σ = log(c / sin x₁)` are smooth and well-defined. We work on the
  regular open coordinate chart `0 < x₀ < π, 0 < x₁ < π` with `h ≠ 0` (and `h > 0`).
- In display `\label{parametrisationS3}`, both the four ambient Cartesian coordinates
  `(x₁, x₂, x₃, x₄)` on `ℝ⁴` and the three hyperspherical angles `(x₁, x₂, x₃)` are denoted by
  the same letter `x`; we distinguish the three angles `(x.1 0, x.1 1, x.1 2)` from the four
  ambient coordinates `Fin 4 → ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

/-! ### 1. Hyperspherical Coordinate Domain and Round Metric on the 3-Sphere -/

/-- Open coordinate chart `(0, π) × (0, π) × ℝ` inside `EuclideanSpace ℝ (Fin 3)` for
hyperspherical coordinates on the unit `3`-sphere. -/
@[expose] def sphericalDomain : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | 0 < x 0 ∧ x 0 < Real.pi ∧ 0 < x 1 ∧ x 1 < Real.pi},
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).inter
      ((isOpen_lt
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
        continuous_const).inter
        ((isOpen_lt continuous_const
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).inter
          (isOpen_lt
            (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
            continuous_const)))⟩

/-- `sphericalDomain` is nonempty (inhabited by `(π / 2, π / 2, 0)`). -/
theorem nonempty_sphericalDomain :
    (sphericalDomain : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
  let p₀ : EuclideanSpace ℝ (Fin 3) :=
    (Real.pi / 2) • EuclideanSpace.single 0 1 + (Real.pi / 2) • EuclideanSpace.single 1 1
  refine ⟨p₀, ?_⟩
  change 0 < p₀ 0 ∧ p₀ 0 < Real.pi ∧ 0 < p₀ 1 ∧ p₀ 1 < Real.pi
  simp [p₀, Real.pi_pos, half_lt_self Real.pi_pos]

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

private lemma mdiffAt_cos_coord (i : Fin 3) (x : sphericalDomain) :
    MDiffAt (fun y : sphericalDomain ↦ Real.cos (y.1 i)) x :=
  Real.differentiableAt_cos.mdifferentiableAt.comp x (mdiffAt_coord i x)

private lemma openCoordPartial_sin_coord (j i : Fin 3) (x : sphericalDomain) :
    openCoordPartial sphericalDomain i (fun y : sphericalDomain ↦ Real.sin (y.1 j)) x =
      if i = j then Real.cos (x.1 j) else 0 := by
  rw [openCoordPartial_comp_coord_eq sphericalDomain Real.differentiableAt_sin, Real.deriv_sin]

private lemma openCoordPartial_cos_coord (j i : Fin 3) (x : sphericalDomain) :
    openCoordPartial sphericalDomain i (fun y : sphericalDomain ↦ Real.cos (y.1 j)) x =
      if i = j then -Real.sin (x.1 j) else 0 := by
  rw [openCoordPartial_comp_coord_eq sphericalDomain Real.differentiableAt_cos, Real.deriv_cos]

private lemma openCoordPartial_sin_mul_sin (i : Fin 3) (x : sphericalDomain) :
    openCoordPartial sphericalDomain i
        (fun y : sphericalDomain ↦ Real.sin (y.1 0) * Real.sin (y.1 1)) x =
      (if i = 0 then Real.cos (x.1 0) else 0) * Real.sin (x.1 1) +
        Real.sin (x.1 0) * (if i = 1 then Real.cos (x.1 1) else 0) := by
  rw [openCoordPartial_mul sphericalDomain (mdiffAt_sin_coord 0 x) (mdiffAt_sin_coord 1 x),
    openCoordPartial_sin_coord 0, openCoordPartial_sin_coord 1]

/-- Hyperspherical parametrisation `(cos x₀, sin x₀ cos x₁, sin x₀ sin x₁ cos x₂,
sin x₀ sin x₁ sin x₂)` mapping `sphericalDomain` into `ℝ⁴`. -/
@[expose] def sphericalParametrisation (x : sphericalDomain) : Fin 4 → ℝ
  | 0 => Real.cos (x.1 0)
  | 1 => Real.sin (x.1 0) * Real.cos (x.1 1)
  | 2 => Real.sin (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2)
  | 3 => Real.sin (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2)

/-- The image of `sphericalParametrisation` lies on the unit sphere `S³ ⊂ ℝ⁴`. -/
theorem sphericalParametrisation_norm_sq (x : sphericalDomain) :
    ∑ i : Fin 4, (sphericalParametrisation x i) ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simp only [sphericalParametrisation]
  calc Real.cos (x.1 0) ^ 2 + (Real.sin (x.1 0) * Real.cos (x.1 1)) ^ 2 +
        (Real.sin (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2)) ^ 2 +
        (Real.sin (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2)) ^ 2
      = Real.cos (x.1 0) ^ 2 + Real.sin (x.1 0) ^ 2 *
          (Real.cos (x.1 1) ^ 2 + Real.sin (x.1 1) ^ 2 *
            (Real.cos (x.1 2) ^ 2 + Real.sin (x.1 2) ^ 2)) := by ring
    _ = 1 := by simp [Real.cos_sq_add_sin_sq]

/-- Diagonal scale functions `(1, sin x₀, sin x₀ sin x₁)` of the round metric on `S³`. -/
@[expose] def sphericalScale : Fin 3 → sphericalDomain → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun x ↦ Real.sin (x.1 0)
  | 2 => fun x ↦ Real.sin (x.1 0) * Real.sin (x.1 1)

/-- Zeroth scale function `sphericalScale 0 x = 1`. -/
theorem sphericalScale_zero (x : sphericalDomain) : sphericalScale 0 x = 1 := rfl

/-- First scale function `sphericalScale 1 x = sin x₀`. -/
theorem sphericalScale_one (x : sphericalDomain) :
    sphericalScale 1 x = Real.sin (x.1 0) := rfl

/-- Second scale function `sphericalScale 2 x = sin x₀ sin x₁`. -/
theorem sphericalScale_two (x : sphericalDomain) :
    sphericalScale 2 x = Real.sin (x.1 0) * Real.sin (x.1 1) := rfl

private lemma contMDiff_sphericalScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (sphericalScale i) := by
  fin_cases i
  · exact contMDiff_const
  · exact Real.contDiff_sin.contMDiff.comp (contMDiff_coord 0)
  · exact (Real.contDiff_sin.contMDiff.comp (contMDiff_coord 0)).mul
      (Real.contDiff_sin.contMDiff.comp (contMDiff_coord 1))

private lemma sphericalScale_ne_zero (i : Fin 3) (x : sphericalDomain) :
    sphericalScale i x ≠ 0 := by
  fin_cases i
  · simp [sphericalScale]
  · exact sin_coord0_ne_zero x
  · exact mul_ne_zero (sin_coord0_ne_zero x) (sin_coord1_ne_zero x)

/-- Round Riemannian metric `g = dx₀² + sin² x₀ (dx₁² + sin² x₁ dx₂²)` on `sphericalDomain`. -/
def sphericalMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphericalDomain ↦ TangentSpace (𝓡 3) x) :=
  openDiagonalRiemannianMetric sphericalDomain sphericalScale
    contMDiff_sphericalScale sphericalScale_ne_zero

/-- Coordinate expansion of the inner product for `sphericalMetric`. -/
theorem sphericalMetric_inner (x : sphericalDomain) (u w : TangentSpace (𝓡 3) x) :
    sphericalMetric.inner x u w =
      ∑ i : Fin 3, (sphericalScale i x) ^ 2 *
        ((tangentSpaceCastModel (𝓡 3) x u) i * (tangentSpaceCastModel (𝓡 3) x w) i) :=
  openDiagonalRiemannianMetric_inner _ _ _ _ x u w

/-- Orthonormal frame `(e₀, e₁, e₂) = (∂_{x₀}, (sin x₀)⁻¹ ∂_{x₁}, (sin x₀ sin x₁)⁻¹ ∂_{x₂})`
for `sphericalMetric`. -/
@[expose] def sphericalFrame (i : Fin 3) (x : sphericalDomain) : TangentSpace (𝓡 3) x :=
  openDiagonalFrame sphericalDomain sphericalScale i x

/-- Unfolding identity for `sphericalFrame`. -/
theorem sphericalFrame_def (i : Fin 3) (x : sphericalDomain) :
    sphericalFrame i x = openDiagonalFrame sphericalDomain sphericalScale i x := by rfl

/-- Orthonormal expansion of the Riemannian gradient of `φ` with respect to `sphericalMetric`. -/
theorem sphericalMetric_mgradient (φ : sphericalDomain → ℝ) (x : sphericalDomain) :
    sphericalMetric.mgradient φ x =
      ∑ i : Fin 3,
        (openCoordPartial sphericalDomain i φ x / sphericalScale i x) • sphericalFrame i x := by
  dsimp only [sphericalMetric]
  rw [ContMDiffRiemannianMetric.mgradient_def]
  exact mgradient_openDiagonalRiemannianMetric sphericalDomain contMDiff_sphericalScale
    sphericalScale_ne_zero φ x

/-- Orthonormality of `sphericalFrame` under `sphericalMetric`. -/
theorem sphericalMetric_inner_sphericalFrame (x : sphericalDomain) (i j : Fin 3) :
    sphericalMetric.inner x (sphericalFrame i x) (sphericalFrame j x) = if i = j then 1 else 0 :=
  openDiagonalRiemannianMetric_inner_openDiagonalFrame sphericalDomain sphericalScale
    contMDiff_sphericalScale sphericalScale_ne_zero x i j

private lemma mvfderiv_sphericalParametrisation_frame (x : sphericalDomain) (i : Fin 3)
    (k : Fin 4) :
    mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
        (sphericalFrame i x) =
      match k, i with
      | 0, 0 => -Real.sin (x.1 0)
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => Real.cos (x.1 0) * Real.cos (x.1 1)
      | 1, 1 => -Real.sin (x.1 1)
      | 1, 2 => 0
      | 2, 0 => Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2)
      | 2, 1 => Real.cos (x.1 1) * Real.cos (x.1 2)
      | 2, 2 => -Real.sin (x.1 2)
      | 3, 0 => Real.cos (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2)
      | 3, 1 => Real.cos (x.1 1) * Real.sin (x.1 2)
      | 3, 2 => Real.cos (x.1 2) := by
  rw [sphericalFrame_def, mvfderiv_openDiagonalFrame]
  have hs0 := sin_coord0_ne_zero x
  have hs1 := sin_coord1_ne_zero x
  have h12 : MDiffAt (fun y : sphericalDomain ↦ Real.sin (y.1 0) * Real.sin (y.1 1)) x :=
    (mdiffAt_sin_coord 0 x).mul (mdiffAt_sin_coord 1 x)
  fin_cases k <;> fin_cases i <;>
    simp [sphericalParametrisation, sphericalScale, openCoordPartial_cos_coord,
      openCoordPartial_sin_coord, openCoordPartial_mul, mdiffAt_sin_coord, mdiffAt_cos_coord,
      h12] <;>
    field_simp

private lemma pullback_sphericalFrame (x : sphericalDomain) (i j : Fin 3) :
    ∑ k : Fin 4,
      mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
        (sphericalFrame i x) *
      mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
        (sphericalFrame j x) =
      if i = j then 1 else 0 := by
  rw [Fin.sum_univ_four]
  simp only [mvfderiv_sphericalParametrisation_frame]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ↓reduceIte, zero_ne_one, one_ne_zero,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · calc (-Real.sin (x.1 0)) * (-Real.sin (x.1 0)) +
          Real.cos (x.1 0) * Real.cos (x.1 1) * (Real.cos (x.1 0) * Real.cos (x.1 1)) +
          Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2) *
            (Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2)) +
          Real.cos (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2) *
            (Real.cos (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2))
        = Real.sin (x.1 0) ^ 2 + Real.cos (x.1 0) ^ 2 *
            (Real.cos (x.1 1) ^ 2 + Real.sin (x.1 1) ^ 2 *
              (Real.cos (x.1 2) ^ 2 + Real.sin (x.1 2) ^ 2)) := by ring
      _ = 1 := by simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
  · calc (-Real.sin (x.1 0)) * 0 +
          Real.cos (x.1 0) * Real.cos (x.1 1) * (-Real.sin (x.1 1)) +
          Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2) *
            (Real.cos (x.1 1) * Real.cos (x.1 2)) +
          Real.cos (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2) *
            (Real.cos (x.1 1) * Real.sin (x.1 2))
        = Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 1) *
            (Real.cos (x.1 2) ^ 2 + Real.sin (x.1 2) ^ 2 - 1) := by ring
      _ = 0 := by simp [Real.cos_sq_add_sin_sq]
  · ring
  · calc 0 * (-Real.sin (x.1 0)) +
          (-Real.sin (x.1 1)) * (Real.cos (x.1 0) * Real.cos (x.1 1)) +
          Real.cos (x.1 1) * Real.cos (x.1 2) *
            (Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 2)) +
          Real.cos (x.1 1) * Real.sin (x.1 2) *
            (Real.cos (x.1 0) * Real.sin (x.1 1) * Real.sin (x.1 2))
        = Real.cos (x.1 0) * Real.sin (x.1 1) * Real.cos (x.1 1) *
            (Real.cos (x.1 2) ^ 2 + Real.sin (x.1 2) ^ 2 - 1) := by ring
      _ = 0 := by simp [Real.cos_sq_add_sin_sq]
  · calc 0 * 0 + (-Real.sin (x.1 1)) * (-Real.sin (x.1 1)) +
          Real.cos (x.1 1) * Real.cos (x.1 2) * (Real.cos (x.1 1) * Real.cos (x.1 2)) +
          Real.cos (x.1 1) * Real.sin (x.1 2) * (Real.cos (x.1 1) * Real.sin (x.1 2))
        = Real.sin (x.1 1) ^ 2 + Real.cos (x.1 1) ^ 2 *
            (Real.cos (x.1 2) ^ 2 + Real.sin (x.1 2) ^ 2) := by ring
      _ = 1 := by simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
  · ring
  · ring
  · ring
  · calc 0 * 0 + 0 * 0 + (-Real.sin (x.1 2)) * (-Real.sin (x.1 2)) +
          Real.cos (x.1 2) * Real.cos (x.1 2)
        = Real.sin (x.1 2) ^ 2 + Real.cos (x.1 2) ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq _

/-- `sphericalMetric` is the pullback of the ambient Euclidean metric on `ℝ⁴` along
`sphericalParametrisation`. -/
theorem sphericalMetric_inner_eq_pullback (x : sphericalDomain) (u w : TangentSpace (𝓡 3) x) :
    ∑ k : Fin 4,
      mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x u *
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x w =
      sphericalMetric.inner x u w := by
  have hframe (i j : Fin 3) :
      ∑ k : Fin 4,
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
          (sphericalFrame i x) *
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
          (sphericalFrame j x) =
        sphericalMetric.inner x (sphericalFrame i x) (sphericalFrame j x) :=
    (pullback_sphericalFrame x i j).trans (sphericalMetric_inner_sphericalFrame x i j).symm
  have hleft (i : Fin 3) (v : TangentSpace (𝓡 3) x) :
      ∑ k : Fin 4,
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
          (sphericalFrame i x) *
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x v =
        sphericalMetric.inner x (sphericalFrame i x) v := by
    refine DFunLike.congr_fun
      (clm_ext_openDiagonalFrame sphericalDomain contMDiff_sphericalScale sphericalScale_ne_zero
        (L₁ := ∑ k : Fin 4,
          (mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x
            (sphericalFrame i x)) •
            mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x)
        (L₂ := sphericalMetric.inner x (sphericalFrame i x)) fun j ↦ ?_) v
    simp only [sum_apply, smul_apply, smul_eq_mul, ← sphericalFrame_def]
    exact hframe i j
  have hright :
      ∑ k : Fin 4,
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x w *
        mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x u =
        sphericalMetric.inner x w u := by
    refine DFunLike.congr_fun
      (clm_ext_openDiagonalFrame sphericalDomain contMDiff_sphericalScale sphericalScale_ne_zero
        (L₁ := ∑ k : Fin 4,
          (mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x w) •
            mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ sphericalParametrisation y k) x)
        (L₂ := sphericalMetric.inner x w) fun i ↦ ?_) u
    simp only [sum_apply, smul_apply, smul_eq_mul, ← sphericalFrame_def]
    rw [sphericalMetric.symm x w (sphericalFrame i x), ← hleft i w]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [sphericalMetric.symm x u w, ← hright]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-! ### 2. Levi-Civita Connection of the Round Metric in the Orthonormal Frame -/

private lemma sphericalMetric_leviCivitaConnection_frame (i j : Fin 3) (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame j) x (sphericalFrame i x) =
      (let _ : RiemannianBundle (fun y : sphericalDomain ↦ TangentSpace (𝓡 3) y) :=
        ⟨(openDiagonalRiemannianMetric sphericalDomain sphericalScale
          contMDiff_sphericalScale sphericalScale_ne_zero).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection (𝓡 3) sphericalDomain
        (openDiagonalFrame sphericalDomain sphericalScale j) x
        (openDiagonalFrame sphericalDomain sphericalScale i x)) := by
  dsimp only [sphericalMetric]
  rw [ContMDiffRiemannianMetric.leviCivitaConnection_def]
  rfl

/-- Covariant derivative `∇_{e₀} e₀ = 0` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_00 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 0) x (sphericalFrame 0 x) = 0 := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_zero_zero sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  simp [sphericalScale]

/-- Covariant derivative `∇_{e₀} e₁ = 0` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_01 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 1) x (sphericalFrame 0 x) = 0 := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_one_zero sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  simp [sphericalScale]

/-- Covariant derivative `∇_{e₀} e₂ = 0` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_02 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 2) x (sphericalFrame 0 x) = 0 := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_two_zero sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  simp [sphericalScale]

/-- Covariant derivative `∇_{e₁} e₀ = cot x₀ • e₁` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_10 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 0) x (sphericalFrame 1 x) =
      Real.cot (x.1 0) • sphericalFrame 1 x := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_zero_one sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  simp [sphericalScale, openCoordPartial_sin_coord 0, Real.cot_eq_cos_div_sin, sphericalFrame]

/-- Covariant derivative `∇_{e₁} e₁ = -cot x₀ • e₀` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_11 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 1) x (sphericalFrame 1 x) =
      -(Real.cot (x.1 0) • sphericalFrame 0 x) := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_one_one sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  simp [sphericalScale, openCoordPartial_sin_coord 0, Real.cot_eq_cos_div_sin, sphericalFrame]

/-- Covariant derivative `∇_{e₁} e₂ = 0` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_12 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 2) x (sphericalFrame 1 x) = 0 := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_two_one sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  simp [sphericalScale, openCoordPartial_sin_coord 0]

/-- Covariant derivative `∇_{e₂} e₀ = cot x₀ • e₂` for the round metric on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_20 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 0) x (sphericalFrame 2 x) =
      Real.cot (x.1 0) • sphericalFrame 2 x := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_zero_two sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  have hs1 := sin_coord1_ne_zero x
  simp only [sphericalScale, openCoordPartial_sin_mul_sin, ↓reduceIte, zero_ne_one, mul_zero,
    add_zero, mul_one, sphericalFrame, Real.cot_eq_cos_div_sin]
  congr 1; field_simp

/-- Covariant derivative `∇_{e₂} e₁ = (cot x₁ / sin x₀) • e₂` on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_21 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 1) x (sphericalFrame 2 x) =
      (Real.cot (x.1 1) / Real.sin (x.1 0)) • sphericalFrame 2 x := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_one_two sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  have hs0 := sin_coord0_ne_zero x
  simp only [sphericalScale, openCoordPartial_sin_mul_sin, one_ne_zero, ↓reduceIte, zero_mul,
    zero_add, sphericalFrame, Real.cot_eq_cos_div_sin]
  congr 1; field_simp

/-- Covariant derivative `∇_{e₂} e₂ = -cot x₀ • e₀ - (cot x₁ / sin x₀) • e₁` on
`sphericalDomain`. -/
theorem leviCivitaConnection_sphericalFrame_22 (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalFrame 2) x (sphericalFrame 2 x) =
      -(Real.cot (x.1 0) • sphericalFrame 0 x) -
        (Real.cot (x.1 1) / Real.sin (x.1 0)) • sphericalFrame 1 x := by
  rw [sphericalMetric_leviCivitaConnection_frame,
    leviCivitaConnection_openDiagonalFrame_two_two sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero x]
  have hs0 := sin_coord0_ne_zero x
  have hs1 := sin_coord1_ne_zero x
  simp only [sphericalScale, openCoordPartial_sin_mul_sin, ↓reduceIte, zero_ne_one, one_ne_zero,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, sphericalFrame, Real.cot_eq_cos_div_sin]
  congr 1
  · congr 2; field_simp
  · congr 1; field_simp

/-! ### 3. Proper Torse-Forming Vector Field on the Round 3-Sphere -/

/-- The vector field `V(x) = h(x₂) sin(x₀) e₀(x)` on `sphericalDomain`. -/
@[expose] def sphericalVectorField (h : ℝ → ℝ) (x : sphericalDomain) : TangentSpace (𝓡 3) x :=
  (h (x.1 2) * Real.sin (x.1 0)) • sphericalFrame 0 x

/-- Pointwise formula for `sphericalVectorField`. -/
theorem sphericalVectorField_def (h : ℝ → ℝ) (x : sphericalDomain) :
    sphericalVectorField h x = (h (x.1 2) * Real.sin (x.1 0)) • sphericalFrame 0 x := rfl

/-- Squared norm `g(V, V) = (h(x₂) sin x₀)²` of `sphericalVectorField h` under `sphericalMetric`. -/
theorem sphericalMetric_inner_sphericalVectorField_self (h : ℝ → ℝ) (x : sphericalDomain) :
    sphericalMetric.inner x (sphericalVectorField h x) (sphericalVectorField h x) =
      (h (x.1 2) * Real.sin (x.1 0)) ^ 2 := by
  simp only [sphericalVectorField, sphericalFrame_def, map_smul, smul_apply, smul_eq_mul,
    sphericalMetric, openDiagonalRiemannianMetric_inner_openDiagonalFrame, ↓reduceIte]
  ring

private lemma mdiffAt_h_coord2 {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) :
    MDiffAt (fun y : sphericalDomain ↦ h (y.1 2)) x :=
  hh.mdifferentiableAt.comp x (mdiffAt_coord 2 x)

private lemma mdiffAt_sphericalCoeff {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) :
    MDiffAt (fun y : sphericalDomain ↦ h (y.1 2) * Real.sin (y.1 0)) x :=
  (mdiffAt_h_coord2 hh).mul (mdiffAt_sin_coord 0 x)

private lemma openCoordPartial_sphericalCoeff {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) (i : Fin 3) :
    openCoordPartial sphericalDomain i (fun y : sphericalDomain ↦ h (y.1 2) * Real.sin (y.1 0)) x =
      (if i = 2 then deriv h (x.1 2) else 0) * Real.sin (x.1 0) +
        h (x.1 2) * (if i = 0 then Real.cos (x.1 0) else 0) := by
  rw [openCoordPartial_mul sphericalDomain (mdiffAt_h_coord2 hh) (mdiffAt_sin_coord 0 x),
    openCoordPartial_comp_coord_eq sphericalDomain hh, openCoordPartial_sin_coord 0]

private lemma sphericalMetric_leviCivitaConnection_vectorField (h : ℝ → ℝ) (i : Fin 3)
    (x : sphericalDomain) :
    sphericalMetric.leviCivitaConnection (sphericalVectorField h) x (sphericalFrame i x) =
      (let _ : RiemannianBundle (fun y : sphericalDomain ↦ TangentSpace (𝓡 3) y) :=
        ⟨(openDiagonalRiemannianMetric sphericalDomain sphericalScale
          contMDiff_sphericalScale sphericalScale_ne_zero).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection (𝓡 3) sphericalDomain
        (fun y : sphericalDomain ↦ (h (y.1 2) * Real.sin (y.1 0)) •
          openDiagonalFrame sphericalDomain sphericalScale 0 y) x
        (openDiagonalFrame sphericalDomain sphericalScale i x)) := by
  dsimp only [sphericalMetric]
  rw [ContMDiffRiemannianMetric.leviCivitaConnection_def]
  rfl

/-- Covariant derivative `∇_{e₀} V = h(x₂) cos x₀ • e₀` on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalVectorField_0 {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) :
    sphericalMetric.leviCivitaConnection (sphericalVectorField h) x (sphericalFrame 0 x) =
      (h (x.1 2) * Real.cos (x.1 0)) • sphericalFrame 0 x := by
  rw [sphericalMetric_leviCivitaConnection_vectorField,
    leviCivitaConnection_smul_openDiagonalFrame_zero sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero (mdiffAt_sphericalCoeff hh) 0]
  simp [openCoordPartial_sphericalCoeff hh, sphericalScale, sphericalFrame]

/-- Covariant derivative `∇_{e₁} V = h(x₂) cos x₀ • e₁` on `sphericalDomain`. -/
theorem leviCivitaConnection_sphericalVectorField_1 {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) :
    sphericalMetric.leviCivitaConnection (sphericalVectorField h) x (sphericalFrame 1 x) =
      (h (x.1 2) * Real.cos (x.1 0)) • sphericalFrame 1 x := by
  rw [sphericalMetric_leviCivitaConnection_vectorField,
    leviCivitaConnection_smul_openDiagonalFrame_zero sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero (mdiffAt_sphericalCoeff hh) 1]
  have hs0 := sin_coord0_ne_zero x
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, openCoordPartial_sphericalCoeff hh,
    show (1 : Fin 3) ≠ 2 by decide, zero_mul, mul_zero, zero_add, zero_div, zero_smul,
    sphericalScale, openCoordPartial_sin_coord 0, mul_one, sphericalFrame]
  congr 1; field_simp

/-- Covariant derivative `∇_{e₂} V = (h'(x₂) / sin x₁) • e₀ + h(x₂) cos x₀ • e₂` on
`sphericalDomain`. -/
theorem leviCivitaConnection_sphericalVectorField_2 {h : ℝ → ℝ} {x : sphericalDomain}
    (hh : DifferentiableAt ℝ h (x.1 2)) :
    sphericalMetric.leviCivitaConnection (sphericalVectorField h) x (sphericalFrame 2 x) =
      (deriv h (x.1 2) / Real.sin (x.1 1)) • sphericalFrame 0 x +
        (h (x.1 2) * Real.cos (x.1 0)) • sphericalFrame 2 x := by
  rw [sphericalMetric_leviCivitaConnection_vectorField,
    leviCivitaConnection_smul_openDiagonalFrame_zero sphericalDomain
      contMDiff_sphericalScale sphericalScale_ne_zero (mdiffAt_sphericalCoeff hh) 2]
  have hs0 := sin_coord0_ne_zero x
  have hs1 := sin_coord1_ne_zero x
  simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, openCoordPartial_sphericalCoeff hh,
    mul_zero, add_zero, sphericalScale, openCoordPartial_sin_mul_sin, zero_ne_one,
    mul_one, sphericalFrame]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

/-- Conformal scalar `f(x) = h(x₂) cos(x₀)` associated with `sphericalVectorField h`. -/
@[expose] def sphericalConformalScalar (h : ℝ → ℝ) (x : sphericalDomain) : ℝ :=
  h (x.1 2) * Real.cos (x.1 0)

/-- Pointwise formula for `sphericalConformalScalar`. -/
theorem sphericalConformalScalar_def (h : ℝ → ℝ) (x : sphericalDomain) :
    sphericalConformalScalar h x = h (x.1 2) * Real.cos (x.1 0) := rfl

/-- Generating one-form `θ_x = (h'(x₂) / h(x₂)) dx₂` associated with `sphericalVectorField h`. -/
@[expose] def sphericalGeneratingForm (h : ℝ → ℝ) (x : sphericalDomain) :
    TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  (deriv h (x.1 2) / h (x.1 2)) • mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ y.1 2) x

/-- Pointwise formula for `sphericalGeneratingForm`. -/
theorem sphericalGeneratingForm_def (h : ℝ → ℝ) (x : sphericalDomain) :
    sphericalGeneratingForm h x =
      (deriv h (x.1 2) / h (x.1 2)) • mvfderiv (𝓡 3) (fun y : sphericalDomain ↦ y.1 2) x := rfl

/-- Evaluation of `sphericalGeneratingForm h` along the orthonormal frame `sphericalFrame`. -/
theorem sphericalGeneratingForm_apply_sphericalFrame (h : ℝ → ℝ) (x : sphericalDomain)
    (i : Fin 3) :
    sphericalGeneratingForm h x (sphericalFrame i x) =
      if i = 2 then (deriv h (x.1 2) / h (x.1 2)) * (Real.sin (x.1 0) * Real.sin (x.1 1))⁻¹
      else 0 := by
  simp only [sphericalGeneratingForm, sphericalFrame_def, smul_apply, smul_eq_mul,
    mvfderiv_openDiagonalFrame, openCoordPartial_coord]
  fin_cases i <;> simp [sphericalScale]

/-- `sphericalVectorField h` is torse-forming on `(sphericalDomain, sphericalMetric)` whenever
`h : ℝ → ℝ` is smooth and nowhere vanishing. -/
theorem isTorseFormingWith_sphericalVectorField_of_ne_zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh_ne : ∀ t : ℝ, h t ≠ 0) :
    sphericalMetric.IsTorseFormingWith (sphericalConformalScalar h) (sphericalGeneratingForm h)
      (sphericalVectorField h) := by
  rw [isTorseFormingWith_iff]
  have hh_comp : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun x : sphericalDomain ↦ h (x.1 2)) :=
    hh.contMDiff.comp (contMDiff_coord 2)
  have hderiv : ContDiff ℝ ∞ (deriv h) :=
    (ContDiff.fderiv_right hh (by simp)).clm_apply contDiff_const
  have hratio : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun x : sphericalDomain ↦ deriv h (x.1 2) / h (x.1 2)) :=
    (hderiv.contMDiff.comp (contMDiff_coord 2)).mul (hh_comp.inv₀ (fun x ↦ hh_ne _))
  have hV_smooth : CMDiff ∞ (T% (sphericalVectorField h)) :=
    (hh_comp.mul (Real.contDiff_sin.contMDiff.comp (contMDiff_coord 0))).smul_section
      (contMDiff_openDiagonalFrame sphericalDomain contMDiff_sphericalScale
        sphericalScale_ne_zero 0)
  refine ⟨hV_smooth, hh_comp.mul (Real.contDiff_cos.contMDiff.comp (contMDiff_coord 0)),
    hratio.smul_section (sphericalMetric.contMDiff_mvfderiv_section (contMDiff_coord 2)), ?_⟩
  intro x u
  refine DFunLike.congr_fun
    (clm_ext_openDiagonalFrame sphericalDomain contMDiff_sphericalScale sphericalScale_ne_zero
      (L₁ := sphericalMetric.leviCivitaConnection (sphericalVectorField h) x)
      (L₂ := sphericalConformalScalar h x •
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
        (sphericalGeneratingForm h x).smulRight (sphericalVectorField h x)) fun i ↦ ?_) u
  have hhx : DifferentiableAt ℝ h (x.1 2) := (hh.differentiable (by simp)) (x.1 2)
  have hs0 := sin_coord0_ne_zero x
  have hs1 := sin_coord1_ne_zero x
  have hhx_ne : h (x.1 2) ≠ 0 := hh_ne _
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [← sphericalFrame_def, leviCivitaConnection_sphericalVectorField_0 hhx,
      sphericalGeneratingForm_apply_sphericalFrame]
    simp [sphericalConformalScalar]
  · rw [← sphericalFrame_def, leviCivitaConnection_sphericalVectorField_1 hhx,
      sphericalGeneratingForm_apply_sphericalFrame]
    simp [sphericalConformalScalar]
  · rw [← sphericalFrame_def, leviCivitaConnection_sphericalVectorField_2 hhx,
      sphericalGeneratingForm_apply_sphericalFrame]
    simp only [↓reduceIte, sphericalVectorField, sphericalConformalScalar, smul_smul]
    rw [add_comm]; congr 2; field_simp

/-- `sphericalVectorField h` is torse-forming on `(sphericalDomain, sphericalMetric)` with
conformal scalar `f(x) = h(x₂) cos x₀` and generating one-form `θ = (h'(x₂) / h(x₂)) dx₂`. -/
theorem isTorseFormingWith_sphericalVectorField {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh_pos : ∀ t : ℝ, 0 < h t) :
    sphericalMetric.IsTorseFormingWith (sphericalConformalScalar h) (sphericalGeneratingForm h)
      (sphericalVectorField h) :=
  isTorseFormingWith_sphericalVectorField_of_ne_zero hh fun t ↦ (hh_pos t).ne'

private lemma dense_preimage_coord2 {U₀ : Set ℝ} (hU₀ : Dense U₀) :
    Dense {x : sphericalDomain | x.1 2 ∈ U₀} := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp sphericalDomain.isOpen x.1 x.2
  set δ : ℝ := min (r / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
  obtain ⟨t, htball, htU⟩ := Metric.dense_iff.mp hU₀ (x.1 2) δ hδ
  let y₁ : EuclideanSpace ℝ (Fin 3) := x.1 + (t - x.1 2) • EuclideanSpace.single 2 1
  have hdist1 : dist y₁ x.1 < δ := by
    rw [dist_eq_norm, show y₁ - x.1 = (t - x.1 2) • EuclideanSpace.single (2 : Fin 3) 1 by
        simp [y₁],
      norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    simpa [Real.dist_eq] using Metric.mem_ball.mp htball
  have hy₁_mem : y₁ ∈ sphericalDomain :=
    hball (Metric.mem_ball.mpr
      (lt_of_lt_of_le hdist1 (le_trans (min_le_right _ _) (half_lt_self hε).le)))
  refine ⟨⟨y₁, hy₁_mem⟩, ?_, ?_⟩
  · rw [Metric.mem_ball]
    exact lt_of_lt_of_le hdist1 (le_trans (min_le_left _ _) (half_lt_self hr).le)
  · change y₁ 2 ∈ U₀
    simpa [y₁, PiLp.single_apply] using htU

/-- `sphericalVectorField h` is a **proper torse-forming** vector field on
`(sphericalDomain, sphericalMetric)` whenever `h : ℝ → ℝ` is smooth, nowhere vanishing, and has
nonvanishing derivative on a dense open set. -/
theorem isProperTorseFormingWith_sphericalVectorField_of_ne_zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh_ne : ∀ t : ℝ, h t ≠ 0)
    (hh_deriv : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Dense U₀ ∧ ∀ t ∈ U₀, deriv h t ≠ 0) :
    sphericalMetric.IsProperTorseFormingWith (sphericalConformalScalar h)
      (sphericalGeneratingForm h) (sphericalVectorField h) := by
  rw [isProperTorseFormingWith_iff]
  refine ⟨isTorseFormingWith_sphericalVectorField_of_ne_zero hh hh_ne, ?_, ?_⟩
  · intro hf0
    let p₀ : EuclideanSpace ℝ (Fin 3) :=
      (Real.pi / 4) • EuclideanSpace.single 0 1 + (Real.pi / 2) • EuclideanSpace.single 1 1
    have hp₀ : p₀ ∈ sphericalDomain := by
      change 0 < p₀ 0 ∧ p₀ 0 < Real.pi ∧ 0 < p₀ 1 ∧ p₀ 1 < Real.pi
      simp [p₀, Real.pi_pos, half_lt_self Real.pi_pos]
      linarith [Real.pi_pos]
    let x₀ : sphericalDomain := ⟨p₀, hp₀⟩
    have hval := congrFun hf0 x₀
    have hcos : Real.cos (x₀.1 0) ≠ 0 := by
      have : x₀.1 0 = Real.pi / 4 := by simp [x₀, p₀]
      rw [this, Real.cos_pi_div_four]
      positivity
    simp only [sphericalConformalScalar, Pi.zero_apply, mul_eq_zero] at hval
    exact hval.elim (fun h0 ↦ hh_ne _ h0) hcos
  · obtain ⟨U₀, hU₀_open, hU₀_dense, hU₀_ne⟩ := hh_deriv
    refine ⟨(fun x : sphericalDomain ↦ x.1 2) ⁻¹' U₀,
      hU₀_open.preimage (contMDiff_coord 2).continuous, dense_preimage_coord2 hU₀_dense, ?_⟩
    intro x hx hθ0
    have h2 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (sphericalFrame 2 x)) hθ0
    rw [sphericalGeneratingForm_apply_sphericalFrame] at h2
    simp only [↓reduceIte, zero_apply] at h2
    have hne : (deriv h (x.1 2) / h (x.1 2)) * (Real.sin (x.1 0) * Real.sin (x.1 1))⁻¹ ≠ 0 :=
      mul_ne_zero (div_ne_zero (hU₀_ne (x.1 2) hx) (hh_ne _))
        (inv_ne_zero (mul_ne_zero (sin_coord0_ne_zero x) (sin_coord1_ne_zero x)))
    exact hne h2

/-- `sphericalVectorField h` is a **proper torse-forming** vector field on
`(sphericalDomain, sphericalMetric)` whenever `h : ℝ → ℝ` is smooth, strictly positive, and has
nonvanishing derivative on a dense open set. -/
theorem isProperTorseFormingWith_sphericalVectorField {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh_pos : ∀ t : ℝ, 0 < h t)
    (hh_deriv : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Dense U₀ ∧ ∀ t ∈ U₀, deriv h t ≠ 0) :
    sphericalMetric.IsProperTorseFormingWith (sphericalConformalScalar h)
      (sphericalGeneratingForm h) (sphericalVectorField h) :=
  isProperTorseFormingWith_sphericalVectorField_of_ne_zero hh (fun t ↦ (hh_pos t).ne') hh_deriv

/-- Existential proper torse-forming property of `sphericalVectorField h` on
`(sphericalDomain, sphericalMetric)`. -/
theorem isProperTorseForming_sphericalVectorField {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh_pos : ∀ t : ℝ, 0 < h t)
    (hh_deriv : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Dense U₀ ∧ ∀ t ∈ U₀, deriv h t ≠ 0) :
    sphericalMetric.IsProperTorseForming (sphericalVectorField h) := by
  rw [isProperTorseForming_iff]
  exact ⟨_, _, isProperTorseFormingWith_sphericalVectorField hh hh_pos hh_deriv⟩

end Papers.arxiv_2602_00112
