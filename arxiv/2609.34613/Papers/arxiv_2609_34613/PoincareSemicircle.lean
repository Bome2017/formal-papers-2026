module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Hyperbolic.UpperHalfSpace
public import Papers.arxiv_2609_34613.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Poincaré Semicircle Parametrization and Velocity Law

This module formalizes the exponential-power velocity pushforward law and the 1D Poincaré semicircle
geodesic parametrization from Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow
Matching on Location-Scale Families* (`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `map_locationScaleVectorField_isoExpPowerMeasure`: velocity pushforward law in the isotropic
  exponential power family.
* `geodesicAspectRatio`, `semicircleCenter`, `semicircleRadius`, `semicircleTheta0`,
  `semicircleTheta1`, `semicircleLogSpeed`, `semicircleAngle`, `semicircleProj`,
  `semicircleScale`, `poincareSemicircleLoc`, `poincareSemicircleScale`, `poincareGeodesicLoc`,
  `poincareGeodesicScale`: Poincaré semicircle parameters, scalar projection, and unified
  Fisher–Rao geodesic path.
* `sin_cos_two_mul_arctan`, `semicircleProj_and_scale_properties`,
  `hasDerivAt_semicircleAngle`, `hasDerivAt_semicircleProj`, `hasDerivAt_semicircleScale`,
  `cosh_semicircleLogSpeed`, `abs_semicircleLogSpeed_eq_arcosh`: trigonometric bridge identities,
  boundary conditions, time derivatives, and closed-form `arcosh` log-speed identity.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 4, and Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace

/-! ### Velocity Law in the Isotropic Exponential Power Family -/

section VelocityLaw

/-- Pushing `isoExpPowerMeasure (μ t) (σ t) q` forward by `locationScaleVectorField μ σ t` yields
`isoExpPowerMeasure (deriv μ t) |deriv σ t| q` whenever `0 < q`, `0 < σ t`, and `deriv σ t ≠ 0`. -/
theorem map_locationScaleVectorField_isoExpPowerMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) {q t : ℝ}
    (hq : 0 < q) (hσ : 0 < σ t) (hdσ : deriv σ t ≠ 0) :
    (isoExpPowerMeasure (μ t) (σ t) q).map (locationScaleVectorField μ σ t) =
      isoExpPowerMeasure (deriv μ t) |deriv σ t| q := by
  have hmeas_vf : Measurable (locationScaleVectorField μ σ t) := by
    rw [locationScaleVectorField_def]; fun_prop
  rw [← isoExpPowerMeasure_eq_locationScaleMeasure hq hσ (μ t), locationScaleMeasure_def,
    Measure.map_map hmeas_vf (measurable_locationScaleTransform (μ t) (σ t))]
  have hcomp : locationScaleVectorField μ σ t ∘ locationScaleTransform (μ t) (σ t) =
      fun z : EuclideanSpace ℝ ι ↦
        deriv μ t + (deriv σ t • (1 : Matrix ι ι ℝ)).toEuclideanLin z := by
    funext z
    simp only [Function.comp_apply, locationScaleVectorField_apply, locationScaleTransform_apply,
      add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hσ.ne']
    rw [← Matrix.toEuclideanCLM_apply, map_smul, map_one, smul_apply, one_apply_eq_self]
  have hS : ((deriv σ t ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hdσ)
  have hL : (deriv σ t • (1 : Matrix ι ι ℝ)) * (deriv σ t • (1 : Matrix ι ι ℝ))ᵀ =
      (deriv σ t ^ 2) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, Matrix.mul_one, sq]
  rw [hcomp, map_affine_expPowerMeasure_zero_one_of_mul_transpose hq hS hL (deriv μ t),
    isoExpPowerMeasure_def, sq_abs]

/-- Equivalent covariance-matrix form of `map_locationScaleVectorField_isoExpPowerMeasure`. -/
theorem map_locationScaleVectorField_isoExpPowerMeasure_eq_expPowerMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) {q t : ℝ}
    (hq : 0 < q) (hσ : 0 < σ t) (hdσ : deriv σ t ≠ 0) :
    (isoExpPowerMeasure (μ t) (σ t) q).map (locationScaleVectorField μ σ t) =
      expPowerMeasure (deriv μ t) ((deriv σ t ^ 2) • (1 : Matrix ι ι ℝ)) q := by
  rw [map_locationScaleVectorField_isoExpPowerMeasure μ σ hq hσ hdσ, isoExpPowerMeasure_def, sq_abs]

end VelocityLaw

/-! ### Poincaré Semicircle Parameters and 1D Scalar Geodesic Core -/

section SemicircleCore

/-- Aspect ratio `λ = √(c_σ / c_μ)` rescaling scale coordinates into Poincaré height. -/
def geodesicAspectRatio (d : ℕ) (q : ℝ) : ℝ :=
  √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q)
/-- Unapplied definitional expansion of `geodesicAspectRatio`. -/
theorem geodesicAspectRatio_def : geodesicAspectRatio = fun d q ↦
    √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q) := by rfl
/-- Evaluation of `geodesicAspectRatio`. -/
@[simp] theorem geodesicAspectRatio_apply (d : ℕ) (q : ℝ) : geodesicAspectRatio d q =
    √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q) := by rfl

/-- Semicircle center `(Δ ^ 2 + λ ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * Δ)` along the chord. -/
def semicircleCenter (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : ℝ :=
  (Δ ^ 2 + geodesicAspectRatio d q ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * Δ)
/-- Unapplied definitional expansion of `semicircleCenter`. -/
theorem semicircleCenter_def (d : ℕ) (q : ℝ) : semicircleCenter d q = fun Δ σ₀ σ₁ ↦
    (Δ ^ 2 + geodesicAspectRatio d q ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * Δ) := by rfl
/-- Evaluation of `semicircleCenter`. -/
@[simp] theorem semicircleCenter_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) :
    semicircleCenter d q Δ σ₀ σ₁ =
      (Δ ^ 2 + geodesicAspectRatio d q ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * Δ) := by rfl

/-- Semicircle radius `√(μ_c ^ 2 + λ ^ 2 * σ₀ ^ 2)` in the rescaled upper half-plane. -/
def semicircleRadius (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : ℝ :=
  √(semicircleCenter d q Δ σ₀ σ₁ ^ 2 + geodesicAspectRatio d q ^ 2 * σ₀ ^ 2)
/-- Unapplied definitional expansion of `semicircleRadius`. -/
theorem semicircleRadius_def (d : ℕ) (q : ℝ) : semicircleRadius d q = fun Δ σ₀ σ₁ ↦
    √(semicircleCenter d q Δ σ₀ σ₁ ^ 2 + geodesicAspectRatio d q ^ 2 * σ₀ ^ 2) := by rfl
/-- Evaluation of `semicircleRadius`. -/
@[simp] theorem semicircleRadius_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) :
    semicircleRadius d q Δ σ₀ σ₁ =
      √(semicircleCenter d q Δ σ₀ σ₁ ^ 2 + geodesicAspectRatio d q ^ 2 * σ₀ ^ 2) := by rfl

/-- Initial semicircle angle `arctan2 (λ * σ₀) (-μ_c)`. -/
def semicircleTheta0 (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : ℝ :=
  Real.arctan2 (geodesicAspectRatio d q * σ₀) (-semicircleCenter d q Δ σ₀ σ₁)
/-- Unapplied definitional expansion of `semicircleTheta0`. -/
theorem semicircleTheta0_def (d : ℕ) (q : ℝ) : semicircleTheta0 d q = fun Δ σ₀ σ₁ ↦
    Real.arctan2 (geodesicAspectRatio d q * σ₀) (-semicircleCenter d q Δ σ₀ σ₁) := by rfl
/-- Evaluation of `semicircleTheta0`. -/
@[simp] theorem semicircleTheta0_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) :
    semicircleTheta0 d q Δ σ₀ σ₁ =
      Real.arctan2 (geodesicAspectRatio d q * σ₀) (-semicircleCenter d q Δ σ₀ σ₁) := by rfl

/-- Terminal semicircle angle `arctan2 (λ * σ₁) (Δ - μ_c)`. -/
def semicircleTheta1 (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : ℝ :=
  Real.arctan2 (geodesicAspectRatio d q * σ₁) (Δ - semicircleCenter d q Δ σ₀ σ₁)
/-- Unapplied definitional expansion of `semicircleTheta1`. -/
theorem semicircleTheta1_def (d : ℕ) (q : ℝ) : semicircleTheta1 d q = fun Δ σ₀ σ₁ ↦
    Real.arctan2 (geodesicAspectRatio d q * σ₁) (Δ - semicircleCenter d q Δ σ₀ σ₁) := by rfl
/-- Evaluation of `semicircleTheta1`. -/
@[simp] theorem semicircleTheta1_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) :
    semicircleTheta1 d q Δ σ₀ σ₁ =
      Real.arctan2 (geodesicAspectRatio d q * σ₁) (Δ - semicircleCenter d q Δ σ₀ σ₁) := by rfl

/-- Signed hyperbolic log-speed `log (tan (θ₁ / 2) / tan (θ₀ / 2))`. -/
def semicircleLogSpeed (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : ℝ :=
  Real.log (Real.tan (semicircleTheta1 d q Δ σ₀ σ₁ / 2) /
    Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2))
/-- Unapplied definitional expansion of `semicircleLogSpeed`. -/
theorem semicircleLogSpeed_def (d : ℕ) (q : ℝ) : semicircleLogSpeed d q = fun Δ σ₀ σ₁ ↦
    Real.log (Real.tan (semicircleTheta1 d q Δ σ₀ σ₁ / 2) /
      Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)) := by rfl
/-- Evaluation of `semicircleLogSpeed`. -/
@[simp] theorem semicircleLogSpeed_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) :
    semicircleLogSpeed d q Δ σ₀ σ₁ = Real.log (Real.tan (semicircleTheta1 d q Δ σ₀ σ₁ / 2) /
      Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)) := by rfl

/-- Angular schedule `2 * arctan (exp (L * t) * tan (θ₀ / 2))`. -/
def semicircleAngle (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ t : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (semicircleLogSpeed d q Δ σ₀ σ₁ * t) *
    Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2))
/-- Unapplied definitional expansion of `semicircleAngle`. -/
theorem semicircleAngle_def (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : semicircleAngle d q Δ σ₀ σ₁ = fun t ↦
    2 * Real.arctan (Real.exp (semicircleLogSpeed d q Δ σ₀ σ₁ * t) *
      Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)) := by rfl
/-- Evaluation of `semicircleAngle`. -/
@[simp] theorem semicircleAngle_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ t : ℝ) :
    semicircleAngle d q Δ σ₀ σ₁ t = 2 * Real.arctan
      (Real.exp (semicircleLogSpeed d q Δ σ₀ σ₁ * t) *
        Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)) := by rfl

/-- Scalar chord projection `μ_c + R * cos θ(t)`. -/
def semicircleProj (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ t : ℝ) : ℝ :=
  semicircleCenter d q Δ σ₀ σ₁ +
    semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleAngle d q Δ σ₀ σ₁ t)
/-- Unapplied definitional expansion of `semicircleProj`. -/
theorem semicircleProj_def (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : semicircleProj d q Δ σ₀ σ₁ = fun t ↦
    semicircleCenter d q Δ σ₀ σ₁ +
      semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleAngle d q Δ σ₀ σ₁ t) := by rfl
/-- Evaluation of `semicircleProj`. -/
@[simp] theorem semicircleProj_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ t : ℝ) :
    semicircleProj d q Δ σ₀ σ₁ t = semicircleCenter d q Δ σ₀ σ₁ +
      semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleAngle d q Δ σ₀ σ₁ t) := by rfl

/-- Scalar semicircle scale schedule `(R / λ) * sin θ(t)`. -/
def semicircleScale (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ t : ℝ) : ℝ :=
  (semicircleRadius d q Δ σ₀ σ₁ / geodesicAspectRatio d q) *
    Real.sin (semicircleAngle d q Δ σ₀ σ₁ t)
/-- Unapplied definitional expansion of `semicircleScale`. -/
theorem semicircleScale_def (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ : ℝ) : semicircleScale d q Δ σ₀ σ₁ = fun t ↦
    (semicircleRadius d q Δ σ₀ σ₁ / geodesicAspectRatio d q) *
      Real.sin (semicircleAngle d q Δ σ₀ σ₁ t) := by rfl
/-- Evaluation of `semicircleScale`. -/
@[simp] theorem semicircleScale_apply (d : ℕ) (q : ℝ) (Δ σ₀ σ₁ t : ℝ) :
    semicircleScale d q Δ σ₀ σ₁ t = (semicircleRadius d q Δ σ₀ σ₁ / geodesicAspectRatio d q) *
      Real.sin (semicircleAngle d q Δ σ₀ σ₁ t) := by rfl

/-- Semicircle location curve `μ₀ + x(t) • (‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀))` for `μ₁ ≠ μ₀`. -/
def poincareSemicircleLoc {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) : EuclideanSpace ℝ ι :=
  μ₀ + semicircleProj d q ‖μ₁ - μ₀‖ σ₀ σ₁ t • (‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀))
/-- Unapplied definitional expansion of `poincareSemicircleLoc`. -/
theorem poincareSemicircleLoc_def {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ : ℝ) :
    poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ = fun t ↦
      μ₀ + semicircleProj d q ‖μ₁ - μ₀‖ σ₀ σ₁ t • (‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀)) := by rfl
/-- Evaluation of `poincareSemicircleLoc`. -/
@[simp] theorem poincareSemicircleLoc_apply {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t =
      μ₀ + semicircleProj d q ‖μ₁ - μ₀‖ σ₀ σ₁ t • (‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀)) := by rfl

/-- Semicircle scale curve `(R / λ) * sin θ(t)` along the chord `‖μ₁ - μ₀‖`. -/
def poincareSemicircleScale {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) : ℝ :=
  (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
    Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t)
/-- Unapplied definitional expansion of `poincareSemicircleScale`. -/
theorem poincareSemicircleScale_def {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ : ℝ) :
    poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ = fun t ↦
      (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
        Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) := by rfl
/-- Evaluation of `poincareSemicircleScale`. -/
@[simp] theorem poincareSemicircleScale_apply {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t =
      (semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ / geodesicAspectRatio d q) *
        Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) := by rfl

/-- Unified Fisher–Rao geodesic location curve (`μ₀` if `μ₁ = μ₀`, else
`poincareSemicircleLoc`). -/
def poincareGeodesicLoc {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) : EuclideanSpace ℝ ι :=
  if μ₁ = μ₀ then μ₀ else poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t
/-- Unapplied definitional expansion of `poincareGeodesicLoc`. -/
theorem poincareGeodesicLoc_def {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ : ℝ) :
    poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ = fun t ↦
      if μ₁ = μ₀ then μ₀ else poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t := by rfl
/-- Evaluation of `poincareGeodesicLoc`. -/
@[simp] theorem poincareGeodesicLoc_apply {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁ t =
      if μ₁ = μ₀ then μ₀ else poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t := by rfl

/-- Unified Fisher–Rao geodesic scale curve (`σ₀ ^ (1 - t) * σ₁ ^ t` if `μ₁ = μ₀`, else
`poincareSemicircleScale`). -/
def poincareGeodesicScale {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) : ℝ :=
  if μ₁ = μ₀ then σ₀ ^ (1 - t) * σ₁ ^ t else poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t
/-- Unapplied definitional expansion of `poincareGeodesicScale`. -/
theorem poincareGeodesicScale_def {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ : ℝ) :
    poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ = fun t ↦
      if μ₁ = μ₀ then σ₀ ^ (1 - t) * σ₁ ^ t
      else poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t := by rfl
/-- Evaluation of `poincareGeodesicScale`. -/
@[simp] theorem poincareGeodesicScale_apply {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ t : ℝ) :
    poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁ t =
      if μ₁ = μ₀ then σ₀ ^ (1 - t) * σ₁ ^ t
      else poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t := by rfl

/-- Strict positivity of `geodesicAspectRatio d q` when `0 < c_μ` and `0 < c_σ`. -/
theorem geodesicAspectRatio_pos {d : ℕ} {q : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q) :
    0 < geodesicAspectRatio d q := Real.sqrt_pos.mpr (div_pos hσc hμc)

/-- Square of `geodesicAspectRatio d q` when `0 ≤ c_μ` and `0 ≤ c_σ`. -/
theorem geodesicAspectRatio_sq {d : ℕ} {q : ℝ}
    (hμc : 0 ≤ expPowerFisherLocConst d q) (hσc : 0 ≤ expPowerFisherScaleConst d q) :
    geodesicAspectRatio d q ^ 2 = expPowerFisherScaleConst d q / expPowerFisherLocConst d q :=
  Real.sq_sqrt (div_nonneg hσc hμc)

/-- Square of `semicircleRadius d q Δ σ₀ σ₁`. -/
theorem semicircleRadius_sq (d : ℕ) (q Δ σ₀ σ₁ : ℝ) :
    semicircleRadius d q Δ σ₀ σ₁ ^ 2 =
      semicircleCenter d q Δ σ₀ σ₁ ^ 2 + geodesicAspectRatio d q ^ 2 * σ₀ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity of `semicircleRadius` for `0 < c_μ`, `0 < c_σ`, and `0 < σ₀`. -/
theorem semicircleRadius_pos {d : ℕ} {q : ℝ} (Δ : ℝ) {σ₀ : ℝ} (σ₁ : ℝ)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) : 0 < semicircleRadius d q Δ σ₀ σ₁ := by
  have hlam := geodesicAspectRatio_pos hμc hσc
  rw [semicircleRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)

/-- Right-endpoint circle identity `(Δ - μ_c) ^ 2 + (λ * σ₁) ^ 2 = R ^ 2` for `Δ ≠ 0`. -/
theorem sub_semicircleCenter_sq_add_sq (d : ℕ) (q : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (σ₀ σ₁ : ℝ) :
    (Δ - semicircleCenter d q Δ σ₀ σ₁) ^ 2 + geodesicAspectRatio d q ^ 2 * σ₁ ^ 2 =
      semicircleRadius d q Δ σ₀ σ₁ ^ 2 := by
  rw [semicircleRadius_sq, semicircleCenter_apply]; field_simp [hΔ]; ring

private lemma arctan2_mem_Ioo_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Real.arctan2 y x ∈ Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (Real.arctan2_nonneg_iff.mpr hy.le)
      (fun h ↦ hy.ne' (Real.arctan2_eq_zero_iff.mp h.symm).2),
    lt_of_le_of_ne (Real.arctan2_le_pi y x) (fun h ↦ hy.ne' (Real.arctan2_eq_pi_iff.mp h).2)⟩

/-- Double-angle tangent substitution identities for `sin (2 * arctan u)` and
`cos (2 * arctan u)`. -/
theorem sin_cos_two_mul_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) ∧
      Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  set α := Real.arctan u; have hcos : 0 < Real.cos α := Real.cos_arctan_pos u
  have htan : Real.tan α = u := Real.tan_arctan u
  have hsec : 1 + u ^ 2 = 1 / Real.cos α ^ 2 := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos.ne']
    linarith [Real.sin_sq_add_cos_sq α]
  exact ⟨by rw [Real.sin_two_mul, hsec, ← htan, Real.tan_eq_sin_div_cos]; field_simp [hcos.ne'],
    by rw [Real.cos_two_mul', hsec, ← htan, Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']⟩

/-- Initial polar recovery `R * cos θ₀ = -μ_c` and `R * sin θ₀ = λ * σ₀`. -/
theorem semicircleRadius_mul_cos_sin_theta0 (d : ℕ) (q Δ σ₀ σ₁ : ℝ) :
    semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleTheta0 d q Δ σ₀ σ₁) =
        -semicircleCenter d q Δ σ₀ σ₁ ∧
      semicircleRadius d q Δ σ₀ σ₁ * Real.sin (semicircleTheta0 d q Δ σ₀ σ₁) =
        geodesicAspectRatio d q * σ₀ := by
  have hR : semicircleRadius d q Δ σ₀ σ₁ =
      √((-semicircleCenter d q Δ σ₀ σ₁) ^ 2 + (geodesicAspectRatio d q * σ₀) ^ 2) := by
    rw [semicircleRadius_apply]; congr 1; ring
  rw [semicircleTheta0_apply, hR]
  exact ⟨Real.norm_mul_cos_arctan2 _ _, Real.norm_mul_sin_arctan2 _ _⟩

/-- Terminal polar recovery `R * cos θ₁ = Δ - μ_c` and `R * sin θ₁ = λ * σ₁` for `Δ ≠ 0`. -/
theorem semicircleRadius_mul_cos_sin_theta1 (d : ℕ) (q : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (σ₀ σ₁ : ℝ) :
    semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleTheta1 d q Δ σ₀ σ₁) =
        Δ - semicircleCenter d q Δ σ₀ σ₁ ∧
      semicircleRadius d q Δ σ₀ σ₁ * Real.sin (semicircleTheta1 d q Δ σ₀ σ₁) =
        geodesicAspectRatio d q * σ₁ := by
  have hR : semicircleRadius d q Δ σ₀ σ₁ =
      √((Δ - semicircleCenter d q Δ σ₀ σ₁) ^ 2 + (geodesicAspectRatio d q * σ₁) ^ 2) := by
    rw [mul_pow, sub_semicircleCenter_sq_add_sq d q hΔ σ₀ σ₁,
      Real.sqrt_sq (by rw [semicircleRadius_apply]; exact Real.sqrt_nonneg _)]
  rw [semicircleTheta1_apply, hR]
  exact ⟨Real.norm_mul_cos_arctan2 _ _, Real.norm_mul_sin_arctan2 _ _⟩

/-- `semicircleTheta0` lies strictly in `(0, π)` when `0 < c_μ`, `0 < c_σ`, and `0 < σ₀`. -/
theorem semicircleTheta0_mem_Ioo {d : ℕ} {q : ℝ} (Δ : ℝ) {σ₀ : ℝ} (σ₁ : ℝ)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) : semicircleTheta0 d q Δ σ₀ σ₁ ∈ Ioo 0 Real.pi :=
  arctan2_mem_Ioo_of_pos (mul_pos (geodesicAspectRatio_pos hμc hσc) hσ₀) _

/-- `semicircleTheta1` lies strictly in `(0, π)` when `0 < c_μ`, `0 < c_σ`, and `0 < σ₁`. -/
theorem semicircleTheta1_mem_Ioo {d : ℕ} {q : ℝ} (Δ σ₀ : ℝ) {σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₁ : 0 < σ₁) : semicircleTheta1 d q Δ σ₀ σ₁ ∈ Ioo 0 Real.pi :=
  arctan2_mem_Ioo_of_pos (mul_pos (geodesicAspectRatio_pos hμc hσc) hσ₁) _

private lemma tan_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < Real.tan (θ / 2) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)

private lemma two_mul_arctan_tan_half {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    2 * Real.arctan (Real.tan (θ / 2)) = θ := by
  rw [Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])]; ring

/-- `0 < tan (θ₀ / 2)` for positive Fisher constants and `0 < σ₀`. -/
theorem tan_half_semicircleTheta0_pos {d : ℕ} {q : ℝ} (Δ : ℝ) {σ₀ : ℝ} (σ₁ : ℝ)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) : 0 < Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2) :=
  tan_half_pos_of_mem_Ioo (semicircleTheta0_mem_Ioo Δ σ₁ hμc hσc hσ₀)

/-- `0 < tan (θ₁ / 2)` for positive Fisher constants and `0 < σ₁`. -/
theorem tan_half_semicircleTheta1_pos {d : ℕ} {q : ℝ} (Δ σ₀ : ℝ) {σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₁ : 0 < σ₁) : 0 < Real.tan (semicircleTheta1 d q Δ σ₀ σ₁ / 2) :=
  tan_half_pos_of_mem_Ioo (semicircleTheta1_mem_Ioo Δ σ₀ hμc hσc hσ₁)

/-- For every `t : ℝ`, `semicircleAngle d q Δ σ₀ σ₁ t ∈ Ioo 0 π` when `0 < σ₀`. -/
theorem semicircleAngle_mem_Ioo {d : ℕ} {q : ℝ} (Δ : ℝ) {σ₀ : ℝ} (σ₁ t : ℝ)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) : semicircleAngle d q Δ σ₀ σ₁ t ∈ Ioo 0 Real.pi := by
  set u := Real.exp (semicircleLogSpeed d q Δ σ₀ σ₁ * t) *
    Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)
  have hu : 0 < u := mul_pos (Real.exp_pos (semicircleLogSpeed d q Δ σ₀ σ₁ * t))
    (tan_half_semicircleTheta0_pos Δ σ₁ hμc hσc hσ₀)
  have h0 : 0 < Real.arctan u := by simpa using Real.arctan_strictMono hu
  have hpi := Real.arctan_lt_pi_div_two u
  rw [semicircleAngle_apply]; exact ⟨by linarith, by linarith⟩

/-- Endpoint values `θ(0) = θ₀` and `θ(1) = θ₁` of `semicircleAngle`. -/
theorem semicircleAngle_endpoints {d : ℕ} {q : ℝ} (Δ : ℝ) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    semicircleAngle d q Δ σ₀ σ₁ 0 = semicircleTheta0 d q Δ σ₀ σ₁ ∧
      semicircleAngle d q Δ σ₀ σ₁ 1 = semicircleTheta1 d q Δ σ₀ σ₁ := by
  have ht0 := tan_half_semicircleTheta0_pos Δ σ₁ hμc hσc hσ₀
  have ht1 := tan_half_semicircleTheta1_pos Δ σ₀ hμc hσc hσ₁
  refine ⟨by rw [semicircleAngle_apply, mul_zero, Real.exp_zero, one_mul]
             exact two_mul_arctan_tan_half (semicircleTheta0_mem_Ioo Δ σ₁ hμc hσc hσ₀), ?_⟩
  rw [semicircleAngle_apply, mul_one, semicircleLogSpeed_apply,
    Real.exp_log (div_pos ht1 ht0), div_mul_cancel₀ _ ht0.ne']
  exact two_mul_arctan_tan_half (semicircleTheta1_mem_Ioo Δ σ₀ hμc hσc hσ₁)

/-- Scalar boundary conditions and semicircle locus equation for `(semicircleProj, semicircleScale)`
at any `Δ ≠ 0`. -/
theorem semicircleProj_and_scale_properties {d : ℕ} {q Δ σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hΔ : Δ ≠ 0) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    semicircleProj d q Δ σ₀ σ₁ 0 = 0 ∧ semicircleProj d q Δ σ₀ σ₁ 1 = Δ ∧
      semicircleScale d q Δ σ₀ σ₁ 0 = σ₀ ∧ semicircleScale d q Δ σ₀ σ₁ 1 = σ₁ ∧
      (∀ t : ℝ, 0 < semicircleScale d q Δ σ₀ σ₁ t) ∧
      (∀ t : ℝ, (semicircleProj d q Δ σ₀ σ₁ t - semicircleCenter d q Δ σ₀ σ₁) ^ 2 +
        (geodesicAspectRatio d q * semicircleScale d q Δ σ₀ σ₁ t) ^ 2 =
          semicircleRadius d q Δ σ₀ σ₁ ^ 2) := by
  have hlam := geodesicAspectRatio_pos hμc hσc; have hR := semicircleRadius_pos Δ σ₁ hμc hσc hσ₀
  obtain ⟨hθ0, hθ1⟩ := semicircleAngle_endpoints Δ hμc hσc hσ₀ hσ₁
  obtain ⟨hc0, hs0⟩ := semicircleRadius_mul_cos_sin_theta0 d q Δ σ₀ σ₁
  obtain ⟨hc1, hs1⟩ := semicircleRadius_mul_cos_sin_theta1 d q hΔ σ₀ σ₁
  refine ⟨by rw [semicircleProj_apply, hθ0, hc0]; ring,
    by rw [semicircleProj_apply, hθ1, hc1]; ring,
    by rw [semicircleScale_apply, hθ0, div_mul_eq_mul_div, hs0, mul_div_cancel_left₀ _ hlam.ne'],
    by rw [semicircleScale_apply, hθ1, div_mul_eq_mul_div, hs1, mul_div_cancel_left₀ _ hlam.ne'],
    fun t ↦ ?_, fun t ↦ ?_⟩
  · have hθt := semicircleAngle_mem_Ioo Δ σ₁ t hμc hσc hσ₀
    rw [semicircleScale_apply]
    exact mul_pos (div_pos hR hlam) (Real.sin_pos_of_pos_of_lt_pi hθt.1 hθt.2)
  · rw [semicircleProj_apply, semicircleScale_apply, add_sub_cancel_left,
      ← mul_assoc, mul_div_cancel₀ _ hlam.ne']
    linear_combination semicircleRadius d q Δ σ₀ σ₁ ^ 2 *
      Real.cos_sq_add_sin_sq (semicircleAngle d q Δ σ₀ σ₁ t)

/-- Time derivative `θ'(t) = L * sin θ(t)` of `semicircleAngle`. -/
theorem hasDerivAt_semicircleAngle (d : ℕ) (q Δ σ₀ σ₁ t : ℝ) :
    HasDerivAt (semicircleAngle d q Δ σ₀ σ₁)
      (semicircleLogSpeed d q Δ σ₀ σ₁ * Real.sin (semicircleAngle d q Δ σ₀ σ₁ t)) t := by
  set L := semicircleLogSpeed d q Δ σ₀ σ₁; set u₀ := Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)
  set u : ℝ → ℝ := fun s ↦ Real.exp (L * s) * u₀
  have hu : HasDerivAt u (L * u t) t :=
    ((((hasDerivAt_id t).const_mul L).exp).mul_const u₀).congr_deriv (by simp only [id_eq, u]; ring)
  refine (((Real.hasDerivAt_arctan (u t)).comp t hu).const_mul 2).congr_deriv ?_
  rw [semicircleAngle_apply, (sin_cos_two_mul_arctan (u t)).1]; ring

/-- Time derivative `x'(t) = - R * L * sin² θ(t)` of `semicircleProj`. -/
theorem hasDerivAt_semicircleProj (d : ℕ) (q Δ σ₀ σ₁ t : ℝ) :
    HasDerivAt (semicircleProj d q Δ σ₀ σ₁)
      (-semicircleRadius d q Δ σ₀ σ₁ * semicircleLogSpeed d q Δ σ₀ σ₁ *
        Real.sin (semicircleAngle d q Δ σ₀ σ₁ t) ^ 2) t := by
  rw [semicircleProj_def]
  exact ((((hasDerivAt_semicircleAngle d q Δ σ₀ σ₁ t).cos).const_mul
    (semicircleRadius d q Δ σ₀ σ₁)).const_add (semicircleCenter d q Δ σ₀ σ₁)).congr_deriv (by ring)

/-- Time derivative `σ'(t) = (R * L / λ) * sin θ(t) * cos θ(t)` of `semicircleScale`. -/
theorem hasDerivAt_semicircleScale (d : ℕ) (q Δ σ₀ σ₁ t : ℝ) :
    HasDerivAt (semicircleScale d q Δ σ₀ σ₁)
      ((semicircleRadius d q Δ σ₀ σ₁ * semicircleLogSpeed d q Δ σ₀ σ₁ /
        geodesicAspectRatio d q) * Real.sin (semicircleAngle d q Δ σ₀ σ₁ t) *
        Real.cos (semicircleAngle d q Δ σ₀ σ₁ t)) t := by
  rw [semicircleScale_def]
  exact (((hasDerivAt_semicircleAngle d q Δ σ₀ σ₁ t).sin).const_mul
    (semicircleRadius d q Δ σ₀ σ₁ / geodesicAspectRatio d q)).congr_deriv (by ring)

/-- When `0 < Δ`, `θ₁ < θ₀` and `semicircleLogSpeed d q Δ σ₀ σ₁ < 0`. -/
theorem semicircleLogSpeed_neg_of_pos {d : ℕ} {q Δ σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hΔ : 0 < Δ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    semicircleLogSpeed d q Δ σ₀ σ₁ < 0 := by
  have hR := semicircleRadius_pos Δ σ₁ hμc hσc hσ₀
  obtain ⟨hc0, _⟩ := semicircleRadius_mul_cos_sin_theta0 d q Δ σ₀ σ₁
  obtain ⟨hc1, _⟩ := semicircleRadius_mul_cos_sin_theta1 d q hΔ.ne' σ₀ σ₁
  have hθ0 := semicircleTheta0_mem_Ioo Δ σ₁ hμc hσc hσ₀
  have hθ1 := semicircleTheta1_mem_Ioo Δ σ₀ hμc hσc hσ₁
  have hcos_lt : Real.cos (semicircleTheta0 d q Δ σ₀ σ₁) <
      Real.cos (semicircleTheta1 d q Δ σ₀ σ₁) :=
    lt_of_mul_lt_mul_left (by linarith [hc0, hc1, hΔ]) hR.le
  have hθ_lt : semicircleTheta1 d q Δ σ₀ σ₁ < semicircleTheta0 d q Δ σ₀ σ₁ := by
    by_contra hge
    linarith [Real.antitoneOn_cos ⟨hθ0.1.le, hθ0.2.le⟩ ⟨hθ1.1.le, hθ1.2.le⟩ (le_of_not_gt hge)]
  have htan_lt := Real.strictMonoOn_tan
    ⟨by linarith [hθ1.1, Real.pi_pos], by linarith [hθ1.2]⟩
    ⟨by linarith [hθ0.1, Real.pi_pos], by linarith [hθ0.2]⟩
    (show semicircleTheta1 d q Δ σ₀ σ₁ / 2 < semicircleTheta0 d q Δ σ₀ σ₁ / 2 by linarith)
  have ht0 := tan_half_semicircleTheta0_pos Δ σ₁ hμc hσc hσ₀
  have ht1 := tan_half_semicircleTheta1_pos Δ σ₀ hμc hσc hσ₁
  rw [semicircleLogSpeed_apply]; exact Real.log_neg (div_pos ht1 ht0) ((div_lt_one ht0).mpr htan_lt)

/-- Exact hyperbolic cosine identity for `semicircleLogSpeed` at any `Δ ≠ 0`. -/
theorem cosh_semicircleLogSpeed {d : ℕ} {q Δ σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hΔ : Δ ≠ 0) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    Real.cosh (semicircleLogSpeed d q Δ σ₀ σ₁) =
      1 + (expPowerFisherLocConst d q * Δ ^ 2 +
        expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
        (2 * expPowerFisherScaleConst d q * σ₀ * σ₁) := by
  have hlam2 := geodesicAspectRatio_sq hμc.le hσc.le
  have hR := semicircleRadius_pos Δ σ₁ hμc hσc hσ₀
  have hR2 := semicircleRadius_sq d q Δ σ₀ σ₁
  have hθ0 := semicircleTheta0_mem_Ioo Δ σ₁ hμc hσc hσ₀
  have hθ1 := semicircleTheta1_mem_Ioo Δ σ₀ hμc hσc hσ₁
  set t₀ := Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)
  set t₁ := Real.tan (semicircleTheta1 d q Δ σ₀ σ₁ / 2)
  have ht0 : 0 < t₀ := tan_half_semicircleTheta0_pos Δ σ₁ hμc hσc hσ₀
  have ht1 : 0 < t₁ := tan_half_semicircleTheta1_pos Δ σ₀ hμc hσc hσ₁
  obtain ⟨hc0, hs0⟩ := semicircleRadius_mul_cos_sin_theta0 d q Δ σ₀ σ₁
  obtain ⟨hc1, hs1⟩ := semicircleRadius_mul_cos_sin_theta1 d q hΔ σ₀ σ₁
  have hcosh1 : Real.cosh (semicircleLogSpeed d q Δ σ₀ σ₁) =
      (1 - Real.cos (semicircleTheta0 d q Δ σ₀ σ₁) * Real.cos (semicircleTheta1 d q Δ σ₀ σ₁)) /
        (Real.sin (semicircleTheta0 d q Δ σ₀ σ₁) * Real.sin (semicircleTheta1 d q Δ σ₀ σ₁)) := by
    rw [semicircleLogSpeed_apply, Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos ht1 ht0),
      ← two_mul_arctan_tan_half hθ0, ← two_mul_arctan_tan_half hθ1,
      (sin_cos_two_mul_arctan t₀).1, (sin_cos_two_mul_arctan t₀).2,
      (sin_cos_two_mul_arctan t₁).1, (sin_cos_two_mul_arctan t₁).2]
    have hd0 : 1 + t₀ ^ 2 ≠ 0 := by positivity
    have hd1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
    field_simp [ht0.ne', ht1.ne', hd0, hd1]; ring
  rw [hcosh1, ← mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]
  have hnum : semicircleRadius d q Δ σ₀ σ₁ ^ 2 *
      (1 - Real.cos (semicircleTheta0 d q Δ σ₀ σ₁) * Real.cos (semicircleTheta1 d q Δ σ₀ σ₁)) =
      (Δ ^ 2 + geodesicAspectRatio d q ^ 2 * (σ₀ ^ 2 + σ₁ ^ 2)) / 2 := by
    have hprod : semicircleRadius d q Δ σ₀ σ₁ ^ 2 *
        (1 - Real.cos (semicircleTheta0 d q Δ σ₀ σ₁) * Real.cos (semicircleTheta1 d q Δ σ₀ σ₁)) =
        semicircleRadius d q Δ σ₀ σ₁ ^ 2 -
          (semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleTheta0 d q Δ σ₀ σ₁)) *
            (semicircleRadius d q Δ σ₀ σ₁ * Real.cos (semicircleTheta1 d q Δ σ₀ σ₁)) := by ring
    rw [hprod, hc0, hc1, hR2, semicircleCenter_apply]; field_simp [hΔ]; ring
  have hden : semicircleRadius d q Δ σ₀ σ₁ ^ 2 *
      (Real.sin (semicircleTheta0 d q Δ σ₀ σ₁) * Real.sin (semicircleTheta1 d q Δ σ₀ σ₁)) =
      geodesicAspectRatio d q ^ 2 * σ₀ * σ₁ := by
    calc semicircleRadius d q Δ σ₀ σ₁ ^ 2 *
          (Real.sin (semicircleTheta0 d q Δ σ₀ σ₁) * Real.sin (semicircleTheta1 d q Δ σ₀ σ₁))
      _ = (semicircleRadius d q Δ σ₀ σ₁ * Real.sin (semicircleTheta0 d q Δ σ₀ σ₁)) *
            (semicircleRadius d q Δ σ₀ σ₁ * Real.sin (semicircleTheta1 d q Δ σ₀ σ₁)) := by ring
      _ = geodesicAspectRatio d q ^ 2 * σ₀ * σ₁ := by rw [hs0, hs1]; ring
  rw [hnum, hden, sq_abs, hlam2]; field_simp [hμc.ne', hσc.ne', hσ₀.ne', hσ₁.ne']; ring

/-- Closed-form `arcosh` identity for `|semicircleLogSpeed d q Δ σ₀ σ₁|` at any `Δ ≠ 0`. -/
theorem abs_semicircleLogSpeed_eq_arcosh {d : ℕ} {q Δ σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hΔ : Δ ≠ 0) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    |semicircleLogSpeed d q Δ σ₀ σ₁| =
      Real.arcosh (1 + (expPowerFisherLocConst d q * Δ ^ 2 +
        expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
        (2 * expPowerFisherScaleConst d q * σ₀ * σ₁)) := by
  rw [← cosh_semicircleLogSpeed hμc hσc hΔ hσ₀ hσ₁, ← Real.cosh_abs,
    Real.arcosh_cosh (abs_nonneg _)]

end SemicircleCore

end Papers.arxiv_2609_34613

end

end
