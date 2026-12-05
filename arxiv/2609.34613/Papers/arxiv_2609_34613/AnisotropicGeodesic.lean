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
public import Papers.arxiv_2609_34613.AnisotropicFisher

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Per-Coordinate Poincaré Geodesics on Anisotropic Exponential Power Manifolds

This module formalizes the decoupled per-coordinate Fisher–Rao geodesic equations, closed-form
Poincaré semicircle and vertical solutions, hyperbolic `sech`/`tanh` reparametrization, and
`arcosh` arc-length formula in Appendix C (`anisotropic_geodesic.tex`) of Zeyuan Yu, Zhi Chang,
and Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale Families*
(`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `anisoScaleFactor`, `anisoCoordCenter`, `anisoCoordRadius`, `anisoCoordTheta0`,
  `anisoCoordTheta1`, `anisoCoordSignedSpeed`, `anisoCoordAngle`, `anisoCoordLoc`,
  `anisoCoordScale`, `anisoGeodesicLoc`, `anisoGeodesicScale`, `anisoCoordLogLength`,
  `anisoFisherRaoDistSq`: per-coordinate Poincaré semicircle / vertical geodesic parametrization
  (`eq:aniso-cR`–`eq:aniso-mu-sigma`), hyperbolic arc-length (`eq:aniso-FR-i`), and additive
  squared Fisher–Rao distance (`eq:aniso-FR-total`).
* `anisoCoord_circle_eq`, `anisoGeodesic_endpoints_and_pos`, `anisoGeodesic_ode`,
  `anisoGeodesic_hyperbolic`, `anisoCoordLogLength_zero_one`: semicircle locus equation
  (`eq:aniso-circle`), endpoint recovery, strict scale positivity, decoupled geodesic ODEs
  (`eq:aniso-geod-eq`), hyperbolic `sech`/`tanh` equivalence (`eq:aniso-hyper`), and the
  symmetric unit-to-`σ_min` arc-length specialization.

## Source correspondence

* `anisotropic_geodesic.tex` (`arXiv:2609.34613v1`): `\label{eq:aniso-geod-eq}`, and
  `\label{eq:aniso-FR-total}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open Real Set

/-! ### Per-Coordinate Poincaré Geodesics (`eq:aniso-geod-eq`–`eq:aniso-FR-total`) -/

section PerCoordinateGeodesic

/-- Hyperbolic scale-rescaling factor `λ = √(c_σ / c_μ)` (`anisotropic_geodesic.tex:83`). -/
def anisoScaleFactor (q : ℝ) : ℝ := √(anisoFisherScaleConst q / anisoFisherLocConst q)
/-- Unapplied definitional expansion of `anisoScaleFactor`. -/
theorem anisoScaleFactor_def :
    anisoScaleFactor = fun q ↦ √(anisoFisherScaleConst q / anisoFisherLocConst q) := by rfl
/-- Evaluation of `anisoScaleFactor`. -/
@[simp] theorem anisoScaleFactor_apply (q : ℝ) :
    anisoScaleFactor q = √(anisoFisherScaleConst q / anisoFisherLocConst q) := by rfl

/-- Per-coordinate Poincaré semicircle center `μ_{c,i}` (`eq:aniso-cR`). -/
def anisoCoordCenter (q μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  ((μ₁ - μ₀) ^ 2 + anisoScaleFactor q ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * (μ₁ - μ₀))
/-- Unapplied definitional expansion of `anisoCoordCenter`. -/
theorem anisoCoordCenter_def :
    anisoCoordCenter = fun q μ₀ σ₀ μ₁ σ₁ ↦
      ((μ₁ - μ₀) ^ 2 + anisoScaleFactor q ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * (μ₁ - μ₀)) := by rfl
/-- Evaluation of `anisoCoordCenter`. -/
@[simp] theorem anisoCoordCenter_apply (q μ₀ σ₀ μ₁ σ₁ : ℝ) :
    anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ =
      ((μ₁ - μ₀) ^ 2 + anisoScaleFactor q ^ 2 * (σ₁ ^ 2 - σ₀ ^ 2)) / (2 * (μ₁ - μ₀)) := by rfl

/-- Per-coordinate Poincaré semicircle radius `R_i` (`eq:aniso-cR`). -/
def anisoCoordRadius (q μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  √(anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ ^ 2 + (anisoScaleFactor q * σ₀) ^ 2)
/-- Unapplied definitional expansion of `anisoCoordRadius`. -/
theorem anisoCoordRadius_def :
    anisoCoordRadius = fun q μ₀ σ₀ μ₁ σ₁ ↦
      √(anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ ^ 2 + (anisoScaleFactor q * σ₀) ^ 2) := by rfl
/-- Evaluation of `anisoCoordRadius`. -/
@[simp] theorem anisoCoordRadius_apply (q μ₀ σ₀ μ₁ σ₁ : ℝ) :
    anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ =
      √(anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ ^ 2 + (anisoScaleFactor q * σ₀) ^ 2) := by rfl

/-- Initial semicircle polar angle `θ_{0,i} = arctan2(λ * σ_{0,i}, -μ_{c,i})`. -/
def anisoCoordTheta0 (q μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  Real.arctan2 (anisoScaleFactor q * σ₀) (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
/-- Unapplied definitional expansion of `anisoCoordTheta0`. -/
theorem anisoCoordTheta0_def :
    anisoCoordTheta0 = fun q μ₀ σ₀ μ₁ σ₁ ↦
      Real.arctan2 (anisoScaleFactor q * σ₀) (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) := by rfl
/-- Evaluation of `anisoCoordTheta0`. -/
@[simp] theorem anisoCoordTheta0_apply (q μ₀ σ₀ μ₁ σ₁ : ℝ) :
    anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ =
      Real.arctan2 (anisoScaleFactor q * σ₀) (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) := by rfl

/-- Terminal semicircle polar angle `θ_{1,i} = arctan2(λ * σ_{1,i}, Δ_i - μ_{c,i})`. -/
def anisoCoordTheta1 (q μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  Real.arctan2 (anisoScaleFactor q * σ₁) ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
/-- Unapplied definitional expansion of `anisoCoordTheta1`. -/
theorem anisoCoordTheta1_def :
    anisoCoordTheta1 = fun q μ₀ σ₀ μ₁ σ₁ ↦
      Real.arctan2 (anisoScaleFactor q * σ₁) ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) := by rfl
/-- Evaluation of `anisoCoordTheta1`. -/
@[simp] theorem anisoCoordTheta1_apply (q μ₀ σ₀ μ₁ σ₁ : ℝ) :
    anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ =
      Real.arctan2 (anisoScaleFactor q * σ₁) ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) := by rfl

/-- Per-coordinate signed logarithmic arc-speed `L_i` (`eq:aniso-theta`). -/
def anisoCoordSignedSpeed (q μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  Real.log (Real.tan (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ / 2) /
    Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2))
/-- Unapplied definitional expansion of `anisoCoordSignedSpeed`. -/
theorem anisoCoordSignedSpeed_def :
    anisoCoordSignedSpeed = fun q μ₀ σ₀ μ₁ σ₁ ↦
      Real.log (Real.tan (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ / 2) /
        Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)) := by rfl
/-- Evaluation of `anisoCoordSignedSpeed`. -/
@[simp] theorem anisoCoordSignedSpeed_apply (q μ₀ σ₀ μ₁ σ₁ : ℝ) :
    anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ =
      Real.log (Real.tan (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ / 2) /
        Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)) := by rfl

/-- Per-coordinate constant-speed angle `θ_i(t)` (`eq:aniso-theta`). -/
def anisoCoordAngle (q μ₀ σ₀ μ₁ σ₁ t : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ * t) *
    Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2))
/-- Unapplied definitional expansion of `anisoCoordAngle`. -/
theorem anisoCoordAngle_def :
    anisoCoordAngle = fun q μ₀ σ₀ μ₁ σ₁ t ↦
      2 * Real.arctan (Real.exp (anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ * t) *
        Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)) := by rfl
/-- Evaluation of `anisoCoordAngle`. -/
@[simp] theorem anisoCoordAngle_apply (q μ₀ σ₀ μ₁ σ₁ t : ℝ) :
    anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t =
      2 * Real.arctan (Real.exp (anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ * t) *
        Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)) := by rfl

/-- Univariate Fisher–Rao geodesic location `μ_i(t)` (`eq:aniso-mu-sigma` and `Δ_i = 0`). -/
def anisoCoordLoc (q μ₀ σ₀ μ₁ σ₁ t : ℝ) : ℝ :=
  if μ₁ - μ₀ = 0 then μ₀
  else μ₀ + anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ +
    anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t)
/-- Unapplied definitional expansion of `anisoCoordLoc`. -/
theorem anisoCoordLoc_def :
    anisoCoordLoc = fun q μ₀ σ₀ μ₁ σ₁ t ↦
      if μ₁ - μ₀ = 0 then μ₀
      else μ₀ + anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ +
        anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by rfl
/-- Evaluation of `anisoCoordLoc`. -/
@[simp] theorem anisoCoordLoc_apply (q μ₀ σ₀ μ₁ σ₁ t : ℝ) :
    anisoCoordLoc q μ₀ σ₀ μ₁ σ₁ t =
      if μ₁ - μ₀ = 0 then μ₀
      else μ₀ + anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ +
        anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by rfl

/-- Univariate Fisher–Rao geodesic scale `σ_i(t)` (`eq:aniso-mu-sigma` and `Δ_i = 0`). -/
def anisoCoordScale (q μ₀ σ₀ μ₁ σ₁ t : ℝ) : ℝ :=
  if μ₁ - μ₀ = 0 then σ₀ ^ (1 - t) * σ₁ ^ t
  else (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ / anisoScaleFactor q) *
    Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t)
/-- Unapplied definitional expansion of `anisoCoordScale`. -/
theorem anisoCoordScale_def :
    anisoCoordScale = fun q μ₀ σ₀ μ₁ σ₁ t ↦
      if μ₁ - μ₀ = 0 then σ₀ ^ (1 - t) * σ₁ ^ t
      else (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ / anisoScaleFactor q) *
        Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by rfl
/-- Evaluation of `anisoCoordScale`. -/
@[simp] theorem anisoCoordScale_apply (q μ₀ σ₀ μ₁ σ₁ t : ℝ) :
    anisoCoordScale q μ₀ σ₀ μ₁ σ₁ t =
      if μ₁ - μ₀ = 0 then σ₀ ^ (1 - t) * σ₁ ^ t
      else (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ / anisoScaleFactor q) *
        Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by rfl

/-- Joint anisotropic Fisher–Rao geodesic location path on `EuclideanSpace ℝ ι`. -/
def anisoGeodesicLoc {ι : Type*} (q : ℝ) (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι)
    (t : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t
/-- Unapplied definitional expansion of `anisoGeodesicLoc`. -/
theorem anisoGeodesicLoc_def {ι : Type*} (q : ℝ) (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι) :
    anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁ = fun t ↦
      WithLp.toLp 2 fun i ↦ anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t := by rfl
/-- Coordinate evaluation of `anisoGeodesicLoc`. -/
@[simp] theorem anisoGeodesicLoc_apply {ι : Type*} (q : ℝ)
    (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι) (t : ℝ) (i : ι) :
    anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁ t i = anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t := by rfl

/-- Joint anisotropic Fisher–Rao geodesic scale path on `EuclideanSpace ℝ ι`. -/
def anisoGeodesicScale {ι : Type*} (q : ℝ) (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι)
    (t : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t
/-- Unapplied definitional expansion of `anisoGeodesicScale`. -/
theorem anisoGeodesicScale_def {ι : Type*} (q : ℝ) (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι) :
    anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ = fun t ↦
      WithLp.toLp 2 fun i ↦ anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t := by rfl
/-- Coordinate evaluation of `anisoGeodesicScale`. -/
@[simp] theorem anisoGeodesicScale_apply {ι : Type*} (q : ℝ)
    (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι) (t : ℝ) (i : ι) :
    anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ t i =
      anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t := by
  rfl

/-- Per-coordinate hyperbolic distance `|L_i|` (`eq:aniso-FR-i`). -/
def anisoCoordLogLength (q μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  Real.arcosh (1 + (anisoFisherLocConst q * (μ₁ - μ₀) ^ 2 +
    anisoFisherScaleConst q * (σ₁ - σ₀) ^ 2) / (2 * anisoFisherScaleConst q * σ₀ * σ₁))
/-- Unapplied definitional expansion of `anisoCoordLogLength`. -/
theorem anisoCoordLogLength_def :
    anisoCoordLogLength = fun q μ₀ σ₀ μ₁ σ₁ ↦
      Real.arcosh (1 + (anisoFisherLocConst q * (μ₁ - μ₀) ^ 2 +
        anisoFisherScaleConst q * (σ₁ - σ₀) ^ 2) / (2 * anisoFisherScaleConst q * σ₀ * σ₁)) := by
  rfl
/-- Evaluation of `anisoCoordLogLength`. -/
@[simp] theorem anisoCoordLogLength_apply (q μ₀ σ₀ μ₁ σ₁ : ℝ) :
    anisoCoordLogLength q μ₀ σ₀ μ₁ σ₁ =
      Real.arcosh (1 + (anisoFisherLocConst q * (μ₁ - μ₀) ^ 2 +
        anisoFisherScaleConst q * (σ₁ - σ₀) ^ 2) / (2 * anisoFisherScaleConst q * σ₀ * σ₁)) := by
  rfl

/-- Additive squared Fisher–Rao distance `c_σ * ∑ i, L_i ^ 2` (`eq:aniso-FR-total`). -/
def anisoFisherRaoDistSq {ι : Type*} [Fintype ι] (q : ℝ)
    (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι) : ℝ :=
  anisoFisherScaleConst q * ∑ i : ι, (anisoCoordLogLength q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) ^ 2
/-- Unapplied definitional expansion of `anisoFisherRaoDistSq`. -/
theorem anisoFisherRaoDistSq_def {ι : Type*} [Fintype ι] (q : ℝ) :
    anisoFisherRaoDistSq (ι := ι) q = fun μ₀ σ₀ μ₁ σ₁ ↦
      anisoFisherScaleConst q *
        ∑ i : ι, (anisoCoordLogLength q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) ^ 2 := by rfl
/-- Evaluation of `anisoFisherRaoDistSq`. -/
@[simp] theorem anisoFisherRaoDistSq_apply {ι : Type*} [Fintype ι] (q : ℝ)
    (μ₀ σ₀ μ₁ σ₁ : EuclideanSpace ℝ ι) :
    anisoFisherRaoDistSq q μ₀ σ₀ μ₁ σ₁ =
      anisoFisherScaleConst q *
        ∑ i : ι, (anisoCoordLogLength q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) ^ 2 := by rfl

/-- Strict positivity of `anisoScaleFactor q` when `1 / 2 < q`. -/
theorem anisoScaleFactor_pos {q : ℝ} (hq : 1 / 2 < q) : 0 < anisoScaleFactor q :=
  Real.sqrt_pos.mpr (div_pos (anisoFisherScaleConst_pos hq) (anisoFisherLocConst_pos hq))

/-- Squared identity `anisoScaleFactor q ^ 2 = c_σ / c_μ` for `1 / 2 < q`. -/
theorem anisoScaleFactor_sq {q : ℝ} (hq : 1 / 2 < q) :
    anisoScaleFactor q ^ 2 = anisoFisherScaleConst q / anisoFisherLocConst q :=
  Real.sq_sqrt (div_pos (anisoFisherScaleConst_pos hq) (anisoFisherLocConst_pos hq)).le

/-- Strict positivity of the Poincaré semicircle radius `R_i` for `1 / 2 < q` and `0 < σ₀`. -/
theorem anisoCoordRadius_pos {q σ₀ : ℝ} (hq : 1 / 2 < q) (hσ₀ : 0 < σ₀) (μ₀ μ₁ σ₁ : ℝ) :
    0 < anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ := by
  have hlam := mul_pos (anisoScaleFactor_pos hq) hσ₀
  rw [anisoCoordRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)

private lemma anisoCoordRadius_sq_right {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hΔ : μ₁ - μ₀ ≠ 0) :
    ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) ^ 2 + (anisoScaleFactor q * σ₁) ^ 2 =
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ ^ 2 := by
  rw [anisoCoordRadius_apply, Real.sq_sqrt (by positivity), anisoCoordCenter_apply]
  field_simp [hΔ]; ring

private lemma arctan2_mem_Ioo_pi_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Real.arctan2 y x ∈ Ioo 0 Real.pi := by
  have hmem := Real.arctan2_mem_Ioc y x
  have hnn : 0 ≤ Real.arctan2 y x := Real.arctan2_nonneg_iff.mpr hy.le
  have hne0 : Real.arctan2 y x ≠ 0 := fun h0 ↦ hy.ne' (Real.arctan2_eq_zero_iff.mp h0).2
  have hnepi : Real.arctan2 y x ≠ Real.pi := fun hpi ↦ hy.ne' (Real.arctan2_eq_pi_iff.mp hpi).2
  exact ⟨lt_of_le_of_ne hnn hne0.symm, lt_of_le_of_ne hmem.2 hnepi⟩

/-- Polar angle bounds `θ₀, θ₁ ∈ (0, π)` and endpoint trigonometric identities (`eq:aniso-cR`). -/
theorem anisoCoord_polar_endpoints {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hq : 1 / 2 < q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hΔ : μ₁ - μ₀ ≠ 0) :
    anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ ∈ Ioo 0 Real.pi ∧
      anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ ∈ Ioo 0 Real.pi ∧
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁) =
        -anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ ∧
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.sin (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁) =
        anisoScaleFactor q * σ₀ ∧
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁) =
        (μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ ∧
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.sin (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁) =
        anisoScaleFactor q * σ₁ := by
  have hlam := anisoScaleFactor_pos hq
  have hR := anisoCoordRadius_pos hq hσ₀ μ₀ μ₁ σ₁
  have h0 := arctan2_mem_Ioo_pi_of_pos (mul_pos hlam hσ₀) (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
  have h1 := arctan2_mem_Ioo_pi_of_pos (mul_pos hlam hσ₁)
    ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
  have hrad0 : √((-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) ^ 2 + (anisoScaleFactor q * σ₀) ^ 2) =
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ := by rw [neg_sq]; rfl
  have hrad1 : √(((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) ^ 2 +
      (anisoScaleFactor q * σ₁) ^ 2) = anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ := by
    rw [anisoCoordRadius_sq_right hΔ, Real.sqrt_sq hR.le]
  refine ⟨h0, h1, ?_, ?_, ?_, ?_⟩
  · have hc := Real.norm_mul_cos_arctan2 (anisoScaleFactor q * σ₀)
      (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
    rwa [hrad0, ← anisoCoordTheta0_apply] at hc
  · have hs := Real.norm_mul_sin_arctan2 (anisoScaleFactor q * σ₀)
      (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
    rwa [hrad0, ← anisoCoordTheta0_apply] at hs
  · have hc := Real.norm_mul_cos_arctan2 (anisoScaleFactor q * σ₁)
      ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
    rwa [hrad1, ← anisoCoordTheta1_apply] at hc
  · have hs := Real.norm_mul_sin_arctan2 (anisoScaleFactor q * σ₁)
      ((μ₁ - μ₀) - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
    rwa [hrad1, ← anisoCoordTheta1_apply] at hs

private lemma sin_two_mul_arctan (u : ℝ) : Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [two_mul, Real.sin_add, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 ≤ 1 + u ^ 2 := by positivity
  calc u / √(1 + u ^ 2) * (1 / √(1 + u ^ 2)) + 1 / √(1 + u ^ 2) * (u / √(1 + u ^ 2))
      = 2 * u / (√(1 + u ^ 2) * √(1 + u ^ 2)) := by ring
    _ = 2 * u / (1 + u ^ 2) := by rw [Real.mul_self_sqrt hpos]

private lemma cos_two_mul_arctan (u : ℝ) :
    Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  rw [two_mul, Real.cos_add, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 ≤ 1 + u ^ 2 := by positivity
  calc 1 / √(1 + u ^ 2) * (1 / √(1 + u ^ 2)) - u / √(1 + u ^ 2) * (u / √(1 + u ^ 2))
      = (1 - u ^ 2) / (√(1 + u ^ 2) * √(1 + u ^ 2)) := by ring
    _ = (1 - u ^ 2) / (1 + u ^ 2) := by rw [Real.mul_self_sqrt hpos]

private lemma sin_two_mul_arctan_exp_neg (s : ℝ) :
    Real.sin (2 * Real.arctan (Real.exp (-s))) = (Real.cosh s)⁻¹ := by
  rw [sin_two_mul_arctan, Real.cosh_eq, Real.exp_neg]
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp

private lemma cos_two_mul_arctan_exp_neg (s : ℝ) :
    Real.cos (2 * Real.arctan (Real.exp (-s))) = Real.tanh s := by
  rw [cos_two_mul_arctan, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp

private lemma tan_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < Real.tan (θ / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])

/-- Strict positivity of `sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t)` for `1 / 2 < q` and `0 < σ₀`. -/
theorem sin_anisoCoordAngle_pos {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hq : 1 / 2 < q) (hσ₀ : 0 < σ₀)
    (t : ℝ) : 0 < Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by
  have hθ0 := arctan2_mem_Ioo_pi_of_pos (mul_pos (anisoScaleFactor_pos hq) hσ₀)
    (-anisoCoordCenter q μ₀ σ₀ μ₁ σ₁)
  have hu : 0 < Real.exp (anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ * t) *
      Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2) :=
    mul_pos (Real.exp_pos _) (tan_half_pos_of_mem_Ioo hθ0)
  rw [anisoCoordAngle_apply, sin_two_mul_arctan]; positivity

/-- Semicircle locus equation `(μ_i(t) - μ_{0,i} - μ_{c,i})^2 + (λ * σ_i(t))^2 = R_i^2`
(`eq:aniso-circle`) along the non-vertical branch `μ₁ - μ₀ ≠ 0`. -/
theorem anisoCoord_circle_eq {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hq : 1 / 2 < q)
    (hΔ : μ₁ - μ₀ ≠ 0) (t : ℝ) :
    (anisoCoordLoc q μ₀ σ₀ μ₁ σ₁ t - μ₀ - anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) ^ 2 +
        (anisoScaleFactor q * anisoCoordScale q μ₀ σ₀ μ₁ σ₁ t) ^ 2 =
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ ^ 2 := by
  have hlam : anisoScaleFactor q ≠ 0 := (anisoScaleFactor_pos hq).ne'
  rw [anisoCoordLoc_apply, anisoCoordScale_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hΔ,
    ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
  set R := anisoCoordRadius q μ₀ σ₀ μ₁ σ₁
  set θ := anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t
  calc (μ₀ + anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ + R * Real.cos θ - μ₀ -
          anisoCoordCenter q μ₀ σ₀ μ₁ σ₁) ^ 2 +
        (anisoScaleFactor q * ((R / anisoScaleFactor q) * Real.sin θ)) ^ 2
      = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          field_simp [hlam]; ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Endpoint recovery and strict scale positivity for `(anisoGeodesicLoc, anisoGeodesicScale)`. -/
theorem anisoGeodesic_endpoints_and_pos {ι : Type*} {q : ℝ} (hq : 1 / 2 < q)
    {σ₀ σ₁ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ₀ i ∧ 0 < σ₁ i)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) :
    anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁ 0 = μ₀ ∧
      anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁ 1 = μ₁ ∧
      anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ 0 = σ₀ ∧
      anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ 1 = σ₁ ∧
      ∀ t i, 0 < anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ t i := by
  have hlam := anisoScaleFactor_pos hq
  have hcoord : ∀ i,
      anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) 0 = μ₀ i ∧
        anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) 1 = μ₁ i ∧
        anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) 0 = σ₀ i ∧
        anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) 1 = σ₁ i ∧
        ∀ t, 0 < anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t := fun i ↦ by
    rcases hσ i with ⟨h0, h1⟩
    by_cases hΔ : μ₁ i - μ₀ i = 0
    · have hμeq : μ₁ i = μ₀ i := sub_eq_zero.mp hΔ
      refine ⟨by rw [anisoCoordLoc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h],
        by rw [anisoCoordLoc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h, hμeq],
        by rw [anisoCoordScale_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h]; simp,
        by rw [anisoCoordScale_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h]; simp,
        fun t ↦ by
          rw [anisoCoordScale_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h]
          exact mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos h1 _)⟩
    · obtain ⟨hθ0, hθ1, hc0, hs0, hc1, hs1⟩ := anisoCoord_polar_endpoints hq h0 h1 hΔ
      have ht0 := tan_half_pos_of_mem_Ioo hθ0
      have ht1 := tan_half_pos_of_mem_Ioo hθ1
      have hang0 : anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) 0 =
          anisoCoordTheta0 q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) := by
        rw [anisoCoordAngle_apply, mul_zero, Real.exp_zero, one_mul,
          Real.arctan_tan (by linarith [hθ0.1, Real.pi_pos]) (by linarith [hθ0.2])]; ring
      have hang1 : anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) 1 =
          anisoCoordTheta1 q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) := by
        rw [anisoCoordAngle_apply, mul_one, anisoCoordSignedSpeed_apply,
          Real.exp_log (div_pos ht1 ht0), div_mul_cancel₀ _ ht0.ne',
          Real.arctan_tan (by linarith [hθ1.1, Real.pi_pos]) (by linarith [hθ1.2])]; ring
      refine ⟨?_, ?_, ?_, ?_, fun t ↦ ?_⟩
      · rw [anisoCoordLoc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ, hang0, hc0]; ring
      · rw [anisoCoordLoc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ, hang1, hc1]; ring
      · rw [anisoCoordScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ, hang0,
          div_mul_eq_mul_div, hs0, mul_div_cancel_left₀ _ hlam.ne']
      · rw [anisoCoordScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ, hang1,
          div_mul_eq_mul_div, hs1, mul_div_cancel_left₀ _ hlam.ne']
      · rw [anisoCoordScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
        exact mul_pos (div_pos (anisoCoordRadius_pos hq h0 _ _ _) hlam)
          (sin_anisoCoordAngle_pos hq h0 t)
  exact ⟨by ext i; exact (hcoord i).1, by ext i; exact (hcoord i).2.1,
    by ext i; exact (hcoord i).2.2.1, by ext i; exact (hcoord i).2.2.2.1,
    fun t i ↦ (hcoord i).2.2.2.2 t⟩

/-- Derivative `dθ_i/dt = L_i * sin(θ_i(t))` of `anisoCoordAngle`. -/
theorem hasDerivAt_anisoCoordAngle (q μ₀ σ₀ μ₁ σ₁ t : ℝ) :
    HasDerivAt (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁)
      (anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ * Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t)) t := by
  set L := anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁
  set a := Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)
  let u : ℝ → ℝ := fun s ↦ Real.exp (L * s) * a
  have hu : HasDerivAt u (L * u t) t := by
    refine (((hasDerivAt_id t).const_mul L).exp.mul_const a).congr_deriv ?_
    simp only [u, id_eq]; ring
  have hpos : 1 + u t ^ 2 ≠ 0 := by positivity
  change HasDerivAt (fun s ↦ 2 * Real.arctan (u s)) (L * Real.sin (2 * Real.arctan (u t))) t
  refine (hu.arctan.const_mul 2).congr_deriv ?_
  rw [sin_two_mul_arctan]; field_simp [hpos]

/-- Coordinate derivatives `(dμ_i/dt, dσ_i/dt)` along the semicircle branch `μ₁ - μ₀ ≠ 0`. -/
theorem hasDerivAt_anisoCoord_of_ne {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hΔ : μ₁ - μ₀ ≠ 0) (t : ℝ) :
    HasDerivAt (anisoCoordLoc q μ₀ σ₀ μ₁ σ₁)
        (-anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ *
          Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) ^ 2) t ∧
      HasDerivAt (anisoCoordScale q μ₀ σ₀ μ₁ σ₁)
        ((anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ / anisoScaleFactor q) *
          anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁ *
          Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) *
          Real.cos (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t)) t := by
  have hθ := hasDerivAt_anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t
  have hloc : anisoCoordLoc q μ₀ σ₀ μ₁ σ₁ = fun s ↦ μ₀ + anisoCoordCenter q μ₀ σ₀ μ₁ σ₁ +
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ s) :=
    funext fun s ↦ by rw [anisoCoordLoc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
  have hsc : anisoCoordScale q μ₀ σ₀ μ₁ σ₁ = fun s ↦
      (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ / anisoScaleFactor q) *
        Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ s) :=
    funext fun s ↦ by rw [anisoCoordScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
  rw [hloc, hsc]
  exact ⟨((hθ.cos.const_mul _).const_add _).congr_deriv (by ring),
    (hθ.sin.const_mul _).congr_deriv (by ring)⟩

/-- Coordinate derivatives `(dμ_i/dt, dσ_i/dt)` along the vertical branch `μ₁ - μ₀ = 0`. -/
theorem hasDerivAt_anisoCoord_of_eq {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hΔ : μ₁ - μ₀ = 0) (t : ℝ) :
    HasDerivAt (anisoCoordLoc q μ₀ σ₀ μ₁ σ₁) 0 t ∧
      HasDerivAt (anisoCoordScale q μ₀ σ₀ μ₁ σ₁)
        ((Real.log σ₁ - Real.log σ₀) * anisoCoordScale q μ₀ σ₀ μ₁ σ₁ t) t := by
  have hloc : anisoCoordLoc q μ₀ σ₀ μ₁ σ₁ = fun _ ↦ μ₀ :=
    funext fun _ ↦ by rw [anisoCoordLoc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h]
  have hsc_exp : ∀ s, σ₀ ^ (1 - s) * σ₁ ^ s =
      σ₀ * Real.exp ((Real.log σ₁ - Real.log σ₀) * s) := fun s ↦ by
    rw [Real.rpow_def_of_pos hσ₀, Real.rpow_def_of_pos hσ₁, ← Real.exp_add]
    calc Real.exp (Real.log σ₀ * (1 - s) + Real.log σ₁ * s)
        = Real.exp (Real.log σ₀ + (Real.log σ₁ - Real.log σ₀) * s) := by congr 1; ring
      _ = σ₀ * Real.exp ((Real.log σ₁ - Real.log σ₀) * s) := by rw [Real.exp_add, Real.exp_log hσ₀]
  have hsc : anisoCoordScale q μ₀ σ₀ μ₁ σ₁ =
      fun s ↦ σ₀ * Real.exp ((Real.log σ₁ - Real.log σ₀) * s) :=
    funext fun s ↦ by rw [anisoCoordScale_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h, hsc_exp]
  refine ⟨by rw [hloc]; exact hasDerivAt_const t μ₀, ?_⟩
  rw [hsc]
  exact ((((hasDerivAt_id t).const_mul (Real.log σ₁ - Real.log σ₀)).exp).const_mul
    σ₀).congr_deriv (by simp only [id_eq]; ring)

/-- Per-coordinate geodesic ODEs (`eq:aniso-geod-eq`) for both `Δ_i ≠ 0` and `Δ_i = 0`. -/
theorem anisoGeodesic_ode {ι : Type*} {q : ℝ} (hq : 1 / 2 < q)
    {σ₀ σ₁ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ₀ i ∧ 0 < σ₁ i)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    let μi := fun s ↦ anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁ s i
    let σi := fun s ↦ anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ s i
    deriv (deriv μi) t - (2 / σi t) * deriv μi t * deriv σi t = 0 ∧
      deriv (deriv σi) t +
          (anisoFisherLocConst q / (anisoFisherScaleConst q * σi t)) * (deriv μi t) ^ 2 -
          (1 / σi t) * (deriv σi t) ^ 2 = 0 := by
  intro μi σi
  rcases hσ i with ⟨h0, h1⟩
  have hμc := anisoFisherLocConst_pos hq
  have hσc := anisoFisherScaleConst_pos hq
  have hlam := anisoScaleFactor_pos hq
  have hlam2 := anisoScaleFactor_sq hq
  have hσt : 0 < σi t := (anisoGeodesic_endpoints_and_pos hq hσ μ₀ μ₁).2.2.2.2 t i
  by_cases hΔ : μ₁ i - μ₀ i = 0
  · have hd1 : deriv μi = fun _ ↦ 0 :=
      funext fun s ↦ (hasDerivAt_anisoCoord_of_eq h0 h1 hΔ s).1.deriv
    have hd2 : deriv σi = fun s ↦ (Real.log (σ₁ i) - Real.log (σ₀ i)) * σi s :=
      funext fun s ↦ (hasDerivAt_anisoCoord_of_eq h0 h1 hΔ s).2.deriv
    have hdd2 : HasDerivAt (deriv σi) ((Real.log (σ₁ i) - Real.log (σ₀ i)) ^ 2 * σi t) t := by
      rw [hd2]
      exact (((hasDerivAt_anisoCoord_of_eq h0 h1 hΔ t).2).const_mul _).congr_deriv
        (by dsimp only [σi]; simp only [anisoGeodesicScale_apply]; ring)
    rw [hd1, deriv_const, hdd2.deriv, hd2]
    exact ⟨by ring, by field_simp [hσt.ne']; ring⟩
  · set R := anisoCoordRadius q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)
    set L := anisoCoordSignedSpeed q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)
    set θ := anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)
    have hθ := hasDerivAt_anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t
    have hdμ : deriv μi = fun s ↦ -R * L * Real.sin (θ s) ^ 2 :=
      funext fun s ↦ (hasDerivAt_anisoCoord_of_ne hΔ s).1.deriv
    have hdσ : deriv σi =
        fun s ↦ (R / anisoScaleFactor q) * L * Real.sin (θ s) * Real.cos (θ s) :=
      funext fun s ↦ (hasDerivAt_anisoCoord_of_ne hΔ s).2.deriv
    have hddμ :
        HasDerivAt (deriv μi) (-2 * R * L ^ 2 * Real.sin (θ t) ^ 2 * Real.cos (θ t)) t := by
      rw [hdμ]
      refine ((hθ.sin.pow 2).const_mul (-R * L)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hddσ : HasDerivAt (deriv σi) ((R / anisoScaleFactor q) * L ^ 2 * Real.sin (θ t) *
        (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2)) t := by
      have hdσ' : deriv σi = fun s ↦
          ((R / anisoScaleFactor q) * L) * (Real.sin (θ s) * Real.cos (θ s)) := by
        rw [hdσ]; funext s; ring
      rw [hdσ']
      have hp : HasDerivAt (fun s ↦ Real.sin (θ s) * Real.cos (θ s))
          (L * Real.sin (θ t) * (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2)) t :=
        (hθ.sin.mul hθ.cos).congr_deriv (by ring)
      exact (hp.const_mul ((R / anisoScaleFactor q) * L)).congr_deriv (by ring)
    have hσ_val : σi t = (R / anisoScaleFactor q) * Real.sin (θ t) := by
      dsimp only [σi]; rw [anisoGeodesicScale_apply, anisoCoordScale_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
    have hsin_ne : Real.sin (θ t) ≠ 0 := (sin_anisoCoordAngle_pos hq h0 t).ne'
    have hR_ne : R ≠ 0 := (anisoCoordRadius_pos hq h0 _ _ _).ne'
    rw [hddμ.deriv, hddσ.deriv, hdμ, hdσ, hσ_val]
    constructor
    · field_simp [hlam.ne', hsin_ne, hR_ne]; ring
    · have hc_ratio :
          anisoFisherLocConst q = anisoFisherScaleConst q / anisoScaleFactor q ^ 2 := by
        rw [hlam2]; field_simp [hμc.ne', hσc.ne']
      rw [hc_ratio]; field_simp [hσc.ne', hlam.ne', hsin_ne, hR_ne]; ring

/-- Equivalent hyperbolic (`sech`/`tanh`) parametrization (`eq:aniso-hyper`) for `Δ_i ≠ 0`. -/
theorem anisoGeodesic_hyperbolic {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hq : 1 / 2 < q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hΔ : μ₁ - μ₀ ≠ 0) :
    ∃ ω κ α : ℝ,
      0 < ω ∧ 0 < κ ∧
      anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ = anisoScaleFactor q * ω / κ ∧
      (ω / κ) * (Real.cosh α)⁻¹ = σ₀ ∧
      (ω / κ) * (Real.cosh (ω + α))⁻¹ = σ₁ ∧
      Real.tanh (ω + α) - Real.tanh α ≠ 0 ∧
      κ = |μ₁ - μ₀| * √(anisoFisherLocConst q / anisoFisherScaleConst q) *
        (κ ^ 2 / (ω * (Real.tanh (ω + α) - Real.tanh α))) ∧
      ∀ t : ℝ,
        anisoCoordLoc q μ₀ σ₀ μ₁ σ₁ t =
            μ₀ + (μ₁ - μ₀) * ((Real.tanh (ω * t + α) - Real.tanh α) /
              (Real.tanh (ω + α) - Real.tanh α)) ∧
          anisoCoordScale q μ₀ σ₀ μ₁ σ₁ t = (ω / κ) * (Real.cosh (ω * t + α))⁻¹ := by
  obtain ⟨hθ0, hθ1, hc0, hs0, hc1, hs1⟩ := anisoCoord_polar_endpoints hq hσ₀ hσ₁ hΔ
  have hμc := anisoFisherLocConst_pos hq
  have hσc := anisoFisherScaleConst_pos hq
  have hlam := anisoScaleFactor_pos hq
  have hR := anisoCoordRadius_pos hq hσ₀ μ₀ μ₁ σ₁
  have ht0 := tan_half_pos_of_mem_Ioo hθ0
  have ht1 := tan_half_pos_of_mem_Ioo hθ1
  set L := anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁
  set R := anisoCoordRadius q μ₀ σ₀ μ₁ σ₁
  have hcos_diff : Real.cos (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁) -
      Real.cos (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁) = (μ₁ - μ₀) / R := by
    field_simp [hR.ne']; linarith [hc0, hc1]
  let sgn : ℝ := if 0 < μ₁ - μ₀ then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_abs : sgn * (μ₁ - μ₀) = |μ₁ - μ₀| := by
    dsimp only [sgn]; split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hΔ)]
  let ω : ℝ := sgn * (-L)
  let κ : ℝ := anisoScaleFactor q * ω / R
  let α : ℝ := sgn * (-Real.log (Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)))
  let sBase : ℝ → ℝ := fun t ↦ -L * t - Real.log (Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2))
  have hs_rel : ∀ t, ω * t + α = sgn * sBase t := fun t ↦ by dsimp only [ω, α, sBase]; ring
  have hang_eq : ∀ t,
      anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t = 2 * Real.arctan (Real.exp (-sBase t)) := fun t ↦ by
    rw [anisoCoordAngle_apply]; congr 2
    rw [show -sBase t = L * t + Real.log (Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2)) by
      dsimp only [sBase]; ring, Real.exp_add, Real.exp_log ht0]
  have hsech :
      ∀ t, (Real.cosh (ω * t + α))⁻¹ = Real.sin (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by
    intro t; rw [hang_eq t, sin_two_mul_arctan_exp_neg, hs_rel t]
    dsimp only [sgn]; split_ifs <;> simp [Real.cosh_neg]
  have htanh : ∀ t,
      Real.tanh (ω * t + α) = sgn * Real.cos (anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ t) := by
    intro t; rw [hang_eq t, cos_two_mul_arctan_exp_neg, hs_rel t]
    dsimp only [sgn]; split_ifs <;> simp [Real.tanh_neg]
  have h0_angle : anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ 0 = anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ := by
    rw [anisoCoordAngle_apply, mul_zero, Real.exp_zero, one_mul,
      Real.arctan_tan (by linarith [hθ0.1, Real.pi_pos]) (by linarith [hθ0.2])]; ring
  have h1_angle : anisoCoordAngle q μ₀ σ₀ μ₁ σ₁ 1 = anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ := by
    rw [anisoCoordAngle_apply, mul_one, anisoCoordSignedSpeed_apply,
      Real.exp_log (div_pos ht1 ht0), div_mul_cancel₀ _ ht0.ne',
      Real.arctan_tan (by linarith [hθ1.1, Real.pi_pos]) (by linarith [hθ1.2])]; ring
  have htanh_diff : Real.tanh (ω + α) - Real.tanh α = |μ₁ - μ₀| / R := by
    have ht1' := htanh 1; rw [mul_one, h1_angle] at ht1'
    have ht0' := htanh 0; rw [mul_zero, zero_add, h0_angle] at ht0'
    rw [ht1', ht0', ← mul_sub, hcos_diff, ← mul_div_assoc, hsgn_abs]
  have htd_pos : 0 < Real.tanh (ω + α) - Real.tanh α := by
    rw [htanh_diff]; exact div_pos (abs_pos.mpr hΔ) hR
  have hω_pos : 0 < ω := by
    by_contra hle
    have hexp_le : Real.exp (2 * (ω + α)) ≤ Real.exp (2 * α) :=
      Real.exp_le_exp.mpr (by linarith)
    have ht_eq : ∀ u, Real.tanh u = 1 - 2 / (Real.exp (2 * u) + 1) := fun u ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
        show 2 * u = u + u by ring, Real.exp_add]
      have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      field_simp; ring
    have hdiv_ge : 2 / (Real.exp (2 * α) + 1) ≤ 2 / (Real.exp (2 * (ω + α)) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
    linarith [ht_eq α, ht_eq (ω + α), htd_pos]
  have hκ_pos : 0 < κ := div_pos (mul_pos hlam hω_pos) hR
  have hωκ : ω / κ = R / anisoScaleFactor q := by
    dsimp only [κ]; field_simp [hlam.ne', hω_pos.ne', hR.ne']
  refine ⟨ω, κ, α, hω_pos, hκ_pos, ?_, ?_, ?_, htd_pos.ne', ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · dsimp only [κ]; field_simp [hlam.ne', hω_pos.ne', hR.ne']
  · have hs0' := hsech 0; rw [mul_zero, zero_add, h0_angle] at hs0'
    rw [hωκ, hs0']; field_simp [hlam.ne']; linarith [hs0]
  · have hs1' := hsech 1; rw [mul_one, h1_angle] at hs1'
    rw [hωκ, hs1']; field_simp [hlam.ne']; linarith [hs1]
  · have hsqrt_inv :
        √(anisoFisherLocConst q / anisoFisherScaleConst q) = (anisoScaleFactor q)⁻¹ := by
      rw [anisoScaleFactor_apply, ← Real.sqrt_inv, inv_div]
    rw [hsqrt_inv, htanh_diff]
    have habs_ne : |μ₁ - μ₀| ≠ 0 := abs_ne_zero.mpr hΔ
    dsimp only [κ]; field_simp [habs_ne, hlam.ne', hω_pos.ne', hR.ne']
  · have ht0' := htanh 0; rw [mul_zero, zero_add, h0_angle] at ht0'
    rw [anisoCoordLoc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ, htanh t, htanh_diff,
      ht0', ← hsgn_abs, ← mul_sub]
    field_simp [hsgn_ne, hΔ, hR.ne']; linarith [hc0]
  · rw [anisoCoordScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ, hωκ, hsech t]

/-- Equality `|L_i| = anisoCoordLogLength q μ₀ σ₀ μ₁ σ₁` along the semicircle branch (`Δ_i ≠ 0`). -/
theorem abs_anisoCoordSignedSpeed_eq_logLength {q μ₀ σ₀ μ₁ σ₁ : ℝ} (hq : 1 / 2 < q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hΔ : μ₁ - μ₀ ≠ 0) :
    |anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁| = anisoCoordLogLength q μ₀ σ₀ μ₁ σ₁ := by
  obtain ⟨hθ0, hθ1, hc0, hs0, hc1, hs1⟩ := anisoCoord_polar_endpoints hq hσ₀ hσ₁ hΔ
  have hμc := anisoFisherLocConst_pos hq
  have hσc := anisoFisherScaleConst_pos hq
  have hlam := anisoScaleFactor_pos hq
  have hlam2 := anisoScaleFactor_sq hq
  have hR := anisoCoordRadius_pos hq hσ₀ μ₀ μ₁ σ₁
  have ht0 := tan_half_pos_of_mem_Ioo hθ0
  have ht1 := tan_half_pos_of_mem_Ioo hθ1
  have hhalf : ∀ {θ : ℝ}, θ ∈ Ioo 0 Real.pi →
      Real.tan (θ / 2) = (1 - Real.cos θ) / Real.sin θ ∧
        (Real.tan (θ / 2))⁻¹ = (1 + Real.cos θ) / Real.sin θ := fun {θ} hθ ↦ by
    have hsinα : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
    have hcosα : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have h2α : θ = 2 * (θ / 2) := by ring
    have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      conv_lhs => rw [h2α, Real.sin_two_mul]
    have hc2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [h2α, Real.cos_two_mul']
    have hsc1 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [Real.tan_eq_sin_div_cos, inv_div, hs2, hc2]
    exact ⟨by field_simp [hsinα.ne', hcosα.ne']; nlinarith [hsc1],
      by field_simp [hsinα.ne', hcosα.ne']; nlinarith [hsc1]⟩
  set L := anisoCoordSignedSpeed q μ₀ σ₀ μ₁ σ₁
  have hcosh : Real.cosh |L| =
      1 + (anisoFisherLocConst q * (μ₁ - μ₀) ^ 2 + anisoFisherScaleConst q * (σ₁ - σ₀) ^ 2) /
        (2 * anisoFisherScaleConst q * σ₀ * σ₁) := by
    have hexpL : Real.exp L = Real.tan (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ / 2) /
        Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2) := Real.exp_log (div_pos ht1 ht0)
    have hsym : (Real.exp L + (Real.exp L)⁻¹) / 2 =
        (Real.tan (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ / 2) *
          (Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2))⁻¹ +
        Real.tan (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁ / 2) *
          (Real.tan (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁ / 2))⁻¹) / 2 := by
      rw [hexpL, inv_div]; simp only [div_eq_mul_inv]
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_neg, hsym,
      (hhalf hθ1).2, (hhalf hθ0).2, (hhalf hθ1).1, (hhalf hθ0).1]
    have hs0_ne : Real.sin (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hs0; exact (mul_pos hlam hσ₀).ne' hs0.symm
    have hs1_ne : Real.sin (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hs1; exact (mul_pos hlam hσ₁).ne' hs1.symm
    have hcs_alg : ((1 - Real.cos (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁)) /
          Real.sin (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁) *
          ((1 + Real.cos (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁)) /
            Real.sin (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁)) +
        (1 - Real.cos (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁)) /
          Real.sin (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁) *
          ((1 + Real.cos (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁)) /
            Real.sin (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁))) / 2 =
        (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ ^ 2 -
          (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁)) *
          (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.cos (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁))) /
        ((anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.sin (anisoCoordTheta0 q μ₀ σ₀ μ₁ σ₁)) *
          (anisoCoordRadius q μ₀ σ₀ μ₁ σ₁ * Real.sin (anisoCoordTheta1 q μ₀ σ₀ μ₁ σ₁))) := by
      field_simp [hs0_ne, hs1_ne, hR.ne']; ring
    rw [hcs_alg, hc0, hc1, hs0, hs1, anisoCoordRadius_apply, Real.sq_sqrt (by positivity),
      anisoCoordCenter_apply]
    have hlam_mul : (anisoScaleFactor q * σ₀) * (anisoScaleFactor q * σ₁) =
        (anisoFisherScaleConst q / anisoFisherLocConst q) * σ₀ * σ₁ := by
      calc (anisoScaleFactor q * σ₀) * (anisoScaleFactor q * σ₁)
          = anisoScaleFactor q ^ 2 * σ₀ * σ₁ := by ring
        _ = (anisoFisherScaleConst q / anisoFisherLocConst q) * σ₀ * σ₁ := by rw [hlam2]
    have hlam_sq0 : (anisoScaleFactor q * σ₀) ^ 2 = anisoScaleFactor q ^ 2 * σ₀ ^ 2 := by ring
    rw [hlam_mul, hlam_sq0, hlam2]
    field_simp [hΔ, hμc.ne', hσc.ne', hσ₀.ne', hσ₁.ne']; ring
  rw [anisoCoordLogLength_apply, ← hcosh, Real.arcosh_cosh (abs_nonneg _)]

/-- Equality `|log σ₁ - log σ₀| = anisoCoordLogLength q μ₀ σ₀ μ₀ σ₁` along the vertical branch. -/
theorem abs_log_div_eq_logLength {q μ₀ σ₀ σ₁ : ℝ} (hq : 1 / 2 < q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    |Real.log σ₁ - Real.log σ₀| = anisoCoordLogLength q μ₀ σ₀ μ₀ σ₁ := by
  have hσc := anisoFisherScaleConst_pos hq
  have hcosh : Real.cosh |Real.log σ₁ - Real.log σ₀| =
      1 + (anisoFisherLocConst q * (μ₀ - μ₀) ^ 2 + anisoFisherScaleConst q * (σ₁ - σ₀) ^ 2) /
        (2 * anisoFisherScaleConst q * σ₀ * σ₁) := by
    rw [Real.cosh_abs, Real.cosh_eq, ← Real.log_div hσ₁.ne' hσ₀.ne',
      Real.exp_neg, Real.exp_log (div_pos hσ₁ hσ₀), sub_self]
    field_simp [hσc.ne', hσ₀.ne', hσ₁.ne']; ring
  rw [anisoCoordLogLength_apply, ← hcosh, Real.arcosh_cosh (abs_nonneg _)]

/-- Symmetric boundary specialization (`anisotropic_geodesic.tex:167–170`) at `μ₀ = 0`, `σ₀ = 1`. -/
theorem anisoCoordLogLength_zero_one (q x₁ σ_min : ℝ) :
    anisoCoordLogLength q 0 1 x₁ σ_min =
      Real.arcosh (1 + (anisoFisherLocConst q * x₁ ^ 2 +
        anisoFisherScaleConst q * (σ_min - 1) ^ 2) / (2 * anisoFisherScaleConst q * σ_min)) := by
  rw [anisoCoordLogLength_apply]; congr 2; ring

end PerCoordinateGeodesic

end Papers.arxiv_2609_34613

end
end
