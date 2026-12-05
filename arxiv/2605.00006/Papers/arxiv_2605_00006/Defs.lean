module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Discrete Quantization on Spherical Geometries

This file establishes the geometric carriers, parametrizations, geodesic offset kernel, discrete
quantization distortion, and block-cost functions for `arXiv:2605.00006`
(`Revisioin2.tex`, Sections 1--6).

All spherical objects are formalized on the canonical unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` equipped with the geodesic distance
`Metric.sphericalDist` and nearest-codepoint distance `Metric.sphereSetDist` from
`PaperLib.Geometry.Sphere.VoronoiComparison`.

## Main declarations

- `UnitSphere2`: the unit sphere `S^2 ⊂ ℝ^3`.
- `spherePoint`: latitude-longitude parametrization `(cos φ cos θ, cos φ sin θ, sin φ) ∈ S^2`.
- `smallCircle`, `equator`, `twoSmallCircles`: the supporting circles of Models I--III.
- `sigma`: equal-latitude geodesic offset `σ(φ₀, Δθ) = arccos(sin² φ₀ + cos² φ₀ cos Δθ)`.
- `discreteDistortion`, `constrainedQuantError`, `quantError`: finite-support squared geodesic
  quantization distortion and optimal `n`-quantization error.
- `smallCircleSample`, `equatorSample`, `twoCircleSample`: uniformly spaced sample supports for
  Models I--III.
- `blockAvgSq`, `blockTotalDistEquator`, `paperBlockDist`, `smallCircleBlockDist`: 1D and
  small-circle block distortion quantities.
- `rotateZ`, `reflectXZ`: rotational and reflectional isometries of `S^2` generating the
  dihedral symmetry action on latitude circles.

## Source correspondence

- `\label{def:sigma}` (`Revisioin2.tex:378-391`): `sigma`, `sphericalDist_spherePoint_same_lat`.
- Section 1 (`Revisioin2.tex:227-244`): `discreteDistortion`, `quantError`,
  `constrainedQuantError`.
- Section 2.2 (`Revisioin2.tex:437-473`): `spherePoint`, `smallCircle`, `equator`.
- Section 3.1 (`Revisioin2.tex:544-563`): `blockAvgSq`.
- Section 4.1 (`Revisioin2.tex:689-712`): `equatorSample`, `blockTotalDistEquator`.
- Section 5.1 (`Revisioin2.tex:896-906`): `twoSmallCircles`, `twoCircleSample`,
  `smallCircleBlockDist`.
- Section 6.1 (`Revisioin2.tex:1495-1512`): `smallCircleSample`.
-/

namespace Papers.arxiv_2605_00006

open scoped RealInnerProductSpace

/-- The canonical unit sphere `S^2 = {x ∈ ℝ^3 : ‖x‖ = 1}`. -/
public abbrev UnitSphere2 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable section

public section

/-- The Euclidean coordinate vector `(cos φ cos θ, cos φ sin θ, sin φ)` in `ℝ^3`. -/
def sphereVec (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, Real.sin φ]

lemma sphereVec_def (φ θ : ℝ) :
    sphereVec φ θ =
      WithLp.toLp 2 ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, Real.sin φ] := by
  rfl

@[simp]
lemma sphereVec_zero (φ θ : ℝ) : sphereVec φ θ 0 = Real.cos φ * Real.cos θ := by rfl

@[simp]
lemma sphereVec_one (φ θ : ℝ) : sphereVec φ θ 1 = Real.cos φ * Real.sin θ := by rfl

@[simp]
lemma sphereVec_two (φ θ : ℝ) : sphereVec φ θ 2 = Real.sin φ := by rfl

/-- Exact Euclidean inner product of two spherical coordinate vectors. -/
theorem inner_sphereVec (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    ⟪sphereVec φ₁ θ₁, sphereVec φ₂ θ₂⟫ =
      Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    sphereVec_zero, sphereVec_one, sphereVec_two, Real.cos_sub]
  ring

/-- Every spherical coordinate vector has unit Euclidean norm. -/
theorem norm_sphereVec (φ θ : ℝ) : ‖sphereVec φ θ‖ = 1 := by
  have hsq : ‖sphereVec φ θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sphereVec, sub_self, Real.cos_zero, mul_one]
    have h := Real.sin_sq_add_cos_sq φ
    linarith [sq (Real.sin φ), sq (Real.cos φ)]
  nlinarith [norm_nonneg (sphereVec φ θ)]

/-- Every spherical coordinate vector lies on the unit sphere `S^2`. -/
theorem sphereVec_mem_sphere (φ θ : ℝ) :
    sphereVec φ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp [norm_sphereVec]

/-- Latitude-longitude parametrization `x(φ, θ) ∈ S^2`. -/
def spherePoint (φ θ : ℝ) : UnitSphere2 :=
  ⟨sphereVec φ θ, sphereVec_mem_sphere φ θ⟩

lemma spherePoint_def (φ θ : ℝ) :
    spherePoint φ θ = ⟨sphereVec φ θ, sphereVec_mem_sphere φ θ⟩ := by
  rfl

@[simp]
lemma coe_spherePoint (φ θ : ℝ) :
    ((spherePoint φ θ : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) = sphereVec φ θ := by
  rfl

/-- Inner product of two parametrized points on `S^2`. -/
theorem inner_spherePoint (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    ⟪(spherePoint φ₁ θ₁ : EuclideanSpace ℝ (Fin 3)),
      (spherePoint φ₂ θ₂ : EuclideanSpace ℝ (Fin 3))⟫ =
      Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂) :=
  inner_sphereVec φ₁ θ₁ φ₂ θ₂

/-- Periodicity of `spherePoint` in longitude by `2π`. -/
@[simp]
theorem spherePoint_add_two_pi (φ θ : ℝ) :
    spherePoint φ (θ + 2 * Real.pi) = spherePoint φ θ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [sphereVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity of `spherePoint` in longitude by integer multiples of `2π`. -/
theorem spherePoint_add_int_mul_two_pi (φ θ : ℝ) (k : ℤ) :
    spherePoint φ (θ + (k : ℝ) * (2 * Real.pi)) = spherePoint φ θ := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [sphereVec_def, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Antipodal map in spherical coordinates: `-x(φ, θ) = x(-φ, θ + π)`. -/
theorem neg_spherePoint (φ θ : ℝ) :
    -spherePoint φ θ = spherePoint (-φ) (θ + Real.pi) := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [sphereVec_def, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi]

/-- Two points at the same non-polar latitude coincide iff their longitudes differ by `2πk`. -/
theorem spherePoint_eq_iff {φ θ₁ θ₂ : ℝ} (hcos : Real.cos φ ≠ 0) :
    spherePoint φ θ₁ = spherePoint φ θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h0 : Real.cos φ * Real.cos θ₁ = Real.cos φ * Real.cos θ₂ := by
      have := congr_arg (fun p : UnitSphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0) h
      simpa using this
    have h1 : Real.cos φ * Real.sin θ₁ = Real.cos φ * Real.sin θ₂ := by
      have := congr_arg (fun p : UnitSphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 1) h
      simpa using this
    have hc : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hcos h0
    have hs : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hcos h1
    have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hc, hs]
      have := Real.cos_sq_add_sin_sq θ₂
      linarith [sq (Real.cos θ₂), sq (Real.sin θ₂)]
    rw [Real.cos_eq_one_iff] at hcos_sub
    rcases hcos_sub with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    have hθ : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by linarith
    rw [hθ, spherePoint_add_int_mul_two_pi]

/-- Geodesic distance between two points parametrized in latitude-longitude coordinates. -/
theorem sphericalDist_spherePoint (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    Metric.sphericalDist (spherePoint φ₁ θ₁) (spherePoint φ₂ θ₂) =
      Real.arccos
        (Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂)) := by
  rw [Metric.sphericalDist_def, inner_spherePoint]

/-- The equal-latitude geodesic offset kernel
`σ(φ₀, Δθ) = arccos(sin² φ₀ + cos² φ₀ cos Δθ)`. -/
def sigma (φ₀ Δθ : ℝ) : ℝ :=
  Real.arccos (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos Δθ)

lemma sigma_def (φ₀ Δθ : ℝ) :
    sigma φ₀ Δθ = Real.arccos (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos Δθ) := by
  rfl

/-- Geodesic distance between two points on the same latitude circle equals `σ(φ₀, Δθ)`. -/
theorem sphericalDist_spherePoint_same_lat (φ₀ θ₁ θ₂ : ℝ) :
    Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint φ₀ θ₂) = sigma φ₀ (θ₁ - θ₂) := by
  rw [sphericalDist_spherePoint, sigma_def]
  ring_nf

/-- Geodesic distance between points on opposite latitude circles `±φ₀`. -/
theorem sphericalDist_spherePoint_opp_lat (φ₀ θ₁ θ₂ : ℝ) :
    Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint (-φ₀) θ₂) =
      Real.arccos (-(Real.sin φ₀ ^ 2) + Real.cos φ₀ ^ 2 * Real.cos (θ₁ - θ₂)) := by
  rw [sphericalDist_spherePoint, Real.sin_neg, Real.cos_neg]
  ring_nf

/-- Geodesic distance on opposite latitude circles is always at least `2 φ₀` for
`φ₀ ∈ [0, π/2]`. -/
theorem two_mul_le_sphericalDist_opp_lat {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    (θ₁ θ₂ : ℝ) :
    2 * φ₀ ≤ Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint (-φ₀) θ₂) := by
  rw [sphericalDist_spherePoint_opp_lat]
  have hcos_le :
      -(Real.sin φ₀ ^ 2) + Real.cos φ₀ ^ 2 * Real.cos (θ₁ - θ₂) ≤ Real.cos (2 * φ₀) := by
    rw [Real.cos_two_mul']
    have hc : Real.cos (θ₁ - θ₂) ≤ 1 := Real.cos_le_one _
    have hsq : 0 ≤ Real.cos φ₀ ^ 2 := sq_nonneg _
    nlinarith
  calc 2 * φ₀ = Real.arccos (Real.cos (2 * φ₀)) :=
        (Real.arccos_cos (by linarith) (by linarith)).symm
    _ ≤ Real.arccos (-(Real.sin φ₀ ^ 2) + Real.cos φ₀ ^ 2 * Real.cos (θ₁ - θ₂)) :=
        Real.arccos_le_arccos hcos_le

/-- `sigma` is even in its longitudinal offset `Δθ`. -/
@[simp]
theorem sigma_neg_right (φ₀ Δθ : ℝ) : sigma φ₀ (-Δθ) = sigma φ₀ Δθ := by
  rw [sigma_def, sigma_def, Real.cos_neg]

/-- `sigma` is even in latitude `φ₀`. -/
@[simp]
theorem sigma_neg_left (φ₀ Δθ : ℝ) : sigma (-φ₀) Δθ = sigma φ₀ Δθ := by
  rw [sigma_def, sigma_def, Real.sin_neg, Real.cos_neg, neg_sq]

/-- `sigma` is `2π`-periodic in `Δθ`. -/
@[simp]
theorem sigma_add_two_pi (φ₀ Δθ : ℝ) : sigma φ₀ (Δθ + 2 * Real.pi) = sigma φ₀ Δθ := by
  rw [sigma_def, sigma_def, Real.cos_add_two_pi]

/-- `sigma` is periodic by integer multiples of `2π`. -/
theorem sigma_add_int_mul_two_pi (φ₀ Δθ : ℝ) (k : ℤ) :
    sigma φ₀ (Δθ + (k : ℝ) * (2 * Real.pi)) = sigma φ₀ Δθ := by
  rw [sigma_def, sigma_def, Real.cos_add_int_mul_two_pi]

/-- `sigma` vanishes at zero longitudinal offset. -/
@[simp]
theorem sigma_zero_right (φ₀ : ℝ) : sigma φ₀ 0 = 0 := by
  rw [sigma_def, Real.cos_zero, mul_one, Real.sin_sq_add_cos_sq, Real.arccos_one]

/-- `sigma` is nonnegative. -/
theorem sigma_nonneg (φ₀ Δθ : ℝ) : 0 ≤ sigma φ₀ Δθ :=
  Real.arccos_nonneg _

/-- `sigma` is bounded above by `π`. -/
theorem sigma_le_pi (φ₀ Δθ : ℝ) : sigma φ₀ Δθ ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Along the equator (`φ₀ = 0`), `sigma 0 Δθ = |Δθ|` for `Δθ ∈ [-π, π]`. -/
theorem sigma_zero_left {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    sigma 0 Δθ = |Δθ| := by
  rw [sigma_def, Real.sin_zero, Real.cos_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, zero_add, one_mul]
  rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg Δθ) (abs_le.mpr ⟨hlo, hhi⟩)]

/-- At opposite longitude `Δθ = π`, `sigma φ₀ π = π - 2 φ₀` for `φ₀ ∈ [0, π/2]`. -/
theorem sigma_pi_right {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2) :
    sigma φ₀ Real.pi = Real.pi - 2 * φ₀ := by
  rw [sigma_def, Real.cos_pi]
  have harg : Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * (-1) = Real.cos (Real.pi - 2 * φ₀) := by
    rw [Real.cos_pi_sub, Real.cos_two_mul']
    ring
  rw [harg, Real.arccos_cos (by linarith) (by linarith)]

/-- The small circle (parallel) at latitude `φ₀`. -/
def smallCircle (φ₀ : ℝ) : Set UnitSphere2 :=
  Set.range (spherePoint φ₀)

lemma smallCircle_def (φ₀ : ℝ) : smallCircle φ₀ = Set.range (spherePoint φ₀) := by rfl

lemma spherePoint_mem_smallCircle (φ₀ θ : ℝ) : spherePoint φ₀ θ ∈ smallCircle φ₀ :=
  ⟨θ, rfl⟩

/-- The equator of `S^2` (great circle at latitude `0`). -/
def equator : Set UnitSphere2 :=
  smallCircle 0

lemma equator_def : equator = smallCircle 0 := by rfl

/-- The union of two antipodally symmetric small circles at latitudes `±φ₀`. -/
def twoSmallCircles (φ₀ : ℝ) : Set UnitSphere2 :=
  smallCircle φ₀ ∪ smallCircle (-φ₀)

lemma twoSmallCircles_def (φ₀ : ℝ) :
    twoSmallCircles φ₀ = smallCircle φ₀ ∪ smallCircle (-φ₀) := by
  rfl

/-- Rotation of `S^2` around the `z`-axis by angle `α`. -/
def rotateZ (α : ℝ) (p : UnitSphere2) : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![
    Real.cos α * (p : EuclideanSpace ℝ (Fin 3)) 0 -
      Real.sin α * (p : EuclideanSpace ℝ (Fin 3)) 1,
    Real.sin α * (p : EuclideanSpace ℝ (Fin 3)) 0 +
      Real.cos α * (p : EuclideanSpace ℝ (Fin 3)) 1,
    (p : EuclideanSpace ℝ (Fin 3)) 2], by
    have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have hp' := p.2
      simp only [Metric.mem_sphere, dist_zero_right] at hp'
      exact hp'
    have hsq : (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      have h1 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hp, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1
      linarith [sq ((p : EuclideanSpace ℝ (Fin 3)) 0),
        sq ((p : EuclideanSpace ℝ (Fin 3)) 1), sq ((p : EuclideanSpace ℝ (Fin 3)) 2)]
    rw [Metric.mem_sphere, dist_zero_right]
    set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![
      Real.cos α * (p : EuclideanSpace ℝ (Fin 3)) 0 -
        Real.sin α * (p : EuclideanSpace ℝ (Fin 3)) 1,
      Real.sin α * (p : EuclideanSpace ℝ (Fin 3)) 0 +
        Real.cos α * (p : EuclideanSpace ℝ (Fin 3)) 1,
      (p : EuclideanSpace ℝ (Fin 3)) 2]
    have hv : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination hsq +
        ((p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) * hsc
    nlinarith [norm_nonneg v]⟩

/-- Action of `rotateZ α` on parametrized spherical coordinates adds `α` to longitude. -/
@[simp]
theorem rotateZ_spherePoint (α φ θ : ℝ) :
    rotateZ α (spherePoint φ θ) = spherePoint φ (θ + α) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [rotateZ, spherePoint_def, sphereVec_def, Real.cos_add]
    ring
  · simp [rotateZ, spherePoint_def, sphereVec_def, Real.sin_add]
    ring
  · simp [rotateZ, spherePoint_def, sphereVec_def]

/-- Reflection of `S^2` across the `xz`-plane, negating longitude. -/
def reflectXZ (p : UnitSphere2) : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![
    (p : EuclideanSpace ℝ (Fin 3)) 0,
    -((p : EuclideanSpace ℝ (Fin 3)) 1),
    (p : EuclideanSpace ℝ (Fin 3)) 2], by
    have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have hp' := p.2
      simp only [Metric.mem_sphere, dist_zero_right] at hp'
      exact hp'
    have hsq : (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      have h1 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hp, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1
      linarith [sq ((p : EuclideanSpace ℝ (Fin 3)) 0),
        sq ((p : EuclideanSpace ℝ (Fin 3)) 1), sq ((p : EuclideanSpace ℝ (Fin 3)) 2)]
    rw [Metric.mem_sphere, dist_zero_right]
    set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![
      (p : EuclideanSpace ℝ (Fin 3)) 0,
      -((p : EuclideanSpace ℝ (Fin 3)) 1),
      (p : EuclideanSpace ℝ (Fin 3)) 2]
    have hv : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hsq
    nlinarith [norm_nonneg v]⟩

/-- Action of `reflectXZ` on parametrized spherical coordinates negates longitude. -/
@[simp]
theorem reflectXZ_spherePoint (φ θ : ℝ) :
    reflectXZ (spherePoint φ θ) = spherePoint φ (-θ) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [reflectXZ, spherePoint_def, sphereVec_def, Real.cos_neg, Real.sin_neg]

/-- `rotateZ α` preserves geodesic distance on `S^2`. -/
theorem sphericalDist_rotateZ (α : ℝ) (p q : UnitSphere2) :
    Metric.sphericalDist (rotateZ α p) (rotateZ α q) = Metric.sphericalDist p q := by
  rw [Metric.sphericalDist_def, Metric.sphericalDist_def]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, rotateZ, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc := Real.sin_sq_add_cos_sq α
  linear_combination
    ((q : EuclideanSpace ℝ (Fin 3)) 0 * (p : EuclideanSpace ℝ (Fin 3)) 0 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 * (p : EuclideanSpace ℝ (Fin 3)) 1) * hsc

/-- `reflectXZ` preserves geodesic distance on `S^2`. -/
theorem sphericalDist_reflectXZ (p q : UnitSphere2) :
    Metric.sphericalDist (reflectXZ p) (reflectXZ q) = Metric.sphericalDist p q := by
  rw [Metric.sphericalDist_def, Metric.sphericalDist_def]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, reflectXZ, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Expected squared geodesic distortion of a finite codebook `Q ⊂ S^2` for a uniform discrete
distribution supported on `x : Fin N → S^2`. -/
def discreteDistortion {N : ℕ} (x : Fin N → UnitSphere2)
    (Q : Finset UnitSphere2) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, (Metric.sphereSetDist Q (x k)) ^ 2

lemma discreteDistortion_def {N : ℕ} (x : Fin N → UnitSphere2) (Q : Finset UnitSphere2) :
    discreteDistortion x Q =
      (1 / (N : ℝ)) * ∑ k : Fin N, (Metric.sphereSetDist Q (x k)) ^ 2 := by
  rfl

/-- Discrete distortion is always nonnegative. -/
theorem discreteDistortion_nonneg {N : ℕ} (x : Fin N → UnitSphere2) (Q : Finset UnitSphere2) :
    0 ≤ discreteDistortion x Q := by
  rw [discreteDistortion_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Enlarging a nonempty codebook cannot increase discrete distortion. -/
theorem discreteDistortion_anti {N : ℕ} (x : Fin N → UnitSphere2)
    {Q₁ Q₂ : Finset UnitSphere2} (hQ₁ : Q₁.Nonempty) (hsub : Q₁ ⊆ Q₂) :
    discreteDistortion x Q₂ ≤ discreteDistortion x Q₁ := by
  rw [discreteDistortion_def, discreteDistortion_def]
  gcongr with k _
  · exact Metric.sphereSetDist_nonneg Q₂ (x k)
  · obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ₁ (x k)
    rw [← hEq]
    exact Metric.sphereSetDist_le (hsub hq) (x k)

/-- The set of achievable distortions for nonempty codebooks of size `≤ n` contained in `C`. -/
def distortionValues {N : ℕ} (C : Set UnitSphere2) (x : Fin N → UnitSphere2) (n : ℕ) : Set ℝ :=
  {v : ℝ | ∃ Q : Finset UnitSphere2,
    Q.Nonempty ∧ Q.card ≤ n ∧ (↑Q : Set UnitSphere2) ⊆ C ∧ v = discreteDistortion x Q}

lemma mem_distortionValues_iff {N : ℕ} {C : Set UnitSphere2} {x : Fin N → UnitSphere2}
    {n : ℕ} {v : ℝ} :
    v ∈ distortionValues C x n ↔
      ∃ Q : Finset UnitSphere2,
        Q.Nonempty ∧ Q.card ≤ n ∧ (↑Q : Set UnitSphere2) ⊆ C ∧ v = discreteDistortion x Q := by
  rfl

/-- Optimal order-2 `n`-quantization error with codepoints constrained to `C ⊆ S^2`. -/
def constrainedQuantError {N : ℕ} (C : Set UnitSphere2)
    (x : Fin N → UnitSphere2) (n : ℕ) : ℝ :=
  sInf (distortionValues C x n)

lemma constrainedQuantError_def {N : ℕ} (C : Set UnitSphere2)
    (x : Fin N → UnitSphere2) (n : ℕ) :
    constrainedQuantError C x n = sInf (distortionValues C x n) := by
  rfl

/-- Unconstrained order-2 `n`-quantization error over all finite subsets `Q ⊂ S^2` with
`1 ≤ |Q| ≤ n`. -/
def quantError {N : ℕ} (x : Fin N → UnitSphere2) (n : ℕ) : ℝ :=
  constrainedQuantError Set.univ x n

lemma quantError_def {N : ℕ} (x : Fin N → UnitSphere2) (n : ℕ) :
    quantError x n = constrainedQuantError Set.univ x n := by
  rfl

/-- The set of achievable distortions is bounded below by `0`. -/
theorem bddBelow_distortionValues {N : ℕ} (C : Set UnitSphere2) (x : Fin N → UnitSphere2)
    (n : ℕ) : BddBelow (distortionValues C x n) :=
  ⟨0, by rintro v ⟨Q, _, _, _, rfl⟩; exact discreteDistortion_nonneg x Q⟩

/-- Upper bound on `constrainedQuantError` from any admissible codebook `Q ⊆ C`. -/
theorem constrainedQuantError_le {N : ℕ} {C : Set UnitSphere2} {x : Fin N → UnitSphere2}
    {n : ℕ} {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ n)
    (hsub : (↑Q : Set UnitSphere2) ⊆ C) :
    constrainedQuantError C x n ≤ discreteDistortion x Q :=
  csInf_le (bddBelow_distortionValues C x n) ⟨Q, hQ, hcard, hsub, rfl⟩

/-- Lower bound on `constrainedQuantError` from a uniform lower bound over all admissible
codebooks. -/
theorem le_constrainedQuantError {N : ℕ} {C : Set UnitSphere2} {x : Fin N → UnitSphere2}
    {n : ℕ} {b : ℝ} (hC : C.Nonempty) (hn : 1 ≤ n)
    (h : ∀ Q : Finset UnitSphere2, Q.Nonempty → Q.card ≤ n → (↑Q : Set UnitSphere2) ⊆ C →
      b ≤ discreteDistortion x Q) :
    b ≤ constrainedQuantError C x n := by
  obtain ⟨c, hc⟩ := hC
  have hne : (distortionValues C x n).Nonempty := by
    refine ⟨discreteDistortion x {c}, {c}, Finset.singleton_nonempty c, by simpa using hn,
      by simp [hc], rfl⟩
  exact le_csInf hne (by rintro v ⟨Q, hQ, hcard, hsub, rfl⟩; exact h Q hQ hcard hsub)

/-- Unconstrained quantization error is always bounded above by any constrained quantization
error. -/
theorem quantError_le_constrainedQuantError {N : ℕ} {C : Set UnitSphere2}
    (hC : C.Nonempty) (x : Fin N → UnitSphere2) {n : ℕ} (hn : 1 ≤ n) :
    quantError x n ≤ constrainedQuantError C x n := by
  apply le_constrainedQuantError hC hn
  intro Q hQ hcard _
  exact constrainedQuantError_le hQ hcard (Set.subset_univ _)

/-- Uniformly spaced `N`-point sample on the small circle at latitude `φ₀`. -/
def smallCircleSample (φ₀ : ℝ) (N : ℕ) (k : Fin N) : UnitSphere2 :=
  spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (N : ℝ))

lemma smallCircleSample_def (φ₀ : ℝ) (N : ℕ) (k : Fin N) :
    smallCircleSample φ₀ N k = spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rfl

/-- Uniformly spaced `N`-point sample on the equator (Model I). -/
def equatorSample (N : ℕ) : Fin N → UnitSphere2 :=
  smallCircleSample 0 N

lemma equatorSample_def (N : ℕ) (k : Fin N) :
    equatorSample N k = spherePoint 0 (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rfl

/-- Uniformly spaced `2M`-point sample on two latitude circles `±φ₀` (Model II):
indices `0, ..., M - 1` lie on latitude `+φ₀` and `M, ..., 2M - 1` lie on latitude `-φ₀`. -/
def twoCircleSample (φ₀ : ℝ) (M : ℕ) (k : Fin (2 * M)) : UnitSphere2 :=
  if (k : ℕ) < M then
    spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ))
  else
    spherePoint (-φ₀) (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ))

lemma twoCircleSample_def (φ₀ : ℝ) (M : ℕ) (k : Fin (2 * M)) :
    twoCircleSample φ₀ M k =
      if (k : ℕ) < M then
        spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ))
      else
        spherePoint (-φ₀) (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ)) := by
  rfl

/-- Average squared angular deviation `F_m(θ)` of `m` consecutive points with spacing `Δ`
starting at `θ₀` (Section 3.1, Lemma `lem:block`). -/
def blockAvgSq (θ₀ Δ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (θ₀ + (j : ℝ) * Δ - θ) ^ 2

lemma blockAvgSq_def (θ₀ Δ : ℝ) (m : ℕ) (θ : ℝ) :
    blockAvgSq θ₀ Δ m θ = (1 / (m : ℝ)) * ∑ j : Fin m, (θ₀ + (j : ℝ) * Δ - θ) ^ 2 := by
  rfl

/-- True unnormalized (total) squared angular distortion `D̃(s) = (Δ² / 12) s (s² - 1)` of a
contiguous equatorial block of `s` points with spacing `Δ`. -/
def blockTotalDistEquator (Δ : ℝ) (s : ℕ) : ℝ :=
  (Δ ^ 2 / 12) * (s : ℝ) * ((s : ℝ) ^ 2 - 1)

lemma blockTotalDistEquator_def (Δ : ℝ) (s : ℕ) :
    blockTotalDistEquator Δ s = (Δ ^ 2 / 12) * (s : ℝ) * ((s : ℝ) ^ 2 - 1) := by
  rfl

@[simp]
lemma blockTotalDistEquator_zero (Δ : ℝ) : blockTotalDistEquator Δ 0 = 0 := by
  simp [blockTotalDistEquator_def]

@[simp]
lemma blockTotalDistEquator_one (Δ : ℝ) : blockTotalDistEquator Δ 1 = 0 := by
  simp [blockTotalDistEquator_def]

/-- The per-point quantity `D(s) = (Δ² / 12) (s² - 1)` as written in Section 3 and Section 4 of
the source preprint (missing the block-size factor `s` when used as total block distortion). -/
def paperBlockDist (Δ : ℝ) (s : ℕ) : ℝ :=
  (Δ ^ 2 / 12) * ((s : ℝ) ^ 2 - 1)

lemma paperBlockDist_def (Δ : ℝ) (s : ℕ) :
    paperBlockDist Δ s = (Δ ^ 2 / 12) * ((s : ℝ) ^ 2 - 1) := by
  rfl

/-- Total (unnormalized) squared geodesic distortion `S(s, φ₀)` of a contiguous block of `s`
equally spaced points with longitudinal spacing `Δ` at latitude `φ₀` relative to its midpoint. -/
def smallCircleBlockDist (φ₀ Δ : ℝ) (s : ℕ) : ℝ :=
  ∑ j : Fin s, (sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ)) ^ 2

lemma smallCircleBlockDist_def (φ₀ Δ : ℝ) (s : ℕ) :
    smallCircleBlockDist φ₀ Δ s =
      ∑ j : Fin s, (sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ)) ^ 2 := by
  rfl

@[simp]
lemma smallCircleBlockDist_zero (φ₀ Δ : ℝ) : smallCircleBlockDist φ₀ Δ 0 = 0 := by
  simp [smallCircleBlockDist_def]

@[simp]
lemma smallCircleBlockDist_one (φ₀ Δ : ℝ) : smallCircleBlockDist φ₀ Δ 1 = 0 := by
  simp [smallCircleBlockDist_def]

/-- `smallCircleBlockDist` is always nonnegative. -/
theorem smallCircleBlockDist_nonneg (φ₀ Δ : ℝ) (s : ℕ) :
    0 ≤ smallCircleBlockDist φ₀ Δ s := by
  rw [smallCircleBlockDist_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end

end

end Papers.arxiv_2605_00006
