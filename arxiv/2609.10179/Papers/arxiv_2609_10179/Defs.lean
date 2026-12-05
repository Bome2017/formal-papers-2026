module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clothoid Parametrization, Evolute Geometry, and Squared-Distance Derivatives

Foundational definitions and calculus APIs for arc-length-parametrized planar clothoids on
`EuclideanSpace ℝ (Fin 2)`, their evolutes, bridges to canonical `EuclideanGeometry` planar-curve
invariants (`PaperLib.Geometry.Euclidean.PlanarCurve`), the squared-distance function to a query
point, and the correspondence between stationary points, clothoid normals, and evolute tangents.

## Main declarations

- **Planar vectors & Frenet frame**: `vec2`, `unitTan`, `unitNorm`, orthonormality
  (`norm_unitTan`, `norm_unitNorm`, `inner_unitTan_unitNorm`), frame expansion
  (`eq_inner_unitTan_smul_add_inner_unitNorm_smul`), and derivatives (`hasDerivAt_unitTan`,
  `hasDerivAt_unitNorm`).
- **Clothoid & evolute**: `angle`, `curvature`, `point`, `evolute`, continuity and derivative
  lemmas (`hasDerivAt_angle`, `hasDerivAt_curvature`, `hasDerivAt_point`, `hasDerivAt_evolute`),
  and canonical bridges (`planarUnitTangent_point`, `planarUnitNormal_point`,
  `planarSignedCurvature_point`, `planarEvolute_point`).
- **Squared distance & tangency**: `sqDist`, `sqDistDeriv`, `sqDistSecondDeriv`,
  `sqDistThirdDeriv`, higher derivative lemmas, `sqDistThirdDeriv_eq_of_eq_zero`,
  `onClothoidNormal`, `onEvoluteTangent`, `onEvoluteTangent_iff_onClothoidNormal`,
  `onClothoidNormal_iff_sqDistDeriv_eq_zero`, `stationarySet`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179):
- Section 2: `angle`, `curvature`, `point`, `evolute`,
  `hasDerivAt_evolute`, `onEvoluteTangent_iff_onClothoidNormal`.
- Section 3: `sqDist`, `sqDistDeriv`,
  `sqDistSecondDeriv`, `sqDistThirdDeriv`, `sqDistThirdDeriv_eq_of_eq_zero`, `stationarySet`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_10179

/-! ### 1. Planar Vectors and Moving Frame -/

/-- Planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := by rfl

@[simp] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl
@[simp] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

@[simp]
theorem vec2_zero_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by ext i; fin_cases i <;> simp [vec2_def]

@[simp]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp [vec2_def]

@[simp]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp [vec2_def]

@[simp]
theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [vec2_def]

@[simp]
theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vec2_def, mul_comm]

@[simp]
theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [vec2_def]

@[simp]
theorem vec2_eq_iff (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

@[simp]
theorem vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp [vec2_def]

/-- Euclidean norm of `vec2 x y`. -/
theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vec2_def, Real.norm_eq_abs, sq_abs]

/-- Action of `EuclideanGeometry.rot90` on `vec2 x y`. -/
@[simp]
theorem rot90_vec2 (x y : ℝ) : EuclideanGeometry.rot90 (vec2 x y) = vec2 (-y) x := by
  ext i; fin_cases i <;>
    simp [EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]

/-- Derivative of a `vec2`-valued curve from the derivatives of its two coordinates. -/
theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ vec2 (f t) (g t)) (vec2 f' g') s := by
  convert (hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1)) using 1 <;>
    first | (funext t; simp) | simp

/-- Continuity of a `vec2`-valued map from the continuity of its two coordinates. -/
theorem continuous_vec2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ vec2 (f t) (g t)) := by
  have heq : (fun t ↦ vec2 (f t) (g t)) = fun t ↦ f t • vec2 1 0 + g t • vec2 0 1 := by
    funext t; simp
  rw [heq]; exact (hf.smul continuous_const).add (hg.smul continuous_const)

/-- Unit tangent vector `(cos θ, sin θ)` at tangent angle `θ`. -/
noncomputable def unitTan (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (Real.cos θ) (Real.sin θ)

/-- Definitional unfolding of `unitTan`. -/
theorem unitTan_def (θ : ℝ) : unitTan θ = vec2 (Real.cos θ) (Real.sin θ) := by rfl
@[simp] theorem unitTan_apply_zero (θ : ℝ) : unitTan θ 0 = Real.cos θ := by rfl
@[simp] theorem unitTan_apply_one (θ : ℝ) : unitTan θ 1 = Real.sin θ := by rfl
@[simp] theorem unitTan_zero : unitTan 0 = vec2 1 0 := by simp [unitTan_def]

/-- Evaluation of `unitTan (-θ)`. -/
theorem unitTan_neg (θ : ℝ) : unitTan (-θ) = vec2 (Real.cos θ) (-Real.sin θ) := by
  simp [unitTan_def]

/-- Unit normal vector `(-sin θ, cos θ)` at tangent angle `θ`. -/
noncomputable def unitNorm (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (-Real.sin θ) (Real.cos θ)

/-- Definitional unfolding of `unitNorm`. -/
theorem unitNorm_def (θ : ℝ) : unitNorm θ = vec2 (-Real.sin θ) (Real.cos θ) := by rfl
@[simp] theorem unitNorm_apply_zero (θ : ℝ) : unitNorm θ 0 = -Real.sin θ := by rfl
@[simp] theorem unitNorm_apply_one (θ : ℝ) : unitNorm θ 1 = Real.cos θ := by rfl
@[simp] theorem unitNorm_zero : unitNorm 0 = vec2 0 1 := by simp [unitNorm_def]

/-- Quarter-turn rotation of `unitTan θ` equals `unitNorm θ`. -/
@[simp]
theorem rot90_unitTan (θ : ℝ) : EuclideanGeometry.rot90 (unitTan θ) = unitNorm θ := by
  rw [unitTan_def, unitNorm_def, rot90_vec2]

/-- Quarter-turn rotation of `unitNorm θ` equals `-unitTan θ`. -/
@[simp]
theorem rot90_unitNorm (θ : ℝ) : EuclideanGeometry.rot90 (unitNorm θ) = -unitTan θ := by
  rw [← rot90_unitTan, EuclideanGeometry.rot90_rot90]

/-- Planar rotation of `unitTan θ` by `α` equals `unitTan (θ + α)`. -/
theorem planarRot_unitTan (α θ : ℝ) :
    EuclideanGeometry.planarRot α (unitTan θ) = unitTan (θ + α) := by
  rw [← vec2_eta (EuclideanGeometry.planarRot α (unitTan θ)),
    EuclideanGeometry.planarRot_apply_zero, EuclideanGeometry.planarRot_apply_one,
    unitTan_apply_zero, unitTan_apply_one, unitTan_def, Real.cos_add, Real.sin_add]
  congr 1 <;> ring

/-- Planar rotation of `unitNorm θ` by `α` equals `unitNorm (θ + α)`. -/
theorem planarRot_unitNorm (α θ : ℝ) :
    EuclideanGeometry.planarRot α (unitNorm θ) = unitNorm (θ + α) := by
  rw [← rot90_unitTan, EuclideanGeometry.planarRot_rot90, planarRot_unitTan, rot90_unitTan]

@[simp]
theorem norm_unitTan (θ : ℝ) : ‖unitTan θ‖ = 1 := by
  rw [unitTan_def, norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp]
theorem norm_unitNorm (θ : ℝ) : ‖unitNorm θ‖ = 1 := by
  rw [unitNorm_def, norm_vec2, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

@[simp]
theorem inner_unitTan_unitNorm (θ : ℝ) : ⟪unitTan θ, unitNorm θ⟫_ℝ = 0 := by
  rw [unitTan_def, unitNorm_def, inner_vec2]; ring

@[simp]
theorem inner_unitNorm_unitTan (θ : ℝ) : ⟪unitNorm θ, unitTan θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_unitTan_unitNorm]

/-- Self inner product of `unitTan θ`. -/
theorem inner_unitTan_self (θ : ℝ) : ⟪unitTan θ, unitTan θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitTan, one_pow]

/-- Self inner product of `unitNorm θ`. -/
theorem inner_unitNorm_self (θ : ℝ) : ⟪unitNorm θ, unitNorm θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitNorm, one_pow]

/-- Expansion of any planar vector in the orthonormal moving frame `{unitTan θ, unitNorm θ}`. -/
theorem eq_inner_unitTan_smul_add_inner_unitNorm_smul
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    v = ⟪v, unitTan θ⟫_ℝ • unitTan θ + ⟪v, unitNorm θ⟫_ℝ • unitNorm θ := by
  rw [← rot90_unitTan]
  simpa only [real_inner_comm v] using
    EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitTan θ) v

/-- Derivative of `unitTan` with respect to `θ` is `unitNorm θ`. -/
theorem hasDerivAt_unitTan (θ : ℝ) : HasDerivAt unitTan (unitNorm θ) θ :=
  hasDerivAt_vec2 (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)

/-- Derivative of `unitNorm` with respect to `θ` is `-unitTan θ`. -/
theorem hasDerivAt_unitNorm (θ : ℝ) : HasDerivAt unitNorm (-unitTan θ) θ := by
  convert hasDerivAt_vec2 (Real.hasDerivAt_sin θ).neg (Real.hasDerivAt_cos θ) using 1
  · funext t; rfl
  · rw [unitTan_def, vec2_neg]

/-- Continuity of `unitTan`. -/
theorem continuous_unitTan : Continuous unitTan :=
  continuous_vec2 Real.continuous_cos Real.continuous_sin

/-- Continuity of `unitNorm`. -/
theorem continuous_unitNorm : Continuous unitNorm :=
  continuous_vec2 Real.continuous_sin.neg Real.continuous_cos

/-! ### 2. Clothoid Angle, Curvature, Point Parametrization, and Evolute -/

/-- Tangent angle `θ(s) = k * s^2 / 2 + k₀ * s + θ₀` of a clothoid at arc length `s`. -/
noncomputable def angle (θ₀ k₀ k s : ℝ) : ℝ := k * s ^ 2 / 2 + k₀ * s + θ₀

/-- Definitional unfolding of `angle`. -/
theorem angle_def (θ₀ k₀ k s : ℝ) : angle θ₀ k₀ k s = k * s ^ 2 / 2 + k₀ * s + θ₀ := by rfl
@[simp] theorem angle_zero (θ₀ k₀ k : ℝ) : angle θ₀ k₀ k 0 = θ₀ := by simp [angle_def]

/-- Signed curvature `κ(s) = k * s + k₀` of a clothoid at arc length `s`. -/
def curvature (k₀ k s : ℝ) : ℝ := k * s + k₀

/-- Definitional unfolding of `curvature`. -/
theorem curvature_def (k₀ k s : ℝ) : curvature k₀ k s = k * s + k₀ := by rfl
@[simp] theorem curvature_zero (k₀ k : ℝ) : curvature k₀ k 0 = k₀ := by simp [curvature_def]

/-- Derivative of `angle θ₀ k₀ k` at `s` is `curvature k₀ k s`. -/
theorem hasDerivAt_angle (θ₀ k₀ k s : ℝ) : HasDerivAt (angle θ₀ k₀ k) (curvature k₀ k s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ k * t ^ 2 / 2) (k * s) s := by
    convert (((hasDerivAt_pow 2 s).const_mul k).div_const 2) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ k₀ * t) k₀ s := by
    convert (hasDerivAt_id s).const_mul k₀ using 1 <;> first | rfl | exact (mul_one k₀).symm
  convert (h1.add h2).add_const θ₀ using 1 <;> first | (funext t; rfl) | rfl

/-- Continuity of `angle θ₀ k₀ k`. -/
theorem continuous_angle (θ₀ k₀ k : ℝ) : Continuous (angle θ₀ k₀ k) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_angle θ₀ k₀ k s).continuousAt

/-- Derivative of `curvature k₀ k` at `s` is `k`. -/
theorem hasDerivAt_curvature (k₀ k s : ℝ) : HasDerivAt (curvature k₀ k) k s := by
  convert ((hasDerivAt_id s).const_mul k).add_const k₀ using 1 <;>
    first | (funext t; rfl) | exact (mul_one k).symm

/-- Continuity of `curvature k₀ k`. -/
theorem continuous_curvature (k₀ k : ℝ) : Continuous (curvature k₀ k) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_curvature k₀ k s).continuousAt

/-- Arc-length-parametrized clothoid point `p(s)` starting at `p₀` with angle `θ₀`, initial
curvature `k₀`, and curvature rate `k`. -/
noncomputable def point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (p₀ 0 + ∫ τ in (0 : ℝ)..s, Real.cos (angle θ₀ k₀ k τ))
    (p₀ 1 + ∫ τ in (0 : ℝ)..s, Real.sin (angle θ₀ k₀ k τ))

/-- Definitional unfolding of `point`. -/
theorem point_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    point p₀ θ₀ k₀ k s = vec2 (p₀ 0 + ∫ τ in (0 : ℝ)..s, Real.cos (angle θ₀ k₀ k τ))
      (p₀ 1 + ∫ τ in (0 : ℝ)..s, Real.sin (angle θ₀ k₀ k τ)) := by rfl

@[simp] theorem point_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ) :
    point p₀ θ₀ k₀ k 0 = p₀ := by simp [point_def]

@[simp] theorem point_apply_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    point p₀ θ₀ k₀ k s 0 = p₀ 0 + ∫ τ in (0 : ℝ)..s, Real.cos (angle θ₀ k₀ k τ) := by rfl

@[simp] theorem point_apply_one (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    point p₀ θ₀ k₀ k s 1 = p₀ 1 + ∫ τ in (0 : ℝ)..s, Real.sin (angle θ₀ k₀ k τ) := by rfl

/-- Derivative of `point p₀ θ₀ k₀ k` at `s` is `unitTan (angle θ₀ k₀ k s)`. -/
theorem hasDerivAt_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    HasDerivAt (point p₀ θ₀ k₀ k) (unitTan (angle θ₀ k₀ k s)) s := by
  have hcos : Continuous (fun τ ↦ Real.cos (angle θ₀ k₀ k τ)) :=
    Real.continuous_cos.comp (continuous_angle θ₀ k₀ k)
  have hsin : Continuous (fun τ ↦ Real.sin (angle θ₀ k₀ k τ)) :=
    Real.continuous_sin.comp (continuous_angle θ₀ k₀ k)
  have hx : HasDerivAt (fun t ↦ p₀ 0 + ∫ τ in (0 : ℝ)..t, Real.cos (angle θ₀ k₀ k τ))
      (Real.cos (angle θ₀ k₀ k s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (hcos.intervalIntegrable 0 s)
      hcos.aestronglyMeasurable.stronglyMeasurableAtFilter hcos.continuousAt).const_add (p₀ 0)
  have hy : HasDerivAt (fun t ↦ p₀ 1 + ∫ τ in (0 : ℝ)..t, Real.sin (angle θ₀ k₀ k τ))
      (Real.sin (angle θ₀ k₀ k s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (hsin.intervalIntegrable 0 s)
      hsin.aestronglyMeasurable.stronglyMeasurableAtFilter hsin.continuousAt).const_add (p₀ 1)
  exact hasDerivAt_vec2 hx hy

/-- Continuity of `point p₀ θ₀ k₀ k`. -/
theorem continuous_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ) :
    Continuous (point p₀ θ₀ k₀ k) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_point p₀ θ₀ k₀ k s).continuousAt

/-- Evolute point `e(s) = p(s) + κ(s)⁻¹ • N(θ(s))` (center of curvature where `κ(s) ≠ 0`). -/
noncomputable def evolute (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  point p₀ θ₀ k₀ k s + (curvature k₀ k s)⁻¹ • unitNorm (angle θ₀ k₀ k s)

/-- Definitional unfolding of `evolute`. -/
theorem evolute_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    evolute p₀ θ₀ k₀ k s =
      point p₀ θ₀ k₀ k s + (curvature k₀ k s)⁻¹ • unitNorm (angle θ₀ k₀ k s) := by rfl

@[simp]
theorem evolute_apply_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    evolute p₀ θ₀ k₀ k s 0 =
      p₀ 0 + (∫ τ in (0 : ℝ)..s, Real.cos (angle θ₀ k₀ k τ)) -
        Real.sin (angle θ₀ k₀ k s) / curvature k₀ k s := by
  simp only [evolute_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_apply_zero,
    unitNorm_apply_zero]; ring

@[simp]
theorem evolute_apply_one (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    evolute p₀ θ₀ k₀ k s 1 =
      p₀ 1 + (∫ τ in (0 : ℝ)..s, Real.sin (angle θ₀ k₀ k τ)) +
        Real.cos (angle θ₀ k₀ k s) / curvature k₀ k s := by
  simp only [evolute_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_apply_one,
    unitNorm_apply_one]; ring

/-- Bridge to canonical `EuclideanGeometry.planarUnitTangent` for a clothoid curve. -/
theorem planarUnitTangent_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    EuclideanGeometry.planarUnitTangent (point p₀ θ₀ k₀ k) s = unitTan (angle θ₀ k₀ k s) := by
  rw [EuclideanGeometry.planarUnitTangent_def, (hasDerivAt_point p₀ θ₀ k₀ k s).deriv,
    norm_unitTan, inv_one, one_smul]

/-- Bridge to canonical `EuclideanGeometry.planarUnitNormal` for a clothoid curve. -/
theorem planarUnitNormal_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    EuclideanGeometry.planarUnitNormal (point p₀ θ₀ k₀ k) s = unitNorm (angle θ₀ k₀ k s) := by
  rw [EuclideanGeometry.planarUnitNormal_def, planarUnitTangent_point, rot90_unitTan]

/-- Bridge to canonical `EuclideanGeometry.planarSignedCurvature` for a clothoid curve. -/
theorem planarSignedCurvature_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    EuclideanGeometry.planarSignedCurvature (point p₀ θ₀ k₀ k) s = curvature k₀ k s := by
  have hd1 : deriv (point p₀ θ₀ k₀ k) = fun t ↦ unitTan (angle θ₀ k₀ k t) :=
    funext fun t ↦ (hasDerivAt_point p₀ θ₀ k₀ k t).deriv
  have hd2 : deriv (deriv (point p₀ θ₀ k₀ k)) s =
      curvature k₀ k s • unitNorm (angle θ₀ k₀ k s) := by
    rw [hd1]
    exact ((hasDerivAt_unitTan (angle θ₀ k₀ k s)).scomp s (hasDerivAt_angle θ₀ k₀ k s)).deriv
  rw [EuclideanGeometry.planarSignedCurvature_def, (hasDerivAt_point p₀ θ₀ k₀ k s).deriv, hd2,
    norm_unitTan, one_pow, div_one, EuclideanGeometry.planarCross_smul_right,
    ← rot90_unitTan, EuclideanGeometry.planarCross_self_rot90, norm_unitTan, one_pow, mul_one]

/-- Bridge to canonical `EuclideanGeometry.planarEvolute` for a clothoid curve. -/
theorem planarEvolute_point (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) :
    EuclideanGeometry.planarEvolute (point p₀ θ₀ k₀ k) s = evolute p₀ θ₀ k₀ k s := by
  rw [EuclideanGeometry.planarEvolute_def, planarSignedCurvature_point, planarUnitNormal_point,
    evolute_def]

/-- Derivative of `evolute p₀ θ₀ k₀ k` at `s` where `curvature k₀ k s ≠ 0` is
`-(k / curvature k₀ k s ^ 2) • unitNorm (angle θ₀ k₀ k s)`. -/
theorem hasDerivAt_evolute (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (hκ : curvature k₀ k s ≠ 0) :
    HasDerivAt (evolute p₀ θ₀ k₀ k)
      (-(k / curvature k₀ k s ^ 2) • unitNorm (angle θ₀ k₀ k s)) s := by
  have hp := hasDerivAt_point p₀ θ₀ k₀ k s
  have hinv : HasDerivAt (fun t ↦ (curvature k₀ k t)⁻¹) (-k / curvature k₀ k s ^ 2) s :=
    (hasDerivAt_curvature k₀ k s).inv hκ
  have hN : HasDerivAt (fun t ↦ unitNorm (angle θ₀ k₀ k t))
      (curvature k₀ k s • (-unitTan (angle θ₀ k₀ k s))) s :=
    (hasDerivAt_unitNorm (angle θ₀ k₀ k s)).scomp s (hasDerivAt_angle θ₀ k₀ k s)
  convert hp.add (hinv.smul hN) using 1
  · funext t; rfl
  · simp only [smul_neg, smul_smul, inv_mul_cancel₀ hκ, one_smul, neg_div]; abel

/-- Continuity of `evolute p₀ θ₀ k₀ k` at `s` where `curvature k₀ k s ≠ 0`. -/
theorem continuousAt_evolute (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (hκ : curvature k₀ k s ≠ 0) :
    ContinuousAt (evolute p₀ θ₀ k₀ k) s :=
  (hasDerivAt_evolute p₀ θ₀ k₀ k s hκ).continuousAt

/-! ### 3. Squared-Distance Function, Derivatives, Stationary Points, and Tangency -/

/-- Smooth half squared-distance function `D(s) = (1 / 2) * ‖p(s) - q‖ ^ 2`. -/
noncomputable def sqDist (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖point p₀ θ₀ k₀ k s - q‖ ^ 2

/-- Definitional unfolding of `sqDist`. -/
theorem sqDist_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    sqDist p₀ θ₀ k₀ k q s = (1 / 2 : ℝ) * ‖point p₀ θ₀ k₀ k s - q‖ ^ 2 := by rfl

/-- Nonnegativity of `sqDist`. -/
theorem sqDist_nonneg (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : 0 ≤ sqDist p₀ θ₀ k₀ k q s := by
  rw [sqDist_def]; positivity

/-- First derivative `D'(s) = ⟪p(s) - q, T(θ(s))⟫` of `sqDist`. -/
noncomputable def sqDistDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ⟪point p₀ θ₀ k₀ k s - q, unitTan (angle θ₀ k₀ k s)⟫_ℝ

/-- Definitional unfolding of `sqDistDeriv`. -/
theorem sqDistDeriv_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    sqDistDeriv p₀ θ₀ k₀ k q s = ⟪point p₀ θ₀ k₀ k s - q, unitTan (angle θ₀ k₀ k s)⟫_ℝ := by rfl

/-- Second derivative `D''(s) = 1 + κ(s) * ⟪p(s) - q, N(θ(s))⟫` of `sqDist`. -/
noncomputable def sqDistSecondDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  1 + curvature k₀ k s * ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ

/-- Definitional unfolding of `sqDistSecondDeriv`. -/
theorem sqDistSecondDeriv_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    sqDistSecondDeriv p₀ θ₀ k₀ k q s =
      1 + curvature k₀ k s * ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ := by rfl

/-- Third derivative `D'''(s) = k * ⟪p(s) - q, N(θ(s))⟫ - κ(s)^2 * ⟪p(s) - q, T(θ(s))⟫`
of `sqDist`. -/
noncomputable def sqDistThirdDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  k * ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ -
    curvature k₀ k s ^ 2 * ⟪point p₀ θ₀ k₀ k s - q, unitTan (angle θ₀ k₀ k s)⟫_ℝ

/-- Definitional unfolding of `sqDistThirdDeriv`. -/
theorem sqDistThirdDeriv_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    sqDistThirdDeriv p₀ θ₀ k₀ k q s =
      k * ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ -
        curvature k₀ k s ^ 2 * ⟪point p₀ θ₀ k₀ k s - q, unitTan (angle θ₀ k₀ k s)⟫_ℝ := by rfl

/-- Derivative of `sqDist` at `s` is `sqDistDeriv`. -/
theorem hasDerivAt_sqDist (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (sqDist p₀ θ₀ k₀ k q) (sqDistDeriv p₀ θ₀ k₀ k q s) s := by
  have hp := (hasDerivAt_point p₀ θ₀ k₀ k s).sub_const q
  convert (hp.inner ℝ hp).const_mul (1 / 2 : ℝ) using 1
  · funext t; rw [sqDist_def, real_inner_self_eq_norm_sq]
  · rw [sqDistDeriv_def, real_inner_comm (unitTan (angle θ₀ k₀ k s))]; ring

/-- Derivative of `sqDistDeriv` at `s` is `sqDistSecondDeriv`. -/
theorem hasDerivAt_sqDistDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (sqDistDeriv p₀ θ₀ k₀ k q) (sqDistSecondDeriv p₀ θ₀ k₀ k q s) s := by
  have hp := (hasDerivAt_point p₀ θ₀ k₀ k s).sub_const q
  have hT := (hasDerivAt_unitTan (angle θ₀ k₀ k s)).scomp s (hasDerivAt_angle θ₀ k₀ k s)
  convert hp.inner ℝ hT using 1
  · funext t; rfl
  · simp only [Function.comp_apply, sqDistSecondDeriv_def, real_inner_smul_right,
      inner_unitTan_self]; ring

/-- Derivative of `sqDistSecondDeriv` at `s` is `sqDistThirdDeriv`. -/
theorem hasDerivAt_sqDistSecondDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (sqDistSecondDeriv p₀ θ₀ k₀ k q) (sqDistThirdDeriv p₀ θ₀ k₀ k q s) s := by
  have hp := (hasDerivAt_point p₀ θ₀ k₀ k s).sub_const q
  have hN := (hasDerivAt_unitNorm (angle θ₀ k₀ k s)).scomp s (hasDerivAt_angle θ₀ k₀ k s)
  convert ((hasDerivAt_curvature k₀ k s).mul (hp.inner ℝ hN)).const_add 1 using 1
  · funext t; rfl
  · simp only [Function.comp_apply, sqDistThirdDeriv_def, real_inner_smul_right,
      inner_neg_right, inner_unitTan_unitNorm]; ring

/-- Continuity of `sqDist`. -/
theorem continuous_sqDist (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Continuous (sqDist p₀ θ₀ k₀ k q) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q s).continuousAt

/-- Continuity of `sqDistDeriv`. -/
theorem continuous_sqDistDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Continuous (sqDistDeriv p₀ θ₀ k₀ k q) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q s).continuousAt

/-- Continuity of `sqDistSecondDeriv`. -/
theorem continuous_sqDistSecondDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Continuous (sqDistSecondDeriv p₀ θ₀ k₀ k q) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_sqDistSecondDeriv p₀ θ₀ k₀ k q s).continuousAt

/-- Continuity of `sqDistThirdDeriv`. -/
theorem continuous_sqDistThirdDeriv (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Continuous (sqDistThirdDeriv p₀ θ₀ k₀ k q) := by
  have hp : Continuous (fun s ↦ point p₀ θ₀ k₀ k s - q) :=
    (continuous_point p₀ θ₀ k₀ k).sub continuous_const
  change Continuous (fun s ↦
    k * ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ -
      curvature k₀ k s ^ 2 * ⟪point p₀ θ₀ k₀ k s - q, unitTan (angle θ₀ k₀ k s)⟫_ℝ)
  exact ((continuous_const (y := k)).mul
      (hp.inner (continuous_unitNorm.comp (continuous_angle θ₀ k₀ k)))).sub
    (((continuous_curvature k₀ k).pow 2).mul
      (hp.inner (continuous_unitTan.comp (continuous_angle θ₀ k₀ k))))

/-- Vanishing of `sqDistSecondDeriv` automatically forces nonzero curvature. -/
theorem curvature_ne_zero_of_sqDistSecondDeriv_eq_zero
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k s : ℝ}
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0) : curvature k₀ k s ≠ 0 := by
  intro hκ; rw [sqDistSecondDeriv_def, hκ, zero_mul, add_zero] at hs₂; exact one_ne_zero hs₂

/-- If `D'(s) = 0`, `D''(s) = 0`, and `κ(s) ≠ 0`, then `D'''(s) = -k / κ(s)` and `q = e(s)`. -/
theorem sqDistThirdDeriv_eq_of_eq_zero
    {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k s : ℝ}
    (hs₁ : sqDistDeriv p₀ θ₀ k₀ k q s = 0)
    (hs₂ : sqDistSecondDeriv p₀ θ₀ k₀ k q s = 0)
    (hκ : curvature k₀ k s ≠ 0) :
    sqDistThirdDeriv p₀ θ₀ k₀ k q s = -k / curvature k₀ k s ∧ q = evolute p₀ θ₀ k₀ k s := by
  rw [sqDistDeriv_def] at hs₁; rw [sqDistSecondDeriv_def] at hs₂
  have hN : ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ = -(curvature k₀ k s)⁻¹ := by
    have hmul : curvature k₀ k s *
        ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ = -1 := by linarith
    calc ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ
        = (curvature k₀ k s)⁻¹ * (curvature k₀ k s *
            ⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
      _ = -(curvature k₀ k s)⁻¹ := by rw [hmul]; ring
  constructor
  · rw [sqDistThirdDeriv_def, hs₁, hN]; ring
  · have hexp := eq_inner_unitTan_smul_add_inner_unitNorm_smul
      (point p₀ θ₀ k₀ k s - q) (angle θ₀ k₀ k s)
    rw [hs₁, hN, zero_smul, zero_add, neg_smul] at hexp
    rw [evolute_def, show q = point p₀ θ₀ k₀ k s - (point p₀ θ₀ k₀ k s - q) by abel,
      hexp, sub_neg_eq_add]

/-- Predicate asserting that `q` lies on the normal line of the clothoid at parameter `s`. -/
def onClothoidNormal (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t : ℝ, q = point p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s)

/-- Definitional unfolding of `onClothoidNormal`. -/
theorem onClothoidNormal_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    onClothoidNormal p₀ θ₀ k₀ k s q =
      ∃ t : ℝ, q = point p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s) := by rfl

/-- Predicate asserting that `q` lies on the tangent line of the evolute at parameter `s`
(interpreted as the limiting line through `p(s)` in direction `N(θ(s))` when `κ(s) = 0`). -/
noncomputable def onEvoluteTangent (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  if curvature k₀ k s ≠ 0 then
    ∃ t : ℝ, q = evolute p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s)
  else
    ∃ t : ℝ, q = point p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s)

/-- Definitional unfolding of `onEvoluteTangent`. -/
theorem onEvoluteTangent_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent p₀ θ₀ k₀ k s q =
      if curvature k₀ k s ≠ 0 then
        ∃ t : ℝ, q = evolute p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s)
      else
        ∃ t : ℝ, q = point p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s) := by rfl

/-- The evolute tangent line at `s` coincides with the clothoid normal line at `s`. -/
theorem onEvoluteTangent_iff_onClothoidNormal
    (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent p₀ θ₀ k₀ k s q ↔ onClothoidNormal p₀ θ₀ k₀ k s q := by
  rw [onEvoluteTangent_def, onClothoidNormal_def]
  split_ifs with hκ
  · refine ⟨fun ⟨t, h⟩ ↦ ⟨(curvature k₀ k s)⁻¹ + t, ?_⟩,
      fun ⟨t, h⟩ ↦ ⟨t - (curvature k₀ k s)⁻¹, ?_⟩⟩
    · rw [h, evolute_def, add_smul]; abel
    · rw [h, evolute_def, sub_smul]; abel
  · rfl

/-- A point `q` lies on the clothoid normal at `s` iff `D'(s) = 0`. -/
theorem onClothoidNormal_iff_sqDistDeriv_eq_zero
    (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    onClothoidNormal p₀ θ₀ k₀ k s q ↔ sqDistDeriv p₀ θ₀ k₀ k q s = 0 := by
  rw [onClothoidNormal_def, sqDistDeriv_def]
  constructor
  · rintro ⟨t, rfl⟩
    rw [show point p₀ θ₀ k₀ k s - (point p₀ θ₀ k₀ k s + t • unitNorm (angle θ₀ k₀ k s)) =
      (-t) • unitNorm (angle θ₀ k₀ k s) by rw [neg_smul]; abel,
      real_inner_smul_left, inner_unitNorm_unitTan, mul_zero]
  · intro h0
    refine ⟨-⟪point p₀ θ₀ k₀ k s - q, unitNorm (angle θ₀ k₀ k s)⟫_ℝ, ?_⟩
    have hexp := eq_inner_unitTan_smul_add_inner_unitNorm_smul
      (point p₀ θ₀ k₀ k s - q) (angle θ₀ k₀ k s)
    rw [h0, zero_smul, zero_add] at hexp
    rw [neg_smul, ← hexp]; abel

/-- A point `q` lies on the evolute tangent at `s` iff `D'(s) = 0`. -/
theorem onEvoluteTangent_iff_sqDistDeriv_eq_zero
    (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent p₀ θ₀ k₀ k s q ↔ sqDistDeriv p₀ θ₀ k₀ k q s = 0 :=
  (onEvoluteTangent_iff_onClothoidNormal p₀ θ₀ k₀ k s q).trans
    (onClothoidNormal_iff_sqDistDeriv_eq_zero p₀ θ₀ k₀ k s q)

/-- Set of stationary points of `sqDist p₀ θ₀ k₀ k q` in `[0, L]`. -/
noncomputable def stationarySet (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Set ℝ :=
  {s ∈ Set.Icc 0 L | sqDistDeriv p₀ θ₀ k₀ k q s = 0}

/-- Definitional unfolding of `stationarySet`. -/
theorem stationarySet_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    stationarySet p₀ θ₀ k₀ k q L = {s ∈ Set.Icc 0 L | sqDistDeriv p₀ θ₀ k₀ k q s = 0} := by rfl

@[simp]
theorem mem_stationarySet_iff {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s : ℝ} :
    s ∈ stationarySet p₀ θ₀ k₀ k q L ↔ s ∈ Set.Icc 0 L ∧ sqDistDeriv p₀ θ₀ k₀ k q s = 0 := by
  rfl

/-- `stationarySet p₀ θ₀ k₀ k q L` is closed. -/
theorem isClosed_stationarySet (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : IsClosed (stationarySet p₀ θ₀ k₀ k q L) :=
  isClosed_Icc.inter (isClosed_eq (continuous_sqDistDeriv p₀ θ₀ k₀ k q) continuous_const)

/-- `stationarySet p₀ θ₀ k₀ k q L` is compact. -/
theorem isCompact_stationarySet (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : IsCompact (stationarySet p₀ θ₀ k₀ k q L) :=
  isCompact_Icc.of_isClosed_subset (isClosed_stationarySet p₀ θ₀ k₀ k q L) fun _ hs ↦ hs.1

end Papers.arxiv_2609_10179
