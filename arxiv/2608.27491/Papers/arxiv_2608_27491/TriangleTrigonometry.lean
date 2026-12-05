module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import PaperLib.Geometry.Polygon.Quadrilateral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Triangle Trigonometry, Half-Angle Cotangent Identities, and Gerber's Inequality

This module formalizes the Euclidean triangle metric, angular, and classical inequality relations
used in Stanley Rabinowitz, *The Probability That the Incenter of a Triangle Lies in a Random
Diameter Disk* (`arXiv:2608.27491v1`), all proved under standard Lean axioms over arbitrary real
inner product spaces and normed affine torsors:

* **Angles, side lengths, area, inradius, and circumradius**: `angleA`, `angleB`, `angleC`,
  `sideA`, `sideB`, `sideC`, interior angle bounds in `(0, π)`, angle sum `A + B + C = π`,
  `semiperimeter_eq`, `volume_eq_inradius_mul_semiperimeter` (`K = r * s`),
  `four_mul_circumradius_mul_volume` (`4 * R * K = a * b * c`), and touchpoint segment formulas
  `dist_point_zero_touchpoint_one`, `dist_point_one_touchpoint_two`, and
  `dist_point_two_touchpoint_zero`.
* **Half-angle cotangent and cosine identities**: `cot_half_angleA_eq`, `cot_half_angleB_eq`,
  `cot_half_angleC_eq` (`cot (A / 2) = (s - a) / r`, etc.), strict pairwise lower bounds
  `one_lt_cot_half_angleB_mul_cot_half_angleC`, `sum_cot_half_eq_semiperimeter_div_inradius`,
  `prod_cot_half_eq_sum_cot_half`, `pairwise_cot_half_eq` (`x * y + y * z + z * x = 1 + 4 * R / r`),
  and `sum_cos_angle_eq` (`cos A + cos B + cos C = 1 + r / R`).
* **Equilateral characterization and classical inequalities**:
  `isEquilateral_iff_angles_eq_pi_div_three`, `isEquilateral_inradius_circumradius_semiperimeter`
  (`R = 2 * r` and `s = 3 * √3 * r`), Schur's inequality `schur_ineq_three`, Euler's inequality
  `two_mul_inradius_le_circumradius` (`2 * r ≤ R`), and Gerber's inequality `gerber_ineq`
  (`16 * R * r - 5 * r ^ 2 ≤ s ^ 2`).
-/

public section

open Affine EuclideanGeometry
open scoped Real

namespace Papers.arxiv_2608_27491

section TriangleGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MetricSpace P] [NormedAddTorsor V P]

/-! ### Interior Angles and Side Lengths -/

/-- The interior angle at vertex `0` (vertex `A`) of a triangle `t : Affine.Triangle ℝ P`. -/
noncomputable def angleA (t : Affine.Triangle ℝ P) : ℝ :=
  EuclideanGeometry.angle (t.points 1) (t.points 0) (t.points 2)

/-- The interior angle at vertex `1` (vertex `B`) of a triangle `t : Affine.Triangle ℝ P`. -/
noncomputable def angleB (t : Affine.Triangle ℝ P) : ℝ :=
  EuclideanGeometry.angle (t.points 2) (t.points 1) (t.points 0)

/-- The interior angle at vertex `2` (vertex `C`) of a triangle `t : Affine.Triangle ℝ P`. -/
noncomputable def angleC (t : Affine.Triangle ℝ P) : ℝ :=
  EuclideanGeometry.angle (t.points 0) (t.points 2) (t.points 1)

/-- The length of the side opposite vertex `0` (`dist (t.points 1) (t.points 2)`). -/
noncomputable def sideA (t : Affine.Triangle ℝ P) : ℝ :=
  dist (t.points 1) (t.points 2)

/-- The length of the side opposite vertex `1` (`dist (t.points 2) (t.points 0)`). -/
noncomputable def sideB (t : Affine.Triangle ℝ P) : ℝ :=
  dist (t.points 2) (t.points 0)

/-- The length of the side opposite vertex `2` (`dist (t.points 0) (t.points 1)`). -/
noncomputable def sideC (t : Affine.Triangle ℝ P) : ℝ :=
  dist (t.points 0) (t.points 1)

private lemma not_collinear_102 (t : Affine.Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 1, t.points 0, t.points 2} : Set P) :=
  (affineIndependent_iff_not_collinear_of_ne (by decide) (by decide) (by decide)).mp t.independent

private lemma not_collinear_210 (t : Affine.Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 2, t.points 1, t.points 0} : Set P) :=
  (affineIndependent_iff_not_collinear_of_ne (by decide) (by decide) (by decide)).mp t.independent

private lemma not_collinear_021 (t : Affine.Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 0, t.points 2, t.points 1} : Set P) :=
  (affineIndependent_iff_not_collinear_of_ne (by decide) (by decide) (by decide)).mp t.independent

/-- The side length `sideA t` of a nondegenerate triangle is strictly positive. -/
theorem sideA_pos (t : Affine.Triangle ℝ P) : 0 < sideA t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- The side length `sideB t` of a nondegenerate triangle is strictly positive. -/
theorem sideB_pos (t : Affine.Triangle ℝ P) : 0 < sideB t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- The side length `sideC t` of a nondegenerate triangle is strictly positive. -/
theorem sideC_pos (t : Affine.Triangle ℝ P) : 0 < sideC t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- The interior angle `angleA t` is strictly positive. -/
theorem angleA_pos (t : Affine.Triangle ℝ P) : 0 < angleA t :=
  angle_pos_of_not_collinear (not_collinear_102 t)

/-- The interior angle `angleA t` is strictly less than `π`. -/
theorem angleA_lt_pi (t : Affine.Triangle ℝ P) : angleA t < Real.pi :=
  angle_lt_pi_of_not_collinear (not_collinear_102 t)

/-- The interior angle `angleB t` is strictly positive. -/
theorem angleB_pos (t : Affine.Triangle ℝ P) : 0 < angleB t :=
  angle_pos_of_not_collinear (not_collinear_210 t)

/-- The interior angle `angleB t` is strictly less than `π`. -/
theorem angleB_lt_pi (t : Affine.Triangle ℝ P) : angleB t < Real.pi :=
  angle_lt_pi_of_not_collinear (not_collinear_210 t)

/-- The interior angle `angleC t` is strictly positive. -/
theorem angleC_pos (t : Affine.Triangle ℝ P) : 0 < angleC t :=
  angle_pos_of_not_collinear (not_collinear_021 t)

/-- The interior angle `angleC t` is strictly less than `π`. -/
theorem angleC_lt_pi (t : Affine.Triangle ℝ P) : angleC t < Real.pi :=
  angle_lt_pi_of_not_collinear (not_collinear_021 t)

/-- The three interior angles of a triangle sum to `π`. -/
theorem angleA_add_angleB_add_angleC (t : Affine.Triangle ℝ P) :
    angleA t + angleB t + angleC t = Real.pi := by
  have h := angle_add_angle_add_angle_eq_pi (t.points 2)
    (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  unfold angleA angleB angleC
  linarith

/-! ### Semiperimeter, Area, Inradius, Circumradius, and Touchpoints -/

/-- The semiperimeter of `t.toPolygon` equals `(sideA t + sideB t + sideC t) / 2`. -/
theorem semiperimeter_eq (t : Affine.Triangle ℝ P) :
    t.toPolygon.semiperimeter = (sideA t + sideB t + sideC t) / 2 := by
  rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_three]
  simp only [Polygon.edgeLength_def, t.toPolygon_vertices]
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  rw [hr0, hr1, hr2]
  unfold sideA sideB sideC
  ring

/-- The semiperimeter of a nondegenerate triangle is strictly positive. -/
theorem semiperimeter_pos (t : Affine.Triangle ℝ P) : 0 < t.toPolygon.semiperimeter := by
  rw [semiperimeter_eq]
  have ha := sideA_pos t
  have hb := sideB_pos t
  have hc := sideC_pos t
  linarith

/-- The Euclidean volume (area) of a nondegenerate triangle is strictly positive. -/
theorem volume_pos (t : Affine.Triangle ℝ P) : 0 < t.volume := by
  rw [t.volume_eq_mul_sin (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2)]
  have hsin : 0 < Real.sin (angleA t) :=
    Real.sin_pos_of_pos_of_lt_pi (angleA_pos t) (angleA_lt_pi t)
  have hb : 0 < dist (t.points 0) (t.points 2) := by
    rw [dist_comm]; exact sideB_pos t
  have hc : 0 < dist (t.points 1) (t.points 0) := by
    rw [dist_comm]; exact sideC_pos t
  unfold angleA at hsin
  positivity

/-- The area of a triangle equals the product of its inradius and its semiperimeter
(`K = r * s`). -/
theorem volume_eq_inradius_mul_semiperimeter (t : Affine.Triangle ℝ P) :
    t.volume = t.inradius * t.toPolygon.semiperimeter := by
  have hK : 0 < t.volume := volume_pos t
  have hs : 0 < t.toPolygon.semiperimeter := semiperimeter_pos t
  have h0 : (t.height 0)⁻¹ = sideA t / (2 * t.volume) := by
    have hv := t.volume_eq_height_mul (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have hh : t.height 0 ≠ 0 := (t.height_pos 0).ne'
    change t.volume = 2⁻¹ * t.height 0 * sideA t at hv
    field_simp at hv ⊢
    linarith
  have h1 : (t.height 1)⁻¹ = sideB t / (2 * t.volume) := by
    have hv := t.volume_eq_height_mul (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
    have hh : t.height 1 ≠ 0 := (t.height_pos 1).ne'
    change t.volume = 2⁻¹ * t.height 1 * sideB t at hv
    field_simp at hv ⊢
    linarith
  have h2 : (t.height 2)⁻¹ = sideC t / (2 * t.volume) := by
    have hv := t.volume_eq_height_mul (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    have hh : t.height 2 ≠ 0 := (t.height_pos 2).ne'
    change t.volume = 2⁻¹ * t.height 2 * sideC t at hv
    field_simp at hv ⊢
    linarith
  have hsum : ∑ i : Fin 3, t.excenterWeightsUnnorm ∅ i =
      t.toPolygon.semiperimeter / t.volume := by
    rw [Fin.sum_univ_three]
    simp only [Simplex.excenterWeightsUnnorm_empty_apply, h0, h1, h2, semiperimeter_eq]
    ring
  have hr : t.inradius = t.volume / t.toPolygon.semiperimeter := by
    rw [t.inradius_eq_abs_inv_sum, hsum, inv_div, abs_of_pos (div_pos hK hs)]
  rw [hr, div_mul_cancel₀ _ hs.ne']

/-- Four times the product of circumradius and area equals the product of the three side lengths
(`4 * R * K = a * b * c`). -/
theorem four_mul_circumradius_mul_volume (t : Affine.Triangle ℝ P) :
    4 * t.circumradius * t.volume = sideA t * sideB t * sideC t := by
  have hv := t.volume_eq_mul_sin (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2)
  have hR := t.dist_div_sin_angle_eq_two_mul_circumradius (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
  have hsin : Real.sin (angleA t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (angleA_pos t) (angleA_lt_pi t)).ne'
  change t.volume = 2⁻¹ * dist (t.points 1) (t.points 0) * dist (t.points 0) (t.points 2) *
    Real.sin (angleA t) at hv
  change sideA t / Real.sin (angleA t) = 2 * t.circumradius at hR
  rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2)] at hv
  change t.volume = 2⁻¹ * sideC t * sideB t * Real.sin (angleA t) at hv
  have ha : sideA t = 2 * t.circumradius * Real.sin (angleA t) := (div_eq_iff hsin).mp hR
  calc
    4 * t.circumradius * t.volume
      = 2 * (2 * t.circumradius * Real.sin (angleA t)) * (2⁻¹ * sideC t * sideB t) := by
          rw [hv]; ring
    _ = 2 * sideA t * (2⁻¹ * sideC t * sideB t) := by rw [← ha]
    _ = sideA t * sideB t * sideC t := by ring

private lemma dist_touchpoint_eq_of_ne (t : Affine.Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) :
    dist (t.points i₁) (t.touchpoint ∅ i₂) = dist (t.points i₁) (t.touchpoint ∅ i₃) := by
  have hm : ∀ {j k : Fin 3}, j ≠ k →
      t.points j ∈ affineSpan ℝ (Set.range (t.faceOpposite k).points) := by
    intro j k hjk
    refine subset_affineSpan ℝ _ ?_
    rw [Simplex.range_faceOpposite_points]
    exact Set.mem_image_of_mem _ (by simp [hjk])
  exact (t.isTangentAt_insphere_touchpoint i₂).dist_eq_of_mem_of_mem
    (t.isTangentAt_insphere_touchpoint i₃) (hm h₁₂) (hm h₁₃)

private lemma dist_add_dist_of_sbtw {p₁ p₂ p₃ : P} (h : Sbtw ℝ p₁ p₂ p₃) :
    dist p₁ p₂ + dist p₂ p₃ = dist p₁ p₃ := by
  rcases h.1 with ⟨a, ha, rfl⟩
  rw [dist_comm p₁, dist_lineMap_left, dist_lineMap_right, Real.norm_of_nonneg ha.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
  ring

private lemma touchpoint_side_splits (t : Affine.Triangle ℝ P) :
    dist (t.points 1) (t.touchpoint ∅ 0) + dist (t.points 2) (t.touchpoint ∅ 0) = sideA t ∧
    dist (t.points 2) (t.touchpoint ∅ 1) + dist (t.points 0) (t.touchpoint ∅ 1) = sideB t ∧
    dist (t.points 0) (t.touchpoint ∅ 2) + dist (t.points 1) (t.touchpoint ∅ 2) = sideC t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm (t.points 2) (t.touchpoint ∅ 0)]
    exact dist_add_dist_of_sbtw
      (t.sbtw_touchpoint_empty (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide))
  · rw [dist_comm (t.points 0) (t.touchpoint ∅ 1)]
    exact dist_add_dist_of_sbtw
      (t.sbtw_touchpoint_empty (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide))
  · rw [dist_comm (t.points 1) (t.touchpoint ∅ 2)]
    exact dist_add_dist_of_sbtw
      (t.sbtw_touchpoint_empty (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide))

/-- The tangent segment from vertex `0` to the incircle touchpoint on side `0–2` has length
`s - a`. -/
theorem dist_point_zero_touchpoint_one (t : Affine.Triangle ℝ P) :
    dist (t.points 0) (t.touchpoint ∅ 1) = t.toPolygon.semiperimeter - sideA t := by
  have ht0 : dist (t.points 0) (t.touchpoint ∅ 1) = dist (t.points 0) (t.touchpoint ∅ 2) :=
    dist_touchpoint_eq_of_ne t (by decide) (by decide)
  have ht1 : dist (t.points 1) (t.touchpoint ∅ 2) = dist (t.points 1) (t.touchpoint ∅ 0) :=
    dist_touchpoint_eq_of_ne t (by decide) (by decide)
  have ht2 : dist (t.points 2) (t.touchpoint ∅ 0) = dist (t.points 2) (t.touchpoint ∅ 1) :=
    dist_touchpoint_eq_of_ne t (by decide) (by decide)
  obtain ⟨ha, hb, hc⟩ := touchpoint_side_splits t
  rw [semiperimeter_eq]
  linarith

/-- The tangent segment from vertex `1` to the incircle touchpoint on side `1–0` has length
`s - b`. -/
theorem dist_point_one_touchpoint_two (t : Affine.Triangle ℝ P) :
    dist (t.points 1) (t.touchpoint ∅ 2) = t.toPolygon.semiperimeter - sideB t := by
  have ht0 : dist (t.points 0) (t.touchpoint ∅ 1) = dist (t.points 0) (t.touchpoint ∅ 2) :=
    dist_touchpoint_eq_of_ne t (by decide) (by decide)
  obtain ⟨-, -, hc⟩ := touchpoint_side_splits t
  have h0 := dist_point_zero_touchpoint_one t
  rw [semiperimeter_eq] at h0 ⊢
  linarith

/-- The tangent segment from vertex `2` to the incircle touchpoint on side `2–1` has length
`s - c`. -/
theorem dist_point_two_touchpoint_zero (t : Affine.Triangle ℝ P) :
    dist (t.points 2) (t.touchpoint ∅ 0) = t.toPolygon.semiperimeter - sideC t := by
  have ht1 : dist (t.points 1) (t.touchpoint ∅ 2) = dist (t.points 1) (t.touchpoint ∅ 0) :=
    dist_touchpoint_eq_of_ne t (by decide) (by decide)
  obtain ⟨ha, -, -⟩ := touchpoint_side_splits t
  have h1 := dist_point_one_touchpoint_two t
  rw [semiperimeter_eq] at h1 ⊢
  linarith

/-! ### Half-Angle Cotangent and Cosine Identities -/

private lemma cot_half_eq_sin_div_one_sub_cos {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    Real.cot (θ / 2) = Real.sin θ / (1 - Real.cos θ) := by
  have hsin : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  rw [Real.cot_eq_cos_div_sin]
  have h1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hc := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc
  have hsq := Real.sin_sq_add_cos_sq (θ / 2)
  have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by linarith
  rw [h1, h2]
  field_simp

private lemma one_sub_cos_and_heron (t : Affine.Triangle ℝ P) :
    (2 * sideB t * sideC t * (1 - Real.cos (angleA t)) =
      4 * (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t)) ∧
    (2 * sideC t * sideA t * (1 - Real.cos (angleB t)) =
      4 * (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t)) ∧
    (2 * sideA t * sideB t * (1 - Real.cos (angleC t)) =
      4 * (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t)) ∧
    (t.inradius ^ 2 * t.toPolygon.semiperimeter =
      (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
        (t.toPolygon.semiperimeter - sideC t)) := by
  have hs := semiperimeter_eq t
  have hcosA := law_cos (t.points 1) (t.points 0) (t.points 2)
  have hcosB := law_cos (t.points 2) (t.points 1) (t.points 0)
  have hcosC := law_cos (t.points 0) (t.points 2) (t.points 1)
  rw [dist_comm (t.points 1) (t.points 0)] at hcosA
  rw [dist_comm (t.points 2) (t.points 1)] at hcosB
  rw [dist_comm (t.points 0) (t.points 2)] at hcosC
  change sideA t * sideA t = sideC t * sideC t + sideB t * sideB t -
    2 * sideC t * sideB t * Real.cos (angleA t) at hcosA
  change sideB t * sideB t = sideA t * sideA t + sideC t * sideC t -
    2 * sideA t * sideC t * Real.cos (angleB t) at hcosB
  change sideC t * sideC t = sideB t * sideB t + sideA t * sideA t -
    2 * sideB t * sideA t * Real.cos (angleC t) at hcosC
  have h1A : 2 * sideB t * sideC t * (1 - Real.cos (angleA t)) =
      4 * (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) := by
    rw [hs]; linarith
  have h1B : 2 * sideC t * sideA t * (1 - Real.cos (angleB t)) =
      4 * (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t) := by
    rw [hs]; linarith
  have h1C : 2 * sideA t * sideB t * (1 - Real.cos (angleC t)) =
      4 * (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) := by
    rw [hs]; linarith
  have h2A : 2 * sideB t * sideC t * (1 + Real.cos (angleA t)) =
      4 * t.toPolygon.semiperimeter * (t.toPolygon.semiperimeter - sideA t) := by
    rw [hs]; linarith
  have hv := t.volume_eq_mul_sin (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2)
  rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2)] at hv
  change t.volume = 2⁻¹ * sideC t * sideB t * Real.sin (angleA t) at hv
  have htrig : Real.sin (angleA t) ^ 2 + Real.cos (angleA t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hKsq : t.volume ^ 2 = t.toPolygon.semiperimeter * (t.toPolygon.semiperimeter - sideA t) *
      (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) := by
    have hprod : (2 * sideB t * sideC t * (1 - Real.cos (angleA t))) *
        (2 * sideB t * sideC t * (1 + Real.cos (angleA t))) =
        (4 * (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t)) *
        (4 * t.toPolygon.semiperimeter * (t.toPolygon.semiperimeter - sideA t)) := by
      rw [h1A, h2A]
    linear_combination (1 / 16 : ℝ) * hprod +
      (1 / 4 : ℝ) * (sideB t * sideC t) ^ 2 * htrig +
      (t.volume + 2⁻¹ * sideC t * sideB t * Real.sin (angleA t)) * hv
  have hrs : t.inradius ^ 2 * t.toPolygon.semiperimeter =
      (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
        (t.toPolygon.semiperimeter - sideC t) := by
    have hKr := volume_eq_inradius_mul_semiperimeter t
    have hsne : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
    have heq : (t.inradius ^ 2 * t.toPolygon.semiperimeter) * t.toPolygon.semiperimeter =
        ((t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
          (t.toPolygon.semiperimeter - sideC t)) * t.toPolygon.semiperimeter := by
      calc
        (t.inradius ^ 2 * t.toPolygon.semiperimeter) * t.toPolygon.semiperimeter
          = (t.inradius * t.toPolygon.semiperimeter) ^ 2 := by ring
        _ = t.volume ^ 2 := by rw [← hKr]
        _ = ((t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
              (t.toPolygon.semiperimeter - sideC t)) * t.toPolygon.semiperimeter := by
            rw [hKsq]; ring
    exact mul_right_cancel₀ hsne heq
  exact ⟨h1A, h1B, h1C, hrs⟩

/-- Half-angle cotangent identity at vertex `A`: `cot (A / 2) = (s - a) / r`. -/
theorem cot_half_angleA_eq (t : Affine.Triangle ℝ P) :
    Real.cot (angleA t / 2) = (t.toPolygon.semiperimeter - sideA t) / t.inradius := by
  obtain ⟨h1A, -, -, hrs⟩ := one_sub_cos_and_heron t
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
  have hsb : t.toPolygon.semiperimeter - sideB t ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hrs; exact mul_ne_zero (pow_ne_zero 2 hr) hs hrs
  have hsc : t.toPolygon.semiperimeter - sideC t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrs; exact mul_ne_zero (pow_ne_zero 2 hr) hs hrs
  have hv := t.volume_eq_mul_sin (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2)
  rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2)] at hv
  change t.volume = 2⁻¹ * sideC t * sideB t * Real.sin (angleA t) at hv
  rw [cot_half_eq_sin_div_one_sub_cos (angleA_pos t) (angleA_lt_pi t),
    ← mul_div_mul_left (Real.sin (angleA t)) (1 - Real.cos (angleA t))
      (mul_ne_zero (mul_ne_zero two_ne_zero (sideB_pos t).ne') (sideC_pos t).ne'),
    h1A, show 2 * sideB t * sideC t * Real.sin (angleA t) = 4 * t.volume by linarith,
    volume_eq_inradius_mul_semiperimeter]
  have hden :
      4 * (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsb) hsc
  rw [div_eq_div_iff hden hr]
  linear_combination 4 * hrs

/-- Half-angle cotangent identity at vertex `B`: `cot (B / 2) = (s - b) / r`. -/
theorem cot_half_angleB_eq (t : Affine.Triangle ℝ P) :
    Real.cot (angleB t / 2) = (t.toPolygon.semiperimeter - sideB t) / t.inradius := by
  obtain ⟨-, h1B, -, hrs⟩ := one_sub_cos_and_heron t
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
  have hsa : t.toPolygon.semiperimeter - sideA t ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hrs; exact mul_ne_zero (pow_ne_zero 2 hr) hs hrs
  have hsc : t.toPolygon.semiperimeter - sideC t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrs; exact mul_ne_zero (pow_ne_zero 2 hr) hs hrs
  have hv := t.volume_eq_mul_sin (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)
    (by decide : (1 : Fin 3) ≠ 0)
  rw [dist_comm (t.points 2) (t.points 1), dist_comm (t.points 1) (t.points 0)] at hv
  change t.volume = 2⁻¹ * sideA t * sideC t * Real.sin (angleB t) at hv
  rw [cot_half_eq_sin_div_one_sub_cos (angleB_pos t) (angleB_lt_pi t),
    ← mul_div_mul_left (Real.sin (angleB t)) (1 - Real.cos (angleB t))
      (mul_ne_zero (mul_ne_zero two_ne_zero (sideC_pos t).ne') (sideA_pos t).ne'),
    h1B, show 2 * sideC t * sideA t * Real.sin (angleB t) = 4 * t.volume by linarith,
    volume_eq_inradius_mul_semiperimeter]
  have hden :
      4 * (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsc) hsa
  rw [div_eq_div_iff hden hr]
  linear_combination 4 * hrs

/-- Half-angle cotangent identity at vertex `C`: `cot (C / 2) = (s - c) / r`. -/
theorem cot_half_angleC_eq (t : Affine.Triangle ℝ P) :
    Real.cot (angleC t / 2) = (t.toPolygon.semiperimeter - sideC t) / t.inradius := by
  obtain ⟨-, -, h1C, hrs⟩ := one_sub_cos_and_heron t
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
  have hsa : t.toPolygon.semiperimeter - sideA t ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hrs; exact mul_ne_zero (pow_ne_zero 2 hr) hs hrs
  have hsb : t.toPolygon.semiperimeter - sideB t ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hrs; exact mul_ne_zero (pow_ne_zero 2 hr) hs hrs
  have hv := t.volume_eq_mul_sin (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 1)
  rw [dist_comm (t.points 0) (t.points 2), dist_comm (t.points 2) (t.points 1)] at hv
  change t.volume = 2⁻¹ * sideB t * sideA t * Real.sin (angleC t) at hv
  rw [cot_half_eq_sin_div_one_sub_cos (angleC_pos t) (angleC_lt_pi t),
    ← mul_div_mul_left (Real.sin (angleC t)) (1 - Real.cos (angleC t))
      (mul_ne_zero (mul_ne_zero two_ne_zero (sideA_pos t).ne') (sideB_pos t).ne'),
    h1C, show 2 * sideA t * sideB t * Real.sin (angleC t) = 4 * t.volume by linarith,
    volume_eq_inradius_mul_semiperimeter]
  have hden :
      4 * (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsa) hsb
  rw [div_eq_div_iff hden hr]
  linear_combination 4 * hrs

private lemma cot_pos_of_pos_of_lt_pi_div_two {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < Real.pi / 2) :
    0 < Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₂⟩)
    (Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith))

/-- Positivity of `cot (angleA t / 2)`. -/
theorem cot_half_angleA_pos (t : Affine.Triangle ℝ P) : 0 < Real.cot (angleA t / 2) :=
  cot_pos_of_pos_of_lt_pi_div_two (by linarith [angleA_pos t]) (by linarith [angleA_lt_pi t])

/-- Positivity of `cot (angleB t / 2)`. -/
theorem cot_half_angleB_pos (t : Affine.Triangle ℝ P) : 0 < Real.cot (angleB t / 2) :=
  cot_pos_of_pos_of_lt_pi_div_two (by linarith [angleB_pos t]) (by linarith [angleB_lt_pi t])

/-- Positivity of `cot (angleC t / 2)`. -/
theorem cot_half_angleC_pos (t : Affine.Triangle ℝ P) : 0 < Real.cot (angleC t / 2) :=
  cot_pos_of_pos_of_lt_pi_div_two (by linarith [angleC_pos t]) (by linarith [angleC_lt_pi t])

/-- Sum of half-angle cotangents: `cot (A / 2) + cot (B / 2) + cot (C / 2) = s / r`. -/
theorem sum_cot_half_eq_semiperimeter_div_inradius (t : Affine.Triangle ℝ P) :
    Real.cot (angleA t / 2) + Real.cot (angleB t / 2) + Real.cot (angleC t / 2) =
      t.toPolygon.semiperimeter / t.inradius := by
  rw [cot_half_angleA_eq, cot_half_angleB_eq, cot_half_angleC_eq, semiperimeter_eq]
  ring

/-- Product of half-angle cotangents equals their sum:
`cot (A / 2) * cot (B / 2) * cot (C / 2) = cot (A / 2) + cot (B / 2) + cot (C / 2)`. -/
theorem prod_cot_half_eq_sum_cot_half (t : Affine.Triangle ℝ P) :
    Real.cot (angleA t / 2) * Real.cot (angleB t / 2) * Real.cot (angleC t / 2) =
      Real.cot (angleA t / 2) + Real.cot (angleB t / 2) + Real.cot (angleC t / 2) := by
  obtain ⟨-, -, -, hrs⟩ := one_sub_cos_and_heron t
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  rw [sum_cot_half_eq_semiperimeter_div_inradius, cot_half_angleA_eq, cot_half_angleB_eq,
    cot_half_angleC_eq, div_mul_div_comm, div_mul_div_comm, ← sq, ← pow_succ,
    div_eq_div_iff (pow_ne_zero 3 hr) hr]
  linear_combination -t.inradius * hrs

/-- Strict lower bound `1 < cot (B / 2) * cot (C / 2)` for any nondegenerate triangle. -/
theorem one_lt_cot_half_angleB_mul_cot_half_angleC (t : Affine.Triangle ℝ P) :
    1 < Real.cot (angleB t / 2) * Real.cot (angleC t / 2) := by
  have hx := cot_half_angleA_pos t
  have hy := cot_half_angleB_pos t
  have hz := cot_half_angleC_pos t
  have hp := prod_cot_half_eq_sum_cot_half t
  have hmul : 0 < Real.cot (angleA t / 2) *
      (Real.cot (angleB t / 2) * Real.cot (angleC t / 2) - 1) := by
    linarith
  have hsub : 0 < Real.cot (angleB t / 2) * Real.cot (angleC t / 2) - 1 :=
    pos_of_mul_pos_right hmul hx.le
  linarith

/-- Pairwise cyclic product sum of half-angle cotangents:
`cot (A / 2) * cot (B / 2) + cot (B / 2) * cot (C / 2) + cot (C / 2) * cot (A / 2) = 1 + 4 * R / r`.
-/
theorem pairwise_cot_half_eq (t : Affine.Triangle ℝ P) :
    Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
      Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
      Real.cot (angleC t / 2) * Real.cot (angleA t / 2) =
      1 + 4 * t.circumradius / t.inradius := by
  obtain ⟨-, -, -, hrs⟩ := one_sub_cos_and_heron t
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
  have habc : sideA t * sideB t * sideC t = 4 * t.circumradius * t.inradius *
      t.toPolygon.semiperimeter := by
    rw [← four_mul_circumradius_mul_volume, volume_eq_inradius_mul_semiperimeter]
    ring
  have hnum : (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) +
      (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) +
      (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t) =
      t.inradius ^ 2 + 4 * t.circumradius * t.inradius := by
    have hpoly : ((t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) +
        (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) +
        (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t)) *
        t.toPolygon.semiperimeter =
        (t.inradius ^ 2 + 4 * t.circumradius * t.inradius) * t.toPolygon.semiperimeter := by
      have h2s : sideA t + sideB t + sideC t = 2 * t.toPolygon.semiperimeter := by
        rw [semiperimeter_eq]; ring
      linear_combination -hrs + habc - t.toPolygon.semiperimeter ^ 2 * h2s
    exact mul_right_cancel₀ hs hpoly
  rw [cot_half_angleA_eq, cot_half_angleB_eq, cot_half_angleC_eq]
  field_simp
  linarith

private lemma cos_eq_one_sub_two_div_cot_sq_add_one {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    Real.cos θ = 1 - 2 / (Real.cot (θ / 2) ^ 2 + 1) := by
  have hsin : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc
  have h2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [Real.cot_eq_cos_div_sin, div_pow, hc]
  generalize Real.sin (θ / 2) = s at hsin h2 ⊢
  generalize Real.cos (θ / 2) = c at h2 ⊢
  field_simp
  calc (c ^ 2 - s ^ 2) * (c ^ 2 + s ^ 2)
      = (c ^ 2 - s ^ 2) * 1 := by rw [add_comm, h2]
    _ = 1 - 2 * s ^ 2 := by linarith [show s ^ 2 + c ^ 2 = 1 from h2]
    _ = c ^ 2 + s ^ 2 - 2 * s ^ 2 := by rw [add_comm, h2]
    _ = c ^ 2 + s ^ 2 - s ^ 2 * 2 := by ring

/-- Sum of the cosines of the three interior angles:
`cos A + cos B + cos C = 1 + r / R`. -/
theorem sum_cos_angle_eq (t : Affine.Triangle ℝ P) :
    Real.cos (angleA t) + Real.cos (angleB t) + Real.cos (angleC t) =
      1 + t.inradius / t.circumradius := by
  have hx : 0 < Real.cot (angleA t / 2) := cot_half_angleA_pos t
  have hy : 0 < Real.cot (angleB t / 2) := cot_half_angleB_pos t
  have hz : 0 < Real.cot (angleC t / 2) := cot_half_angleC_pos t
  have hp : Real.cot (angleA t / 2) * Real.cot (angleB t / 2) * Real.cot (angleC t / 2) =
      Real.cot (angleA t / 2) + Real.cot (angleB t / 2) + Real.cot (angleC t / 2) :=
    prod_cot_half_eq_sum_cot_half t
  have hq : Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
      Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
      Real.cot (angleC t / 2) * Real.cot (angleA t / 2) =
      1 + 4 * t.circumradius / t.inradius := pairwise_cot_half_eq t
  have hcosA : Real.cos (angleA t) = 1 - 2 / (Real.cot (angleA t / 2) ^ 2 + 1) :=
    cos_eq_one_sub_two_div_cot_sq_add_one (angleA_pos t) (angleA_lt_pi t)
  have hcosB : Real.cos (angleB t) = 1 - 2 / (Real.cot (angleB t / 2) ^ 2 + 1) :=
    cos_eq_one_sub_two_div_cot_sq_add_one (angleB_pos t) (angleB_lt_pi t)
  have hcosC : Real.cos (angleC t) = 1 - 2 / (Real.cot (angleC t / 2) ^ 2 + 1) :=
    cos_eq_one_sub_two_div_cot_sq_add_one (angleC_pos t) (angleC_lt_pi t)
  have hq_pos : 0 < 4 * t.circumradius / t.inradius :=
    div_pos (mul_pos (by norm_num) t.circumradius_pos) t.inradius_pos
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hR : t.circumradius ≠ 0 := t.circumradius_pos.ne'
  rw [hcosA, hcosB, hcosC]
  generalize Real.cot (angleA t / 2) = x at hx hp hq ⊢
  generalize Real.cot (angleB t / 2) = y at hy hp hq ⊢
  generalize Real.cot (angleC t / 2) = z at hz hp hq ⊢
  have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
  have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
  have hz1 : z ^ 2 + 1 ≠ 0 := by positivity
  have hxy : x + y ≠ 0 := by positivity
  have hyz : y + z ≠ 0 := by positivity
  have hzx : z + x ≠ 0 := by positivity
  have hfacX : y * z * (x ^ 2 + 1) = (x + y) * (z + x) :=
    calc y * z * (x ^ 2 + 1) = x * (x * y * z) + y * z := by ring
      _ = x * (x + y + z) + y * z := by rw [hp]
      _ = (x + y) * (z + x) := by ring
  have hfacY : z * x * (y ^ 2 + 1) = (y + z) * (x + y) :=
    calc z * x * (y ^ 2 + 1) = y * (x * y * z) + z * x := by ring
      _ = y * (x + y + z) + z * x := by rw [hp]
      _ = (y + z) * (x + y) := by ring
  have hfacZ : x * y * (z ^ 2 + 1) = (z + x) * (y + z) :=
    calc x * y * (z ^ 2 + 1) = z * (x * y * z) + x * y := by ring
      _ = z * (x + y + z) + x * y := by rw [hp]
      _ = (z + x) * (y + z) := by ring
  have hrecX : 1 / (x ^ 2 + 1) = y * z / ((x + y) * (z + x)) := by
    rw [div_eq_div_iff hx1 (mul_ne_zero hxy hzx)]
    calc 1 * ((x + y) * (z + x)) = (x + y) * (z + x) := by ring
      _ = y * z * (x ^ 2 + 1) := hfacX.symm
  have hrecY : 1 / (y ^ 2 + 1) = z * x / ((y + z) * (x + y)) := by
    rw [div_eq_div_iff hy1 (mul_ne_zero hyz hxy)]
    calc 1 * ((y + z) * (x + y)) = (y + z) * (x + y) := by ring
      _ = z * x * (y ^ 2 + 1) := hfacY.symm
  have hrecZ : 1 / (z ^ 2 + 1) = x * y / ((z + x) * (y + z)) := by
    rw [div_eq_div_iff hz1 (mul_ne_zero hzx hyz)]
    calc 1 * ((z + x) * (y + z)) = (z + x) * (y + z) := by ring
      _ = x * y * (z ^ 2 + 1) := hfacZ.symm
  have hsum_rec : 1 / (x ^ 2 + 1) + 1 / (y ^ 2 + 1) + 1 / (z ^ 2 + 1) =
      (x * y + y * z + z * x - 3) / (x * y + y * z + z * x - 1) := by
    rw [hrecX, hrecY, hrecZ]
    have hden_eq : (x + y) * (y + z) * (z + x) =
        (x + y + z) * (x * y + y * z + z * x - 1) :=
      calc (x + y) * (y + z) * (z + x)
          = (x + y + z) * (x * y + y * z + z * x) - x * y * z := by ring
        _ = (x + y + z) * (x * y + y * z + z * x) - (x + y + z) := by rw [hp]
        _ = (x + y + z) * (x * y + y * z + z * x - 1) := by ring
    have hq1 : x * y + y * z + z * x - 1 ≠ 0 := by linarith
    have hp_ne : x + y + z ≠ 0 := by positivity
    rw [div_add_div _ _ (mul_ne_zero hxy hzx) (mul_ne_zero hyz hxy),
      div_add_div _ _ (mul_ne_zero (mul_ne_zero hxy hzx) (mul_ne_zero hyz hxy))
        (mul_ne_zero hzx hyz)]
    have hprod_den : ((x + y) * (z + x)) * ((y + z) * (x + y)) * ((z + x) * (y + z)) ≠ 0 := by
      positivity
    rw [div_eq_div_iff hprod_den hq1]
    have hnum_eq : (y * z * ((y + z) * (x + y)) + (x + y) * (z + x) * (z * x)) *
        ((z + x) * (y + z)) + (x + y) * (z + x) * ((y + z) * (x + y)) * (x * y) =
        (x + y + z) * (x * y + y * z + z * x - 3) * ((x + y) * (y + z) * (z + x)) :=
      calc (y * z * ((y + z) * (x + y)) + (x + y) * (z + x) * (z * x)) *
            ((z + x) * (y + z)) + (x + y) * (z + x) * ((y + z) * (x + y)) * (x * y)
          = ((x + y) * (y + z) * (z + x)) *
              ((x + y + z) * (x * y + y * z + z * x) - 3 * (x * y * z)) := by ring
        _ = ((x + y) * (y + z) * (z + x)) *
              ((x + y + z) * (x * y + y * z + z * x) - 3 * (x + y + z)) := by rw [hp]
        _ = (x + y + z) * (x * y + y * z + z * x - 3) * ((x + y) * (y + z) * (z + x)) := by ring
    rw [hnum_eq]
    calc (x + y + z) * (x * y + y * z + z * x - 3) * ((x + y) * (y + z) * (z + x)) *
          (x * y + y * z + z * x - 1)
        = (x * y + y * z + z * x - 3) * (((x + y) * (y + z) * (z + x)) *
            ((x + y + z) * (x * y + y * z + z * x - 1))) := by ring
      _ = (x * y + y * z + z * x - 3) * (((x + y) * (y + z) * (z + x)) *
            ((x + y) * (y + z) * (z + x))) := by rw [← hden_eq]
      _ = (x * y + y * z + z * x - 3) *
            ((x + y) * (z + x) * ((y + z) * (x + y)) * ((z + x) * (y + z))) := by ring
  have hlin : (1 - 2 / (x ^ 2 + 1)) + (1 - 2 / (y ^ 2 + 1)) + (1 - 2 / (z ^ 2 + 1)) =
      3 - 2 * (1 / (x ^ 2 + 1) + 1 / (y ^ 2 + 1) + 1 / (z ^ 2 + 1)) := by ring
  rw [hlin, hsum_rec, hq]
  field_simp
  ring

/-! ### Equilateral Characterization -/

/-- A triangle is equilateral if and only if each of its three interior angles equals `π / 3`. -/
theorem isEquilateral_iff_angles_eq_pi_div_three (t : Affine.Triangle ℝ P) :
    t.toPolygon.IsEquilateral ↔
      angleA t = Real.pi / 3 ∧ angleB t = Real.pi / 3 ∧ angleC t = Real.pi / 3 := by
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have he0 : t.toPolygon.edgeLength 0 = sideC t := by
    simp [Polygon.edgeLength_def, t.toPolygon_vertices, hr0, sideC]
  have he1 : t.toPolygon.edgeLength 1 = sideA t := by
    simp [Polygon.edgeLength_def, t.toPolygon_vertices, hr1, sideA]
  have he2 : t.toPolygon.edgeLength 2 = sideB t := by
    simp [Polygon.edgeLength_def, t.toPolygon_vertices, hr2, sideB]
  constructor
  · intro heq
    have h01 : sideC t = sideA t := by rw [← he0, ← he1]; exact heq 0 1
    have h02 : sideC t = sideB t := by rw [← he0, ← he2]; exact heq 0 2
    have hBC : angleB t = angleC t := by
      have h := angle_eq_angle_of_dist_eq (p₁ := t.points 0) (p₂ := t.points 1) (p₃ := t.points 2)
        (by rw [dist_comm (t.points 0) (t.points 2)]; exact h02)
      rwa [angle_comm (t.points 0) (t.points 1) (t.points 2)] at h
    have hAC : angleA t = angleC t := by
      have h := angle_eq_angle_of_dist_eq (p₁ := t.points 1) (p₂ := t.points 0) (p₃ := t.points 2)
        (by rw [dist_comm (t.points 1) (t.points 0)]; exact h01)
      rwa [angle_comm (t.points 1) (t.points 2) (t.points 0)] at h
    have hsum := angleA_add_angleB_add_angleC t
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hA, hB, hC⟩
    have hCB : sideC t = sideB t := by
      have h := dist_eq_of_angle_eq_angle_of_angle_ne_pi
        (p₁ := t.points 0) (p₂ := t.points 1) (p₃ := t.points 2)
        (by
          rw [angle_comm (t.points 0) (t.points 1) (t.points 2)]
          exact hB.trans hC.symm)
        (by change angleA t ≠ Real.pi; linarith [Real.pi_pos])
      rwa [dist_comm (t.points 0) (t.points 2)] at h
    have hCA : sideC t = sideA t := by
      have h := dist_eq_of_angle_eq_angle_of_angle_ne_pi
        (p₁ := t.points 1) (p₂ := t.points 0) (p₃ := t.points 2)
        (by
          rw [angle_comm (t.points 1) (t.points 2) (t.points 0)]
          exact hA.trans hC.symm)
        (by
          rw [angle_comm (t.points 0) (t.points 1) (t.points 2)]
          change angleB t ≠ Real.pi
          linarith [Real.pi_pos])
      rwa [dist_comm (t.points 1) (t.points 0)] at h
    have hall : ∀ i : Fin 3, t.toPolygon.edgeLength i = sideC t := by
      rintro ⟨_ | _ | _ | n, hn⟩
      · exact he0
      · have h1 : (⟨0 + 1, hn⟩ : Fin 3) = 1 := rfl
        rw [h1, he1, ← hCA]
      · have h2 : (⟨0 + 1 + 1, hn⟩ : Fin 3) = 2 := rfl
        rw [h2, he2, ← hCB]
      · exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 n) hn)
    intro i j
    rw [hall i, hall j]

/-- In an equilateral triangle, `R = 2 * r` and `s = 3 * √3 * r`. -/
theorem isEquilateral_inradius_circumradius_semiperimeter (t : Affine.Triangle ℝ P)
    (h : t.toPolygon.IsEquilateral) :
    t.circumradius = 2 * t.inradius ∧ t.toPolygon.semiperimeter = 3 * Real.sqrt 3 * t.inradius := by
  obtain ⟨hA, hB, hC⟩ := (isEquilateral_iff_angles_eq_pi_div_three t).mp h
  have hcot : Real.cot (Real.pi / 6) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hx : Real.cot (angleA t / 2) = Real.sqrt 3 := by
    rw [hA, show Real.pi / 3 / 2 = Real.pi / 6 by ring, hcot]
  have hy : Real.cot (angleB t / 2) = Real.sqrt 3 := by
    rw [hB, show Real.pi / 3 / 2 = Real.pi / 6 by ring, hcot]
  have hz : Real.cot (angleC t / 2) = Real.sqrt 3 := by
    rw [hC, show Real.pi / 3 / 2 = Real.pi / 6 by ring, hcot]
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs := sum_cot_half_eq_semiperimeter_div_inradius t
  have hq := pairwise_cot_half_eq t
  rw [hx, hy, hz] at hs hq
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · have hq' : 1 + 4 * t.circumradius / t.inradius = 9 := by linarith
    field_simp at hq'
    linarith
  · rw [eq_div_iff hr] at hs
    linarith

/-! ### Schur's Inequality, Euler's Inequality, and Gerber's Inequality -/

/-- **Schur's inequality** of degree one for three positive reals:
`4 * (x + y + z) * (x * y + y * z + z * x) ≤ (x + y + z) ^ 3 + 9 * x * y * z`. -/
theorem schur_ineq_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    4 * (x + y + z) * (x * y + y * z + z * x) ≤ (x + y + z) ^ 3 + 9 * x * y * z := by
  suffices h : 0 ≤ (x + y + z) ^ 3 + 9 * x * y * z - 4 * (x + y + z) * (x * y + y * z + z * x) by
    linarith
  wlog hxy : y ≤ x generalizing x y z
  · have := this hy hx hz (le_of_not_ge hxy)
    linarith [show (y + x + z) ^ 3 + 9 * y * x * z - 4 * (y + x + z) * (y * x + x * z + z * y) =
      (x + y + z) ^ 3 + 9 * x * y * z - 4 * (x + y + z) * (x * y + y * z + z * x) by ring]
  wlog hyz : z ≤ y generalizing x y z
  · have hyz' : y ≤ z := le_of_not_ge hyz
    rcases le_total z x with hzx | hxz
    · have := this hx hz hy hzx hyz'
      linarith [show (x + z + y) ^ 3 + 9 * x * z * y - 4 * (x + z + y) * (x * z + z * y + y * x) =
        (x + y + z) ^ 3 + 9 * x * y * z - 4 * (x + y + z) * (x * y + y * z + z * x) by ring]
    · have := this hz hx hy hxz hxy
      linarith [show (z + x + y) ^ 3 + 9 * z * x * y - 4 * (z + x + y) * (z * x + x * y + y * z) =
        (x + y + z) ^ 3 + 9 * x * y * z - 4 * (x + y + z) * (x * y + y * z + z * x) by ring]
  have hid : (x + y + z) ^ 3 + 9 * x * y * z - 4 * (x + y + z) * (x * y + y * z + z * x) =
      (x - y) ^ 2 * (x + y - z) + z * (x - z) * (y - z) := by ring
  rw [hid]
  have h1 : 0 ≤ x + y - z := by linarith
  have h2 : 0 ≤ x - z := by linarith
  have h3 : 0 ≤ y - z := by linarith
  positivity

/-- **Euler's triangle inequality**: for every nondegenerate triangle, `2 * r ≤ R`. -/
theorem two_mul_inradius_le_circumradius (t : Affine.Triangle ℝ P) :
    2 * t.inradius ≤ t.circumradius := by
  have hx : 0 < Real.cot (angleA t / 2) := cot_half_angleA_pos t
  have hy : 0 < Real.cot (angleB t / 2) := cot_half_angleB_pos t
  have hz : 0 < Real.cot (angleC t / 2) := cot_half_angleC_pos t
  have hp : Real.cot (angleA t / 2) * Real.cot (angleB t / 2) * Real.cot (angleC t / 2) =
      Real.cot (angleA t / 2) + Real.cot (angleB t / 2) + Real.cot (angleC t / 2) :=
    prod_cot_half_eq_sum_cot_half t
  have hq : Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
      Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
      Real.cot (angleC t / 2) * Real.cot (angleA t / 2) =
      1 + 4 * t.circumradius / t.inradius := pairwise_cot_half_eq t
  generalize Real.cot (angleA t / 2) = x at hx hp hq
  generalize Real.cot (angleB t / 2) = y at hy hp hq
  generalize Real.cot (angleC t / 2) = z at hz hp hq
  set p := x + y + z
  set q := x * y + y * z + z * x
  have hq_pos : 0 < q := by positivity
  have h1 : 3 * q ≤ p ^ 2 := by
    have hsq : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
    linarith [show 2 * p ^ 2 - 6 * q = (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 by ring]
  have h2 : 3 * p ^ 2 ≤ q ^ 2 := by
    have hsq : 0 ≤ (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 := by
      positivity
    have hid : 2 * q ^ 2 - 6 * (x * y * z) * p =
        (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 := by ring
    rw [hp] at hid
    linarith
  have h9q : 9 * q ≤ q ^ 2 := by linarith
  have hq9 : 9 ≤ q := by nlinarith
  have hq9' : 8 ≤ 4 * t.circumradius / t.inradius := by linarith
  rw [le_div_iff₀ t.inradius_pos] at hq9'
  linarith

/-- **Gerber's inequality**: for every nondegenerate triangle, `16 * R * r - 5 * r ^ 2 ≤ s ^ 2`. -/
theorem gerber_ineq (t : Affine.Triangle ℝ P) :
    16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2 ≤ t.toPolygon.semiperimeter ^ 2 := by
  have hx : 0 < Real.cot (angleA t / 2) := cot_half_angleA_pos t
  have hy : 0 < Real.cot (angleB t / 2) := cot_half_angleB_pos t
  have hz : 0 < Real.cot (angleC t / 2) := cot_half_angleC_pos t
  have hschur : 4 * (Real.cot (angleA t / 2) + Real.cot (angleB t / 2) + Real.cot (angleC t / 2)) *
      (Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
        Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
        Real.cot (angleC t / 2) * Real.cot (angleA t / 2)) ≤
      (Real.cot (angleA t / 2) + Real.cot (angleB t / 2) + Real.cot (angleC t / 2)) ^ 3 +
        9 * (Real.cot (angleA t / 2) * Real.cot (angleB t / 2) * Real.cot (angleC t / 2)) := by
    linarith [schur_ineq_three hx hy hz]
  have hp_sum := sum_cot_half_eq_semiperimeter_div_inradius t
  have hp_prod := prod_cot_half_eq_sum_cot_half t
  have hq := pairwise_cot_half_eq t
  generalize Real.cot (angleA t / 2) = x at hx hschur hp_sum hp_prod hq
  generalize Real.cot (angleB t / 2) = y at hy hschur hp_sum hp_prod hq
  generalize Real.cot (angleC t / 2) = z at hz hschur hp_sum hp_prod hq
  have hp_pos : 0 < x + y + z := by positivity
  rw [hp_prod] at hschur
  have hdiv : 4 * (x * y + y * z + z * x) ≤ (x + y + z) ^ 2 + 9 := by
    have hmul : (x + y + z) * (4 * (x * y + y * z + z * x)) ≤
        (x + y + z) * ((x + y + z) ^ 2 + 9) := by linarith
    exact le_of_mul_le_mul_left hmul hp_pos
  rw [hp_sum, hq] at hdiv
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hmul : (4 * (1 + 4 * t.circumradius / t.inradius)) * t.inradius ^ 2 ≤
      ((t.toPolygon.semiperimeter / t.inradius) ^ 2 + 9) * t.inradius ^ 2 :=
    mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  field_simp at hmul
  rw [mul_div_cancel_left₀ _ hr] at hmul
  linarith

end TriangleGeometry

end Papers.arxiv_2608_27491
