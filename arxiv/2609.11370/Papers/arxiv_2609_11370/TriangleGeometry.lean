module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Average Chord Lengths
   in a Triangle", arXiv:2609.11370 (v1), https://arxiv.org/abs/2609.11370. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11370.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Classical Triangle Identities and Center Coordinates

This module develops the Euclidean triangle identities and center formulas used in Sections 2–5
of Stanley Rabinowitz's *Average Chord Lengths in a Triangle* (`arXiv:2609.11370v1`).

## Main declarations

* Positivity and strict triangle inequalities: `sideA_pos`, `perim_pos`, `semiperim_pos`,
  `area_pos`, `inrad_pos`, `circumrad_pos`, `altA_pos`, `medA_pos`,
  `sideA_lt_sideB_add_sideC`, `semiperim_sub_sideA_pos`.
* Angle sum, law of cosines, area formulas, and Apollonius median identities:
  `angleA_add_angleB_add_angleC`, `sideA_sq_eq`, `two_mul_area_eq_sideA_mul_altA`,
  `area_eq_half_mul_sin_angleA`, `area_eq_inrad_mul_semiperim`, `area_sq_eq_heron`,
  `area_eq_prod_sides_div_four_circumrad`, `semiperim_eq_inrad_mul_sum_cot_half`,
  `four_mul_medA_sq`.
* Barycentric interior membership, sideline distances, and vertex distances for the six
  classical centers ($I, G, K, N, G_e, M$): `barycentricPoint_mem_interior`,
  `distSideA_barycentricPoint`, `distSideA_incenterPt`, `distSideA_centroidPt`,
  `distSideA_symmedianPt`, `distSideA_nagelPt`, `distSideA_gergonnePt`,
  `distSideA_mittenpunktPt`, `dist_centroidPt_vertA`, `dist_symmedianPt_vertA`.
* Equilateral characterizations: `isEquilateral_iff_angles`,
  `incenterPt_eq_centroidPt_of_isEquilateral`, `inrad_eq_of_isEquilateral`,
  `perim_eq_three_mul_sideA_of_isEquilateral`.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Sections 2–5 (`prop:centroid`, `prop:symmedian`, Section 4.3 center table).

-/

public section

noncomputable section

open Affine EuclideanGeometry Metric Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2609_11370

section PositivityAndTriangleInequalities

variable (T : PlaneTriangle)

private lemma not_collinear_pts {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({T.points i, T.points j, T.points k} : Set Plane) :=
  (affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp T.independent

/-- Side length $a = BC$ is strictly positive. -/
theorem sideA_pos : 0 < sideA T := by
  rw [sideA_def, vertB_def, vertC_def, dist_pos]; exact T.independent.injective.ne (by decide)

/-- Side length $b = CA$ is strictly positive. -/
theorem sideB_pos : 0 < sideB T := by
  rw [sideB_def, vertC_def, vertA_def, dist_pos]; exact T.independent.injective.ne (by decide)

/-- Side length $c = AB$ is strictly positive. -/
theorem sideC_pos : 0 < sideC T := by
  rw [sideC_def, vertA_def, vertB_def, dist_pos]; exact T.independent.injective.ne (by decide)

/-- Perimeter $p = a + b + c$ is strictly positive. -/
theorem perim_pos : 0 < perim T := by
  rw [perim_def]; linarith [sideA_pos T, sideB_pos T, sideC_pos T]

/-- Semiperimeter $s = p / 2$ is strictly positive. -/
theorem semiperim_pos : 0 < semiperim T := by rw [semiperim_def]; linarith [perim_pos T]

/-- Area $\Delta$ of a nondegenerate triangle is strictly positive. -/
theorem area_pos : 0 < area T := by rw [area_def]; exact T.volume_pos

/-- Inradius $r$ of a nondegenerate triangle is strictly positive. -/
theorem inrad_pos : 0 < inrad T := by rw [inrad_def]; exact T.inradius_pos

/-- Circumradius $R$ of a nondegenerate triangle is strictly positive. -/
theorem circumrad_pos : 0 < circumrad T := by rw [circumrad_def]; exact T.circumradius_pos

/-- Altitude $h_a$ is strictly positive. -/
theorem altA_pos : 0 < altA T := by rw [altA_def]; exact T.height_pos 0

/-- Altitude $h_b$ is strictly positive. -/
theorem altB_pos : 0 < altB T := by rw [altB_def]; exact T.height_pos 1

/-- Altitude $h_c$ is strictly positive. -/
theorem altC_pos : 0 < altC T := by rw [altC_def]; exact T.height_pos 2

private lemma med_pos_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < dist (T.points i) (midpoint ℝ (T.points j) (T.points k)) := by
  rw [dist_pos]; intro heq; apply not_collinear_pts T hij hik hjk
  refine collinear_insert_of_mem_affineSpan_pair ?_
  rw [heq]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- Median length $m_a$ is strictly positive. -/
theorem medA_pos : 0 < medA T := by
  rw [medA_def, vertA_def, vertB_def, vertC_def]
  exact med_pos_of_ne T (by decide) (by decide) (by decide)

/-- Median length $m_b$ is strictly positive. -/
theorem medB_pos : 0 < medB T := by
  rw [medB_def, vertB_def, vertC_def, vertA_def]
  exact med_pos_of_ne T (by decide) (by decide) (by decide)

/-- Median length $m_c$ is strictly positive. -/
theorem medC_pos : 0 < medC T := by
  rw [medC_def, vertC_def, vertA_def, vertB_def]
  exact med_pos_of_ne T (by decide) (by decide) (by decide)

/-- Interior angle $A = \angle BAC$ is strictly positive. -/
theorem angleA_pos : 0 < angleA T := by
  rw [angleA_def, vertA_def, vertB_def, vertC_def]
  exact angle_pos_of_not_collinear (not_collinear_pts T (by decide) (by decide) (by decide))

/-- Interior angle $B = \angle CBA$ is strictly positive. -/
theorem angleB_pos : 0 < angleB T := by
  rw [angleB_def, vertA_def, vertB_def, vertC_def]
  exact angle_pos_of_not_collinear (not_collinear_pts T (by decide) (by decide) (by decide))

/-- Interior angle $C = \angle ACB$ is strictly positive. -/
theorem angleC_pos : 0 < angleC T := by
  rw [angleC_def, vertA_def, vertB_def, vertC_def]
  exact angle_pos_of_not_collinear (not_collinear_pts T (by decide) (by decide) (by decide))

/-- Interior angle $A = \angle BAC$ is strictly less than $\pi$. -/
theorem angleA_lt_pi : angleA T < Real.pi := by
  rw [angleA_def, vertA_def, vertB_def, vertC_def]
  exact angle_lt_pi_of_not_collinear (not_collinear_pts T (by decide) (by decide) (by decide))

/-- Interior angle $B = \angle CBA$ is strictly less than $\pi$. -/
theorem angleB_lt_pi : angleB T < Real.pi := by
  rw [angleB_def, vertA_def, vertB_def, vertC_def]
  exact angle_lt_pi_of_not_collinear (not_collinear_pts T (by decide) (by decide) (by decide))

/-- Interior angle $C = \angle ACB$ is strictly less than $\pi$. -/
theorem angleC_lt_pi : angleC T < Real.pi := by
  rw [angleC_def, vertA_def, vertB_def, vertC_def]
  exact angle_lt_pi_of_not_collinear (not_collinear_pts T (by decide) (by decide) (by decide))

private lemma dist_lt_add_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (T.points j) (T.points k) <
      dist (T.points k) (T.points i) + dist (T.points i) (T.points j) := by
  have hlt := angle_lt_pi_of_not_collinear (not_collinear_pts T hij.symm hjk hik)
  refine lt_of_le_of_ne ?_ fun heq => hlt.ne ?_
  · rw [dist_comm (T.points k) (T.points i), dist_comm (T.points i) (T.points j), add_comm]
    exact dist_triangle (T.points j) (T.points i) (T.points k)
  · rw [add_comm, dist_comm (T.points i) (T.points j)] at heq
    exact (dist_eq_add_dist_iff_angle_eq_pi (T.independent.injective.ne hij.symm)
      (T.independent.injective.ne hik.symm)).mp heq

/-- Strict triangle inequality $a < b + c$. -/
theorem sideA_lt_sideB_add_sideC : sideA T < sideB T + sideC T := by
  rw [sideA_def, sideB_def, sideC_def, vertA_def, vertB_def, vertC_def]
  exact dist_lt_add_of_ne T (by decide) (by decide) (by decide)

/-- Strict triangle inequality $b < c + a$. -/
theorem sideB_lt_sideC_add_sideA : sideB T < sideC T + sideA T := by
  rw [sideA_def, sideB_def, sideC_def, vertA_def, vertB_def, vertC_def]
  exact dist_lt_add_of_ne T (by decide) (by decide) (by decide)

/-- Strict triangle inequality $c < a + b$. -/
theorem sideC_lt_sideA_add_sideB : sideC T < sideA T + sideB T := by
  rw [sideA_def, sideB_def, sideC_def, vertA_def, vertB_def, vertC_def]
  exact dist_lt_add_of_ne T (by decide) (by decide) (by decide)

/-- $s - a > 0$ for every nondegenerate triangle. -/
theorem semiperim_sub_sideA_pos : 0 < semiperim T - sideA T := by
  rw [semiperim_def, perim_def]; linarith [sideA_lt_sideB_add_sideC T]

/-- $s - b > 0$ for every nondegenerate triangle. -/
theorem semiperim_sub_sideB_pos : 0 < semiperim T - sideB T := by
  rw [semiperim_def, perim_def]; linarith [sideB_lt_sideC_add_sideA T]

/-- $s - c > 0$ for every nondegenerate triangle. -/
theorem semiperim_sub_sideC_pos : 0 < semiperim T - sideC T := by
  rw [semiperim_def, perim_def]; linarith [sideC_lt_sideA_add_sideB T]

end PositivityAndTriangleInequalities

section AnglesAreaAndMedians

variable (T : PlaneTriangle)

/-- The interior angles of a triangle sum to $\pi$. -/
theorem angleA_add_angleB_add_angleC : angleA T + angleB T + angleC T = Real.pi := by
  rw [angleA_def, angleB_def, angleC_def]
  have h := angle_add_angle_add_angle_eq_pi (p₁ := vertB T) (p₂ := vertA T) (vertC T)
    (by rw [vertA_def, vertB_def]; exact T.independent.injective.ne (by decide))
  linarith

private lemma law_cos_pts (i j k : Fin 3) :
    dist (T.points j) (T.points k) ^ 2 =
      dist (T.points k) (T.points i) ^ 2 + dist (T.points i) (T.points j) ^ 2 -
        2 * dist (T.points k) (T.points i) * dist (T.points i) (T.points j) *
          Real.cos (∠ (T.points j) (T.points i) (T.points k)) := by
  have h := law_cos (T.points j) (T.points i) (T.points k)
  rw [dist_comm (T.points j) (T.points i)] at h; linear_combination h

/-- Law of cosines at vertex $A$: $a^2 = b^2 + c^2 - 2bc \cos A$. -/
theorem sideA_sq_eq :
    sideA T ^ 2 = sideB T ^ 2 + sideC T ^ 2 - 2 * sideB T * sideC T * Real.cos (angleA T) := by
  rw [sideA_def, sideB_def, sideC_def, angleA_def, vertA_def, vertB_def, vertC_def]
  exact law_cos_pts T 0 1 2

/-- Law of cosines at vertex $B$: $b^2 = c^2 + a^2 - 2ca \cos B$. -/
theorem sideB_sq_eq :
    sideB T ^ 2 = sideC T ^ 2 + sideA T ^ 2 - 2 * sideC T * sideA T * Real.cos (angleB T) := by
  rw [sideA_def, sideB_def, sideC_def, angleB_def, vertA_def, vertB_def, vertC_def]
  exact law_cos_pts T 1 2 0

/-- Law of cosines at vertex $C$: $c^2 = a^2 + b^2 - 2ab \cos C$. -/
theorem sideC_sq_eq :
    sideC T ^ 2 = sideA T ^ 2 + sideB T ^ 2 - 2 * sideA T * sideB T * Real.cos (angleC T) := by
  rw [sideA_def, sideB_def, sideC_def, angleC_def, vertA_def, vertB_def, vertC_def]
  exact law_cos_pts T 2 0 1

/-- Base-times-height area identity $2\Delta = a h_a$. -/
theorem two_mul_area_eq_sideA_mul_altA : 2 * area T = sideA T * altA T := by
  rw [area_def, sideA_def, vertB_def, vertC_def, altA_def, T.volume_eq_height_mul
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- Base-times-height area identity $2\Delta = b h_b$. -/
theorem two_mul_area_eq_sideB_mul_altB : 2 * area T = sideB T * altB T := by
  rw [area_def, sideB_def, vertC_def, vertA_def, altB_def, T.volume_eq_height_mul
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)]
  ring

/-- Base-times-height area identity $2\Delta = c h_c$. -/
theorem two_mul_area_eq_sideC_mul_altC : 2 * area T = sideC T * altC T := by
  rw [area_def, sideC_def, vertA_def, vertB_def, altC_def, T.volume_eq_height_mul
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)]
  ring

private lemma area_eq_half_mul_sin_pts {i j k : Fin 3} (hji : j ≠ i) (hjk : j ≠ k) (hik : i ≠ k) :
    area T =
      2⁻¹ * dist (T.points k) (T.points i) * dist (T.points i) (T.points j) *
        Real.sin (∠ (T.points j) (T.points i) (T.points k)) := by
  rw [area_def, T.volume_eq_mul_sin hji hjk hik,
    dist_comm (T.points j) (T.points i), dist_comm (T.points i) (T.points k)]
  ring

/-- Trigonometric area identity $\Delta = \frac{1}{2} bc \sin A$. -/
theorem area_eq_half_mul_sin_angleA :
    area T = 2⁻¹ * sideB T * sideC T * Real.sin (angleA T) := by
  rw [sideB_def, sideC_def, angleA_def, vertA_def, vertB_def, vertC_def]
  exact area_eq_half_mul_sin_pts T (by decide) (by decide) (by decide)

/-- Trigonometric area identity $\Delta = \frac{1}{2} ca \sin B$. -/
theorem area_eq_half_mul_sin_angleB :
    area T = 2⁻¹ * sideC T * sideA T * Real.sin (angleB T) := by
  rw [sideC_def, sideA_def, angleB_def, vertA_def, vertB_def, vertC_def]
  exact area_eq_half_mul_sin_pts T (by decide) (by decide) (by decide)

/-- Trigonometric area identity $\Delta = \frac{1}{2} ab \sin C$. -/
theorem area_eq_half_mul_sin_angleC :
    area T = 2⁻¹ * sideA T * sideB T * Real.sin (angleC T) := by
  rw [sideA_def, sideB_def, angleC_def, vertA_def, vertB_def, vertC_def]
  exact area_eq_half_mul_sin_pts T (by decide) (by decide) (by decide)

/-- Inradius area identity $\Delta = r s$. -/
theorem area_eq_inrad_mul_semiperim : area T = inrad T * semiperim T := by
  have hinv : (inrad T)⁻¹ = (altA T)⁻¹ + (altB T)⁻¹ + (altC T)⁻¹ := by
    rw [inrad_def, T.inradius_eq_abs_inv_sum,
      abs_of_pos (inv_pos.2 T.sum_excenterWeightsUnnorm_empty_pos), inv_inv, Fin.sum_univ_three]
    simp only [Simplex.excenterWeightsUnnorm_empty_apply, altA_def, altB_def, altC_def]
  have ha := two_mul_area_eq_sideA_mul_altA T
  have hb := two_mul_area_eq_sideB_mul_altB T
  have hc := two_mul_area_eq_sideC_mul_altC T
  have hha : altA T ≠ 0 := (altA_pos T).ne'
  have hhb : altB T ≠ 0 := (altB_pos T).ne'
  have hhc : altC T ≠ 0 := (altC_pos T).ne'
  have hr : inrad T ≠ 0 := (inrad_pos T).ne'
  have h1 : 2 * area T * (inrad T)⁻¹ = perim T := by
    rw [hinv, perim_def]; field_simp
    linear_combination (altB T * altC T) * ha + (altA T * altC T) * hb + (altA T * altB T) * hc
  rw [semiperim_def]; field_simp at h1 ⊢; linarith

/-- Heron's formula $\Delta^2 = s(s - a)(s - b)(s - c)$. -/
theorem area_sq_eq_heron :
    area T ^ 2 =
      semiperim T * (semiperim T - sideA T) * (semiperim T - sideB T) *
        (semiperim T - sideC T) := by
  have hsin := area_eq_half_mul_sin_angleA T
  have hcos := sideA_sq_eq T
  have h1 : 16 * area T ^ 2 =
      4 * sideB T ^ 2 * sideC T ^ 2 * (Real.sin (angleA T) ^ 2 + Real.cos (angleA T) ^ 2) -
        (2 * sideB T * sideC T * Real.cos (angleA T)) ^ 2 := by
    rw [hsin]; ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at h1
  have h2 : 2 * sideB T * sideC T * Real.cos (angleA T) =
      sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2 := by linarith
  rw [h2] at h1
  rw [semiperim_def, perim_def]
  linarith [show 16 * ((sideA T + sideB T + sideC T) / 2 *
      ((sideA T + sideB T + sideC T) / 2 - sideA T) *
      ((sideA T + sideB T + sideC T) / 2 - sideB T) *
      ((sideA T + sideB T + sideC T) / 2 - sideC T)) =
    4 * sideB T ^ 2 * sideC T ^ 2 - (sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2) ^ 2 by ring]

/-- Circumradius area identity $\Delta = \frac{abc}{4R}$. -/
theorem area_eq_prod_sides_div_four_circumrad :
    area T = sideA T * sideB T * sideC T / (4 * circumrad T) := by
  have hR : sideA T / Real.sin (angleA T) = 2 * circumrad T := by
    rw [sideA_def, angleA_def, circumrad_def, vertA_def, vertB_def, vertC_def]
    exact T.dist_div_sin_angle_eq_two_mul_circumradius (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
  have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T)).ne'
  have ha : sideA T = 2 * circumrad T * Real.sin (angleA T) := (div_eq_iff hsin_ne).mp hR
  have h4R : 4 * circumrad T ≠ 0 := by linarith [circumrad_pos T]
  rw [eq_div_iff h4R, area_eq_half_mul_sin_angleA T, ha]; ring

/-- Positivity of $4R + r$. -/
theorem four_circumrad_add_inrad_pos : 0 < 4 * circumrad T + inrad T := by
  linarith [circumrad_pos T, inrad_pos T]

private lemma inrad_mul_inv_tan_half_of_law_cos {a b c θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi)
    (hb : 0 < b) (hc : 0 < c) (hperim : a + b + c = 2 * semiperim T)
    (hcos : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos θ)
    (harea : area T = 2⁻¹ * b * c * Real.sin θ) :
    inrad T * (Real.tan (θ / 2))⁻¹ = semiperim T - a := by
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have htan : (Real.tan (θ / 2))⁻¹ = (1 + Real.cos θ) / Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, inv_div, show θ = 2 * (θ / 2) by ring,
      Real.cos_two_mul, Real.sin_two_mul]; field_simp; ring
  have hr := (inrad_pos T).ne'
  have hs_ne := (semiperim_pos T).ne'
  have hb_ne := hb.ne'; have hc_ne := hc.ne'
  have harea_r := area_eq_inrad_mul_semiperim T
  rw [htan]; field_simp
  apply mul_right_cancel₀ (by positivity : 2 * b * c ≠ 0)
  have hcos_eq : 2 * b * c * Real.cos θ = b ^ 2 + c ^ 2 - a ^ 2 := by linarith
  have hsin_eq : b * c * Real.sin θ = 2 * inrad T * semiperim T := by linarith
  have hsub : b + c - a = 2 * semiperim T - 2 * a := by linarith
  calc inrad T * (1 + Real.cos θ) * (2 * b * c)
    _ = inrad T * (2 * b * c + 2 * b * c * Real.cos θ) := by ring
    _ = inrad T * ((a + b + c) * (b + c - a)) := by rw [hcos_eq]; ring
    _ = 2 * (2 * inrad T * semiperim T) * (semiperim T - a) := by rw [hperim, hsub]; ring
    _ = Real.sin θ * (semiperim T - a) * (2 * b * c) := by rw [← hsin_eq]; ring

/-- Half-angle cotangent identity $s = r(\cot(A/2) + \cot(B/2) + \cot(C/2))$. -/
theorem semiperim_eq_inrad_mul_sum_cot_half :
    semiperim T =
      inrad T * ((Real.tan (angleA T / 2))⁻¹ + (Real.tan (angleB T / 2))⁻¹ +
        (Real.tan (angleC T / 2))⁻¹) := by
  have hs : sideA T + sideB T + sideC T = 2 * semiperim T := by
    rw [semiperim_def, perim_def]; ring
  have ha := inrad_mul_inv_tan_half_of_law_cos T (angleA_pos T) (angleA_lt_pi T)
    (sideB_pos T) (sideC_pos T) hs (sideA_sq_eq T) (area_eq_half_mul_sin_angleA T)
  have hb := inrad_mul_inv_tan_half_of_law_cos T (angleB_pos T) (angleB_lt_pi T)
    (sideC_pos T) (sideA_pos T) (by linarith) (sideB_sq_eq T) (area_eq_half_mul_sin_angleB T)
  have hc := inrad_mul_inv_tan_half_of_law_cos T (angleC_pos T) (angleC_lt_pi T)
    (sideA_pos T) (sideB_pos T) (by linarith) (sideC_sq_eq T) (area_eq_half_mul_sin_angleC T)
  linarith

private lemma four_mul_med_sq_pts (P Q R : Plane) :
    4 * dist P (midpoint ℝ Q R) ^ 2 = 2 * dist R P ^ 2 + 2 * dist P Q ^ 2 - dist Q R ^ 2 := by
  have h := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq P Q R
  rw [dist_comm P R] at h; linarith

/-- Apollonius median identity $4 m_a^2 = 2 b^2 + 2 c^2 - a^2$. -/
theorem four_mul_medA_sq :
    4 * medA T ^ 2 = 2 * sideB T ^ 2 + 2 * sideC T ^ 2 - sideA T ^ 2 := by
  rw [medA_def, sideB_def, sideC_def, sideA_def]; exact four_mul_med_sq_pts _ _ _

/-- Apollonius median identity $4 m_b^2 = 2 c^2 + 2 a^2 - b^2$. -/
theorem four_mul_medB_sq :
    4 * medB T ^ 2 = 2 * sideC T ^ 2 + 2 * sideA T ^ 2 - sideB T ^ 2 := by
  rw [medB_def, sideC_def, sideA_def, sideB_def]; exact four_mul_med_sq_pts _ _ _

/-- Apollonius median identity $4 m_c^2 = 2 a^2 + 2 b^2 - c^2$. -/
theorem four_mul_medC_sq :
    4 * medC T ^ 2 = 2 * sideA T ^ 2 + 2 * sideB T ^ 2 - sideC T ^ 2 := by
  rw [medC_def, sideA_def, sideB_def, sideC_def]; exact four_mul_med_sq_pts _ _ _

end AnglesAreaAndMedians

section BarycentricAndCenters

variable (T : PlaneTriangle)

private lemma sum_barycentric_weights {u₀ u₁ u₂ : ℝ} (hs : u₀ + u₁ + u₂ ≠ 0) :
    ∑ i : Fin 3, ![u₀ / (u₀ + u₁ + u₂), u₁ / (u₀ + u₁ + u₂), u₂ / (u₀ + u₁ + u₂)] i = 1 := by
  rw [Fin.sum_univ_three]
  change u₀ / (u₀ + u₁ + u₂) + u₁ / (u₀ + u₁ + u₂) + u₂ / (u₀ + u₁ + u₂) = 1
  field_simp

/-- A point with strictly positive barycentric weights lies in the open interior of $T$. -/
theorem barycentricPoint_mem_interior {u₀ u₁ u₂ : ℝ} (hu₀ : 0 < u₀) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    barycentricPoint T u₀ u₁ u₂ ∈ T.interior := by
  have hs : 0 < u₀ + u₁ + u₂ := by linarith
  rw [barycentricPoint_def, T.affineCombination_mem_interior_iff (sum_barycentric_weights hs.ne')]
  intro i
  fin_cases i
  · exact ⟨div_pos hu₀ hs, (div_lt_one hs).mpr (by linarith)⟩
  · exact ⟨div_pos hu₁ hs, (div_lt_one hs).mpr (by linarith)⟩
  · exact ⟨div_pos hu₂ hs, (div_lt_one hs).mpr (by linarith)⟩

/-- A point with strictly positive barycentric weights lies in the closed interior of $T$. -/
theorem barycentricPoint_mem_closedInterior {u₀ u₁ u₂ : ℝ} (hu₀ : 0 < u₀) (hu₁ : 0 < u₁)
    (hu₂ : 0 < u₂) : barycentricPoint T u₀ u₁ u₂ ∈ T.closedInterior :=
  T.interior_subset_closedInterior (barycentricPoint_mem_interior T hu₀ hu₁ hu₂)

private lemma distSide_barycentricPoint_of_idx {u₀ u₁ u₂ : ℝ} (hs : u₀ + u₁ + u₂ ≠ 0)
    (i : Fin 3) (hpos : 0 < T.height i) :
    |T.signedInfDist i (barycentricPoint T u₀ u₁ u₂)| =
      |![u₀, u₁, u₂] i / (u₀ + u₁ + u₂)| * T.height i := by
  rw [barycentricPoint_def, T.signedInfDist_affineCombination i (sum_barycentric_weights hs),
    ← dist_eq_norm_vsub, ← Simplex.altitudeFoot, ← Simplex.height, abs_mul, abs_of_pos hpos]
  fin_cases i <;> rfl

/-- Distance from a barycentric point $(u_0 : u_1 : u_2)$ to sideline $BC$. -/
theorem distSideA_barycentricPoint {u₀ u₁ u₂ : ℝ} (hs : u₀ + u₁ + u₂ ≠ 0) :
    distSideA T (barycentricPoint T u₀ u₁ u₂) = |u₀ / (u₀ + u₁ + u₂)| * altA T := by
  rw [distSideA_def, altA_def]
  exact distSide_barycentricPoint_of_idx T hs 0 (by rw [← altA_def]; exact altA_pos T)

/-- Distance from a barycentric point $(u_0 : u_1 : u₂)$ to sideline $CA$. -/
theorem distSideB_barycentricPoint {u₀ u₁ u₂ : ℝ} (hs : u₀ + u₁ + u₂ ≠ 0) :
    distSideB T (barycentricPoint T u₀ u₁ u₂) = |u₁ / (u₀ + u₁ + u₂)| * altB T := by
  rw [distSideB_def, altB_def]
  exact distSide_barycentricPoint_of_idx T hs 1 (by rw [← altB_def]; exact altB_pos T)

/-- Distance from a barycentric point $(u_0 : u_1 : u_2)$ to sideline $AB$. -/
theorem distSideC_barycentricPoint {u₀ u₁ u₂ : ℝ} (hs : u₀ + u₁ + u₂ ≠ 0) :
    distSideC T (barycentricPoint T u₀ u₁ u₂) = |u₂ / (u₀ + u₁ + u₂)| * altC T := by
  rw [distSideC_def, altC_def]
  exact distSide_barycentricPoint_of_idx T hs 2 (by rw [← altC_def]; exact altC_pos T)

private lemma centroidPt_eq_barycentricPoint :
    centroidPt T = barycentricPoint T 1 1 1 := by
  rw [centroidPt_def, barycentricPoint_def, Simplex.centroid_eq_affineCombination]
  congr 1; ext i; fin_cases i <;> simp [Finset.centroidWeights_apply] <;> norm_num

/-- The incenter $I$ lies in the open interior of $T$. -/
theorem incenterPt_mem_interior : incenterPt T ∈ T.interior := by
  rw [incenterPt_def]; exact T.incenter_mem_interior

/-- The centroid $G$ lies in the open interior of $T$. -/
theorem centroidPt_mem_interior : centroidPt T ∈ T.interior := by
  rw [centroidPt_eq_barycentricPoint]
  exact barycentricPoint_mem_interior T zero_lt_one one_pos one_pos

/-- The symmedian point $K$ lies in the open interior of $T$. -/
theorem symmedianPt_mem_interior : symmedianPt T ∈ T.interior := by
  rw [symmedianPt_def]
  exact barycentricPoint_mem_interior T (sq_pos_of_pos (sideA_pos T))
    (sq_pos_of_pos (sideB_pos T)) (sq_pos_of_pos (sideC_pos T))

/-- The Nagel point $N$ lies in the open interior of $T$. -/
theorem nagelPt_mem_interior : nagelPt T ∈ T.interior := by
  rw [nagelPt_def]
  exact barycentricPoint_mem_interior T (semiperim_sub_sideA_pos T)
    (semiperim_sub_sideB_pos T) (semiperim_sub_sideC_pos T)

/-- The Gergonne point $G_e$ lies in the open interior of $T$. -/
theorem gergonnePt_mem_interior : gergonnePt T ∈ T.interior := by
  rw [gergonnePt_def]
  exact barycentricPoint_mem_interior T
    (mul_pos (semiperim_sub_sideB_pos T) (semiperim_sub_sideC_pos T))
    (mul_pos (semiperim_sub_sideC_pos T) (semiperim_sub_sideA_pos T))
    (mul_pos (semiperim_sub_sideA_pos T) (semiperim_sub_sideB_pos T))

/-- The Mittenpunkt $M$ lies in the open interior of $T$. -/
theorem mittenpunktPt_mem_interior : mittenpunktPt T ∈ T.interior := by
  rw [mittenpunktPt_def]
  exact barycentricPoint_mem_interior T
    (mul_pos (sideA_pos T) (semiperim_sub_sideA_pos T))
    (mul_pos (sideB_pos T) (semiperim_sub_sideB_pos T))
    (mul_pos (sideC_pos T) (semiperim_sub_sideC_pos T))

/-- The incenter $I$ lies in the closed interior of $T$. -/
theorem incenterPt_mem_closedInterior : incenterPt T ∈ T.closedInterior :=
  T.interior_subset_closedInterior (incenterPt_mem_interior T)

/-- The centroid $G$ lies in the closed interior of $T$. -/
theorem centroidPt_mem_closedInterior : centroidPt T ∈ T.closedInterior :=
  T.interior_subset_closedInterior (centroidPt_mem_interior T)

/-- The symmedian point $K$ lies in the closed interior of $T$. -/
theorem symmedianPt_mem_closedInterior : symmedianPt T ∈ T.closedInterior :=
  T.interior_subset_closedInterior (symmedianPt_mem_interior T)

/-- The Nagel point $N$ lies in the closed interior of $T$. -/
theorem nagelPt_mem_closedInterior : nagelPt T ∈ T.closedInterior :=
  T.interior_subset_closedInterior (nagelPt_mem_interior T)

/-- The Gergonne point $G_e$ lies in the closed interior of $T$. -/
theorem gergonnePt_mem_closedInterior : gergonnePt T ∈ T.closedInterior :=
  T.interior_subset_closedInterior (gergonnePt_mem_interior T)

/-- The Mittenpunkt $M$ lies in the closed interior of $T$. -/
theorem mittenpunktPt_mem_closedInterior : mittenpunktPt T ∈ T.closedInterior :=
  T.interior_subset_closedInterior (mittenpunktPt_mem_interior T)

/-- Distance from the incenter $I$ to sideline $BC$ is $r$. -/
theorem distSideA_incenterPt : distSideA T (incenterPt T) = inrad T := by
  rw [distSideA_def, incenterPt_def, inrad_def, T.signedInfDist_incenter 0,
    abs_of_pos T.inradius_pos]

/-- Distance from the incenter $I$ to sideline $CA$ is $r$. -/
theorem distSideB_incenterPt : distSideB T (incenterPt T) = inrad T := by
  rw [distSideB_def, incenterPt_def, inrad_def, T.signedInfDist_incenter 1,
    abs_of_pos T.inradius_pos]

/-- Distance from the incenter $I$ to sideline $AB$ is $r$. -/
theorem distSideC_incenterPt : distSideC T (incenterPt T) = inrad T := by
  rw [distSideC_def, incenterPt_def, inrad_def, T.signedInfDist_incenter 2,
    abs_of_pos T.inradius_pos]

/-- Distance from the centroid $G$ to sideline $BC$ is $h_a / 3$. -/
theorem distSideA_centroidPt : distSideA T (centroidPt T) = altA T / 3 := by
  rw [centroidPt_eq_barycentricPoint, distSideA_barycentricPoint _ (by norm_num)]; norm_num; ring

/-- Distance from the centroid $G$ to sideline $CA$ is $h_b / 3$. -/
theorem distSideB_centroidPt : distSideB T (centroidPt T) = altB T / 3 := by
  rw [centroidPt_eq_barycentricPoint, distSideB_barycentricPoint _ (by norm_num)]; norm_num; ring

/-- Distance from the centroid $G$ to sideline $AB$ is $h_c / 3$. -/
theorem distSideC_centroidPt : distSideC T (centroidPt T) = altC T / 3 := by
  rw [centroidPt_eq_barycentricPoint, distSideC_barycentricPoint _ (by norm_num)]; norm_num; ring

private lemma bary_ratio_mul_alt_inrad {a h u den : ℝ} (ha : a ≠ 0) (hden : den ≠ 0)
    (hah : 2 * area T = a * h) :
    u / den * h = 2 * inrad T * semiperim T * u / (a * den) := by
  have hr : area T = inrad T * semiperim T := area_eq_inrad_mul_semiperim T
  field_simp; linear_combination u * (hah.symm.trans (by rw [hr]))

private lemma distSide_symmedianPt_of_idx (i : Fin 3) {a : ℝ} (ha : 0 < a)
    (hw : ![sideA T ^ 2, sideB T ^ 2, sideC T ^ 2] i = a ^ 2)
    (hah : 2 * area T = a * T.height i) :
    |T.signedInfDist i (symmedianPt T)| =
      2 * area T * a / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  have hs : 0 < sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 := by
    positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  rw [symmedianPt_def, distSide_barycentricPoint_of_idx T hs.ne' i (T.height_pos i), hw,
    abs_of_pos (div_pos (sq_pos_of_pos ha) hs), hah]
  have ha_ne := ha.ne'; have hs_ne := hs.ne'; field_simp

/-- Distance from the symmedian point $K$ to sideline $BC$ is
$\frac{2\Delta a}{a^2 + b^2 + c^2}$. -/
theorem distSideA_symmedianPt :
    distSideA T (symmedianPt T) =
      2 * area T * sideA T / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  rw [distSideA_def]
  exact distSide_symmedianPt_of_idx T 0 (sideA_pos T) rfl
    (by rw [← altA_def]; exact two_mul_area_eq_sideA_mul_altA T)

/-- Distance from the symmedian point $K$ to sideline $CA$ is
$\frac{2\Delta b}{a^2 + b^2 + c^2}$. -/
theorem distSideB_symmedianPt :
    distSideB T (symmedianPt T) =
      2 * area T * sideB T / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  rw [distSideB_def]
  exact distSide_symmedianPt_of_idx T 1 (sideB_pos T) rfl
    (by rw [← altB_def]; exact two_mul_area_eq_sideB_mul_altB T)

/-- Distance from the symmedian point $K$ to sideline $AB$ is
$\frac{2\Delta c}{a^2 + b^2 + c^2}$. -/
theorem distSideC_symmedianPt :
    distSideC T (symmedianPt T) =
      2 * area T * sideC T / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  rw [distSideC_def]
  exact distSide_symmedianPt_of_idx T 2 (sideC_pos T) rfl
    (by rw [← altC_def]; exact two_mul_area_eq_sideC_mul_altC T)

private lemma sum_nagel_weights :
    (semiperim T - sideA T) + (semiperim T - sideB T) + (semiperim T - sideC T) = semiperim T := by
  rw [semiperim_def, perim_def]; ring

private lemma sum_gergonne_weights :
    (semiperim T - sideB T) * (semiperim T - sideC T) +
      (semiperim T - sideC T) * (semiperim T - sideA T) +
      (semiperim T - sideA T) * (semiperim T - sideB T) =
      inrad T * (4 * circumrad T + inrad T) := by
  have h4R : 4 * circumrad T ≠ 0 := by linarith [circumrad_pos T]
  have hR_ne := (circumrad_pos T).ne'
  have hR : 4 * circumrad T * area T = sideA T * sideB T * sideC T := by
    rw [area_eq_prod_sides_div_four_circumrad T]; field_simp
  have hr : inrad T * semiperim T = area T := (area_eq_inrad_mul_semiperim T).symm
  have hs_ne := (semiperim_pos T).ne'
  have h1 : semiperim T * (inrad T * (4 * circumrad T + inrad T)) =
      sideA T * sideB T * sideC T +
        (semiperim T - sideA T) * (semiperim T - sideB T) * (semiperim T - sideC T) := by
    calc semiperim T * (inrad T * (4 * circumrad T + inrad T))
      _ = 4 * circumrad T * (inrad T * semiperim T) +
            (inrad T * semiperim T) ^ 2 / semiperim T := by field_simp
      _ = 4 * circumrad T * area T + area T ^ 2 / semiperim T := by rw [hr]
      _ = sideA T * sideB T * sideC T +
            (semiperim T - sideA T) * (semiperim T - sideB T) * (semiperim T - sideC T) := by
        rw [hR, area_sq_eq_heron T]; field_simp
  apply mul_left_cancel₀ hs_ne; rw [h1, semiperim_def, perim_def]; ring

private lemma sum_mittenpunkt_weights :
    sideA T * (semiperim T - sideA T) + sideB T * (semiperim T - sideB T) +
      sideC T * (semiperim T - sideC T) = 2 * inrad T * (4 * circumrad T + inrad T) := by
  have hg := sum_gergonne_weights T
  have hpoly : sideA T * (semiperim T - sideA T) + sideB T * (semiperim T - sideB T) +
      sideC T * (semiperim T - sideC T) =
      2 * ((semiperim T - sideB T) * (semiperim T - sideC T) +
        (semiperim T - sideC T) * (semiperim T - sideA T) +
        (semiperim T - sideA T) * (semiperim T - sideB T)) := by
    rw [semiperim_def, perim_def]; ring
  linarith

private lemma distSide_nagelPt_of_idx (i : Fin 3) {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hw : ![semiperim T - sideA T, semiperim T - sideB T, semiperim T - sideC T] i = x)
    (hah : 2 * area T = a * T.height i) :
    |T.signedInfDist i (nagelPt T)| = 2 * inrad T * x / a := by
  have hs := semiperim_pos T
  rw [nagelPt_def, distSide_barycentricPoint_of_idx T (by rw [sum_nagel_weights]; exact hs.ne')
      i (T.height_pos i), hw, sum_nagel_weights, abs_of_pos (div_pos hx hs),
    bary_ratio_mul_alt_inrad T ha.ne' hs.ne' hah]
  have hs_ne := hs.ne'; field_simp

/-- Distance from the Nagel point $N$ to sideline $BC$ is $\frac{2r(s - a)}{a}$. -/
theorem distSideA_nagelPt :
    distSideA T (nagelPt T) = 2 * inrad T * (semiperim T - sideA T) / sideA T := by
  rw [distSideA_def]
  exact distSide_nagelPt_of_idx T 0 (sideA_pos T) (semiperim_sub_sideA_pos T) rfl
    (by rw [← altA_def]; exact two_mul_area_eq_sideA_mul_altA T)

/-- Distance from the Nagel point $N$ to sideline $CA$ is $\frac{2r(s - b)}{b}$. -/
theorem distSideB_nagelPt :
    distSideB T (nagelPt T) = 2 * inrad T * (semiperim T - sideB T) / sideB T := by
  rw [distSideB_def]
  exact distSide_nagelPt_of_idx T 1 (sideB_pos T) (semiperim_sub_sideB_pos T) rfl
    (by rw [← altB_def]; exact two_mul_area_eq_sideB_mul_altB T)

/-- Distance from the Nagel point $N$ to sideline $AB$ is $\frac{2r(s - c)}{c}$. -/
theorem distSideC_nagelPt :
    distSideC T (nagelPt T) = 2 * inrad T * (semiperim T - sideC T) / sideC T := by
  rw [distSideC_def]
  exact distSide_nagelPt_of_idx T 2 (sideC_pos T) (semiperim_sub_sideC_pos T) rfl
    (by rw [← altC_def]; exact two_mul_area_eq_sideC_mul_altC T)

private lemma distSide_gergonnePt_of_idx (i : Fin 3) {a y z : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hz : 0 < z)
    (hw : ![(semiperim T - sideB T) * (semiperim T - sideC T),
      (semiperim T - sideC T) * (semiperim T - sideA T),
      (semiperim T - sideA T) * (semiperim T - sideB T)] i = y * z)
    (hah : 2 * area T = a * T.height i) :
    |T.signedInfDist i (gergonnePt T)| =
      2 * semiperim T * y * z / (a * (4 * circumrad T + inrad T)) := by
  have hden := mul_pos (inrad_pos T) (four_circumrad_add_inrad_pos T)
  rw [gergonnePt_def,
    distSide_barycentricPoint_of_idx T (by rw [sum_gergonne_weights]; exact hden.ne')
      i (T.height_pos i), hw, sum_gergonne_weights, abs_of_pos (div_pos (mul_pos hy hz) hden),
    bary_ratio_mul_alt_inrad T ha.ne' hden.ne' hah]
  have hr := (inrad_pos T).ne'; field_simp

/-- Distance from the Gergonne point $G_e$ to sideline $BC$ is $\frac{2s(s-b)(s-c)}{a(4R+r)}$. -/
theorem distSideA_gergonnePt :
    distSideA T (gergonnePt T) =
      2 * semiperim T * (semiperim T - sideB T) * (semiperim T - sideC T) /
        (sideA T * (4 * circumrad T + inrad T)) := by
  rw [distSideA_def]
  exact distSide_gergonnePt_of_idx T 0 (sideA_pos T) (semiperim_sub_sideB_pos T)
    (semiperim_sub_sideC_pos T) rfl (by rw [← altA_def]; exact two_mul_area_eq_sideA_mul_altA T)

/-- Distance from the Gergonne point $G_e$ to sideline $CA$ is $\frac{2s(s-c)(s-a)}{b(4R+r)}$. -/
theorem distSideB_gergonnePt :
    distSideB T (gergonnePt T) =
      2 * semiperim T * (semiperim T - sideC T) * (semiperim T - sideA T) /
        (sideB T * (4 * circumrad T + inrad T)) := by
  rw [distSideB_def]
  exact distSide_gergonnePt_of_idx T 1 (sideB_pos T) (semiperim_sub_sideC_pos T)
    (semiperim_sub_sideA_pos T) rfl (by rw [← altB_def]; exact two_mul_area_eq_sideB_mul_altB T)

/-- Distance from the Gergonne point $G_e$ to sideline $AB$ is $\frac{2s(s-a)(s-b)}{c(4R+r)}$. -/
theorem distSideC_gergonnePt :
    distSideC T (gergonnePt T) =
      2 * semiperim T * (semiperim T - sideA T) * (semiperim T - sideB T) /
        (sideC T * (4 * circumrad T + inrad T)) := by
  rw [distSideC_def]
  exact distSide_gergonnePt_of_idx T 2 (sideC_pos T) (semiperim_sub_sideA_pos T)
    (semiperim_sub_sideB_pos T) rfl (by rw [← altC_def]; exact two_mul_area_eq_sideC_mul_altC T)

private lemma distSide_mittenpunktPt_of_idx (i : Fin 3) {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hw : ![sideA T * (semiperim T - sideA T), sideB T * (semiperim T - sideB T),
      sideC T * (semiperim T - sideC T)] i = a * x)
    (hah : 2 * area T = a * T.height i) :
    |T.signedInfDist i (mittenpunktPt T)| = semiperim T * x / (4 * circumrad T + inrad T) := by
  have hden := mul_pos (mul_pos zero_lt_two (inrad_pos T)) (four_circumrad_add_inrad_pos T)
  rw [mittenpunktPt_def, distSide_barycentricPoint_of_idx T
      (by rw [sum_mittenpunkt_weights]; exact hden.ne') i (T.height_pos i), hw,
    sum_mittenpunkt_weights, abs_of_pos (div_pos (mul_pos ha hx) hden),
    bary_ratio_mul_alt_inrad T ha.ne' hden.ne' hah]
  have ha_ne := ha.ne'; have hr := (inrad_pos T).ne'; field_simp

/-- Distance from the Mittenpunkt $M$ to sideline $BC$ is $\frac{s(s - a)}{4R + r}$. -/
theorem distSideA_mittenpunktPt :
    distSideA T (mittenpunktPt T) =
      semiperim T * (semiperim T - sideA T) / (4 * circumrad T + inrad T) := by
  rw [distSideA_def]
  exact distSide_mittenpunktPt_of_idx T 0 (sideA_pos T) (semiperim_sub_sideA_pos T) rfl
    (by rw [← altA_def]; exact two_mul_area_eq_sideA_mul_altA T)

/-- Distance from the Mittenpunkt $M$ to sideline $CA$ is $\frac{s(s - b)}{4R + r}$. -/
theorem distSideB_mittenpunktPt :
    distSideB T (mittenpunktPt T) =
      semiperim T * (semiperim T - sideB T) / (4 * circumrad T + inrad T) := by
  rw [distSideB_def]
  exact distSide_mittenpunktPt_of_idx T 1 (sideB_pos T) (semiperim_sub_sideB_pos T) rfl
    (by rw [← altB_def]; exact two_mul_area_eq_sideB_mul_altB T)

/-- Distance from the Mittenpunkt $M$ to sideline $AB$ is $\frac{s(s - c)}{4R + r}$. -/
theorem distSideC_mittenpunktPt :
    distSideC T (mittenpunktPt T) =
      semiperim T * (semiperim T - sideC T) / (4 * circumrad T + inrad T) := by
  rw [distSideC_def]
  exact distSide_mittenpunktPt_of_idx T 2 (sideC_pos T) (semiperim_sub_sideC_pos T) rfl
    (by rw [← altC_def]; exact two_mul_area_eq_sideC_mul_altC T)

private lemma two_smul_midpoint_vsub (x y z : Plane) :
    (2 : ℝ) • (midpoint ℝ x y -ᵥ z) = (x -ᵥ z) + (y -ᵥ z) := by
  rw [midpoint_eq_smul_add, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, smul_sub, ← smul_assoc,
    smul_eq_mul, mul_invOf_self, one_smul, two_smul]; abel

private lemma dist_centroidPt_vert_of_fin (k : Fin 3) {Q R : Plane}
    (hsum : (∑ i : Fin 3, (T.points i -ᵥ T.points k)) = (Q -ᵥ T.points k) + (R -ᵥ T.points k)) :
    dist (centroidPt T) (T.points k) = 2 / 3 * dist (T.points k) (midpoint ℝ Q R) := by
  have hv : (3 : ℝ) • (centroidPt T -ᵥ T.points k) =
      (2 : ℝ) • (midpoint ℝ Q R -ᵥ T.points k) := by
    rw [two_smul_midpoint_vsub, centroidPt_def, Simplex.centroid_vsub_eq, hsum, smul_smul]; norm_num
  have hn := congrArg norm hv
  simp only [norm_smul, Real.norm_ofNat, ← dist_eq_norm_vsub] at hn
  rw [dist_comm (midpoint ℝ Q R) (T.points k)] at hn; linarith

/-- Distance $GA = \frac{2}{3} m_a$ from the centroid $G$ to vertex $A$. -/
theorem dist_centroidPt_vertA : dist (centroidPt T) (vertA T) = 2 / 3 * medA T := by
  rw [vertA_def, medA_def, vertA_def, vertB_def, vertC_def]
  exact dist_centroidPt_vert_of_fin T 0 (by rw [Fin.sum_univ_three, vsub_self, zero_add])

/-- Distance $GB = \frac{2}{3} m_b$ from the centroid $G$ to vertex $B$. -/
theorem dist_centroidPt_vertB : dist (centroidPt T) (vertB T) = 2 / 3 * medB T := by
  rw [vertB_def, medB_def, vertB_def, vertC_def, vertA_def]
  exact dist_centroidPt_vert_of_fin T 1 (by rw [Fin.sum_univ_three, vsub_self, add_zero, add_comm])

/-- Distance $GC = \frac{2}{3} m_c$ from the centroid $G$ to vertex $C$. -/
theorem dist_centroidPt_vertC : dist (centroidPt T) (vertC T) = 2 / 3 * medC T := by
  rw [vertC_def, medC_def, vertC_def, vertA_def, vertB_def]
  exact dist_centroidPt_vert_of_fin T 2 (by rw [Fin.sum_univ_three, vsub_self, add_zero])

private lemma symmedianPt_vsub_vert (k : Fin 3) :
    (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) • (symmedianPt T -ᵥ T.points k) =
      sideA T ^ 2 • (T.points 0 -ᵥ T.points k) +
        sideB T ^ 2 • (T.points 1 -ᵥ T.points k) +
        sideC T ^ 2 • (T.points 2 -ᵥ T.points k) := by
  have hs : sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 ≠ 0 := by
    positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  rw [symmedianPt_def, barycentricPoint_def,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      _ _ _ (sum_barycentric_weights hs) (T.points k), vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, smul_add, smul_add]
  congr 1
  · congr 1 <;> rw [smul_smul] <;> congr 1 <;> exact mul_div_cancel₀ _ hs
  · rw [smul_smul]; congr 1; exact mul_div_cancel₀ _ hs

private lemma dist_symmedianPt_vert_of_vsub {P Q R : Plane} {b c m : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (hv : (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) • (symmedianPt T -ᵥ P) =
      b ^ 2 • (Q -ᵥ P) + c ^ 2 • (R -ᵥ P))
    (hQ : dist Q P = c) (hR : dist R P = b) (hM : dist (midpoint ℝ Q R) P = m) :
    dist (symmedianPt T) P = 2 * b * c * m / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  have hs : 0 < sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 := by
    positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  have hmed : ‖(Q -ᵥ P) + (R -ᵥ P)‖ = 2 * m := by
    have hm' := congrArg norm (two_smul_midpoint_vsub Q R P)
    simp only [norm_smul, Real.norm_ofNat, ← dist_eq_norm_vsub, hM] at hm'; exact hm'.symm
  have hnorm_sq :
      ‖(sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) • (symmedianPt T -ᵥ P)‖ ^ 2 =
        (2 * b * c * m) ^ 2 := by
    rw [hv, norm_add_sq_real, norm_smul, norm_smul, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      hQ, hR, Real.norm_of_nonneg (sq_nonneg b), Real.norm_of_nonneg (sq_nonneg c),
      real_inner_smul_left, real_inner_smul_right]
    have hadd_sq := norm_add_sq_real (Q -ᵥ P) (R -ᵥ P)
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hQ, hR, hmed] at hadd_sq
    calc (b ^ 2 * c) ^ 2 + 2 * (b ^ 2 * (c ^ 2 * ⟪Q -ᵥ P, R -ᵥ P⟫)) + (c ^ 2 * b) ^ 2
      _ = b ^ 2 * c ^ 2 * (c ^ 2 + 2 * ⟪Q -ᵥ P, R -ᵥ P⟫ + b ^ 2) := by ring
      _ = (2 * b * c * m) ^ 2 := by rw [← hadd_sq]; ring
  have hnorm : (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) * dist (symmedianPt T) P =
      2 * b * c * m := by
    have hsq := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
    rwa [norm_smul, Real.norm_of_nonneg hs.le, ← dist_eq_norm_vsub] at hsq
  rw [eq_div_iff hs.ne', mul_comm]; exact hnorm

/-- Distance $KA = \frac{2bc\,m_a}{a^2 + b^2 + c^2}$ from the symmedian point $K$ to vertex $A$. -/
theorem dist_symmedianPt_vertA :
    dist (symmedianPt T) (vertA T) =
      2 * sideB T * sideC T * medA T / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  rw [vertA_def]
  have hv := symmedianPt_vsub_vert T 0
  rw [vsub_self, smul_zero, zero_add] at hv
  exact dist_symmedianPt_vert_of_vsub T (sideB_pos T) (sideC_pos T) (medA_pos T) hv
    (by rw [dist_comm, ← vertB_def, ← vertA_def, ← sideC_def])
    (by rw [← vertC_def, ← vertA_def, ← sideB_def])
    (by rw [dist_comm, ← vertA_def, ← vertB_def, ← vertC_def, ← medA_def])

/-- Distance $KB = \frac{2ca\,m_b}{a^2 + b^2 + c^2}$ from the symmedian point $K$ to vertex $B$. -/
theorem dist_symmedianPt_vertB :
    dist (symmedianPt T) (vertB T) =
      2 * sideC T * sideA T * medB T / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  rw [vertB_def]
  have hv : (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) • (symmedianPt T -ᵥ T.points 1) =
      sideC T ^ 2 • (T.points 2 -ᵥ T.points 1) + sideA T ^ 2 • (T.points 0 -ᵥ T.points 1) := by
    have h := symmedianPt_vsub_vert T 1; rw [vsub_self, smul_zero, add_zero] at h; rw [h, add_comm]
  exact dist_symmedianPt_vert_of_vsub T (sideC_pos T) (sideA_pos T) (medB_pos T) hv
    (by rw [dist_comm, ← vertC_def, ← vertB_def, ← sideA_def])
    (by rw [← vertA_def, ← vertB_def, ← sideC_def])
    (by rw [dist_comm, ← vertB_def, ← vertC_def, ← vertA_def, ← medB_def])

/-- Distance $KC = \frac{2ab\,m_c}{a^2 + b^2 + c^2}$ from the symmedian point $K$ to vertex $C$. -/
theorem dist_symmedianPt_vertC :
    dist (symmedianPt T) (vertC T) =
      2 * sideA T * sideB T * medC T / (sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2) := by
  rw [vertC_def]
  have hv := symmedianPt_vsub_vert T 2
  rw [vsub_self, smul_zero, add_zero] at hv
  exact dist_symmedianPt_vert_of_vsub T (sideA_pos T) (sideB_pos T) (medC_pos T) hv
    (by rw [dist_comm, ← vertA_def, ← vertC_def, ← sideB_def])
    (by rw [← vertB_def, ← vertC_def, ← sideA_def])
    (by rw [dist_comm, ← vertC_def, ← vertA_def, ← vertB_def, ← medC_def])

end BarycentricAndCenters

section EquilateralCharacterizations

variable (T : PlaneTriangle)

/-- A triangle is equilateral if and only if all three interior angles equal $\pi / 3$. -/
theorem isEquilateral_iff_angles :
    IsEquilateral T ↔ angleA T = Real.pi / 3 ∧ angleB T = Real.pi / 3 ∧ angleC T = Real.pi / 3 := by
  rw [isEquilateral_iff]
  constructor
  · rintro ⟨hab, hbc⟩
    have hBC : angleB T = angleC T := by
      rw [angleB_def, angleC_def, angle_comm (vertC T) (vertB T) (vertA T)]
      refine angle_eq_angle_of_dist_eq ?_
      rw [← sideC_def, dist_comm (vertA T) (vertC T), ← sideB_def]; linarith
    have hCA : angleC T = angleA T := by
      rw [angleC_def, angleA_def, angle_comm (vertA T) (vertC T) (vertB T)]
      refine angle_eq_angle_of_dist_eq ?_
      rw [← sideA_def, dist_comm (vertB T) (vertA T), ← sideC_def]; linarith
    have hsum := angleA_add_angleB_add_angleC T; refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hA, hB, hC⟩
    have hcb : sideC T = sideB T := by
      rw [sideC_def, sideB_def, dist_comm (vertC T) (vertA T)]
      refine dist_eq_of_angle_eq_angle_of_angle_ne_pi
        (by rw [angle_comm (vertA T) (vertB T) (vertC T), ← angleB_def, ← angleC_def, hB, hC])
        (by rw [← angleA_def]; exact (angleA_lt_pi T).ne)
    have hac : sideA T = sideC T := by
      rw [sideA_def, sideC_def, dist_comm (vertA T) (vertB T)]
      refine dist_eq_of_angle_eq_angle_of_angle_ne_pi
        (by rw [angle_comm (vertB T) (vertC T) (vertA T), ← angleC_def, ← angleA_def, hC, hA])
        (by rw [← angleB_def]; exact (angleB_lt_pi T).ne)
    exact ⟨by linarith, by linarith⟩

/-- In an equilateral triangle, the incenter $I$ and centroid $G$ coincide. -/
theorem incenterPt_eq_centroidPt_of_isEquilateral (h : IsEquilateral T) :
    incenterPt T = centroidPt T := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp h
  have hAltAB : altA T = altB T := by
    have h1 := two_mul_area_eq_sideA_mul_altA T; have h2 := two_mul_area_eq_sideB_mul_altB T
    rw [hab] at h1; exact mul_left_cancel₀ (sideB_pos T).ne' (by linarith)
  have hAltBC : altB T = altC T := by
    have h1 := two_mul_area_eq_sideB_mul_altB T; have h2 := two_mul_area_eq_sideC_mul_altC T
    rw [hbc] at h1; exact mul_left_cancel₀ (sideC_pos T).ne' (by linarith)
  have hs : (1 : ℝ) + 1 + 1 ≠ 0 := by norm_num
  have hG : ∀ i : Fin 3, T.signedInfDist i T.centroid = altA T / 3 := by
    intro i
    rw [← centroidPt_def, centroidPt_eq_barycentricPoint, barycentricPoint_def,
      T.signedInfDist_affineCombination i (sum_barycentric_weights hs),
      ← dist_eq_norm_vsub, ← Simplex.altitudeFoot, ← Simplex.height]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [← altA_def]; simp; ring
    · rw [← altB_def, ← hAltAB]; simp; ring
    · rw [← altC_def, ← hAltBC, ← hAltAB]; simp; ring
  rw [incenterPt_def, centroidPt_def, eq_comm]
  exact (T.exists_forall_signedInfDist_eq_iff_eq_incenter T.centroid_mem_affineSpan).mp ⟨_, hG⟩

/-- In an equilateral triangle of side $a$, the inradius is $r = \frac{\sqrt{3}}{6} a$. -/
theorem inrad_eq_of_isEquilateral (h : IsEquilateral T) :
    inrad T = Real.sqrt 3 / 6 * sideA T := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp h
  have hs : semiperim T = 3 / 2 * sideA T := by rw [semiperim_def, perim_def]; linarith
  have hheron := area_sq_eq_heron T; rw [hs, ← hbc, ← hab] at hheron
  have harea_sq : area T ^ 2 = (Real.sqrt 3 / 4 * sideA T ^ 2) ^ 2 := by
    calc area T ^ 2 = 3 / 16 * sideA T ^ 4 := by linarith
      _ = Real.sqrt 3 ^ 2 / 16 * sideA T ^ 4 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ = (Real.sqrt 3 / 4 * sideA T ^ 2) ^ 2 := by ring
  have harea : area T = Real.sqrt 3 / 4 * sideA T ^ 2 :=
    (sq_eq_sq₀ (area_pos T).le (by positivity [sideA_pos T])).mp harea_sq
  have hr := area_eq_inrad_mul_semiperim T; rw [harea, hs] at hr
  have ha_ne := (sideA_pos T).ne'; field_simp at hr ⊢; linarith

/-- In an equilateral triangle of side $a$, the perimeter is $p = 3a$. -/
theorem perim_eq_three_mul_sideA_of_isEquilateral (h : IsEquilateral T) :
    perim T = 3 * sideA T := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp h; rw [perim_def]; linarith

end EquilateralCharacterizations

end Papers.arxiv_2609_11370
