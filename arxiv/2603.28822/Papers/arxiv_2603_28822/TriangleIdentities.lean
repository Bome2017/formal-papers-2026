module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.Defs
public import Mathlib.Geometry.Euclidean.NinePointCircle
import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Classical Euclidean Triangle Identities for Circumscribed Poncelet Geometry

Proves the classical Euclidean triangle identities used throughout `arXiv:2603.28822v1` directly
under standard Lean axioms on `Affine.Triangle ℝ Plane`:
- Euler line identities (`G = (2O + H)/3`, `H = O + ∑(A_i - O)`, `N`, `L`)
- Circumradius positivity and cosine/sine triangle identities
- Sum of squared side lengths (`eq:2.3`: `|AB|^2 + |BC|^2 + |CA|^2 = 9R^2 - |OH|^2`)
- Acute / right / obtuse characterizations via `dist O H` vs `R`
- Extended law of sines (`2R`), `sin^2 A + sin^2 B + sin^2 C = 9/4 - |OH|^2/(4R^2)` (`eq:5.1`),
  and `cos A cos B cos C = 1/8 - |OH|^2/(8R^2)` (`eq:5.2`).

## Main declarations

* `circumradius_pos`, `centroid_eq_euler_combination`, `ninePointCenter_eq_ninePointCircle_center`
* `sum_side_dist_sq_eq`: `eq:2.3`
* `isRightTriangle_iff_dist_orthocenter`, `isAcuteTriangle_iff_dist_orthocenter`,
  `isObtuseTriangle_iff_dist_orthocenter`
* `sum_sq_sin_interiorAngle_eq`: `eq:5.1`
* `prod_cos_interiorAngle_eq`: `eq:5.2`

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`):
  Equations `eq:2.3`, `eq:5.1`, `eq:5.2`.

## Formalization Notes

None in this module; orthic area ratio repair is proved in `OrthicFoundations.lean`.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Real
open scoped RealInnerProductSpace

section EulerAndVectors

/-- The three vertices of `T` are pairwise distinct. -/
theorem vertices_ne (T : Affine.Triangle ℝ Plane) {i j : Fin 3} (hij : i ≠ j) :
    T.points i ≠ T.points j :=
  T.independent.injective.ne hij

/-- The circumradius of a nondegenerate triangle is strictly positive. -/
theorem circumradius_pos (T : Affine.Triangle ℝ Plane) : 0 < T.circumradius :=
  Affine.Simplex.circumradius_pos T

/-- Squared norm of `T.points i - T.circumcenter` equals `T.circumradius ^ 2`. -/
theorem norm_sq_vertex_sub_circumcenter (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    ‖T.points i - T.circumcenter‖ ^ 2 = T.circumradius ^ 2 := by
  have h := T.dist_circumcenter_eq_circumradius i
  rw [dist_eq_norm] at h
  change ‖T.points i - T.circumcenter‖ = T.circumradius at h
  rw [h]

/-- Inner product of `T.points i - T.circumcenter` with itself equals `T.circumradius ^ 2`. -/
theorem inner_vertex_sub_circumcenter_self (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    ⟪T.points i - T.circumcenter, T.points i - T.circumcenter⟫ = T.circumradius ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_sq_vertex_sub_circumcenter]

/-- Relation `H - O = (A - O) + (B - O) + (C - O)` for orthocenter and circumcenter. -/
theorem orthocenter_sub_circumcenter_eq (T : Affine.Triangle ℝ Plane) :
    T.orthocenter - T.circumcenter =
      (T.points 0 - T.circumcenter) + (T.points 1 - T.circumcenter) +
        (T.points 2 - T.circumcenter) := by
  have h := T.orthocenter_vsub_circumcenter_eq_sum_vsub
  change T.orthocenter - T.circumcenter = ∑ x : Fin 3, (T.points x - T.circumcenter) at h
  rw [h, Fin.sum_univ_three]

/-- Centroid expression `G = (A + B + C)/3` in `Plane`. -/
theorem centroid_eq_add_div_three (T : Affine.Triangle ℝ Plane) :
    T.centroid = (1 / 3 : ℝ) • (T.points 0 + T.points 1 + T.points 2) := by
  have h0 := T.centroid_vsub_eq (0 : Plane)
  change T.centroid - 0 = ((2 : ℝ) + 1)⁻¹ • ∑ x : Fin 3, (T.points x - 0) at h0
  simp only [sub_zero, Fin.sum_univ_three] at h0
  rw [h0]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Euler line relation `G - O = (1/3) • (H - O)`. -/
theorem centroid_sub_circumcenter_eq (T : Affine.Triangle ℝ Plane) :
    T.centroid - T.circumcenter = (1 / 3 : ℝ) • (T.orthocenter - T.circumcenter) := by
  have hc := centroid_eq_add_div_three T
  have ho := orthocenter_sub_circumcenter_eq T
  rw [hc, ho]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Euler line formula `G = (2/3) • O + (1/3) • H`. -/
theorem centroid_eq_euler_combination (T : Affine.Triangle ℝ Plane) :
    T.centroid = (2 / 3 : ℝ) • T.circumcenter + (1 / 3 : ℝ) • T.orthocenter := by
  have h := centroid_sub_circumcenter_eq T
  ext i
  have hi := congr_arg (fun p : Plane ↦ p i) h
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
  linarith

/-- `ninePointCenter T` agrees with Mathlib's `T.ninePointCircle.center`. -/
theorem ninePointCenter_eq_ninePointCircle_center (T : Affine.Triangle ℝ Plane) :
    ninePointCenter T = T.ninePointCircle.center := by
  rw [ninePointCenter_def, Affine.Simplex.ninePointCircle_center]
  have hc := centroid_sub_circumcenter_eq T
  ext i
  have hi := congr_arg (fun p : Plane ↦ p i) hc
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
  simp only [midpoint_eq_smul_add, vadd_eq_add, vsub_eq_sub, Nat.cast_ofNat, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv]
  linarith

/-- Equation `eq:2.3`: `|AB|^2 + |BC|^2 + |CA|^2 = 9R^2 - |OH|^2`. -/
theorem sum_side_dist_sq_eq (T : Affine.Triangle ℝ Plane) :
    dist (T.points 0) (T.points 1) ^ 2 + dist (T.points 1) (T.points 2) ^ 2 +
      dist (T.points 2) (T.points 0) ^ 2 =
      9 * T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 := by
  let O := T.circumcenter
  let R := T.circumradius
  let u := T.points 0 - O
  let v := T.points 1 - O
  let w := T.points 2 - O
  have hu : ⟪u, u⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T 0
  have hv : ⟪v, v⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T 1
  have hw : ⟪w, w⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T 2
  have hOH : T.orthocenter - O = u + v + w := orthocenter_sub_circumcenter_eq T
  have hd01 : dist (T.points 0) (T.points 1) ^ 2 = ⟪u - v, u - v⟫ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, show T.points 0 - T.points 1 = u - v by
      simp [u, v]]
  have hd12 : dist (T.points 1) (T.points 2) ^ 2 = ⟪v - w, v - w⟫ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, show T.points 1 - T.points 2 = v - w by
      simp [v, w]]
  have hd20 : dist (T.points 2) (T.points 0) ^ 2 = ⟪w - u, w - u⟫ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, show T.points 2 - T.points 0 = w - u by
      simp [w, u]]
  have hdOH : dist T.circumcenter T.orthocenter ^ 2 = ⟪u + v + w, u + v + w⟫ := by
    rw [dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, hOH]
  rw [hd01, hd12, hd20, hdOH]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hu, hv, hw,
    real_inner_comm v u, real_inner_comm w v, real_inner_comm w u]
  ring

/-- Inner product of pairwise centered vertices via squared side length. -/
theorem inner_centered_vertices (T : Affine.Triangle ℝ Plane) (i j : Fin 3) :
    ⟪T.points i - T.circumcenter, T.points j - T.circumcenter⟫ =
      T.circumradius ^ 2 - dist (T.points i) (T.points j) ^ 2 / 2 := by
  simpa [vsub_eq_sub] using T.inner_vsub_circumcenter_vsub_circumcenter i j

/-- Distance between `O` and `H` is strictly less than `3R`. -/
theorem dist_circumcenter_orthocenter_lt_three_mul (T : Affine.Triangle ℝ Plane) :
    dist T.circumcenter T.orthocenter < 3 * T.circumradius := by
  have hsum := sum_side_dist_sq_eq T
  have hd01 : 0 < dist (T.points 0) (T.points 1) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr (vertices_ne T (by decide)))
  have hd12 : 0 < dist (T.points 1) (T.points 2) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr (vertices_ne T (by decide)))
  have hd20 : 0 < dist (T.points 2) (T.points 0) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr (vertices_ne T (by decide)))
  have hsq : dist T.circumcenter T.orthocenter ^ 2 < (3 * T.circumradius) ^ 2 := by
    linarith
  nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter), circumradius_pos T]

end EulerAndVectors

section AnglesAndOrthocenter

/-- Three vertices `{p, q, r}` of `T` are non-collinear whenever indices are pairwise distinct. -/
theorem not_collinear_triple (T : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({T.points i, T.points j, T.points k} : Set Plane) :=
  (affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp T.independent

/-- Cosine of interior angle at vertex `i` in terms of edge vectors. -/
theorem cos_interiorAngle_eq_inner (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
    let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
    Real.cos (interiorAngle T i) =
      ⟪T.points j - T.points i, T.points k - T.points i⟫ /
        (dist (T.points j) (T.points i) * dist (T.points k) (T.points i)) := by
  fin_cases i
  · change Real.cos (interiorAngle T 0) =
        ⟪T.points 1 - T.points 0, T.points 2 - T.points 0⟫ /
          (dist (T.points 1) (T.points 0) * dist (T.points 2) (T.points 0))
    rw [interiorAngle_zero, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    simp [vsub_eq_sub, dist_eq_norm]
  · change Real.cos (interiorAngle T 1) =
        ⟪T.points 2 - T.points 1, T.points 0 - T.points 1⟫ /
          (dist (T.points 2) (T.points 1) * dist (T.points 0) (T.points 1))
    rw [interiorAngle_one, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    simp [vsub_eq_sub, dist_eq_norm]
  · change Real.cos (interiorAngle T 2) =
        ⟪T.points 0 - T.points 2, T.points 1 - T.points 2⟫ /
          (dist (T.points 0) (T.points 2) * dist (T.points 1) (T.points 2))
    rw [interiorAngle_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    simp [vsub_eq_sub, dist_eq_norm]

/-- Each interior angle of a nondegenerate triangle lies strictly in `(0, π)`. -/
theorem interiorAngle_pos (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    0 < interiorAngle T i := by
  fin_cases i
  · change 0 < interiorAngle T 0
    rw [interiorAngle_zero]
    exact EuclideanGeometry.angle_pos_of_not_collinear
      (not_collinear_triple T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide))
  · change 0 < interiorAngle T 1
    rw [interiorAngle_one]
    exact EuclideanGeometry.angle_pos_of_not_collinear
      (not_collinear_triple T (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide))
  · change 0 < interiorAngle T 2
    rw [interiorAngle_two]
    exact EuclideanGeometry.angle_pos_of_not_collinear
      (not_collinear_triple T (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide))

/-- Each interior angle of a nondegenerate triangle is strictly less than `π`. -/
theorem interiorAngle_lt_pi (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    interiorAngle T i < Real.pi := by
  fin_cases i
  · change interiorAngle T 0 < Real.pi
    rw [interiorAngle_zero]
    exact EuclideanGeometry.angle_lt_pi_of_not_collinear
      (not_collinear_triple T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide))
  · change interiorAngle T 1 < Real.pi
    rw [interiorAngle_one]
    exact EuclideanGeometry.angle_lt_pi_of_not_collinear
      (not_collinear_triple T (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide))
  · change interiorAngle T 2 < Real.pi
    rw [interiorAngle_two]
    exact EuclideanGeometry.angle_lt_pi_of_not_collinear
      (not_collinear_triple T (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide))

/-- Sine of each interior angle is strictly positive. -/
theorem sin_interiorAngle_pos (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    0 < Real.sin (interiorAngle T i) :=
  Real.sin_pos_of_pos_of_lt_pi (interiorAngle_pos T i) (interiorAngle_lt_pi T i)

/-- Sum of the three interior angles equals `π`. -/
theorem sum_interiorAngle_eq_pi (T : Affine.Triangle ℝ Plane) :
    interiorAngle T 0 + interiorAngle T 1 + interiorAngle T 2 = Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (p₁ := T.points 0) (p₂ := T.points 1) (T.points 2) (vertices_ne T (by decide)).symm
  simp only [interiorAngle_zero, interiorAngle_one, interiorAngle_two]
  rw [EuclideanGeometry.angle_comm (T.points 0) (T.points 1) (T.points 2),
    EuclideanGeometry.angle_comm (T.points 1) (T.points 2) (T.points 0),
    EuclideanGeometry.angle_comm (T.points 2) (T.points 0) (T.points 1)] at h
  linarith

/-- Extended law of sines: `dist (T.points j) (T.points k) = 2 R sin (interiorAngle T i)`. -/
theorem side_eq_two_mul_circumradius_mul_sin (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
    let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
    dist (T.points j) (T.points k) = 2 * T.circumradius * Real.sin (interiorAngle T i) := by
  fin_cases i
  · change dist (T.points 1) (T.points 2) = 2 * T.circumradius * Real.sin (interiorAngle T 0)
    have h := T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    have hs : 0 < Real.sin (interiorAngle T 0) := sin_interiorAngle_pos T 0
    rw [interiorAngle_zero] at hs ⊢
    field_simp [hs.ne'] at h ⊢
    linarith
  · change dist (T.points 2) (T.points 0) = 2 * T.circumradius * Real.sin (interiorAngle T 1)
    have h := T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 2) (i₂ := 1) (i₃ := 0)
      (by decide) (by decide) (by decide)
    have hs : 0 < Real.sin (interiorAngle T 1) := sin_interiorAngle_pos T 1
    rw [interiorAngle_one] at hs ⊢
    field_simp [hs.ne'] at h ⊢
    linarith
  · change dist (T.points 0) (T.points 1) = 2 * T.circumradius * Real.sin (interiorAngle T 2)
    have h := T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 2) (i₃ := 1)
      (by decide) (by decide) (by decide)
    have hs : 0 < Real.sin (interiorAngle T 2) := sin_interiorAngle_pos T 2
    rw [interiorAngle_two] at hs ⊢
    field_simp [hs.ne'] at h ⊢
    linarith

/-- Key identity connecting `R^2 - |OH|^2` to `8 R^2 cos A cos B cos C`. -/
theorem eight_mul_circumradius_sq_mul_prod_cos (T : Affine.Triangle ℝ Plane) :
    8 * T.circumradius ^ 2 *
      (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) * Real.cos (interiorAngle T 2)) =
      T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 := by
  let R := T.circumradius
  let a := dist (T.points 1) (T.points 2)
  let b := dist (T.points 2) (T.points 0)
  let c := dist (T.points 0) (T.points 1)
  have hid :
      Real.cos (interiorAngle T 0) ^ 2 + Real.cos (interiorAngle T 1) ^ 2 +
        Real.cos (interiorAngle T 2) ^ 2 +
        2 * Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2) = 1 := by
    have hpi : interiorAngle T 2 = Real.pi - (interiorAngle T 0 + interiorAngle T 1) := by
      linarith [sum_interiorAngle_eq_pi T]
    rw [hpi, Real.cos_pi_sub, Real.cos_add]
    have hs0 := Real.sin_sq_add_cos_sq (interiorAngle T 0)
    have hs1 := Real.sin_sq_add_cos_sq (interiorAngle T 1)
    nlinarith [hs0, hs1]
  have hlaw0 : a = 2 * R * Real.sin (interiorAngle T 0) :=
    side_eq_two_mul_circumradius_mul_sin T 0
  have hlaw1 : b = 2 * R * Real.sin (interiorAngle T 1) :=
    side_eq_two_mul_circumradius_mul_sin T 1
  have hlaw2 : c = 2 * R * Real.sin (interiorAngle T 2) :=
    side_eq_two_mul_circumradius_mul_sin T 2
  have hsum_sin :
      Real.sin (interiorAngle T 0) ^ 2 + Real.sin (interiorAngle T 1) ^ 2 +
        Real.sin (interiorAngle T 2) ^ 2 =
        2 + 2 * Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2) := by
    have hs0 := Real.sin_sq_add_cos_sq (interiorAngle T 0)
    have hs1 := Real.sin_sq_add_cos_sq (interiorAngle T 1)
    have hs2 := Real.sin_sq_add_cos_sq (interiorAngle T 2)
    linarith
  have hsum_side : a ^ 2 + b ^ 2 + c ^ 2 = 9 * R ^ 2 - dist T.circumcenter T.orthocenter ^ 2 := by
    have h := sum_side_dist_sq_eq T
    dsimp [a, b, c, R] at h ⊢
    linarith
  have hsub : a ^ 2 + b ^ 2 + c ^ 2 =
      4 * R ^ 2 * (Real.sin (interiorAngle T 0) ^ 2 + Real.sin (interiorAngle T 1) ^ 2 +
        Real.sin (interiorAngle T 2) ^ 2) := by
    rw [hlaw0, hlaw1, hlaw2]
    ring
  rw [hsum_sin] at hsub
  nlinarith [hsum_side]

/-- Equation `eq:5.1`: `sin^2 A + sin^2 B + sin^2 C = 9/4 - |OH|^2 / (4 R^2)`. -/
theorem sum_sq_sin_interiorAngle_eq (T : Affine.Triangle ℝ Plane) :
    Real.sin (interiorAngle T 0) ^ 2 + Real.sin (interiorAngle T 1) ^ 2 +
      Real.sin (interiorAngle T 2) ^ 2 =
      9 / 4 - dist T.circumcenter T.orthocenter ^ 2 / (4 * T.circumradius ^ 2) := by
  have hR : T.circumradius ≠ 0 := (circumradius_pos T).ne'
  have ha := side_eq_two_mul_circumradius_mul_sin T 0
  have hb := side_eq_two_mul_circumradius_mul_sin T 1
  have hc := side_eq_two_mul_circumradius_mul_sin T 2
  simp only at ha hb hc
  have hs := sum_side_dist_sq_eq T
  rw [ha, hb, hc] at hs
  field_simp [hR]
  linarith

/-- Equation `eq:5.2`: `cos A cos B cos C = 1/8 - |OH|^2 / (8 R^2)`. -/
theorem prod_cos_interiorAngle_eq (T : Affine.Triangle ℝ Plane) :
    Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) * Real.cos (interiorAngle T 2) =
      1 / 8 - dist T.circumcenter T.orthocenter ^ 2 / (8 * T.circumradius ^ 2) := by
  have hR : T.circumradius ≠ 0 := (circumradius_pos T).ne'
  have h := eight_mul_circumradius_sq_mul_prod_cos T
  field_simp [hR]
  linarith

/-- Extended law of sines for distance from a vertex to the orthocenter:
`|A_i H| = 2 R |cos A_i|`. -/
theorem dist_vertex_orthocenter_eq (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    dist (T.points i) T.orthocenter = 2 * T.circumradius * |Real.cos (interiorAngle T i)| := by
  let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
  let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
  let O := T.circumcenter
  let R := T.circumradius
  let u := T.points i - O
  let v := T.points j - O
  let w := T.points k - O
  have hH : T.points i - T.orthocenter = -(v + w) := by
    have hs := orthocenter_sub_circumcenter_eq T
    have hsum : (T.points 0 - O) + (T.points 1 - O) + (T.points 2 - O) = u + v + w := by
      fin_cases i <;> dsimp [u, v, w] <;> abel
    rw [hsum] at hs
    have hiO : T.points i - T.orthocenter = u - (T.orthocenter - O) := by
      simp [u, O]
    rw [hiO, hs]
    abel
  have hnorm_H : dist (T.points i) T.orthocenter ^ 2 = 2 * R ^ 2 + 2 * ⟪v, w⟫ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hH, inner_neg_left, inner_neg_right, neg_neg,
      inner_add_left, inner_add_right, inner_add_right,
      show ⟪v, v⟫ = R ^ 2 from by fin_cases i <;> exact inner_vertex_sub_circumcenter_self T _,
      show ⟪w, w⟫ = R ^ 2 from by fin_cases i <;> exact inner_vertex_sub_circumcenter_self T _,
      real_inner_comm w v]
    ring
  have hvw : ⟪v, w⟫ = R ^ 2 - dist (T.points j) (T.points k) ^ 2 / 2 := by
    fin_cases i <;> exact inner_centered_vertices T _ _
  have hside : dist (T.points j) (T.points k) = 2 * R * Real.sin (interiorAngle T i) := by
    simpa [j, k] using side_eq_two_mul_circumradius_mul_sin T i
  have hsq : dist (T.points i) T.orthocenter ^ 2 =
      (2 * R * |Real.cos (interiorAngle T i)|) ^ 2 := by
    rw [hnorm_H, hvw, hside]
    have hsc := Real.sin_sq_add_cos_sq (interiorAngle T i)
    have habs : |Real.cos (interiorAngle T i)| ^ 2 = Real.cos (interiorAngle T i) ^ 2 :=
      sq_abs _
    calc 2 * R ^ 2 + 2 * (R ^ 2 - (2 * R * Real.sin (interiorAngle T i)) ^ 2 / 2)
        = 4 * R ^ 2 * (1 - Real.sin (interiorAngle T i) ^ 2) := by ring
      _ = 4 * R ^ 2 * Real.cos (interiorAngle T i) ^ 2 := by nlinarith [hsc]
      _ = 4 * R ^ 2 * |Real.cos (interiorAngle T i)| ^ 2 := by rw [habs]
      _ = (2 * R * |Real.cos (interiorAngle T i)|) ^ 2 := by ring
  have hpos : 0 ≤ 2 * R * |Real.cos (interiorAngle T i)| :=
    mul_nonneg (mul_nonneg (by norm_num) (circumradius_pos T).le) (abs_nonneg _)
  nlinarith [dist_nonneg (x := T.points i) (y := T.orthocenter)]

/-- At most one interior angle of a triangle is `≥ π / 2`. -/
theorem angle_lt_half_pi_of_other_ge {T : Affine.Triangle ℝ Plane} {i j : Fin 3} (hij : i ≠ j)
    (hi : Real.pi / 2 ≤ interiorAngle T i) : interiorAngle T j < Real.pi / 2 := by
  have hsum := sum_interiorAngle_eq_pi T
  have h0 := interiorAngle_pos T 0
  have h1 := interiorAngle_pos T 1
  have h2 := interiorAngle_pos T 2
  fin_cases i <;> fin_cases j <;> dsimp at hij hi ⊢
  · exact absurd rfl hij
  · linarith
  · linarith
  · linarith
  · exact absurd rfl hij
  · linarith
  · linarith
  · linarith
  · exact absurd rfl hij

/-- Cosine on `(0, π)` vanishes iff the angle equals `π / 2`. -/
theorem cos_eq_zero_iff_eq_pi_div_two {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos θ = 0 ↔ θ = Real.pi / 2 := by
  constructor
  · intro hc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
      linarith
    · have hn := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
      linarith
  · intro h
    rw [h, Real.cos_pi_div_two]

/-- A triangle is right-angled if and only if `dist O H = R`. -/
theorem isRightTriangle_iff_dist_orthocenter (T : Affine.Triangle ℝ Plane) :
    IsRightTriangle T ↔ dist T.circumcenter T.orthocenter = T.circumradius := by
  rw [isRightTriangle_iff]
  have hcos := eight_mul_circumradius_sq_mul_prod_cos T
  have hR := circumradius_pos T
  constructor
  · rintro ⟨i, hi⟩
    have hci : Real.cos (interiorAngle T i) = 0 := by rw [hi, Real.cos_pi_div_two]
    have hprod : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) = 0 := by
      fin_cases i <;> dsimp at hci
      · rw [hci]; ring
      · rw [hci]; ring
      · rw [hci]; ring
    rw [hprod, mul_zero] at hcos
    have hsq : dist T.circumcenter T.orthocenter ^ 2 = T.circumradius ^ 2 := by linarith
    nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter), hR]
  · intro hd
    have hsq : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 = 0 := by rw [hd]; ring
    rw [hsq] at hcos
    have h8 : 8 * T.circumradius ^ 2 ≠ 0 := by positivity
    have hprod0 : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) = 0 := (mul_eq_zero.mp hcos).resolve_left h8
    rcases mul_eq_zero.mp hprod0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, (cos_eq_zero_iff_eq_pi_div_two (interiorAngle_pos T 0)
          (interiorAngle_lt_pi T 0)).mp h0⟩
      · exact ⟨1, (cos_eq_zero_iff_eq_pi_div_two (interiorAngle_pos T 1)
          (interiorAngle_lt_pi T 1)).mp h1⟩
    · exact ⟨2, (cos_eq_zero_iff_eq_pi_div_two (interiorAngle_pos T 2)
        (interiorAngle_lt_pi T 2)).mp h2⟩

/-- An angle in `(0, π)` has strictly positive cosine iff it is `< π / 2`. -/
theorem cos_pos_iff_lt_pi_div_two {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    0 < Real.cos θ ↔ θ < Real.pi / 2 := by
  constructor
  · intro hc
    by_contra hge
    push Not at hge
    have hc_le : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  · intro hlt
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

/-- An angle in `(0, π)` has strictly negative cosine iff it is `> π / 2`. -/
theorem cos_neg_iff_pi_div_two_lt {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos θ < 0 ↔ Real.pi / 2 < θ := by
  constructor
  · intro hc
    by_contra hle
    push Not at hle
    have hc_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
    linarith
  · intro hgt
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)

/-- `T` is acute if and only if `dist O H < R`. -/
theorem isAcuteTriangle_iff_dist_orthocenter (T : Affine.Triangle ℝ Plane) :
    IsAcuteTriangle T ↔ dist T.circumcenter T.orthocenter < T.circumradius := by
  rw [isAcuteTriangle_iff]
  have hcos := eight_mul_circumradius_sq_mul_prod_cos T
  have hR := circumradius_pos T
  have hcpos (i : Fin 3) : 0 < Real.cos (interiorAngle T i) ↔ interiorAngle T i < Real.pi / 2 :=
    cos_pos_iff_lt_pi_div_two (interiorAngle_pos T i) (interiorAngle_lt_pi T i)
  constructor
  · intro h
    have hc0 := (hcpos 0).mpr (h 0)
    have hc1 := (hcpos 1).mpr (h 1)
    have hc2 := (hcpos 2).mpr (h 2)
    have hprod : 0 < 8 * T.circumradius ^ 2 *
        (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2)) := by positivity
    rw [hcos] at hprod
    nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter), hR]
  · intro hlt
    have hdiff : 0 < T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 := by
      nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter), hR]
    rw [← hcos] at hdiff
    have hprod_pos : 0 < Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) := by
      nlinarith [sq_pos_of_pos hR]
    intro i
    by_contra hge
    push Not at hge
    have hne : Real.cos (interiorAngle T i) ≠ 0 := by
      intro hz
      fin_cases i <;> dsimp at hz
      · rw [hz, zero_mul, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
      · rw [hz, mul_zero, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
      · rw [hz, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hgt : Real.pi / 2 < interiorAngle T i := by
      rcases lt_or_eq_of_le hge with hlt' | heq
      · exact hlt'
      · exact absurd (by rw [← heq, Real.cos_pi_div_two]) hne
    have hneg_i : Real.cos (interiorAngle T i) < 0 :=
      (cos_neg_iff_pi_div_two_lt (interiorAngle_pos T i) (interiorAngle_lt_pi T i)).mpr hgt
    have hother_pos : ∀ j : Fin 3, j ≠ i → 0 < Real.cos (interiorAngle T j) := by
      intro j hji
      exact (hcpos j).mpr (angle_lt_half_pi_of_other_ge hji.symm hge)
    fin_cases i <;> dsimp at hneg_i
    · have h1 := hother_pos 1 (by decide)
      have h2 := hother_pos 2 (by decide)
      have hneg : Real.cos (interiorAngle T 0) *
          (Real.cos (interiorAngle T 1) * Real.cos (interiorAngle T 2)) < 0 :=
        mul_neg_of_neg_of_pos hneg_i (mul_pos h1 h2)
      rw [mul_assoc] at hprod_pos
      linarith
    · have h0 := hother_pos 0 (by decide)
      have h2 := hother_pos 2 (by decide)
      have hneg : Real.cos (interiorAngle T 1) *
          (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 2)) < 0 :=
        mul_neg_of_neg_of_pos hneg_i (mul_pos h0 h2)
      rw [mul_comm (Real.cos (interiorAngle T 0)) (Real.cos (interiorAngle T 1)), mul_assoc]
        at hprod_pos
      linarith
    · have h0 := hother_pos 0 (by decide)
      have h1 := hother_pos 1 (by decide)
      have hneg : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos h0 h1) hneg_i
      linarith

/-- `T` is obtuse if and only if `R < dist O H`. -/
theorem isObtuseTriangle_iff_dist_orthocenter (T : Affine.Triangle ℝ Plane) :
    IsObtuseTriangle T ↔ T.circumradius < dist T.circumcenter T.orthocenter := by
  rw [isObtuseTriangle_iff]
  have hcos := eight_mul_circumradius_sq_mul_prod_cos T
  have hR := circumradius_pos T
  have hcneg (i : Fin 3) : Real.cos (interiorAngle T i) < 0 ↔ Real.pi / 2 < interiorAngle T i :=
    cos_neg_iff_pi_div_two_lt (interiorAngle_pos T i) (interiorAngle_lt_pi T i)
  have hcpos (i : Fin 3) : 0 < Real.cos (interiorAngle T i) ↔ interiorAngle T i < Real.pi / 2 :=
    cos_pos_iff_lt_pi_div_two (interiorAngle_pos T i) (interiorAngle_lt_pi T i)
  constructor
  · rintro ⟨i, hi⟩
    have hni := (hcneg i).mpr hi
    have hother : ∀ j : Fin 3, j ≠ i → 0 < Real.cos (interiorAngle T j) := fun j hji ↦
      (hcpos j).mpr (angle_lt_half_pi_of_other_ge hji.symm hi.le)
    have hprod_neg : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) < 0 := by
      fin_cases i <;> dsimp at hni
      · have h1 := hother 1 (by decide); have h2 := hother 2 (by decide)
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos hni (mul_pos h1 h2)
      · have h0 := hother 0 (by decide); have h2 := hother 2 (by decide)
        rw [mul_comm (Real.cos (interiorAngle T 0)) (Real.cos (interiorAngle T 1)), mul_assoc]
        exact mul_neg_of_neg_of_pos hni (mul_pos h0 h2)
      · have h0 := hother 0 (by decide); have h1 := hother 1 (by decide)
        exact mul_neg_of_pos_of_neg (mul_pos h0 h1) hni
    have hdiff : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 < 0 := by
      rw [← hcos]
      nlinarith [sq_pos_of_pos hR]
    nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter), hR]
  · intro hlt
    have hdiff : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 < 0 := by
      nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter), hR]
    rw [← hcos] at hdiff
    have hprod_neg : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) < 0 := by
      nlinarith [sq_pos_of_pos hR]
    by_contra hnot
    push Not at hnot
    have hnn : ∀ i : Fin 3, 0 ≤ Real.cos (interiorAngle T i) := fun i ↦
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [interiorAngle_pos T i, Real.pi_pos], hnot i⟩
    have hprod_nn : 0 ≤ Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) := mul_nonneg (mul_nonneg (hnn 0) (hnn 1)) (hnn 2)
    linarith

/-- Trichotomy for nondegenerate triangles: acute, right, or obtuse. -/
theorem acute_or_right_or_obtuse (T : Affine.Triangle ℝ Plane) :
    IsAcuteTriangle T ∨ IsRightTriangle T ∨ IsObtuseTriangle T := by
  rw [isAcuteTriangle_iff_dist_orthocenter, isRightTriangle_iff_dist_orthocenter,
    isObtuseTriangle_iff_dist_orthocenter]
  rcases lt_trichotomy (dist T.circumcenter T.orthocenter) T.circumradius with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- An oblique triangle is either acute or obtuse. -/
theorem IsObliqueTriangle.acute_or_obtuse {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) : IsAcuteTriangle T ∨ IsObtuseTriangle T := by
  rcases acute_or_right_or_obtuse T with h | h | h
  · exact Or.inl h
  · exact absurd h ((isObliqueTriangle_iff_not_isRightTriangle T).mp hob)
  · exact Or.inr h

end AnglesAndOrthocenter


end Papers.arxiv_2603_28822
