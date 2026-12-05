module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "On the Babylonian
   Division of Trapezoids", arXiv:2608.29659 (v1), https://arxiv.org/abs/2608.29659. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29659.Trapezoid
public import Papers.arxiv_2608_29659.Triples
public import Papers.arxiv_2608_29659.FourBricks
public import Papers.arxiv_2608_29659.PythagorasQuadratics
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Division of Trapezoids using Four Bricks

Formalization of the Four Bricks constructions of Babylonian trapezoids, the green-triangle
rectangle rearrangement and quadratic height derivation, and the Pythagorean-triangle trapezoid
decomposition from `trapez.tex` (`arXiv:2608.29659v1`), proved
under standard Lean axioms.

## Main declarations

- `pythagorean_param_bounds`, `turnedInnerSquare`, `fourBricks45Trapezoid`,
  `isTrapezoid_fourBricks45Trapezoid`, `fourBricks45Trapezoid_dimensions`,
  `fourBricks45Trapezoid_base_angles`, `fourBricks45Trapezoid_corner_incidence`,
  `fourBricks45Trapezoid_bisection`: sharp Pythagorean parameter bounds, the axis-aligned turned
  inner square of side `c` inside `[0, a + b]^2`, the `45°` Four Bricks trapezoid of bases `a + b`
  and `b - a`, corner incidence on its legs, and area bisection by a transversal of length `c`.
- `fourBricksGreenLeftTriangle`, `fourBricksGreenMovedTriangle`, `fourBricksGreenMoveIso`,
  `fourBricksRedRightTrapezoid`, `fourBricksGreenTriangle_rearrangement`,
  `fourBricks45Trapezoid_upperCut_area_eq_cornerRect`, `dividing_rectangle_quad_iff`,
  `dividing_rectangle_roots_iff`, `dividing_rectangle_unique_root_of_le`: isometric rearrangement
  of the green `(a, a)` triangle with the red right-trapezoid into an `a × b` rectangle, equality
  of the upper partial trapezoid area with `(a - h) * (b - h)`, and uniqueness of the geometric
  root `h = (a + b - c) / 2`.
- `pythagoreanTrapezoid`, `isTrapezoid_pythagoreanTrapezoid`, `pythagoreanTrapezoid_dimensions`,
  `fourBricks_two_distinct_trapezoids`, `pythagoreanLeftTriangle`, `pythagoreanRightTriangle`,
  `pythagoreanTrapezoid_partition`, `pythagoreanTrapezoid_bisection`,
  `pythagoreanTrapezoid_three_four_five`, `pythagoreanTrapezoid_of_natTriple`: the second
  Babylonian trapezoid of height `b` and legs `c` built from two Pythagorean triangles and a
  `(b - a) × b` rectangle, distinctness from `fourBricks45Trapezoid`, `3`-piece Lebesgue hull
  dissection, area bisection, the `(3, 4, 5)` specialization, and the bridge to integer
  Pythagorean and Babylonian triples.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), section "Division of
  Trapezoids using Four Bricks" (lines 573-740), including `\label{AbbHR}` and `\label{AbbT2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29659

open Module Set MeasureTheory Polygon EuclideanGeometry
open scoped Real RealInnerProductSpace EuclideanGeometry

/-! ### Local Euclidean & Measure Helpers -/

private lemma r2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma dist_r2_vec (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_r2_horiz (x₁ x₂ y : ℝ) :
    dist (!₂[x₁, y] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y] = |x₁ - x₂| := by
  simp [dist_r2_vec, Real.sqrt_sq_eq_abs]

private lemma dist_r2_vert (x y₁ y₂ : ℝ) :
    dist (!₂[x, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x, y₂] = |y₁ - y₂| := by
  simp [dist_r2_vec, Real.sqrt_sq_eq_abs]

private lemma angle_vec_45 (s : ℝ) (hs : s ^ 2 = 1) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    InnerProductGeometry.angle
      (!₂[s * u, 0] : EuclideanSpace ℝ (Fin 2)) !₂[s * v, v] = Real.pi / 4 := by
  have hu_smul : (!₂[s * u, 0] : EuclideanSpace ℝ (Fin 2)) = u • !₂[s, 0] :=
    r2_ext (by simp [ mul_comm]) (by simp)
  have hv_smul : (!₂[s * v, v] : EuclideanSpace ℝ (Fin 2)) = v • !₂[s, 1] :=
    r2_ext (by simp [mul_comm]) (by simp)
  rw [hu_smul, hv_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ hu,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hv, InnerProductGeometry.angle]
  have hnorm1 : ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, hs]
    norm_num
  have hnorm2 : ‖(!₂[s, 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, hs]
    norm_num
  have hinner : ⟪(!₂[s, 0] : EuclideanSpace ℝ (Fin 2)), !₂[s, 1]⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    linear_combination hs
  have hcos : (1 : ℝ) / (1 * Real.sqrt 2) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, one_mul]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  rw [hinner, hnorm1, hnorm2, hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma convex_halfplane (c₀ c₁ d : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | c₀ * p 0 + c₁ * p 1 ≤ d} := by
  intro p hp q hq u v hu hv huv
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  calc c₀ * (u * p 0 + v * q 0) + c₁ * (u * p 1 + v * q 1)
      = u * (c₀ * p 0 + c₁ * p 1) + v * (c₀ * q 0 + c₁ * q 1) := by ring
    _ ≤ u * d + v * d := by gcongr
    _ = d := by rw [← add_mul, huv, one_mul]

private lemma volume_linear_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := by rcases hab with ha | hb <;> positivity
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ a * p 0 + b * p 1
      map_add' := fun p q ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r p ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let p₀ : EuclideanSpace ℝ (Fin 2) := (c / (a ^ 2 + b ^ 2)) • !₂[a, b]
  have hp₀ : f p₀ = c := by
    change a * ((c / (a ^ 2 + b ^ 2)) * a) + b * ((c / (a ^ 2 + b ^ 2)) * b) = c
    field_simp [hsq]
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' p₀ (LinearMap.ker f)
  have hS_set : (S : Set (EuclideanSpace ℝ (Fin 2))) = {p | a * p 0 + b * p 1 = c} := by
    ext p; change p -ᵥ p₀ ∈ LinearMap.ker f ↔ a * p 0 + b * p 1 = c
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, hp₀, sub_eq_zero]; rfl
  have hne : S ≠ ⊤ := fun htop ↦ hsq <| by
    have hker : p₀ + !₂[a, b] -ᵥ p₀ ∈ LinearMap.ker f := by
      change p₀ + !₂[a, b] ∈ (S : Set (EuclideanSpace ℝ (Fin 2))); rw [htop]; trivial
    rw [vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hker
    exact (show a * a + b * b = a ^ 2 + b ^ 2 by ring) ▸ hker
  rw [← hS_set]; exact Measure.addHaar_affineSubspace volume S hne

private lemma measureReal_union_null_inter {s t : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsCompact s) (ht : IsCompact t) (hint : volume (s ∩ t) = 0) :
    volume.real (s ∪ t) = volume.real s + volume.real t :=
  measureReal_union₀ ht.isClosed.measurableSet.nullMeasurableSet hint
    hs.measure_lt_top.ne ht.measure_lt_top.ne

private lemma three_points_affineIndependent_of_areaForm_pos
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀)) :
    AffineIndependent ℝ ![p₀, p₁, p₂] :=
  (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p₀ p₁ p₂).mp h.ne'

private lemma r2_triangle_volume {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {v : ℝ}
    (hv : 0 ≤ v)
    (hdet : 2⁻¹ * stdPlaneOrientation.areaForm (T.points 1 - T.points 0)
      (T.points 2 - T.points 0) = v) :
    T.volume = v := by
  rw [← T.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation, Polygon.signedArea_three,
    Affine.Triangle.toPolygon_vertices, vsub_eq_sub, vsub_eq_sub, hdet, abs_of_nonneg hv]

private lemma triangle_closedInterior_eq_set {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) (hV : ∀ i : Fin 3, T.points i ∈ S)
    (hR : ∀ p ∈ S, ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 = p)) :
    T.closedInterior = S := by
  refine Subset.antisymm (T.convexHull_eq_closedInterior ▸
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hV i) hS) fun p hp ↦ ?_
  obtain ⟨w, hw0, hw1, hcomb⟩ := hR p hp
  have haff : Finset.univ.affineCombination ℝ T.points w = p := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
    exact hcomb
  rw [← T.convexHull_eq_closedInterior, ← haff]
  exact affineCombination_mem_convexHull (fun i _ ↦ hw0 i) hw1

/-! ### Section 1: Parameter Bounds, Turned Inner Square, and `45°` Trapezoid -/

section TurnedSquareAnd45Trapezoid

/-- Sharp order bounds for real right-triangle side lengths `(a, b, c)` with `0 < a < b`,
`0 < c`, and `a ^ 2 + b ^ 2 = c ^ 2`: `b < c`, `c < a + b`, `b - a < c`,
`(a + b - c) / 2 ∈ (0, a)`, and `t₀ = (a + b - c) / (2 * a) ∈ (0, 1)`. -/
theorem pythagorean_param_bounds {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    b < c ∧ c < a + b ∧ b - a < c ∧
      (a + b - c) / 2 ∈ Set.Ioo 0 a ∧
      (a + b - c) / (2 * a) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb : 0 < b := ha.trans hab
  have hbc : b < c := by nlinarith [sq_pos_of_pos ha]
  have hcab : c < a + b := by nlinarith [mul_pos ha hb]
  exact ⟨hbc, hcab, by linarith, ⟨by linarith, by linarith⟩,
    ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩⟩

/-- Axis-aligned inner square of side `c` centered in `[0, a + b]^2`, obtained by rotating
`fourBricksInnerSquare a b` until its edges are parallel to the outer square. -/
noncomputable def turnedInnerSquare (a b c : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisRect ((a + b - c) / 2) ((a + b + c) / 2) ((a + b - c) / 2) ((a + b + c) / 2)

/-- Definitional expansion of `turnedInnerSquare` in terms of `axisRect`. -/
theorem turnedInnerSquare_def (a b c : ℝ) :
    turnedInnerSquare a b c =
      axisRect ((a + b - c) / 2) ((a + b + c) / 2) ((a + b - c) / 2) ((a + b + c) / 2) := by rfl

/-- Vertex `0` of `turnedInnerSquare a b c` is `((a + b - c) / 2, (a + b - c) / 2)`. -/
@[simp, grind =]
theorem turnedInnerSquare_zero (a b c : ℝ) :
    turnedInnerSquare a b c 0 = !₂[(a + b - c) / 2, (a + b - c) / 2] := by
  rw [turnedInnerSquare_def, axisRect_zero]

/-- Vertex `1` of `turnedInnerSquare a b c` is `((a + b + c) / 2, (a + b - c) / 2)`. -/
@[simp, grind =]
theorem turnedInnerSquare_one (a b c : ℝ) :
    turnedInnerSquare a b c 1 = !₂[(a + b + c) / 2, (a + b - c) / 2] := by
  rw [turnedInnerSquare_def, axisRect_one]

/-- Vertex `2` of `turnedInnerSquare a b c` is `((a + b + c) / 2, (a + b + c) / 2)`. -/
@[simp, grind =]
theorem turnedInnerSquare_two (a b c : ℝ) :
    turnedInnerSquare a b c 2 = !₂[(a + b + c) / 2, (a + b + c) / 2] := by
  rw [turnedInnerSquare_def, axisRect_two]

/-- Vertex `3` of `turnedInnerSquare a b c` is `((a + b - c) / 2, (a + b + c) / 2)`. -/
@[simp, grind =]
theorem turnedInnerSquare_three (a b c : ℝ) :
    turnedInnerSquare a b c 3 = !₂[(a + b - c) / 2, (a + b + c) / 2] := by
  rw [turnedInnerSquare_def, axisRect_three]

/-- For `0 < c`, `turnedInnerSquare a b c` is strictly positively convex under
`stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_turnedInnerSquare {a b c : ℝ} (hc : 0 < c) :
    (turnedInnerSquare a b c).IsStrictlyPosConvex stdPlaneOrientation := by
  rw [turnedInnerSquare_def]; exact isStrictlyPosConvex_axisRect (by linarith) (by linarith)

/-- Every edge of `turnedInnerSquare a b c` (`0 ≤ c`) has Euclidean length `c`. -/
theorem turnedInnerSquare_edgeLength {a b c : ℝ} (hc : 0 ≤ c) (i : Fin 4) :
    (turnedInnerSquare a b c).edgeLength i = c := by
  rw [Polygon.edgeLength_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd, turnedInnerSquare_zero, turnedInnerSquare_one, turnedInnerSquare_two,
      turnedInnerSquare_three]
  · rw [dist_r2_horiz, show (a + b - c) / 2 - (a + b + c) / 2 = -c by ring, abs_neg,
      abs_of_nonneg hc]
  · rw [dist_r2_vert, show (a + b - c) / 2 - (a + b + c) / 2 = -c by ring, abs_neg,
      abs_of_nonneg hc]
  · rw [dist_r2_horiz, show (a + b + c) / 2 - (a + b - c) / 2 = c by ring, abs_of_nonneg hc]
  · rw [dist_r2_vert, show (a + b + c) / 2 - (a + b - c) / 2 = c by ring, abs_of_nonneg hc]

/-- For `0 < a < b`, `0 < c`, and `a ^ 2 + b ^ 2 = c ^ 2`, `turnedInnerSquare a b c` lies inside
the Four Bricks outer square `[0, a + b]^2` and has Lebesgue area `c ^ 2`, matching the area of
`fourBricksInnerSquare a b`. -/
theorem turnedInnerSquare_subset_and_area {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    (turnedInnerSquare a b c).hull ℝ ⊆ (axisRect 0 (a + b) 0 (a + b)).hull ℝ ∧
      volume.real ((turnedInnerSquare a b c).hull ℝ) = c ^ 2 ∧
      volume.real ((turnedInnerSquare a b c).hull ℝ) =
        volume.real ((fourBricksInnerSquare a b).hull ℝ) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨_, hcab, _, ⟨hm0, _⟩, _⟩ := pythagorean_param_bounds ha hab hc hpyth
  have hle : (a + b - c) / 2 < (a + b + c) / 2 := by linarith
  have hab_pos : 0 < a + b := by positivity
  have hsub : (turnedInnerSquare a b c).hull ℝ ⊆ (axisRect 0 (a + b) 0 (a + b)).hull ℝ := by
    rw [turnedInnerSquare_def, axisRect_hull_eq hle.le hle.le,
      axisRect_hull_eq hab_pos.le hab_pos.le]
    rintro p ⟨hx₀, hx₁, hy₀, hy₁⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have harea : volume.real ((turnedInnerSquare a b c).hull ℝ) = c ^ 2 := by
    rw [turnedInnerSquare_def, axisRect_measureReal_hull hle hle]; ring
  exact ⟨hsub, harea, by rw [harea, fourBricksInnerSquare_area_eq ha hb, hpyth]⟩

/-- The `45°` Four Bricks trapezoid on the bottom side of `[0, a + b]^2`, with vertices
`(0, 0)`, `(a + b, 0)`, `(b, a)`, `(a, a)`. -/
noncomputable def fourBricks45Trapezoid (a b : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[a + b, 0], !₂[b, a], !₂[a, a]]⟩

/-- Definitional expansion of `fourBricks45Trapezoid`. -/
theorem fourBricks45Trapezoid_def (a b : ℝ) :
    fourBricks45Trapezoid a b = ⟨![!₂[0, 0], !₂[a + b, 0], !₂[b, a], !₂[a, a]]⟩ := by rfl

/-- Vertex `0` of `fourBricks45Trapezoid a b` is `(0, 0)`. -/
@[simp, grind =]
theorem fourBricks45Trapezoid_zero (a b : ℝ) : fourBricks45Trapezoid a b 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `fourBricks45Trapezoid a b` is `(a + b, 0)`. -/
@[simp, grind =]
theorem fourBricks45Trapezoid_one (a b : ℝ) :
    fourBricks45Trapezoid a b 1 = !₂[a + b, 0] := by rfl

/-- Vertex `2` of `fourBricks45Trapezoid a b` is `(b, a)`. -/
@[simp, grind =]
theorem fourBricks45Trapezoid_two (a b : ℝ) : fourBricks45Trapezoid a b 2 = !₂[b, a] := by rfl

/-- Vertex `3` of `fourBricks45Trapezoid a b` is `(a, a)`. -/
@[simp, grind =]
theorem fourBricks45Trapezoid_three (a b : ℝ) : fourBricks45Trapezoid a b 3 = !₂[a, a] := by rfl

/-- For `0 < a` and `a < b`, `fourBricks45Trapezoid a b` satisfies
`IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_fourBricks45Trapezoid {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsTrapezoid stdPlaneOrientation (fourBricks45Trapezoid a b) := by
  have hsum : 0 < a + b := by linarith
  have hdiff : 0 < b - a := sub_pos.mpr hab
  rw [isTrapezoid_iff]
  simp only [fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one, fourBricks45Trapezoid_two,
    fourBricks45Trapezoid_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, ?_, by nlinarith⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  nlinarith

/-- Dimensions and Lebesgue area of `fourBricks45Trapezoid a b` (`0 < a < b`): bottom base
`a + b`, top base `b - a`, height `a`, slanted legs `a * √2`, and total hull area `a * b`. -/
theorem fourBricks45Trapezoid_dimensions {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    dist (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 1) = a + b ∧
      dist (fourBricks45Trapezoid a b 3) (fourBricks45Trapezoid a b 2) = b - a ∧
      (isTrapezoid_fourBricks45Trapezoid ha hab).height = a ∧
      dist (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 3) = a * Real.sqrt 2 ∧
      dist (fourBricks45Trapezoid a b 1) (fourBricks45Trapezoid a b 2) = a * Real.sqrt 2 ∧
      volume.real ((fourBricks45Trapezoid a b).hull ℝ) = a * b := by
  have hsum : 0 < a + b := by linarith
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hbase : dist (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 1) = a + b := by
    rw [fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one, dist_r2_horiz, zero_sub, abs_neg,
      abs_of_pos hsum]
  have htop : dist (fourBricks45Trapezoid a b 3) (fourBricks45Trapezoid a b 2) = b - a := by
    rw [fourBricks45Trapezoid_three, fourBricks45Trapezoid_two, dist_r2_horiz, abs_sub_comm,
      abs_of_pos hdiff]
  have hH : (isTrapezoid_fourBricks45Trapezoid ha hab).height = a := by
    rw [IsTrapezoid.height_def, hbase]
    simp only [fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one,
      fourBricks45Trapezoid_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsum.ne']; ring
  have hlegL : dist (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 3) =
      a * Real.sqrt 2 := by
    rw [fourBricks45Trapezoid_zero, fourBricks45Trapezoid_three, dist_r2_vec,
      show (0 - a) ^ 2 + (0 - a) ^ 2 = a ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have hlegR : dist (fourBricks45Trapezoid a b 1) (fourBricks45Trapezoid a b 2) =
      a * Real.sqrt 2 := by
    rw [fourBricks45Trapezoid_one, fourBricks45Trapezoid_two, dist_r2_vec,
      show (a + b - b) ^ 2 + (0 - a) ^ 2 = a ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have harea : volume.real ((fourBricks45Trapezoid a b).hull ℝ) = a * b := by
    rw [(isTrapezoid_fourBricks45Trapezoid ha hab).measureReal_hull_eq, hbase, htop, hH]; ring
  exact ⟨hbase, htop, hH, hlegL, hlegR, harea⟩

/-- Both interior base angles of `fourBricks45Trapezoid a b` (`0 < a < b`) equal `π / 4`
(`45°`). -/
theorem fourBricks45Trapezoid_base_angles {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∠ (fourBricks45Trapezoid a b 1) (fourBricks45Trapezoid a b 0)
        (fourBricks45Trapezoid a b 3) = Real.pi / 4 ∧
      ∠ (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 1)
        (fourBricks45Trapezoid a b 2) = Real.pi / 4 := by
  have hsum : 0 < a + b := by linarith
  simp only [EuclideanGeometry.angle, fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one,
    fourBricks45Trapezoid_two, fourBricks45Trapezoid_three, vsub_eq_sub]
  refine ⟨?_, ?_⟩
  · rw [show (!₂[a + b, 0] - !₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[1 * (a + b), 0] from
        r2_ext (by simp) (by simp),
      show (!₂[a, a] - !₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[1 * a, a] from
        r2_ext (by simp) (by simp)]
    exact angle_vec_45 1 (by norm_num) hsum ha
  · rw [show (!₂[0, 0] - !₂[a + b, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[-1 * (a + b), 0] from
        r2_ext (by simp) (by simp),
      show (!₂[b, a] - !₂[a + b, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[-1 * a, a] from
        r2_ext (by simp only [PiLp.sub_apply, Matrix.cons_val_zero]; ring) (by simp)]
    exact angle_vec_45 (-1) (by norm_num) hsum ha

/-- At parameter `t₀ = (a + b - c) / (2 * a)` (`a ≠ 0`), the leg points of
`fourBricks45Trapezoid a b` coincide with the two bottom corners of `turnedInnerSquare a b c`. -/
theorem fourBricks45Trapezoid_corner_incidence {a b c : ℝ} (ha : a ≠ 0) :
    AffineMap.lineMap (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 3)
        ((a + b - c) / (2 * a)) = turnedInnerSquare a b c 0 ∧
      AffineMap.lineMap (fourBricks45Trapezoid a b 1) (fourBricks45Trapezoid a b 2)
        ((a + b - c) / (2 * a)) = turnedInnerSquare a b c 1 := by
  simp only [fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one, fourBricks45Trapezoid_two,
    fourBricks45Trapezoid_three, turnedInnerSquare_zero, turnedInnerSquare_one,
    AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  refine ⟨r2_ext ?_ ?_, r2_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero]; field_simp [ha]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [ha]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero]; field_simp [ha]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [ha]; ring

/-- Bisection of `fourBricks45Trapezoid a b` (`0 < a < b`, `0 < c`, `a ^ 2 + b ^ 2 = c ^ 2`):
at `t₀ = (a + b - c) / (2 * a) ∈ (0, 1)`, the parallel transversal coincides with the bottom side
of `turnedInnerSquare a b c` of length `c`, bisects the trapezoid into two sub-trapezoids of
Lebesgue area `a * b / 2`, and realizes `(b + a) ^ 2 + (b - a) ^ 2 = 2 * c ^ 2`. -/
theorem fourBricks45Trapezoid_bisection {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    let t₀ := (a + b - c) / (2 * a)
    t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      trapezoidTransversalLength (fourBricks45Trapezoid a b) t₀ = c ∧
      volume.real ((trapezoidLowerCut (fourBricks45Trapezoid a b) t₀).hull ℝ) = a * b / 2 ∧
      volume.real ((trapezoidUpperCut (fourBricks45Trapezoid a b) t₀).hull ℝ) = a * b / 2 ∧
      (b + a) ^ 2 + (b - a) ^ 2 = 2 * c ^ 2 := by
  intro t₀
  have hT := isTrapezoid_fourBricks45Trapezoid ha hab
  obtain ⟨hbase, htop, _, _, _, htot⟩ := fourBricks45Trapezoid_dimensions ha hab
  obtain ⟨_, _, _, _, ht₀⟩ := pythagorean_param_bounds ha hab hc hpyth
  obtain ⟨hincL, hincR⟩ := fourBricks45Trapezoid_corner_incidence ha.ne' (b := b) (c := c)
  have hrot : finRotate 4 (0 : Fin 4) = 1 := rfl
  have hlen : trapezoidTransversalLength (fourBricks45Trapezoid a b) t₀ = c := by
    rw [trapezoidTransversalLength_def]
    change dist (AffineMap.lineMap (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 3)
        ((a + b - c) / (2 * a)))
      (AffineMap.lineMap (fourBricks45Trapezoid a b 1) (fourBricks45Trapezoid a b 2)
        ((a + b - c) / (2 * a))) = c
    rw [hincL, hincR, ← hrot, ← Polygon.edgeLength_def (turnedInnerSquare a b c) 0]
    exact turnedInnerSquare_edgeLength hc.le 0
  have hbab : (b + a) ^ 2 + (b - a) ^ 2 = 2 * c ^ 2 := by
    linear_combination add_sq_add_sub_sq_eq b a + 2 * hpyth
  have hac : dist (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 1) ≠
      dist (fourBricks45Trapezoid a b 3) (fourBricks45Trapezoid a b 2) := by
    rw [hbase, htop]; linarith
  have hbis : volume.real ((trapezoidLowerCut (fourBricks45Trapezoid a b) t₀).hull ℝ) =
      volume.real ((trapezoidUpperCut (fourBricks45Trapezoid a b) t₀).hull ℝ) := by
    rw [hT.bisects_hull_iff_sq_add_sq_eq_two_mul_sq hac ht₀, hbase, htop, hlen]
    linarith [hbab]
  have hsum := measureReal_lowerCut_add_upperCut hT ht₀
  rw [htot] at hsum
  exact ⟨ht₀, hlen, by linarith, by linarith, hbab⟩

/-- Radical specialization of `fourBricks45Trapezoid_bisection` to `c = √(a ^ 2 + b ^ 2)`. -/
theorem fourBricks45Trapezoid_bisection_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let c := Real.sqrt (a ^ 2 + b ^ 2)
    let t₀ := (a + b - c) / (2 * a)
    t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      trapezoidTransversalLength (fourBricks45Trapezoid a b) t₀ = c ∧
      volume.real ((trapezoidLowerCut (fourBricks45Trapezoid a b) t₀).hull ℝ) = a * b / 2 ∧
      volume.real ((trapezoidUpperCut (fourBricks45Trapezoid a b) t₀).hull ℝ) = a * b / 2 ∧
      (b + a) ^ 2 + (b - a) ^ 2 = 2 * c ^ 2 :=
  fourBricks45Trapezoid_bisection ha hab (by positivity) (Real.sq_sqrt (by positivity)).symm

end TurnedSquareAnd45Trapezoid

/-! ### Section 2: Moving the Green Triangle & Dividing a Rectangle -/

section GreenTriangleAndRectangle

/-- Left green `(a, a)` right-isosceles triangle `(0, 0), (a, 0), (a, a)` inside
`fourBricks45Trapezoid a b`. -/
noncomputable def fourBricksGreenLeftTriangle {a : ℝ} (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[a, 0], !₂[a, a]], three_points_affineIndependent_of_areaForm_pos (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply]; nlinarith)⟩

/-- Evaluative vertex tuple of `fourBricksGreenLeftTriangle`. -/
@[simp, grind =]
theorem fourBricksGreenLeftTriangle_points {a : ℝ} (ha : 0 < a) :
    (fourBricksGreenLeftTriangle ha).points = ![!₂[0, 0], !₂[a, 0], !₂[a, a]] := by rfl

/-- Moved green `(a, a)` right-isosceles triangle `(a + b, 0), (a + b, a), (b, a)` completing
the rectangle `[a, a + b] × [0, a]`. -/
noncomputable def fourBricksGreenMovedTriangle {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[a + b, 0], !₂[a + b, a], !₂[b, a]], three_points_affineIndependent_of_areaForm_pos (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply]; nlinarith)⟩

/-- Evaluative vertex tuple of `fourBricksGreenMovedTriangle`. -/
@[simp, grind =]
theorem fourBricksGreenMovedTriangle_points {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fourBricksGreenMovedTriangle ha b).points = ![!₂[a + b, 0], !₂[a + b, a], !₂[b, a]] := by rfl

private noncomputable def rot90Iso :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun p ↦ !₂[-p 1, p 0]
    invFun := fun p ↦ !₂[p 1, -p 0]
    map_add' := fun p q ↦ r2_ext (by simp; ring) (by simp)
    map_smul' := fun r p ↦ r2_ext (by simp) (by simp)
    left_inv := fun p ↦ r2_ext (by simp) (by simp)
    right_inv := fun p ↦ r2_ext (by simp) (by simp)
    norm_map' := fun p ↦ by
      have hsq : ‖(!₂[-p 1, p 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Orientation-preserving planar rigid motion `p ↦ (a + b - p 1, p 0)` (`90°` rotation plus
horizontal translation by `a + b`) moving `fourBricksGreenLeftTriangle` onto
`fourBricksGreenMovedTriangle`. -/
noncomputable def fourBricksGreenMoveIso (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rot90Iso.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ !₂[a + b, 0])

/-- Pointwise coordinate formula for `fourBricksGreenMoveIso`. -/
@[simp]
theorem fourBricksGreenMoveIso_apply (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fourBricksGreenMoveIso a b p = !₂[a + b - p 1, p 0] :=
  r2_ext (by simp [fourBricksGreenMoveIso, rot90Iso]; ring)
    (by simp [fourBricksGreenMoveIso, rot90Iso])

/-- Red right-trapezoid `(a, 0), (a + b, 0), (b, a), (a, a)` shared between
`fourBricks45Trapezoid a b` and the brick `axisRect a (a + b) 0 a`. -/
noncomputable def fourBricksRedRightTrapezoid (a b : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[a, 0], !₂[a + b, 0], !₂[b, a], !₂[a, a]]⟩

/-- Definitional expansion of `fourBricksRedRightTrapezoid`. -/
theorem fourBricksRedRightTrapezoid_def (a b : ℝ) :
    fourBricksRedRightTrapezoid a b = ⟨![!₂[a, 0], !₂[a + b, 0], !₂[b, a], !₂[a, a]]⟩ := by rfl

/-- Vertex `0` of `fourBricksRedRightTrapezoid a b` is `(a, 0)`. -/
@[simp, grind =]
theorem fourBricksRedRightTrapezoid_zero (a b : ℝ) :
    fourBricksRedRightTrapezoid a b 0 = !₂[a, 0] := by rfl

/-- Vertex `1` of `fourBricksRedRightTrapezoid a b` is `(a + b, 0)`. -/
@[simp, grind =]
theorem fourBricksRedRightTrapezoid_one (a b : ℝ) :
    fourBricksRedRightTrapezoid a b 1 = !₂[a + b, 0] := by rfl

/-- Vertex `2` of `fourBricksRedRightTrapezoid a b` is `(b, a)`. -/
@[simp, grind =]
theorem fourBricksRedRightTrapezoid_two (a b : ℝ) :
    fourBricksRedRightTrapezoid a b 2 = !₂[b, a] := by rfl

/-- Vertex `3` of `fourBricksRedRightTrapezoid a b` is `(a, a)`. -/
@[simp, grind =]
theorem fourBricksRedRightTrapezoid_three (a b : ℝ) :
    fourBricksRedRightTrapezoid a b 3 = !₂[a, a] := by rfl

/-- For `0 < a < b`, `fourBricksRedRightTrapezoid a b` satisfies
`IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_fourBricksRedRightTrapezoid {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsTrapezoid stdPlaneOrientation (fourBricksRedRightTrapezoid a b) := by
  have hb : 0 < b := ha.trans hab
  have hdiff : 0 < b - a := sub_pos.mpr hab
  rw [isTrapezoid_iff]
  simp only [fourBricksRedRightTrapezoid_zero, fourBricksRedRightTrapezoid_one,
    fourBricksRedRightTrapezoid_two, fourBricksRedRightTrapezoid_three, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, ?_, by nlinarith⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  nlinarith

private lemma greenLeftTriangle_closedInterior {a : ℝ} (ha : 0 < a) :
    (fourBricksGreenLeftTriangle ha).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 0 ≤ a ∧ p 1 ≤ p 0} := by
  refine triangle_closedInterior_eq_set ?_ ?_ ?_
  · convert ((convex_halfplane 0 (-1) 0).inter ((convex_halfplane 1 0 a).inter
      (convex_halfplane (-1) 1 0))) using 1
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; constructor <;>
      intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        fourBricksGreenLeftTriangle_points, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  · rintro p ⟨hp1, hp0, hle⟩
    refine ⟨![1 - p 0 / a, (p 0 - p 1) / a, p 1 / a], fun i ↦ ?_,
      by rw [Fin.sum_univ_three]; dsimp; field_simp [ha.ne']; ring, ?_⟩
    · fin_cases i <;> dsimp
      · rw [sub_nonneg, div_le_one ha]; exact hp0
      · exact div_nonneg (sub_nonneg.mpr hle) ha.le
      · exact div_nonneg hp1 ha.le
    · refine r2_ext ?_ ?_ <;>
        (simp only [fourBricksGreenLeftTriangle_points, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
         dsimp; field_simp [ha.ne']; ring)

private lemma greenMovedTriangle_closedInterior {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fourBricksGreenMovedTriangle ha b).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ a + b ∧ p 1 ≤ a ∧ a + b ≤ p 0 + p 1} := by
  refine triangle_closedInterior_eq_set ?_ ?_ ?_
  · convert ((convex_halfplane 1 0 (a + b)).inter ((convex_halfplane 0 1 a).inter
      (convex_halfplane (-1) (-1) (-(a + b))))) using 1
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; constructor <;>
      intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        fourBricksGreenMovedTriangle_points, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  · rintro p ⟨hp0, hp1, hsum⟩
    refine ⟨![1 - p 1 / a, (p 0 + p 1 - (a + b)) / a, (a + b - p 0) / a], fun i ↦ ?_,
      by rw [Fin.sum_univ_three]; dsimp; field_simp [ha.ne']; ring, ?_⟩
    · fin_cases i <;> dsimp
      · rw [sub_nonneg, div_le_one ha]; exact hp1
      · exact div_nonneg (sub_nonneg.mpr hsum) ha.le
      · exact div_nonneg (sub_nonneg.mpr hp0) ha.le
    · refine r2_ext ?_ ?_ <;>
        (simp only [fourBricksGreenMovedTriangle_points, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
         dsimp; field_simp [ha.ne']; ring)

private lemma redRightTrapezoid_hull_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fourBricksRedRightTrapezoid a b).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ a ∧ p 0 + p 1 ≤ a + b} := by
  have hb : 0 < b := ha.trans hab
  have hconv := (isTrapezoid_fourBricksRedRightTrapezoid ha hab).isStrictlyPosConvex
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  ext p
  simp only [mem_iInter, mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.reduceAdd, fourBricksRedRightTrapezoid_zero, fourBricksRedRightTrapezoid_one,
      fourBricksRedRightTrapezoid_two, fourBricksRedRightTrapezoid_three] at h0 h1 h2 h3
    dsimp at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy0, hya, hsum⟩ i
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        fourBricksRedRightTrapezoid_zero, fourBricksRedRightTrapezoid_one,
        fourBricksRedRightTrapezoid_two, fourBricksRedRightTrapezoid_three]; dsimp; nlinarith)

private lemma fourBricks45Trapezoid_hull_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fourBricks45Trapezoid a b).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 1 ≤ a ∧ p 1 ≤ p 0 ∧ p 0 + p 1 ≤ a + b} := by
  have hsum_pos : 0 < a + b := by linarith
  have hconv := (isTrapezoid_fourBricks45Trapezoid ha hab).isStrictlyPosConvex
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  ext p
  simp only [mem_iInter, mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.reduceAdd, fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one,
      fourBricks45Trapezoid_two, fourBricks45Trapezoid_three] at h0 h1 h2 h3
    dsimp at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hya, hle, hsum⟩ i
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        fourBricks45Trapezoid_zero, fourBricks45Trapezoid_one,
        fourBricks45Trapezoid_two, fourBricks45Trapezoid_three]; dsimp; nlinarith)

/-- Moving the green `(a, a)` triangle via `fourBricksGreenMoveIso a b` maps it onto
`fourBricksGreenMovedTriangle ha b`, transforming the partition of `fourBricks45Trapezoid a b`
into a partition of the `b × a` brick `axisRect a (a + b) 0 a` of Lebesgue area `a * b`. -/
theorem fourBricksGreenTriangle_rearrangement {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let G₁ := (fourBricksGreenLeftTriangle ha).closedInterior
    let G₂ := (fourBricksGreenMovedTriangle ha b).closedInterior
    let R := (fourBricksRedRightTrapezoid a b).hull ℝ
    (∀ i : Fin 3,
      fourBricksGreenMoveIso a b ((fourBricksGreenLeftTriangle ha).points i) =
        (fourBricksGreenMovedTriangle ha b).points i) ∧
      fourBricksGreenMoveIso a b '' G₁ = G₂ ∧
      (fourBricksGreenLeftTriangle ha).volume = a ^ 2 / 2 ∧
      (fourBricksGreenMovedTriangle ha b).volume = a ^ 2 / 2 ∧
      G₁ ∪ R = (fourBricks45Trapezoid a b).hull ℝ ∧
      volume (G₁ ∩ R) = 0 ∧
      R ∪ G₂ = (axisRect a (a + b) 0 a).hull ℝ ∧
      volume (R ∩ G₂) = 0 ∧
      volume.real ((fourBricks45Trapezoid a b).hull ℝ) =
        volume.real ((axisRect a (a + b) 0 a).hull ℝ) ∧
      volume.real ((axisRect a (a + b) 0 a).hull ℝ) = a * b := by
  intro G₁ G₂ R
  have ha1 : a < a + b := by linarith [ha.trans hab]
  have hpts : ∀ i : Fin 3,
      fourBricksGreenMoveIso a b ((fourBricksGreenLeftTriangle ha).points i) =
        (fourBricksGreenMovedTriangle ha b).points i := fun i ↦ by
    rw [fourBricksGreenLeftTriangle_points, fourBricksGreenMovedTriangle_points]
    fin_cases i
    · exact r2_ext (by simp) (by simp)
    · exact r2_ext (by simp) (by simp)
    · exact r2_ext (by dsimp; simp) (by dsimp; simp)
  have himg : fourBricksGreenMoveIso a b '' G₁ = G₂ := by
    dsimp [G₁, G₂]
    rw [greenLeftTriangle_closedInterior ha, greenMovedTriangle_closedInterior ha b]
    ext q; constructor
    · rintro ⟨p, ⟨hp1, hp0, hle⟩, rfl⟩
      simp only [fourBricksGreenMoveIso_apply, mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by linarith, hp0, by linarith⟩
    · rintro ⟨hq0, hq1, hsum⟩
      refine ⟨!₂[q 1, a + b - q 0], ⟨by simp; linarith, by simpa using hq1, by simp; linarith⟩,
        r2_ext (by simp) (by simp)⟩
  have hvol1 : (fourBricksGreenLeftTriangle ha).volume = a ^ 2 / 2 := by
    refine r2_triangle_volume (by positivity) ?_
    simp only [fourBricksGreenLeftTriangle_points, stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply]; dsimp; ring
  have hvol2 : (fourBricksGreenMovedTriangle ha b).volume = a ^ 2 / 2 := by
    refine r2_triangle_volume (by positivity) ?_
    simp only [fourBricksGreenMovedTriangle_points, stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply]; dsimp; ring
  have hpart1 : G₁ ∪ R = (fourBricks45Trapezoid a b).hull ℝ := by
    dsimp [G₁, R]
    rw [greenLeftTriangle_closedInterior ha, redRightTrapezoid_hull_eq ha hab,
      fourBricks45Trapezoid_hull_eq ha hab]
    ext p; simp only [mem_union, mem_ofPred_eq]; constructor
    · rintro (⟨hp1, hp0, hle⟩ | ⟨hp0, hp1, hpa, hsum⟩)
      · exact ⟨hp1, by linarith, hle, by linarith⟩
      · exact ⟨hp1, hpa, by linarith, hsum⟩
    · rintro ⟨hp1, hpa, hle, hsum⟩
      by_cases h0 : p 0 ≤ a
      · exact Or.inl ⟨hp1, h0, hle⟩
      · exact Or.inr ⟨le_of_not_ge h0, hp1, hpa, hsum⟩
  have hn1 : volume (G₁ ∩ R) = 0 := measure_mono_null (by
    dsimp [G₁, R]; rw [greenLeftTriangle_closedInterior ha, redRightTrapezoid_hull_eq ha hab]
    rintro p ⟨⟨_, hp0, _⟩, ⟨hp0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hpart2 : R ∪ G₂ = (axisRect a (a + b) 0 a).hull ℝ := by
    dsimp [R, G₂]
    rw [redRightTrapezoid_hull_eq ha hab, greenMovedTriangle_closedInterior ha b,
      axisRect_hull_eq ha1.le ha.le]
    ext p; simp only [mem_union, mem_ofPred_eq]; constructor
    · rintro (⟨hp0, hp1, hpa, hsum⟩ | ⟨hp0, hpa, hsum⟩)
      · exact ⟨hp0, by linarith, hp1, hpa⟩
      · exact ⟨by linarith, hp0, by linarith, hpa⟩
    · rintro ⟨hp0, hp0', hp1, hpa⟩
      by_cases hsum : p 0 + p 1 ≤ a + b
      · exact Or.inl ⟨hp0, hp1, hpa, hsum⟩
      · exact Or.inr ⟨hp0', hpa, le_of_not_ge hsum⟩
  have hn2 : volume (R ∩ G₂) = 0 := measure_mono_null (by
    dsimp [R, G₂]; rw [redRightTrapezoid_hull_eq ha hab, greenMovedTriangle_closedInterior ha b]
    rintro p ⟨⟨_, _, _, hle⟩, ⟨_, _, hge⟩⟩
    change 1 * p 0 + 1 * p 1 = a + b; linarith)
    (volume_linear_eq_zero 1 1 (a + b) (Or.inl one_ne_zero))
  have hrect : volume.real ((axisRect a (a + b) 0 a).hull ℝ) = a * b := by
    rw [axisRect_measureReal_hull ha1 ha]; ring
  have htrap : volume.real ((fourBricks45Trapezoid a b).hull ℝ) = a * b :=
    (fourBricks45Trapezoid_dimensions ha hab).2.2.2.2.2
  exact ⟨hpts, himg, hvol1, hvol2, hpart1, hn1, hpart2, hn2, htrap.trans hrect.symm, hrect⟩

/-- For any transversal height `h ∈ (0, a)` (`0 < a < b`), the upper partial trapezoid
`trapezoidUpperCut (fourBricks45Trapezoid a b) (h / a)` and the upper-left corner rectangle
`axisRect 0 (b - h) h a` inside `axisRect 0 b 0 a` both have Lebesgue area `(a - h) * (b - h)`. -/
theorem fourBricks45Trapezoid_upperCut_area_eq_cornerRect {a b h : ℝ} (ha : 0 < a) (hab : a < b)
    (hh : h ∈ Set.Ioo 0 a) :
    h / a ∈ Set.Ioo (0 : ℝ) 1 ∧
      (axisRect 0 (b - h) h a).hull ℝ ⊆ (axisRect 0 b 0 a).hull ℝ ∧
      volume.real ((axisRect 0 b 0 a).hull ℝ) = a * b ∧
      volume.real ((trapezoidUpperCut (fourBricks45Trapezoid a b) (h / a)).hull ℝ) =
        (a - h) * (b - h) ∧
      volume.real ((axisRect 0 (b - h) h a).hull ℝ) = (a - h) * (b - h) := by
  have hb : 0 < b := ha.trans hab
  have ht : h / a ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hh.1 ha, (div_lt_one ha).mpr hh.2⟩
  have hbh : 0 < b - h := by linarith [hh.2]
  have hsub : (axisRect 0 (b - h) h a).hull ℝ ⊆ (axisRect 0 b 0 a).hull ℝ := by
    rw [axisRect_hull_eq hbh.le hh.2.le, axisRect_hull_eq hb.le ha.le]
    rintro p ⟨hx₀, hx₁, hy₀, hy₁⟩
    exact ⟨hx₀, by linarith [hh.1], by linarith [hh.1], hy₁⟩
  have hbig : volume.real ((axisRect 0 b 0 a).hull ℝ) = a * b := by
    rw [axisRect_measureReal_hull hb ha]; ring
  have hcorner : volume.real ((axisRect 0 (b - h) h a).hull ℝ) = (a - h) * (b - h) := by
    rw [axisRect_measureReal_hull hbh hh.2]; ring
  have hT := isTrapezoid_fourBricks45Trapezoid ha hab
  obtain ⟨hbase, htop, hH, _, _, _⟩ := fourBricks45Trapezoid_dimensions ha hab
  have hupper : volume.real ((trapezoidUpperCut (fourBricks45Trapezoid a b) (h / a)).hull ℝ) =
      (a - h) * (b - h) := by
    rw [(isTrapezoid_upperCut hT ht).measureReal_hull_eq, height_upperCut hT ht, hH]
    simp only [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidUpperCut_two,
      trapezoidUpperCut_three, ← trapezoidTransversalLength_def]
    rw [transversalLength_eq hT ht, hbase, htop]
    field_simp [ha.ne']; ring
  exact ⟨ht, hsub, hbig, hupper, hcorner⟩

/-- Algebraic equivalence between the half-area condition `(a - h) * (b - h) = a * b / 2` and the
quadratic equation `h ^ 2 - (a + b) * h + a * b / 2 = 0`. -/
theorem dividing_rectangle_quad_iff (a b h : ℝ) :
    (a - h) * (b - h) = a * b / 2 ↔ h ^ 2 - (a + b) * h + a * b / 2 = 0 := by
  constructor <;> intro heq <;> linarith

/-- Under `a ^ 2 + b ^ 2 = c ^ 2`, the quadratic `h ^ 2 - (a + b) * h + a * b / 2 = 0` factors as
`(h - (a + b - c) / 2) * (h - (a + b + c) / 2) = 0`, yielding the two algebraic roots
`(a + b - c) / 2` and `(a + b + c) / 2`. -/
theorem dividing_rectangle_roots_iff {a b c h : ℝ} (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    h ^ 2 - (a + b) * h + a * b / 2 = 0 ↔
      h = (a + b - c) / 2 ∨ h = (a + b + c) / 2 := by
  have hfac : h ^ 2 - (a + b) * h + a * b / 2 =
      (h - (a + b - c) / 2) * (h - (a + b + c) / 2) := by
    linear_combination -hpyth / 4
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Unique geometric root: for `a < b`, `0 < c`, `a ^ 2 + b ^ 2 = c ^ 2`, and `h ≤ a`, the larger
root `(a + b + c) / 2 > a` is excluded, so `(a - h) * (b - h) = a * b / 2` holds if and only if
`h = (a + b - c) / 2`. -/
theorem dividing_rectangle_unique_root_of_le {a b c h : ℝ} (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hh : h ≤ a) :
    (a - h) * (b - h) = a * b / 2 ↔ h = (a + b - c) / 2 := by
  rw [dividing_rectangle_quad_iff, dividing_rectangle_roots_iff hpyth]
  exact ⟨fun h ↦ h.elim id fun h2 ↦ absurd h2 (by linarith), Or.inl⟩

/-- Geometric bisection characterization via rectangle division: for `0 < a < b` and `h ∈ (0, a)`,
the upper partial trapezoid at height `h` has half the area `a * b / 2` if and only if
`h = (a + b - c) / 2`. -/
theorem dividing_rectangle_unique_root_mem_Ioo {a b c h : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hh : h ∈ Set.Ioo 0 a) :
    volume.real ((trapezoidUpperCut (fourBricks45Trapezoid a b) (h / a)).hull ℝ) = a * b / 2 ↔
      h = (a + b - c) / 2 := by
  rw [(fourBricks45Trapezoid_upperCut_area_eq_cornerRect ha hab hh).2.2.2.1]
  exact dividing_rectangle_unique_root_of_le hab hc hpyth hh.2.le

end GreenTriangleAndRectangle

/-! ### Section 3: Second Trapezoid Built from Two Pythagorean Triangles -/

section PythagoreanTrapezoid

/-- Second Babylonian trapezoid built by inserting the `(b - a) × b` rectangle between two
Pythagorean right triangles of legs `(a, b)`: vertices `(0, 0)`, `(a + b, 0)`, `(b, b)`,
`(a, b)`. -/
noncomputable def pythagoreanTrapezoid (a b : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[a + b, 0], !₂[b, b], !₂[a, b]]⟩

/-- Definitional expansion of `pythagoreanTrapezoid`. -/
theorem pythagoreanTrapezoid_def (a b : ℝ) :
    pythagoreanTrapezoid a b = ⟨![!₂[0, 0], !₂[a + b, 0], !₂[b, b], !₂[a, b]]⟩ := by rfl

/-- Vertex `0` of `pythagoreanTrapezoid a b` is `(0, 0)`. -/
@[simp, grind =]
theorem pythagoreanTrapezoid_zero (a b : ℝ) : pythagoreanTrapezoid a b 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `pythagoreanTrapezoid a b` is `(a + b, 0)`. -/
@[simp, grind =]
theorem pythagoreanTrapezoid_one (a b : ℝ) : pythagoreanTrapezoid a b 1 = !₂[a + b, 0] := by rfl

/-- Vertex `2` of `pythagoreanTrapezoid a b` is `(b, b)`. -/
@[simp, grind =]
theorem pythagoreanTrapezoid_two (a b : ℝ) : pythagoreanTrapezoid a b 2 = !₂[b, b] := by rfl

/-- Vertex `3` of `pythagoreanTrapezoid a b` is `(a, b)`. -/
@[simp, grind =]
theorem pythagoreanTrapezoid_three (a b : ℝ) : pythagoreanTrapezoid a b 3 = !₂[a, b] := by rfl

private lemma isTrapezoid_pythagoreanTrapezoid_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsTrapezoid stdPlaneOrientation (pythagoreanTrapezoid a b) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hsum : 0 < a + b := by linarith
  have hdiff : 0 < b - a := sub_pos.mpr hab
  rw [isTrapezoid_iff]
  simp only [pythagoreanTrapezoid_zero, pythagoreanTrapezoid_one, pythagoreanTrapezoid_two,
    pythagoreanTrapezoid_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, ?_, by nlinarith⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  nlinarith

/-- For `0 < a` and `a < b`, `pythagoreanTrapezoid a b` satisfies
`IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_pythagoreanTrapezoid {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsTrapezoid stdPlaneOrientation (pythagoreanTrapezoid a b) :=
  isTrapezoid_pythagoreanTrapezoid_of_nonneg ha.le hab

private lemma pythagoreanTrapezoid_dimensions_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 1) = a + b ∧
      dist (pythagoreanTrapezoid a b 3) (pythagoreanTrapezoid a b 2) = b - a ∧
      (isTrapezoid_pythagoreanTrapezoid_of_nonneg ha hab).height = b ∧
      dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 3) = c ∧
      dist (pythagoreanTrapezoid a b 1) (pythagoreanTrapezoid a b 2) = c ∧
      volume.real ((pythagoreanTrapezoid a b).hull ℝ) = b ^ 2 := by
  have hsum : 0 < a + b := by linarith [lt_of_le_of_lt ha hab]
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hbase : dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 1) = a + b := by
    rw [pythagoreanTrapezoid_zero, pythagoreanTrapezoid_one, dist_r2_horiz, zero_sub, abs_neg,
      abs_of_pos hsum]
  have htop : dist (pythagoreanTrapezoid a b 3) (pythagoreanTrapezoid a b 2) = b - a := by
    rw [pythagoreanTrapezoid_three, pythagoreanTrapezoid_two, dist_r2_horiz, abs_sub_comm,
      abs_of_pos hdiff]
  have hH : (isTrapezoid_pythagoreanTrapezoid_of_nonneg ha hab).height = b := by
    rw [IsTrapezoid.height_def, hbase]
    simp only [pythagoreanTrapezoid_zero, pythagoreanTrapezoid_one, pythagoreanTrapezoid_three,
      vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hsum.ne']; ring
  have hlegL : dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 3) = c := by
    rw [pythagoreanTrapezoid_zero, pythagoreanTrapezoid_three, dist_r2_vec,
      show (0 - a) ^ 2 + (0 - b) ^ 2 = c ^ 2 by linarith [hpyth], Real.sqrt_sq hc.le]
  have hlegR : dist (pythagoreanTrapezoid a b 1) (pythagoreanTrapezoid a b 2) = c := by
    rw [pythagoreanTrapezoid_one, pythagoreanTrapezoid_two, dist_r2_vec,
      show (a + b - b) ^ 2 + (0 - b) ^ 2 = c ^ 2 by linarith [hpyth], Real.sqrt_sq hc.le]
  have harea : volume.real ((pythagoreanTrapezoid a b).hull ℝ) = b ^ 2 := by
    rw [(isTrapezoid_pythagoreanTrapezoid_of_nonneg ha hab).measureReal_hull_eq, hbase, htop, hH]
    ring
  exact ⟨hbase, htop, hH, hlegL, hlegR, harea⟩

/-- Dimensions and Lebesgue area of `pythagoreanTrapezoid a b` (`0 < a < b`, `0 < c`,
`a ^ 2 + b ^ 2 = c ^ 2`): bottom base `a + b`, top base `b - a`, height `b`, both slanted legs
equal to `c`, and total Lebesgue hull area `b ^ 2`. -/
theorem pythagoreanTrapezoid_dimensions {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 1) = a + b ∧
      dist (pythagoreanTrapezoid a b 3) (pythagoreanTrapezoid a b 2) = b - a ∧
      (isTrapezoid_pythagoreanTrapezoid ha hab).height = b ∧
      dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 3) = c ∧
      dist (pythagoreanTrapezoid a b 1) (pythagoreanTrapezoid a b 2) = c ∧
      volume.real ((pythagoreanTrapezoid a b).hull ℝ) = b ^ 2 :=
  pythagoreanTrapezoid_dimensions_of_nonneg ha.le hab hc hpyth

/-- Left Pythagorean right triangle `(0, 0), (a, 0), (a, b)` inside `pythagoreanTrapezoid a b`. -/
noncomputable def pythagoreanLeftTriangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[a, 0], !₂[a, b]], three_points_affineIndependent_of_areaForm_pos (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply]; nlinarith)⟩

/-- Evaluative vertex tuple of `pythagoreanLeftTriangle`. -/
@[simp, grind =]
theorem pythagoreanLeftTriangle_points {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (pythagoreanLeftTriangle ha hb).points = ![!₂[0, 0], !₂[a, 0], !₂[a, b]] := by rfl

/-- Right Pythagorean right triangle `(b, 0), (a + b, 0), (b, b)` inside
`pythagoreanTrapezoid a b`. -/
noncomputable def pythagoreanRightTriangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[b, 0], !₂[a + b, 0], !₂[b, b]], three_points_affineIndependent_of_areaForm_pos (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply]; nlinarith)⟩

/-- Evaluative vertex tuple of `pythagoreanRightTriangle`. -/
@[simp, grind =]
theorem pythagoreanRightTriangle_points {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (pythagoreanRightTriangle ha hb).points = ![!₂[b, 0], !₂[a + b, 0], !₂[b, b]] := by rfl

/-- Right angles (`π / 2`), leg lengths `(a, b)`, hypotenuse `c`, and volume `a * b / 2` for both
`pythagoreanLeftTriangle` and `pythagoreanRightTriangle`. -/
theorem pythagoreanTriangles_geometry {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    let TL := pythagoreanLeftTriangle ha hb
    let TR := pythagoreanRightTriangle ha hb
    (∠ (TL.points 0) (TL.points 1) (TL.points 2) = Real.pi / 2 ∧
      dist (TL.points 0) (TL.points 1) = a ∧
      dist (TL.points 1) (TL.points 2) = b ∧
      dist (TL.points 0) (TL.points 2) = c ∧
      TL.volume = a * b / 2) ∧
    (∠ (TR.points 1) (TR.points 0) (TR.points 2) = Real.pi / 2 ∧
      dist (TR.points 0) (TR.points 1) = a ∧
      dist (TR.points 0) (TR.points 2) = b ∧
      dist (TR.points 1) (TR.points 2) = c ∧
      TR.volume = a * b / 2) := by
  intro TL TR
  have hangL : ∠ (TL.points 0) (TL.points 1) (TL.points 2) = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [TL, pythagoreanLeftTriangle_points, vsub_eq_sub, PiLp.sub_apply, star_trivial]
    dsimp; ring
  have hangR : ∠ (TR.points 1) (TR.points 0) (TR.points 2) = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [TR, pythagoreanRightTriangle_points, vsub_eq_sub, PiLp.sub_apply, star_trivial]
    dsimp; ring
  have hvolL : TL.volume = a * b / 2 := by
    refine r2_triangle_volume (by positivity) ?_
    simp only [TL, pythagoreanLeftTriangle_points, stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply]; dsimp; ring
  have hvolR : TR.volume = a * b / 2 := by
    refine r2_triangle_volume (by positivity) ?_
    simp only [TR, pythagoreanRightTriangle_points, stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply]; dsimp; ring
  refine ⟨⟨hangL, ?_, ?_, ?_, hvolL⟩, ⟨hangR, ?_, ?_, ?_, hvolR⟩⟩
  · simp only [TL, pythagoreanLeftTriangle_points]; dsimp
    rw [dist_r2_horiz, zero_sub, abs_neg, abs_of_pos ha]
  · simp only [TL, pythagoreanLeftTriangle_points]; dsimp
    rw [dist_r2_vert, zero_sub, abs_neg, abs_of_pos hb]
  · simp only [TL, pythagoreanLeftTriangle_points]; dsimp
    rw [dist_r2_vec, show (0 - a) ^ 2 + (0 - b) ^ 2 = c ^ 2 by linarith [hpyth],
      Real.sqrt_sq hc.le]
  · simp only [TR, pythagoreanRightTriangle_points]; dsimp
    rw [dist_r2_horiz, show b - (a + b) = -a by ring, abs_neg, abs_of_pos ha]
  · simp only [TR, pythagoreanRightTriangle_points]; dsimp
    rw [dist_r2_vert, zero_sub, abs_neg, abs_of_pos hb]
  · simp only [TR, pythagoreanRightTriangle_points]; dsimp
    rw [dist_r2_vec, show (a + b - b) ^ 2 + (0 - b) ^ 2 = c ^ 2 by linarith [hpyth],
      Real.sqrt_sq hc.le]

private lemma pythagoreanLeftTriangle_closedInterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (pythagoreanLeftTriangle ha hb).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 0 ≤ a ∧ a * p 1 ≤ b * p 0} := by
  refine triangle_closedInterior_eq_set ?_ ?_ ?_
  · convert ((convex_halfplane 0 (-1) 0).inter ((convex_halfplane 1 0 a).inter
      (convex_halfplane (-b) a 0))) using 1
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; constructor <;>
      intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        pythagoreanLeftTriangle_points, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; nlinarith⟩
  · rintro p ⟨hp1, hp0, hle⟩
    refine ⟨![1 - p 0 / a, p 0 / a - p 1 / b, p 1 / b], fun i ↦ ?_,
      by rw [Fin.sum_univ_three]; dsimp; ring, ?_⟩
    · fin_cases i <;> dsimp
      · rw [sub_nonneg, div_le_one ha]; exact hp0
      · rw [sub_nonneg, div_le_div_iff₀ hb ha]; linarith
      · exact div_nonneg hp1 hb.le
    · refine r2_ext ?_ ?_ <;>
        (simp only [pythagoreanLeftTriangle_points, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
         dsimp; field_simp [ha.ne', hb.ne']; ring)

private lemma pythagoreanRightTriangle_closedInterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (pythagoreanRightTriangle ha hb).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ b ≤ p 0 ∧ b * p 0 + a * p 1 ≤ b * (a + b)} := by
  refine triangle_closedInterior_eq_set ?_ ?_ ?_
  · convert ((convex_halfplane 0 (-1) 0).inter ((convex_halfplane (-1) 0 (-b)).inter
      (convex_halfplane b a (b * (a + b))))) using 1
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; constructor <;>
      intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        pythagoreanRightTriangle_points, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; nlinarith⟩
  · rintro p ⟨hp1, hp0, hle⟩
    refine ⟨![1 - (p 0 - b) / a - p 1 / b, (p 0 - b) / a, p 1 / b], fun i ↦ ?_,
      by rw [Fin.sum_univ_three]; dsimp; ring, ?_⟩
    · fin_cases i <;> dsimp
      · rw [sub_sub, sub_nonneg, div_add_div _ _ ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
        nlinarith
      · exact div_nonneg (sub_nonneg.mpr hp0) ha.le
      · exact div_nonneg hp1 hb.le
    · refine r2_ext ?_ ?_ <;>
        (simp only [pythagoreanRightTriangle_points, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
         dsimp; field_simp [ha.ne', hb.ne']; ring)

private lemma pythagoreanTrapezoid_hull_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (pythagoreanTrapezoid a b).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) |
        0 ≤ p 1 ∧ p 1 ≤ b ∧ a * p 1 ≤ b * p 0 ∧ b * p 0 + a * p 1 ≤ b * (a + b)} := by
  have hb : 0 < b := ha.trans hab
  have hsum : 0 < a + b := by linarith
  have hconv := (isTrapezoid_pythagoreanTrapezoid ha hab).isStrictlyPosConvex
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  ext p
  simp only [mem_iInter, mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.reduceAdd, pythagoreanTrapezoid_zero, pythagoreanTrapezoid_one,
      pythagoreanTrapezoid_two, pythagoreanTrapezoid_three] at h0 h1 h2 h3
    dsimp at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hyb, hleft, hright⟩ i
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        pythagoreanTrapezoid_zero, pythagoreanTrapezoid_one, pythagoreanTrapezoid_two,
        pythagoreanTrapezoid_three]; dsimp; nlinarith)

/-- Three-piece Lebesgue hull partition of `pythagoreanTrapezoid a b` (`0 < a < b`) into
`pythagoreanLeftTriangle`, the central `(b - a) × b` rectangle `axisRect a b 0 b`, and
`pythagoreanRightTriangle`, with pairwise Lebesgue-null intersections and areas summing to
`a * b / 2 + (b - a) * b + a * b / 2 = b ^ 2`. -/
theorem pythagoreanTrapezoid_partition {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let hb := ha.trans hab
    let L := (pythagoreanLeftTriangle ha hb).closedInterior
    let M := (axisRect a b 0 b).hull ℝ
    let R := (pythagoreanRightTriangle ha hb).closedInterior
    L ∪ M ∪ R = (pythagoreanTrapezoid a b).hull ℝ ∧
      (volume (L ∩ M) = 0 ∧ volume (M ∩ R) = 0 ∧ volume (L ∩ R) = 0) ∧
      volume.real ((pythagoreanTrapezoid a b).hull ℝ) =
        (pythagoreanLeftTriangle ha hb).volume + volume.real M +
          (pythagoreanRightTriangle ha hb).volume ∧
      volume.real M = (b - a) * b ∧
      a * b / 2 + (b - a) * b + a * b / 2 = b ^ 2 := by
  intro hb L M R
  have hL := pythagoreanLeftTriangle_closedInterior ha hb
  have hM := axisRect_hull_eq hab.le hb.le
  have hR := pythagoreanRightTriangle_closedInterior ha hb
  have hT := pythagoreanTrapezoid_hull_eq ha hab
  have hpart : L ∪ M ∪ R = (pythagoreanTrapezoid a b).hull ℝ := by
    dsimp [L, M, R]; rw [hL, hM, hR, hT]
    ext p; simp only [mem_union, mem_ofPred_eq]; constructor
    · rintro ((⟨hy0, hx, hleft⟩ | ⟨hxa, hxb, hy0, hyb⟩) | ⟨hy0, hxb, hright⟩)
      · exact ⟨hy0, by nlinarith, hleft, by nlinarith⟩
      · exact ⟨hy0, hyb, by nlinarith, by nlinarith⟩
      · exact ⟨hy0, by nlinarith, by nlinarith, hright⟩
    · rintro ⟨hy0, hyb, hleft, hright⟩
      by_cases hxa : p 0 ≤ a
      · exact Or.inl (Or.inl ⟨hy0, hxa, hleft⟩)
      · by_cases hxb : p 0 ≤ b
        · exact Or.inl (Or.inr ⟨le_of_not_ge hxa, hxb, hy0, hyb⟩)
        · exact Or.inr ⟨hy0, le_of_not_ge hxb, hright⟩
  have hnLM : volume (L ∩ M) = 0 := measure_mono_null (by
    dsimp [L, M]; rw [hL, hM]; rintro p ⟨⟨_, hxa, _⟩, ⟨hxa', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hnMR : volume (M ∩ R) = 0 := measure_mono_null (by
    dsimp [M, R]; rw [hM, hR]; rintro p ⟨⟨_, hxb, _, _⟩, ⟨_, hxb', _⟩⟩
    change 1 * p 0 + 0 * p 1 = b; linarith) (volume_linear_eq_zero 1 0 b (Or.inl one_ne_zero))
  have hnLR : volume (L ∩ R) = 0 := by
    have hem : L ∩ R = ∅ := by
      dsimp [L, R]; rw [hL, hR]
      ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hxa, _⟩, ⟨_, hxb, _⟩⟩; linarith
    rw [hem, measure_empty]
  have hcL : IsCompact L := (pythagoreanLeftTriangle ha hb).isCompact_closedInterior
  have hcM : IsCompact M := (axisRect a b 0 b).isCompact_hull
  have hcR : IsCompact R := (pythagoreanRightTriangle ha hb).isCompact_closedInterior
  have hvol_sum : volume.real ((pythagoreanTrapezoid a b).hull ℝ) =
      (pythagoreanLeftTriangle ha hb).volume + volume.real M +
        (pythagoreanRightTriangle ha hb).volume := by
    rw [← hpart,
      measureReal_union_null_inter (hcL.union hcM) hcR (by
        simp only [union_inter_distrib_right, measure_union_null_iff]; exact ⟨hnLR, hnMR⟩),
      measureReal_union_null_inter hcL hcM hnLM,
      ← (pythagoreanLeftTriangle ha hb).volume_eq_volume_real_closedInterior
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)),
      ← (pythagoreanRightTriangle ha hb).volume_eq_volume_real_closedInterior
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))]
  have hM_area : volume.real M = (b - a) * b := by
    dsimp [M]; rw [axisRect_measureReal_hull hab hb]; ring
  exact ⟨hpart, ⟨hnLM, hnMR, hnLR⟩, hvol_sum, hM_area, by ring⟩

/-- Bisection of `pythagoreanTrapezoid a b` (`0 < a < b`, `0 < c`, `a ^ 2 + b ^ 2 = c ^ 2`):
at `t₀ = (a + b - c) / (2 * a) ∈ (0, 1)`, the transversal connects
`((a + b - c) / 2, b * (a + b - c) / (2 * a))` to
`((a + b + c) / 2, b * (a + b - c) / (2 * a))`, has length `c`, and divides the trapezoid into
two sub-trapezoids of equal Lebesgue area `b ^ 2 / 2`. -/
theorem pythagoreanTrapezoid_bisection {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    let t₀ := (a + b - c) / (2 * a)
    t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      AffineMap.lineMap (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 3) t₀ =
        !₂[(a + b - c) / 2, b * (a + b - c) / (2 * a)] ∧
      AffineMap.lineMap (pythagoreanTrapezoid a b 1) (pythagoreanTrapezoid a b 2) t₀ =
        !₂[(a + b + c) / 2, b * (a + b - c) / (2 * a)] ∧
      trapezoidTransversalLength (pythagoreanTrapezoid a b) t₀ = c ∧
      volume.real ((trapezoidLowerCut (pythagoreanTrapezoid a b) t₀).hull ℝ) = b ^ 2 / 2 ∧
      volume.real ((trapezoidUpperCut (pythagoreanTrapezoid a b) t₀).hull ℝ) = b ^ 2 / 2 := by
  intro t₀
  have hT := isTrapezoid_pythagoreanTrapezoid ha hab
  obtain ⟨hbase, htop, _, _, _, htot⟩ := pythagoreanTrapezoid_dimensions ha hab hc hpyth
  obtain ⟨_, _, _, _, ht₀⟩ := pythagorean_param_bounds ha hab hc hpyth
  have hendL : AffineMap.lineMap (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 3) t₀ =
      !₂[(a + b - c) / 2, b * (a + b - c) / (2 * a)] := by
    simp only [pythagoreanTrapezoid_zero, pythagoreanTrapezoid_three, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, t₀]
    refine r2_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero]; field_simp [ha.ne']; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [ha.ne']; ring
  have hendR : AffineMap.lineMap (pythagoreanTrapezoid a b 1) (pythagoreanTrapezoid a b 2) t₀ =
      !₂[(a + b + c) / 2, b * (a + b - c) / (2 * a)] := by
    simp only [pythagoreanTrapezoid_one, pythagoreanTrapezoid_two, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, t₀]
    refine r2_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero]; field_simp [ha.ne']; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [ha.ne']; ring
  have hlen : trapezoidTransversalLength (pythagoreanTrapezoid a b) t₀ = c := by
    rw [transversalLength_eq hT ht₀, hbase, htop]
    field_simp [t₀, ha.ne']; ring
  have hac : dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 1) ≠
      dist (pythagoreanTrapezoid a b 3) (pythagoreanTrapezoid a b 2) := by
    rw [hbase, htop]; linarith
  have hbis : volume.real ((trapezoidLowerCut (pythagoreanTrapezoid a b) t₀).hull ℝ) =
      volume.real ((trapezoidUpperCut (pythagoreanTrapezoid a b) t₀).hull ℝ) := by
    rw [hT.bisects_hull_iff_sq_add_sq_eq_two_mul_sq hac ht₀, hbase, htop, hlen]
    linear_combination add_sq_add_sub_sq_eq a b + 2 * hpyth
  have hsum := measureReal_lowerCut_add_upperCut hT ht₀
  rw [htot] at hsum
  exact ⟨ht₀, hendL, hendR, hlen, by linarith, by linarith⟩

/-- Radical specialization of `pythagoreanTrapezoid_bisection` to `c = √(a ^ 2 + b ^ 2)`. -/
theorem pythagoreanTrapezoid_bisection_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let c := Real.sqrt (a ^ 2 + b ^ 2)
    let t₀ := (a + b - c) / (2 * a)
    t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      trapezoidTransversalLength (pythagoreanTrapezoid a b) t₀ = c ∧
      volume.real ((trapezoidLowerCut (pythagoreanTrapezoid a b) t₀).hull ℝ) = b ^ 2 / 2 ∧
      volume.real ((trapezoidUpperCut (pythagoreanTrapezoid a b) t₀).hull ℝ) = b ^ 2 / 2 := by
  obtain ⟨ht₀, _, _, hlen, hl, hu⟩ :=
    pythagoreanTrapezoid_bisection ha hab (by positivity) (Real.sq_sqrt (by positivity)).symm
  exact ⟨ht₀, hlen, hl, hu⟩

/-- Comparison of the two Four Bricks trapezoids (`0 < a < b`, `0 < c`, `a ^ 2 + b ^ 2 = c ^ 2`):
`fourBricks45Trapezoid a b` and `pythagoreanTrapezoid a b` are distinct polygons with distinct
heights (`a ≠ b`) and distinct Lebesgue areas (`a * b ≠ b ^ 2`), yet share the exact same parallel
bases (`a + b` and `b - a`) and the same bisecting transversal length `c`. -/
theorem fourBricks_two_distinct_trapezoids {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    let t₀ := (a + b - c) / (2 * a)
    fourBricks45Trapezoid a b ≠ pythagoreanTrapezoid a b ∧
      (isTrapezoid_fourBricks45Trapezoid ha hab).height ≠
        (isTrapezoid_pythagoreanTrapezoid ha hab).height ∧
      volume.real ((fourBricks45Trapezoid a b).hull ℝ) ≠
        volume.real ((pythagoreanTrapezoid a b).hull ℝ) ∧
      dist (fourBricks45Trapezoid a b 0) (fourBricks45Trapezoid a b 1) =
        dist (pythagoreanTrapezoid a b 0) (pythagoreanTrapezoid a b 1) ∧
      dist (fourBricks45Trapezoid a b 3) (fourBricks45Trapezoid a b 2) =
        dist (pythagoreanTrapezoid a b 3) (pythagoreanTrapezoid a b 2) ∧
      trapezoidTransversalLength (fourBricks45Trapezoid a b) t₀ = c ∧
      trapezoidTransversalLength (pythagoreanTrapezoid a b) t₀ = c := by
  intro t₀
  have hb : 0 < b := ha.trans hab
  obtain ⟨hb1, ht1, hH1, _, _, ha1⟩ := fourBricks45Trapezoid_dimensions ha hab
  obtain ⟨hb2, ht2, hH2, _, _, ha2⟩ := pythagoreanTrapezoid_dimensions ha hab hc hpyth
  have hne_poly : fourBricks45Trapezoid a b ≠ pythagoreanTrapezoid a b := fun heq ↦ hab.ne <| by
    have hv : (fourBricks45Trapezoid a b 3) 1 = (pythagoreanTrapezoid a b 3) 1 := by rw [heq]
    simpa only [fourBricks45Trapezoid_three, pythagoreanTrapezoid_three, Matrix.cons_val_one,
      Matrix.cons_val_zero] using hv
  exact ⟨hne_poly, by rw [hH1, hH2]; exact hab.ne, by rw [ha1, ha2]; intro h; nlinarith,
    hb1.trans hb2.symm, ht1.trans ht2.symm,
    (fourBricks45Trapezoid_bisection ha hab hc hpyth).2.1,
    (pythagoreanTrapezoid_bisection ha hab hc hpyth).2.2.2.1⟩

/-- Concrete `(3, 4, 5)` specialization: at `t₀ = 1 / 3`, `pythagoreanTrapezoid 3 4` has
transversal endpoints `(1, 4 / 3)` and `(6, 4 / 3)`, transversal length `5`, and partial areas
`8`, while `fourBricks45Trapezoid 3 4` has transversal endpoints `(1, 1)` and `(6, 1)`,
transversal length `5`, and partial areas `6`. -/
theorem pythagoreanTrapezoid_three_four_five :
    ((3 : ℝ) + 4 - 5) / (2 * 3) = 1 / 3 ∧
      AffineMap.lineMap (pythagoreanTrapezoid (3 : ℝ) 4 0)
        (pythagoreanTrapezoid (3 : ℝ) 4 3) (1 / 3 : ℝ) =
        (!₂[1, 4 / 3] : EuclideanSpace ℝ (Fin 2)) ∧
      AffineMap.lineMap (pythagoreanTrapezoid (3 : ℝ) 4 1)
        (pythagoreanTrapezoid (3 : ℝ) 4 2) (1 / 3 : ℝ) =
        (!₂[6, 4 / 3] : EuclideanSpace ℝ (Fin 2)) ∧
      trapezoidTransversalLength (pythagoreanTrapezoid (3 : ℝ) 4) (1 / 3 : ℝ) = 5 ∧
      volume.real ((trapezoidLowerCut (pythagoreanTrapezoid (3 : ℝ) 4) (1 / 3 : ℝ)).hull ℝ) = 8 ∧
      volume.real ((trapezoidUpperCut (pythagoreanTrapezoid (3 : ℝ) 4) (1 / 3 : ℝ)).hull ℝ) = 8 ∧
      AffineMap.lineMap (fourBricks45Trapezoid (3 : ℝ) 4 0)
        (fourBricks45Trapezoid (3 : ℝ) 4 3) (1 / 3 : ℝ) =
        (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∧
      AffineMap.lineMap (fourBricks45Trapezoid (3 : ℝ) 4 1)
        (fourBricks45Trapezoid (3 : ℝ) 4 2) (1 / 3 : ℝ) =
        (!₂[6, 1] : EuclideanSpace ℝ (Fin 2)) ∧
      trapezoidTransversalLength (fourBricks45Trapezoid (3 : ℝ) 4) (1 / 3 : ℝ) = 5 ∧
      volume.real ((trapezoidLowerCut (fourBricks45Trapezoid (3 : ℝ) 4) (1 / 3 : ℝ)).hull ℝ) = 6 ∧
      volume.real ((trapezoidUpperCut (fourBricks45Trapezoid (3 : ℝ) 4) (1 / 3 : ℝ)).hull ℝ) =
        6 := by
  have ht0 : ((3 : ℝ) + 4 - 5) / (2 * 3) = (1 / 3 : ℝ) := by norm_num
  obtain ⟨_, hpL, hpR, hplen, hplow, hpup⟩ :=
    pythagoreanTrapezoid_bisection (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 5) (by norm_num : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2)
  obtain ⟨_, h45len, h45low, h45up, _⟩ :=
    fourBricks45Trapezoid_bisection (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 5) (by norm_num : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2)
  obtain ⟨hcL, hcR⟩ := fourBricks45Trapezoid_corner_incidence (by norm_num : (3 : ℝ) ≠ 0)
    (b := 4) (c := 5)
  change AffineMap.lineMap _ _ (((3 : ℝ) + 4 - 5) / (2 * 3)) = _ at hpL hpR
  change trapezoidTransversalLength _ (((3 : ℝ) + 4 - 5) / (2 * 3)) = 5 at hplen h45len
  change volume.real ((trapezoidLowerCut _ (((3 : ℝ) + 4 - 5) / (2 * 3))).hull ℝ) = _
    at hplow h45low
  change volume.real ((trapezoidUpperCut _ (((3 : ℝ) + 4 - 5) / (2 * 3))).hull ℝ) = _
    at hpup h45up
  rw [ht0] at hpL hpR hplen hplow hpup h45len h45low h45up hcL hcR
  refine ⟨ht0, ?_, ?_, hplen, by linarith, by linarith, ?_, ?_, h45len, by linarith, by linarith⟩
  · rw [hpL]; exact r2_ext (by norm_num) (by norm_num)
  · rw [hpR]; exact r2_ext (by norm_num) (by norm_num)
  · rw [hcL, turnedInnerSquare_zero]; exact r2_ext (by norm_num) (by norm_num)
  · rw [hcR, turnedInnerSquare_one]; exact r2_ext (by norm_num) (by norm_num)

/-- General integer bridge: every natural-number Pythagorean triple `(x, y, z)` with `x < y`
gives a genuine Euclidean trapezoid `pythagoreanTrapezoid (x : ℝ) (y : ℝ)` with parallel bases
`x + y` and `y - x`, slanted legs `z`, and a bisecting parallel transversal of length `z`,
realizing `IsBabylonianTriple (x + y) z (y - x)`. -/
theorem pythagoreanTrapezoid_of_natTriple {x y z : ℕ} (h : IsNatPythagoreanTriple x y z)
    (hxy : x < y) :
    IsTrapezoid stdPlaneOrientation (pythagoreanTrapezoid (x : ℝ) (y : ℝ)) ∧
      dist (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 0)
        (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 1) = ((x + y : ℕ) : ℝ) ∧
      dist (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 3)
        (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 2) = ((y - x : ℕ) : ℝ) ∧
      dist (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 0)
        (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 3) = (z : ℝ) ∧
      dist (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 1)
        (pythagoreanTrapezoid (x : ℝ) (y : ℝ) 2) = (z : ℝ) ∧
      (∃ t ∈ Set.Ioo (0 : ℝ) 1,
        trapezoidTransversalLength (pythagoreanTrapezoid (x : ℝ) (y : ℝ)) t = (z : ℝ) ∧
        volume.real ((trapezoidLowerCut (pythagoreanTrapezoid (x : ℝ) (y : ℝ)) t).hull ℝ) =
          volume.real ((trapezoidUpperCut (pythagoreanTrapezoid (x : ℝ) (y : ℝ)) t).hull ℝ)) ∧
      IsBabylonianTriple (x + y) z (y - x) := by
  have hy_pos : 0 < y := Nat.zero_lt_of_lt hxy
  have hz_pos : 0 < z := by
    have hz2 : 0 < z ^ 2 := by rw [← h.eq]; nlinarith
    exact Nat.pos_of_ne_zero fun hz0 ↦ by simp [hz0] at hz2
  have hxyR : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  have hpythR : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = (z : ℝ) ^ 2 := by exact_mod_cast h.eq
  have hT := isTrapezoid_pythagoreanTrapezoid_of_nonneg (Nat.cast_nonneg x) hxyR
  obtain ⟨hbase, htop, hH, hlegL, hlegR, _⟩ :=
    pythagoreanTrapezoid_dimensions_of_nonneg (Nat.cast_nonneg x) hxyR hzR hpythR
  have hbab : IsBabylonianTriple (x + y) z (y - x) := by
    rw [add_comm]; exact isBabylonianTriple_of_natPythagoreanTriple h hxy.le
  refine ⟨hT, by simpa [Nat.cast_add] using hbase,
    by simpa [Nat.cast_sub hxy.le] using htop, hlegL, hlegR, ?_, hbab⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · have hyz : (y : ℝ) = (z : ℝ) := by
      have hyz_nat : y ^ 2 = z ^ 2 := by simpa using h.eq
      exact_mod_cast (by nlinarith : y = z)
    have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨1 / 2, ht, ?_, ?_⟩
    · rw [transversalLength_eq hT ht, hbase, htop, Nat.cast_zero, zero_add, sub_zero, ← hyz]
      ring
    · rw [(isTrapezoid_lowerCut hT ht).measureReal_hull_eq,
        (isTrapezoid_upperCut hT ht).measureReal_hull_eq,
        height_lowerCut hT ht, height_upperCut hT ht, hH]
      simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_two,
        trapezoidLowerCut_three, trapezoidUpperCut_zero, trapezoidUpperCut_one,
        trapezoidUpperCut_two, trapezoidUpperCut_three, ← trapezoidTransversalLength_def]
      rw [hbase, htop]; ring
  · have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    obtain ⟨ht₀, _, _, hlen, hl, hu⟩ := pythagoreanTrapezoid_bisection hxR hxyR hzR hpythR
    exact ⟨((x : ℝ) + y - z) / (2 * x), ht₀, hlen, hl.trans hu.symm⟩

end PythagoreanTrapezoid

end Papers.arxiv_2608_29659
