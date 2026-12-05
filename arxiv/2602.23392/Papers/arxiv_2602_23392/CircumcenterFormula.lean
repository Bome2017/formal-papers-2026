module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "The sad life
   of lattice triangles", arXiv:2602.23392, https://arxiv.org/abs/2602.23392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Euclidean.BarycentricLine
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Pick
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Lattice Triangles, Classical Centers, and the Complex Circumcenter Formula

Foundational definitions, center-integrality relations, and complex/Cartesian circumcenter
formulas for planar lattice triangles:

- **Planar integer lattice and lattice triangles**: `IsLatticePoint` and `IsLatticeTriangle` on
  `EuclideanSpace ℝ (Fin 2)` and `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, connecting
  to `AlgebraicGeometry.intToEuclidean 2` and `Polygon.IsLatticePolygon`, together with lattice
  translations `translateTriangle`, positive-integer dilations `dilateTriangle`, and the
  origin-anchored constructor `originLatticeTriangle`.
- **Centroid, orthocenter, and Euler line relations**: modulo-$3$ characterization of lattice
  centroids (`centroid_isLatticePoint_iff`), Euler line relation $H = 3G - 2F$, and integrality
  of the orthocenter whenever the circumcenter of a lattice triangle is a lattice point
  (`orthocenter_isLatticePoint_of_circumcenter`).
- **Complex and Cartesian circumcenter formulas**: identification of the circumcenter of a
  non-degenerate triangle $(O, v_1, v_2)$ with the complex quotient
  $F = v_1 v_2 (\overline{v_2} - \overline{v_1}) / (v_1 \overline{v_2} - \overline{v_1} v_2)$
  (`complexCircumcenter_eq_circumcenter`), its cleared-denominator Gaussian-integer and Cartesian
  expansions, and Cartesian coordinate formulas.

## Main declarations

- `Papers.«arxiv-2602.23392».IsLatticePoint`, `Papers.«arxiv-2602.23392».IsLatticeTriangle`,
  `Papers.«arxiv-2602.23392».originLatticeTriangle`,
  `Papers.«arxiv-2602.23392».translateTriangle`,
  `Papers.«arxiv-2602.23392».dilateTriangle`
- `Papers.«arxiv-2602.23392».centroid_isLatticePoint_iff`,
  `Papers.«arxiv-2602.23392».orthocenter_isLatticePoint_of_circumcenter`
- `Papers.«arxiv-2602.23392».complexCircumcenter_eq_circumcenter`,
  `Papers.«arxiv-2602.23392».complexCircumcenter_num_eq`,
  `Papers.«arxiv-2602.23392».circumcenter_eq_cartesian`
-/

@[expose] public section

open AlgebraicGeometry EuclideanGeometry
open scoped ComplexConjugate EuclideanGeometry

namespace Papers.arxiv_2602_23392

/-! ### Planar Integer Lattice Points and Lattice Triangles -/

/-- A point `p : EuclideanSpace ℝ (Fin 2)` is an integer lattice point if it lies in the range
of `AlgebraicGeometry.intToEuclidean 2`. -/
def IsLatticePoint (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ∈ Set.range (intToEuclidean 2)

/-- Definitional unfolding of `IsLatticePoint`. -/
theorem isLatticePoint_def (p : EuclideanSpace ℝ (Fin 2)) :
    IsLatticePoint p = (p ∈ Set.range (intToEuclidean 2)) := rfl

/-- Membership characterization of `IsLatticePoint`. -/
@[simp, grind =] theorem isLatticePoint_iff (p : EuclideanSpace ℝ (Fin 2)) :
    IsLatticePoint p ↔ ∃ z : Fin 2 → ℤ, intToEuclidean 2 z = p := Iff.rfl

/-- Every embedded integer vector `intToEuclidean 2 z` is a lattice point. -/
theorem isLatticePoint_intToEuclidean (z : Fin 2 → ℤ) :
    IsLatticePoint (intToEuclidean 2 z) := ⟨z, rfl⟩

/-- Coordinate characterization of `IsLatticePoint p` via integer coordinates `(x, y) : ℤ × ℤ`. -/
theorem isLatticePoint_iff_exists_int (p : EuclideanSpace ℝ (Fin 2)) :
    IsLatticePoint p ↔ ∃ x y : ℤ, p 0 = (x : ℝ) ∧ p 1 = (y : ℝ) := by
  rw [isLatticePoint_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z 0, z 1, ?_, ?_⟩, fun ⟨x, y, hx, hy⟩ ↦ ⟨![x, y], ?_⟩⟩
  · rw [← hz, intToEuclidean_apply]
  · rw [← hz, intToEuclidean_apply]
  · ext i; fin_cases i <;> simp [hx, hy]

/-- Gaussian-integer characterization of `IsLatticePoint p` via `planeToComplexL2`. -/
theorem isLatticePoint_iff_exists_gaussianInt (p : EuclideanSpace ℝ (Fin 2)) :
    IsLatticePoint p ↔ ∃ w : GaussianInt, planeToComplexL2 p = (w : ℂ) := by
  rw [isLatticePoint_iff_exists_int]
  refine ⟨fun ⟨x, y, hx, hy⟩ ↦ ⟨⟨x, y⟩, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w.re, w.im, ?_, ?_⟩⟩
  · rw [planeToComplexL2_apply, hx, hy, GaussianInt.toComplex_def₂]
  · rw [← planeToComplexL2_re, hw, GaussianInt.intCast_re]
  · rw [← planeToComplexL2_im, hw, GaussianInt.intCast_im]

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is a lattice point. -/
theorem isLatticePoint_zero :
    IsLatticePoint (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨0, map_zero (intToEuclidean 2)⟩

/-- Lattice points are closed under addition. -/
theorem IsLatticePoint.add {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsLatticePoint p) (hq : IsLatticePoint q) : IsLatticePoint (p + q) := by
  rcases hp with ⟨u, rfl⟩; rcases hq with ⟨v, rfl⟩
  exact ⟨u + v, map_add (intToEuclidean 2) u v⟩

/-- Lattice points are closed under negation. -/
theorem IsLatticePoint.neg {p : EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePoint p) :
    IsLatticePoint (-p) := by
  rcases hp with ⟨u, rfl⟩
  exact ⟨-u, map_neg (intToEuclidean 2) u⟩

/-- Lattice points are closed under subtraction. -/
theorem IsLatticePoint.sub {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsLatticePoint p) (hq : IsLatticePoint q) : IsLatticePoint (p - q) := by
  rcases hp with ⟨u, rfl⟩; rcases hq with ⟨v, rfl⟩
  exact ⟨u - v, map_sub (intToEuclidean 2) u v⟩

/-- Lattice points are closed under integer scalar multiplication. -/
theorem IsLatticePoint.zsmul {p : EuclideanSpace ℝ (Fin 2)} (k : ℤ) (hp : IsLatticePoint p) :
    IsLatticePoint (k • p) := by
  rcases hp with ⟨u, rfl⟩
  exact ⟨k • u, map_zsmul (intToEuclidean 2) k u⟩

/-- Lattice points are closed under natural-number scalar multiplication. -/
theorem IsLatticePoint.nsmul {p : EuclideanSpace ℝ (Fin 2)} (k : ℕ) (hp : IsLatticePoint p) :
    IsLatticePoint (k • p) := by
  simpa only [natCast_zsmul] using hp.zsmul (k : ℤ)

/-- If a coordinate of `p` is not an integer, then `p` is not a lattice point. -/
theorem not_isLatticePoint_of_coord_ne_int {p : EuclideanSpace ℝ (Fin 2)} (j : Fin 2)
    (h : ∀ z : ℤ, p j ≠ (z : ℝ)) : ¬ IsLatticePoint p := by
  rintro ⟨u, rfl⟩
  exact h (u j) rfl

/-- A planar Euclidean triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` is a
**lattice triangle** if all three of its vertices are integer lattice points. -/
def IsLatticeTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i : Fin 3, IsLatticePoint (T.points i)

/-- Definitional unfolding of `IsLatticeTriangle`. -/
theorem isLatticeTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsLatticeTriangle T = (∀ i : Fin 3, IsLatticePoint (T.points i)) := rfl

/-- Vertexwise characterization of `IsLatticeTriangle`. -/
@[simp, grind =] theorem isLatticeTriangle_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsLatticeTriangle T ↔ ∀ i : Fin 3, IsLatticePoint (T.points i) := Iff.rfl

/-- `IsLatticeTriangle T` holds if and only if `T.toPolygon.IsLatticePolygon` holds. -/
theorem isLatticeTriangle_iff_isLatticePolygon
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsLatticeTriangle T ↔ T.toPolygon.IsLatticePolygon := by
  rw [isLatticeTriangle_iff, Polygon.isLatticePolygon_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h i; exact ⟨z, hz.symm⟩
  · obtain ⟨z, hz⟩ := h i; exact ⟨z, hz.symm⟩

/-- Non-zero determinant ensures `(0, 0)`, `(x₁, y₁)`, and `(x₂, y₂)` are affinely independent. -/
theorem affineIndependent_originLattice (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    AffineIndependent ℝ
      ![intToEuclidean 2 ![0, 0], intToEuclidean 2 ![x₁, y₁], intToEuclidean 2 ![x₂, y₂]] := by
  rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
  simp only [vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
  change ((intToEuclidean 2 ![x₁, y₁] 0 - intToEuclidean 2 ![0, 0] 0) *
      (intToEuclidean 2 ![x₂, y₂] 1 - intToEuclidean 2 ![0, 0] 1) -
    (intToEuclidean 2 ![x₁, y₁] 1 - intToEuclidean 2 ![0, 0] 1) *
      (intToEuclidean 2 ![x₂, y₂] 0 - intToEuclidean 2 ![0, 0] 0)) ≠ 0
  simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
    sub_zero]
  rw [mul_comm (y₁ : ℝ) x₂]
  exact_mod_cast hdet

/-- Construct a non-degenerate planar lattice triangle with vertices `(0, 0)`, `(x₁, y₁)`, and
`(x₂, y₂)` from integers satisfying `x₁ * y₂ - x₂ * y₁ ≠ 0`. -/
noncomputable def originLatticeTriangle (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![intToEuclidean 2 ![0, 0], intToEuclidean 2 ![x₁, y₁], intToEuclidean 2 ![x₂, y₂]],
    affineIndependent_originLattice x₁ y₁ x₂ y₂ hdet⟩

/-- Vertex evaluation of `originLatticeTriangle x₁ y₁ x₂ y₂ hdet`. -/
@[simp, grind =] theorem originLatticeTriangle_points (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) (i : Fin 3) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).points i =
      ![intToEuclidean 2 ![0, 0], intToEuclidean 2 ![x₁, y₁], intToEuclidean 2 ![x₂, y₂]] i :=
  rfl

/-- Zeroth vertex of `originLatticeTriangle x₁ y₁ x₂ y₂ hdet` is `0`. -/
@[grind =] theorem originLatticeTriangle_point_zero (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).points 0 = 0 := by
  rw [originLatticeTriangle_points]
  ext i; fin_cases i <;> simp

/-- First vertex of `originLatticeTriangle x₁ y₁ x₂ y₂ hdet` is `intToEuclidean 2 ![x₁, y₁]`. -/
@[simp, grind =] theorem originLatticeTriangle_point_one (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).points 1 = intToEuclidean 2 ![x₁, y₁] := by
  rw [originLatticeTriangle_points]; rfl

/-- Second vertex of `originLatticeTriangle x₁ y₁ x₂ y₂ hdet` is `intToEuclidean 2 ![x₂, y₂]`. -/
@[grind =] theorem originLatticeTriangle_point_two (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).points 2 = intToEuclidean 2 ![x₂, y₂] := by
  rw [originLatticeTriangle_points]; rfl

/-- Every `originLatticeTriangle` is a lattice triangle. -/
theorem isLatticeTriangle_originLatticeTriangle (x₁ y₁ x₂ y₂ : ℤ)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    IsLatticeTriangle (originLatticeTriangle x₁ y₁ x₂ y₂ hdet) := by
  intro i; fin_cases i <;> simp

/-- Area of a planar triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` in terms of
its vertex coordinates. -/
theorem volume_eq_half_abs_det (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.volume =
      |(T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0)| / 2 := by
  rw [← T.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
    Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_three]
  simp only [finRotate_apply, Fin.isValue]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), div_eq_inv_mul]
  congr 2
  change ((T.points 0 0 * T.points 1 1 - T.points 0 1 * T.points 1 0) +
    (T.points 1 0 * T.points 2 1 - T.points 1 1 * T.points 2 0) +
    (T.points 2 0 * T.points 0 1 - T.points 2 1 * T.points 0 0)) =
    (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
      (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0)
  ring

/-- Area of `originLatticeTriangle x₁ y₁ x₂ y₂ hdet` equals `|x₁ * y₂ - x₂ * y₁| / 2`. -/
theorem volume_originLatticeTriangle (x₁ y₁ x₂ y₂ : ℤ) (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).volume = |(x₁ * y₂ - x₂ * y₁ : ℤ)| / 2 := by
  rw [volume_eq_half_abs_det]
  simp only [originLatticeTriangle_point_zero, originLatticeTriangle_point_one,
    originLatticeTriangle_point_two, PiLp.zero_apply, sub_zero, intToEuclidean_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm (y₁ : ℝ) x₂]
  norm_cast

/-- Translate a planar triangle `T` by a vector `v : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def translateTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  T.map (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v).toAffineIsometry.toAffineMap
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v).toAffineIsometry.injective

/-- Definitional unfolding of `translateTriangle`. -/
theorem translateTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    translateTriangle T v =
      T.map
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v).toAffineIsometry.toAffineMap
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v).toAffineIsometry.injective :=
  rfl

/-- Vertex evaluation of `translateTriangle T v`. -/
@[simp, grind =] theorem translateTriangle_points
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    (translateTriangle T v).points i = v + T.points i := rfl

/-- Circumcenter of `translateTriangle T v` is `v + T.circumcenter`. -/
@[simp, grind =] theorem translateTriangle_circumcenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    (translateTriangle T v).circumcenter = v + T.circumcenter := by
  rw [translateTriangle_def, Affine.Simplex.circumcenter_map]; rfl

/-- Centroid of `translateTriangle T v` is `v + T.centroid`. -/
@[grind =] theorem translateTriangle_centroid
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    (translateTriangle T v).centroid = v + T.centroid := by
  rw [translateTriangle_def, Affine.Simplex.centroid_map]; rfl

/-- Orthocenter of `translateTriangle T v` is `v + T.orthocenter`. -/
@[simp, grind =] theorem translateTriangle_orthocenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    (translateTriangle T v).orthocenter = v + T.orthocenter := by
  rw [translateTriangle_def, Affine.Triangle.orthocenter_eq_mongePoint,
    Affine.Simplex.mongePoint_map, ← Affine.Triangle.orthocenter_eq_mongePoint]
  rfl

/-- Circumradius of `translateTriangle T v` equals `T.circumradius`. -/
@[simp, grind =] theorem translateTriangle_circumradius
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    (translateTriangle T v).circumradius = T.circumradius := by
  rw [translateTriangle_def, Affine.Simplex.circumradius_map]

/-- Area of `translateTriangle T v` equals `T.volume`. -/
@[simp, grind =] theorem translateTriangle_volume
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    (translateTriangle T v).volume = T.volume := by
  rw [volume_eq_half_abs_det, volume_eq_half_abs_det]
  simp only [translateTriangle_points, PiLp.add_apply, add_sub_add_left_eq_sub]

/-- Translating a lattice triangle by a lattice vector produces a lattice triangle. -/
theorem isLatticeTriangle_translateTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsLatticePoint v) :
    IsLatticeTriangle (translateTriangle T v) := fun i ↦ hv.add (hT i)

/-- Dilate a planar triangle `T` by a nonzero real scalar `c : ℝ`. -/
noncomputable def dilateTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {c : ℝ} (hc : c ≠ 0) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  T.map (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) c hc).toAffineEquiv.toAffineMap
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) c hc).toAffineEquiv.injective

/-- Definitional unfolding of `dilateTriangle`. -/
theorem dilateTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {c : ℝ} (hc : c ≠ 0) :
    dilateTriangle T hc =
      T.map (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) c hc).toAffineEquiv.toAffineMap
        (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) c hc).toAffineEquiv.injective := rfl

/-- Vertex evaluation of `dilateTriangle T hc`. -/
@[simp, grind =] theorem dilateTriangle_points
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : c ≠ 0) (i : Fin 3) :
    (dilateTriangle T hc).points i = c • T.points i := rfl

/-- Dilating a lattice triangle by a nonzero integer produces a lattice triangle. -/
theorem isLatticeTriangle_dilateTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T)
    {k : ℤ} (hk : (k : ℝ) ≠ 0) :
    IsLatticeTriangle (dilateTriangle T hk) := fun i ↦ by
  simpa only [dilateTriangle_points, ← Int.cast_smul_eq_zsmul ℝ k] using (hT i).zsmul k

/-- Circumcenter of `dilateTriangle T hc` is `c • T.circumcenter`. -/
@[simp, grind =] theorem dilateTriangle_circumcenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : c ≠ 0) :
    (dilateTriangle T hc).circumcenter = c • T.circumcenter := by
  have hspan : affineSpan ℝ (Set.range (dilateTriangle T hc).points) = ⊤ :=
    ((dilateTriangle T hc).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
      (by simp)
  symm
  refine (dilateTriangle T hc).eq_circumcenter_of_dist_eq (r := |c| * T.circumradius)
    (hspan ▸ AffineSubspace.mem_top ℝ _ _) fun i ↦ ?_
  rw [dilateTriangle_points, dist_smul₀, Real.norm_eq_abs, T.dist_circumcenter_eq_circumradius]

/-- Centroid of `dilateTriangle T hc` is `c • T.centroid`. -/
@[grind =] theorem dilateTriangle_centroid
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : c ≠ 0) :
    (dilateTriangle T hc).centroid = c • T.centroid := by
  rw [dilateTriangle_def]
  exact Affine.Simplex.centroid_map T
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) c hc).toAffineEquiv.toAffineMap
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) c hc).toAffineEquiv.injective

/-! ### Centroid, Orthocenter, and Euler Line Relations -/

/-- Three times the centroid of a triangle equals the sum of its three vertices:
`3 • T.centroid = T.points 0 + T.points 1 + T.points 2`. -/
theorem three_smul_centroid_eq_sum (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (3 : ℝ) • T.centroid = T.points 0 + T.points 1 + T.points 2 := by
  have h := baryPoint_vsub_right (T.points 0) (T.points 1) (T.points 2)
    (0 : EuclideanSpace ℝ (Fin 2)) (u := 1) (v := 1) (w := 1) (by norm_num)
  rw [baryPoint_triangle_one_one_one] at h
  simp only [vsub_eq_sub, sub_zero] at h
  rw [h]
  module

/-- For any lattice triangle `T`, `3 • T.centroid` is a lattice point. -/
theorem three_smul_centroid_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T) :
    IsLatticePoint ((3 : ℝ) • T.centroid) := by
  rw [three_smul_centroid_eq_sum]
  exact ((hT 0).add (hT 1)).add (hT 2)

/-- Euler-line identity for the orthocenter:
`T.orthocenter = 3 • T.centroid - 2 • T.circumcenter`. -/
theorem orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.orthocenter = (3 : ℝ) • T.centroid - (2 : ℝ) • T.circumcenter := by
  have h := orthocenter_vsub_circumcenter T
  simp only [vsub_eq_sub] at h
  have h' : T.orthocenter = (3 : ℝ) • (T.centroid - T.circumcenter) + T.circumcenter :=
    eq_add_of_sub_eq h
  rw [h']
  module

/-- Orthocenter of `dilateTriangle T hc` is `c • T.orthocenter`. -/
@[simp, grind =] theorem dilateTriangle_orthocenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : c ≠ 0) :
    (dilateTriangle T hc).orthocenter = c • T.orthocenter := by
  rw [orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter,
    orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter,
    dilateTriangle_centroid, dilateTriangle_circumcenter]
  module

/-- Coordinate formula for the centroid of a planar triangle. -/
theorem centroid_coord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : Fin 2) :
    T.centroid j = (T.points 0 j + T.points 1 j + T.points 2 j) / 3 := by
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) (three_smul_centroid_eq_sum T)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h
  linarith

/-- For a lattice triangle with integer vertices `(x₀, y₀)`, `(x₁, y₁)`, `(x₂, y₂)`,
the centroid is a lattice point if and only if `3` divides both `x₀ + x₁ + x₂` and
`y₀ + y₁ + y₂`. -/
theorem centroid_isLatticePoint_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (z₀ z₁ z₂ : Fin 2 → ℤ)
    (h₀ : T.points 0 = intToEuclidean 2 z₀)
    (h₁ : T.points 1 = intToEuclidean 2 z₁)
    (h₂ : T.points 2 = intToEuclidean 2 z₂) :
    IsLatticePoint T.centroid ↔
      (3 : ℤ) ∣ z₀ 0 + z₁ 0 + z₂ 0 ∧ (3 : ℤ) ∣ z₀ 1 + z₁ 1 + z₂ 1 := by
  rw [isLatticePoint_iff_exists_int]
  simp only [centroid_coord, h₀, h₁, h₂, intToEuclidean_apply]
  constructor
  · rintro ⟨cx, cy, hcx, hcy⟩
    have hcx' : (z₀ 0 + z₁ 0 + z₂ 0 : ℤ) = 3 * cx := by
      exact_mod_cast (by linarith : ((z₀ 0 : ℝ) + (z₁ 0 : ℝ) + (z₂ 0 : ℝ)) = 3 * (cx : ℝ))
    have hcy' : (z₀ 1 + z₁ 1 + z₂ 1 : ℤ) = 3 * cy := by
      exact_mod_cast (by linarith : ((z₀ 1 : ℝ) + (z₁ 1 : ℝ) + (z₂ 1 : ℝ)) = 3 * (cy : ℝ))
    exact ⟨⟨cx, hcx'⟩, ⟨cy, hcy'⟩⟩
  · rintro ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩
    refine ⟨cx, cy, ?_, ?_⟩
    · have hcxR : (z₀ 0 : ℝ) + (z₁ 0 : ℝ) + (z₂ 0 : ℝ) = 3 * (cx : ℝ) := by exact_mod_cast hcx
      linarith
    · have hcyR : (z₀ 1 : ℝ) + (z₁ 1 : ℝ) + (z₂ 1 : ℝ) = 3 * (cy : ℝ) := by exact_mod_cast hcy
      linarith

/-- Modulo-$3$ characterization of lattice centroids: for a triangle `T` with integer vertex
coordinates `(x i, y i)`, `T.centroid` is a lattice point if and only if
`x 0 + x 1 + x 2 ≡ 0 (mod 3)` and `y 0 + y 1 + y 2 ≡ 0 (mod 3)`. -/
theorem centroid_isLatticePoint_iff_zmod_three
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x y : Fin 3 → ℤ)
    (hx : ∀ i : Fin 3, T.points i 0 = (x i : ℝ))
    (hy : ∀ i : Fin 3, T.points i 1 = (y i : ℝ)) :
    IsLatticePoint T.centroid ↔
      ((x 0 + x 1 + x 2 : ℤ) : ZMod 3) = 0 ∧ ((y 0 + y 1 + y 2 : ℤ) : ZMod 3) = 0 := by
  have hp : ∀ i : Fin 3, T.points i = intToEuclidean 2 ![x i, y i] := fun i ↦ by
    ext j; fin_cases j <;> simp [hx i, hy i]
  rw [centroid_isLatticePoint_iff T ![x 0, y 0] ![x 1, y 1] ![x 2, y 2] (hp 0) (hp 1) (hp 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- If the circumcenter of a lattice triangle `T` is a lattice point, then its orthocenter
`T.orthocenter` is also a lattice point (since `H = 3G - 2F` and `3G = v₀ + v₁ + v₂`). -/
theorem orthocenter_isLatticePoint_of_circumcenter
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hF : IsLatticePoint T.circumcenter) :
    IsLatticePoint T.orthocenter := by
  rw [orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter]
  have h2F : IsLatticePoint ((2 : ℝ) • T.circumcenter) := by
    have h := hF.zsmul 2
    rwa [← Int.cast_smul_eq_zsmul ℝ (2 : ℤ), Int.cast_ofNat] at h
  exact (three_smul_centroid_isLatticePoint hT).sub h2F

/-! ### Complex and Cartesian Circumcenter Formulas -/

/-- Complex denominator identity `v₁ * conj v₂ - conj v₁ * v₂ = 2 * I * (x₂ * y₁ - x₁ * y₂)`. -/
theorem complex_mul_star_sub_star_mul_eq (v₁ v₂ : ℂ) :
    v₁ * star v₂ - star v₁ * v₂ =
      2 * Complex.I * ((v₂.re : ℂ) * v₁.im - v₁.re * v₂.im) := by
  apply Complex.ext
  · simp [Complex.conj_re, Complex.conj_im]
  · simp [Complex.conj_re, Complex.conj_im]; ring

/-- Norm of `v₁ * conj v₂ - conj v₁ * v₂` equals `2 * |x₁ * y₂ - x₂ * y₁|`. -/
theorem norm_complex_mul_star_sub_star_mul_eq (v₁ v₂ : ℂ) :
    ‖v₁ * star v₂ - star v₁ * v₂‖ = 2 * |v₁.re * v₂.im - v₂.re * v₁.im| := by
  rw [complex_mul_star_sub_star_mul_eq, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- Non-vanishing of `v₁ * conj v₂ - conj v₁ * v₂` for a non-degenerate triangle with vertex
`0` at the origin. -/
theorem complexCircumcenter_denom_ne_zero
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : T.points 0 = 0) :
    planeToComplexL2 (T.points 1) * star (planeToComplexL2 (T.points 2)) -
      star (planeToComplexL2 (T.points 1)) * planeToComplexL2 (T.points 2) ≠ 0 := by
  have hdet : T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1 ≠ 0 := by
    have hind := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
      (T.points 0) (T.points 1) (T.points 2)).mpr
      (by convert T.independent; ext i; fin_cases i <;> rfl)
    simp only [h0, vsub_eq_sub, sub_zero, stdPlaneOrientation_areaForm_apply] at hind
    exact fun h ↦ hind (by linear_combination h)
  intro hzero
  have hnorm := congrArg norm hzero
  rw [norm_complex_mul_star_sub_star_mul_eq, norm_zero, planeToComplexL2_re, planeToComplexL2_im,
    planeToComplexL2_re, planeToComplexL2_im] at hnorm
  have habs : |T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1| = 0 := by linarith
  exact hdet (abs_eq_zero.mp habs)

/-- Difference vector from `v₁` to the complex circumcenter quotient:
`v₁ * v₂ * (conj v₂ - conj v₁) / (v₁ * conj v₂ - conj v₁ * v₂) - v₁ =
  v₁ * conj v₂ * (v₂ - v₁) / (v₁ * conj v₂ - conj v₁ * v₂)`. -/
theorem complexCircumcenter_sub_left {v₁ v₂ : ℂ}
    (hD : v₁ * star v₂ - star v₁ * v₂ ≠ 0) :
    v₁ * v₂ * (star v₂ - star v₁) / (v₁ * star v₂ - star v₁ * v₂) - v₁ =
      v₁ * star v₂ * (v₂ - v₁) / (v₁ * star v₂ - star v₁ * v₂) := by
  calc v₁ * v₂ * (star v₂ - star v₁) / (v₁ * star v₂ - star v₁ * v₂) - v₁
      = v₁ * v₂ * (star v₂ - star v₁) / (v₁ * star v₂ - star v₁ * v₂) -
          v₁ * (v₁ * star v₂ - star v₁ * v₂) / (v₁ * star v₂ - star v₁ * v₂) := by
        rw [mul_div_cancel_right₀ v₁ hD]
    _ = (v₁ * v₂ * (star v₂ - star v₁) - v₁ * (v₁ * star v₂ - star v₁ * v₂)) /
          (v₁ * star v₂ - star v₁ * v₂) := (sub_div _ _ _).symm
    _ = v₁ * star v₂ * (v₂ - v₁) / (v₁ * star v₂ - star v₁ * v₂) := by
        congr 1; ring

/-- Difference vector from `v₂` to the complex circumcenter quotient:
`v₁ * v₂ * (conj v₂ - conj v₁) / (v₁ * conj v₂ - conj v₁ * v₂) - v₂ =
  v₂ * conj v₁ * (v₂ - v₁) / (v₁ * conj v₂ - conj v₁ * v₂)`. -/
theorem complexCircumcenter_sub_right {v₁ v₂ : ℂ}
    (hD : v₁ * star v₂ - star v₁ * v₂ ≠ 0) :
    v₁ * v₂ * (star v₂ - star v₁) / (v₁ * star v₂ - star v₁ * v₂) - v₂ =
      v₂ * star v₁ * (v₂ - v₁) / (v₁ * star v₂ - star v₁ * v₂) := by
  calc v₁ * v₂ * (star v₂ - star v₁) / (v₁ * star v₂ - star v₁ * v₂) - v₂
      = v₁ * v₂ * (star v₂ - star v₁) / (v₁ * star v₂ - star v₁ * v₂) -
          v₂ * (v₁ * star v₂ - star v₁ * v₂) / (v₁ * star v₂ - star v₁ * v₂) := by
        rw [mul_div_cancel_right₀ v₂ hD]
    _ = (v₁ * v₂ * (star v₂ - star v₁) - v₂ * (v₁ * star v₂ - star v₁ * v₂)) /
          (v₁ * star v₂ - star v₁ * v₂) := (sub_div _ _ _).symm
    _ = v₂ * star v₁ * (v₂ - v₁) / (v₁ * star v₂ - star v₁ * v₂) := by
        congr 1; ring

/-- Complex circumcenter formula: for any planar triangle `T` with `T.points 0 = 0`, letting
`v₁ = planeToComplexL2 (T.points 1)` and `v₂ = planeToComplexL2 (T.points 2)`, the complex
coordinate of `T.circumcenter` is
`v₁ * v₂ * (conj v₂ - conj v₁) / (v₁ * conj v₂ - conj v₁ * v₂)`. -/
theorem complexCircumcenter_eq_circumcenter
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : T.points 0 = 0) :
    planeToComplexL2 T.circumcenter =
      planeToComplexL2 (T.points 1) * planeToComplexL2 (T.points 2) *
        (star (planeToComplexL2 (T.points 2)) - star (planeToComplexL2 (T.points 1))) /
        (planeToComplexL2 (T.points 1) * star (planeToComplexL2 (T.points 2)) -
          star (planeToComplexL2 (T.points 1)) * planeToComplexL2 (T.points 2)) := by
  set v₁ : ℂ := planeToComplexL2 (T.points 1)
  set v₂ : ℂ := planeToComplexL2 (T.points 2)
  set D : ℂ := v₁ * star v₂ - star v₁ * v₂
  have hD : D ≠ 0 := complexCircumcenter_denom_ne_zero h0
  set F : ℂ := v₁ * v₂ * (star v₂ - star v₁) / D
  set pF : EuclideanSpace ℝ (Fin 2) := planeToComplexL2.symm F
  have hpF_span : pF ∈ affineSpan ℝ (Set.range T.points) := by
    have htop : affineSpan ℝ (Set.range T.points) = ⊤ :=
      (T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    exact htop ▸ AffineSubspace.mem_top ℝ _ pF
  have hdist0 : dist (T.points 0) pF = ‖F‖ := by
    rw [h0, dist_comm, dist_zero_right, ← planeToComplexL2.norm_map]
    simp [pF]
  have hdist1 : dist (T.points 1) pF = ‖F‖ := by
    rw [dist_comm, ← planeToComplexL2.isometry.dist_eq]
    simp only [pF, LinearIsometryEquiv.apply_symm_apply, Complex.dist_eq]
    rw [complexCircumcenter_sub_left hD, norm_div, norm_mul, norm_mul, norm_star,
      show ‖v₂ - v₁‖ = ‖star v₂ - star v₁‖ from by rw [← star_sub, norm_star]]
    simp only [F, D, norm_div, norm_mul]
  have hdist2 : dist (T.points 2) pF = ‖F‖ := by
    rw [dist_comm, ← planeToComplexL2.isometry.dist_eq]
    simp only [pF, LinearIsometryEquiv.apply_symm_apply, Complex.dist_eq]
    rw [complexCircumcenter_sub_right hD, norm_div, norm_mul, norm_mul, norm_star,
      show ‖v₂ - v₁‖ = ‖star v₂ - star v₁‖ from by rw [← star_sub, norm_star]]
    simp only [F, D, norm_div, norm_mul]
    rw [mul_comm ‖v₂‖ ‖v₁‖]
  have heq : pF = T.circumcenter := T.eq_circumcenter_of_dist_eq hpF_span fun i ↦ by
    fin_cases i
    · exact hdist0
    · exact hdist1
    · exact hdist2
  rw [← heq]
  simp [pF]

/-- Cleared-denominator complex circumcenter equation: for `T.points 0 = 0`,
`2 * I * (x₂ * y₁ - x₁ * y₂) * planeToComplexL2 T.circumcenter = v₁ * v₂ * (conj v₂ - conj v₁)`. -/
theorem two_mul_I_mul_det_mul_circumcenter_eq
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : T.points 0 = 0) :
    2 * Complex.I *
        ((T.points 2 0 : ℂ) * T.points 1 1 - T.points 1 0 * T.points 2 1) *
        planeToComplexL2 T.circumcenter =
      planeToComplexL2 (T.points 1) * planeToComplexL2 (T.points 2) *
        (star (planeToComplexL2 (T.points 2)) - star (planeToComplexL2 (T.points 1))) := by
  have hD := complexCircumcenter_denom_ne_zero h0
  have hF := complexCircumcenter_eq_circumcenter h0
  have hden := complex_mul_star_sub_star_mul_eq
    (planeToComplexL2 (T.points 1)) (planeToComplexL2 (T.points 2))
  simp only [planeToComplexL2_re, planeToComplexL2_im] at hden
  rw [← hden, hF, mul_div_cancel₀ _ hD]

/-- Cartesian numerator expansion:
`v₁ * v₂ * (conj v₂ - conj v₁) = (x₂² + y₂²) * v₁ - (x₁² + y₁²) * v₂`. -/
theorem complexCircumcenter_num_eq (v₁ v₂ : ℂ) :
    v₁ * v₂ * (star v₂ - star v₁) =
      ((v₂.re ^ 2 + v₂.im ^ 2 : ℝ) : ℂ) * v₁ -
        ((v₁.re ^ 2 + v₁.im ^ 2 : ℝ) : ℂ) * v₂ := by
  apply Complex.ext
  · simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Explicit Cartesian coordinates of the circumcenter of a planar triangle `T` with
`T.points 0 = 0`, `T.points 1 = (x₁, y₁)`, `T.points 2 = (x₂, y₂)`:
`2 * (x₁ * y₂ - x₂ * y₁) * F.0 = (x₁² + y₁²) * y₂ - (x₂² + y₂²) * y₁` and
`2 * (x₁ * y₂ - x₂ * y₁) * F.1 = (x₂² + y₂²) * x₁ - (x₁² + y₁²) * x₂`. -/
theorem two_mul_det_mul_circumcenter_coords
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : T.points 0 = 0) :
    (2 * (T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1) * T.circumcenter 0 =
      (T.points 1 0 ^ 2 + T.points 1 1 ^ 2) * T.points 2 1 -
        (T.points 2 0 ^ 2 + T.points 2 1 ^ 2) * T.points 1 1) ∧
    (2 * (T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1) * T.circumcenter 1 =
      (T.points 2 0 ^ 2 + T.points 2 1 ^ 2) * T.points 1 0 -
        (T.points 1 0 ^ 2 + T.points 1 1 ^ 2) * T.points 2 0) := by
  have heq := two_mul_I_mul_det_mul_circumcenter_eq h0
  rw [complexCircumcenter_num_eq] at heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, planeToComplexL2_re, planeToComplexL2_im] at hre him
  exact ⟨by linarith, by linarith⟩

/-- Vector form of the cleared-denominator Cartesian circumcenter equation for a planar triangle `T`
with `T.points 0 = 0`, `T.points 1 = (x₁, y₁)`, and `T.points 2 = (x₂, y₂)`:
`2 * (x₁ * y₂ - x₂ * y₁) • F = (x₁² + y₁²) • !₂[y₂, -x₂] + (x₂² + y₂²) • !₂[-y₁, x₁]`. -/
theorem two_mul_det_mul_circumcenter_vec
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : T.points 0 = 0) :
    (2 * (T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1)) • T.circumcenter =
      (T.points 1 0 ^ 2 + T.points 1 1 ^ 2) • !₂[T.points 2 1, -T.points 2 0] +
        (T.points 2 0 ^ 2 + T.points 2 1 ^ 2) • !₂[-T.points 1 1, T.points 1 0] := by
  obtain ⟨hc0, hc1⟩ := two_mul_det_mul_circumcenter_coords h0
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero]
    linarith
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-- Explicit Cartesian division formula for `T.circumcenter` when `T.points 0 = 0`. -/
theorem circumcenter_eq_cartesian
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : T.points 0 = 0) :
    T.circumcenter 0 =
      ((T.points 1 0 ^ 2 + T.points 1 1 ^ 2) * T.points 2 1 -
        (T.points 2 0 ^ 2 + T.points 2 1 ^ 2) * T.points 1 1) /
        (2 * (T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1)) ∧
    T.circumcenter 1 =
      ((T.points 2 0 ^ 2 + T.points 2 1 ^ 2) * T.points 1 0 -
        (T.points 1 0 ^ 2 + T.points 1 1 ^ 2) * T.points 2 0) /
        (2 * (T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1)) := by
  have hD : 2 * (T.points 1 0 * T.points 2 1 - T.points 2 0 * T.points 1 1) ≠ 0 := by
    have hD_c := complexCircumcenter_denom_ne_zero h0
    rw [complex_mul_star_sub_star_mul_eq] at hD_c
    intro hzero
    apply hD_c
    simp only [planeToComplexL2_re, planeToComplexL2_im]
    have hzero' : (T.points 2 0 : ℂ) * T.points 1 1 - T.points 1 0 * T.points 2 1 = 0 := by
      exact_mod_cast (by linarith : T.points 2 0 * T.points 1 1 - T.points 1 0 * T.points 2 1 = 0)
    rw [hzero', mul_zero]
  obtain ⟨hc0, hc1⟩ := two_mul_det_mul_circumcenter_coords h0
  exact ⟨eq_div_of_mul_eq hD (by linarith), eq_div_of_mul_eq hD (by linarith)⟩

/-- Helper for verifying the circumcenter and squared circumradius of a planar triangle `T`
from equal squared distances to its three vertices. -/
theorem circumcenter_eq_of_dist_sq_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (r2 : ℝ) (hr2 : 0 ≤ r2)
    (hdist : ∀ i : Fin 3, dist (T.points i) c ^ 2 = r2) :
    T.circumcenter = c ∧ T.circumradius ^ 2 = r2 := by
  have hspan : affineSpan ℝ (Set.range T.points) = ⊤ :=
    (T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hc_span : c ∈ affineSpan ℝ (Set.range T.points) := hspan ▸ AffineSubspace.mem_top ℝ _ c
  have hdist' : ∀ i : Fin 3, dist (T.points i) c = √r2 := fun i ↦ by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg r2), Real.sq_sqrt hr2, hdist i]
  have hc_eq : c = T.circumcenter := T.eq_circumcenter_of_dist_eq hc_span hdist'
  have hr_eq : √r2 = T.circumradius := T.eq_circumradius_of_dist_eq hc_span hdist'
  refine ⟨hc_eq.symm, ?_⟩
  rw [← hr_eq, Real.sq_sqrt hr2]

/-! ### Rationality of Classical Centers and Common-Denominator Dilations -/

/-- Every coordinate of the centroid of a lattice triangle is rational. -/
theorem centroid_coords_rat_of_isLatticeTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T) (j : Fin 2) :
    ∃ q : ℚ, T.centroid j = (q : ℝ) := by
  obtain ⟨z₀, hz₀⟩ := hT 0
  obtain ⟨z₁, hz₁⟩ := hT 1
  obtain ⟨z₂, hz₂⟩ := hT 2
  refine ⟨((z₀ j + z₁ j + z₂ j : ℤ) : ℚ) / 3, ?_⟩
  rw [centroid_coord, ← hz₀, ← hz₁, ← hz₂]
  simp only [intToEuclidean_apply]
  push_cast
  ring

/-- Every coordinate of the circumcenter of a lattice triangle is rational. -/
theorem circumcenter_coords_rat_of_isLatticeTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T) (j : Fin 2) :
    ∃ q : ℚ, T.circumcenter j = (q : ℝ) := by
  let T₀ := translateTriangle T (-T.points 0)
  have hT₀_0 : T₀.points 0 = 0 := neg_add_cancel (T.points 0)
  have hT₀_lat : IsLatticeTriangle T₀ := isLatticeTriangle_translateTriangle hT (hT 0).neg
  obtain ⟨z₀, hz₀⟩ := hT 0
  obtain ⟨z₁, hz₁⟩ := hT₀_lat 1
  obtain ⟨z₂, hz₂⟩ := hT₀_lat 2
  obtain ⟨hc0, hc1⟩ := circumcenter_eq_cartesian hT₀_0
  have hT_eq : T.circumcenter = T.points 0 + T₀.circumcenter := by
    simp only [T₀, translateTriangle_circumcenter, add_neg_cancel_left]
  fin_cases j
  · simp only [Fin.zero_eta]
    refine ⟨(z₀ 0 : ℚ) +
        (((z₁ 0 ^ 2 + z₁ 1 ^ 2) * z₂ 1 - (z₂ 0 ^ 2 + z₂ 1 ^ 2) * z₁ 1 : ℤ) : ℚ) /
          ((2 * (z₁ 0 * z₂ 1 - z₂ 0 * z₁ 1) : ℤ) : ℚ), ?_⟩
    rw [hT_eq, PiLp.add_apply, hc0, ← hz₀, ← hz₁, ← hz₂]
    simp only [intToEuclidean_apply]
    push_cast
    ring
  · simp only [Fin.mk_one]
    refine ⟨(z₀ 1 : ℚ) +
        (((z₂ 0 ^ 2 + z₂ 1 ^ 2) * z₁ 0 - (z₁ 0 ^ 2 + z₁ 1 ^ 2) * z₂ 0 : ℤ) : ℚ) /
          ((2 * (z₁ 0 * z₂ 1 - z₂ 0 * z₁ 1) : ℤ) : ℚ), ?_⟩
    rw [hT_eq, PiLp.add_apply, hc1, ← hz₀, ← hz₁, ← hz₂]
    simp only [intToEuclidean_apply]
    push_cast
    ring

/-- Every coordinate of the orthocenter of a lattice triangle is rational. -/
theorem orthocenter_coords_rat_of_isLatticeTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T) (j : Fin 2) :
    ∃ q : ℚ, T.orthocenter j = (q : ℝ) := by
  obtain ⟨qG, hqG⟩ := centroid_coords_rat_of_isLatticeTriangle hT j
  obtain ⟨qF, hqF⟩ := circumcenter_coords_rat_of_isLatticeTriangle hT j
  refine ⟨3 * qG - 2 * qF, ?_⟩
  rw [orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hqG, hqF]
  push_cast
  ring

/-- Every lattice triangle `T` admits a positive integer dilation `k > 0` for which the
circumcenter, centroid, and orthocenter of `dilateTriangle T k` are all integer lattice points. -/
theorem exists_pos_nat_dilate_centers_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T) :
    ∃ (k : ℕ) (hk : 0 < k),
      IsLatticePoint (dilateTriangle T (Nat.cast_ne_zero.mpr hk.ne')).circumcenter ∧
      IsLatticePoint (dilateTriangle T (Nat.cast_ne_zero.mpr hk.ne')).centroid ∧
      IsLatticePoint (dilateTriangle T (Nat.cast_ne_zero.mpr hk.ne')).orthocenter := by
  obtain ⟨q₀, hq₀⟩ := circumcenter_coords_rat_of_isLatticeTriangle hT 0
  obtain ⟨q₁, hq₁⟩ := circumcenter_coords_rat_of_isLatticeTriangle hT 1
  let k : ℕ := 3 * q₀.den * q₁.den
  have hk : 0 < k := by positivity
  let hc : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hF : IsLatticePoint (dilateTriangle T hc).circumcenter := by
    rw [isLatticePoint_iff_exists_int]
    refine ⟨3 * (q₁.den : ℤ) * q₀.num, 3 * (q₀.den : ℤ) * q₁.num, ?_, ?_⟩
    · rw [dilateTriangle_circumcenter, PiLp.smul_apply, smul_eq_mul, hq₀]
      have hmul0 : (q₀.den : ℝ) * (q₀ : ℝ) = (q₀.num : ℝ) := by exact_mod_cast q₀.den_mul_eq_num
      have hk_cast : (k : ℝ) = 3 * (q₁.den : ℝ) * (q₀.den : ℝ) := by
        simp only [k, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hk_cast, mul_assoc, hmul0]
      push_cast
      ring
    · rw [dilateTriangle_circumcenter, PiLp.smul_apply, smul_eq_mul, hq₁]
      have hmul1 : (q₁.den : ℝ) * (q₁ : ℝ) = (q₁.num : ℝ) := by exact_mod_cast q₁.den_mul_eq_num
      have hk_cast : (k : ℝ) = 3 * (q₀.den : ℝ) * (q₁.den : ℝ) := by
        simp only [k, Nat.cast_mul, Nat.cast_ofNat]
      rw [hk_cast, mul_assoc, hmul1]
      push_cast
      ring
  have hG : IsLatticePoint (dilateTriangle T hc).centroid := by
    have hG3 : IsLatticePoint ((q₀.den * q₁.den) • ((3 : ℝ) • T.centroid)) :=
      (three_smul_centroid_isLatticePoint hT).nsmul (q₀.den * q₁.den)
    have heq : (dilateTriangle T hc).centroid = (q₀.den * q₁.den) • ((3 : ℝ) • T.centroid) := by
      rw [dilateTriangle_centroid, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      simp only [k, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [heq]
  have hT_dil : IsLatticeTriangle (dilateTriangle T hc) :=
    isLatticeTriangle_dilateTriangle hT (k := (k : ℤ)) (by exact_mod_cast hc)
  exact ⟨k, hk, hF, hG, orthocenter_isLatticePoint_of_circumcenter hT_dil hF⟩

end Papers.arxiv_2602_23392
