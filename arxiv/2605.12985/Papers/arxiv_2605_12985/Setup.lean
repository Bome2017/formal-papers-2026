module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommy Murphy, Kevin Tran, "An optimization
   problem for triangles", arXiv:2605.12985, https://arxiv.org/abs/2605.12985. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12985/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Geometric Setup and Adapted Coordinates for Planar Triangles

This module provides the foundational Euclidean planar geometry, triangle classification, and
adapted coordinate system used in the formalization of Tommy Murphy and Kevin Tran,
*An optimization problem for triangles* (`arXiv:2605.12985`).

## Main declarations

* `Plane`: the Euclidean plane $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`).
* `triangleHull`, `triangleSide`, `triangleOpenSide`, `triDistProd`: the closed triangle hull,
  closed and open edges, and vertex-distance product $\varphi(p) = |pA||pB||pC|$.
* `angle_pos_of_triangle`, `angle_lt_pi_of_triangle`, `IsAcuteTriangle`, `IsRightTriangle`,
  `IsObtuseTriangle`, `triangle_angle_trichotomy`: strict interior angle bounds, angle
  predicates on `Affine.Triangle ℝ Plane`, trichotomy, and uniqueness of non-acute vertices.
* `adaptedScale`, `adaptedEquiv`, `adaptedHomeomorph`, `adaptedA`, `adaptedB`, `coordPhiSq`,
  `coordPhi`: adapted affine/topological coordinate charts placing a chosen side along $[0, 1]$
  and the opposite vertex at $(a, b)$ with $b > 0$, transporting distances, `triDistProd`, hull,
  interior, frontier, angle conditions, and local extrema.

## Source correspondence

* Initial setup and rescaling invariance (`arXiv:2605.12985`, Section 2): `triangleHull`,
  `triangleSide`, `triangleOpenSide`, `triDistProd`, `adaptedScale`, `adaptedEquiv`,
  `adaptedA`, `adaptedB`, `adaptedB_pos`, `dist_adaptedEquiv`, `coordPhiSq`, `coordPhi`,
  `triDistProd_adaptedEquiv`.
* Triangle classification and adapted-coordinate angle characterizations:
  `IsAcuteTriangle`, `IsRightTriangle`, `IsObtuseTriangle`, `triangle_angle_trichotomy`,
  `angle_at_i_lt_pi_div_two_iff`, `angle_at_j_lt_pi_div_two_iff`, `angle_at_k_lt_pi_div_two_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped EuclideanGeometry RealInnerProductSpace Convex

namespace Papers.arxiv_2605_12985

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

/-! ### Euclidean plane, triangle hull, edges, and distance product -/

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section TriangleProps

variable (t : Affine.Triangle ℝ Plane)

/-- The closed triangle spanned by `t` as the convex hull of its three vertices. -/
@[expose] def triangleHull : Set Plane := convexHull ℝ (Set.range t.points)

theorem triangleHull_def : triangleHull t = convexHull ℝ (Set.range t.points) := rfl

/-- Every vertex of `t` belongs to `triangleHull t`. -/
theorem points_mem_triangleHull (i : Fin 3) : t.points i ∈ triangleHull t :=
  subset_convexHull ℝ (Set.range t.points) ⟨i, rfl⟩

/-- `triangleHull t` is convex over `ℝ`. -/
theorem convex_triangleHull : Convex ℝ (triangleHull t) := convex_convexHull ℝ (Set.range t.points)

/-- `triangleHull t` is compact. -/
theorem isCompact_triangleHull : IsCompact (triangleHull t) :=
  (Set.finite_range t.points).isCompact_convexHull ℝ

/-- `triangleHull t` is closed. -/
theorem isClosed_triangleHull : IsClosed (triangleHull t) := (isCompact_triangleHull t).isClosed

/-- `triangleHull t` is nonempty. -/
theorem nonempty_triangleHull : (triangleHull t).Nonempty :=
  ⟨t.points 0, points_mem_triangleHull t 0⟩

/-- The closed edge joining vertices `i` and `j` of a triangle `t`. -/
@[expose] def triangleSide (i j : Fin 3) : Set Plane := segment ℝ (t.points i) (t.points j)

/-- The open edge joining vertices `i` and `j` of a triangle `t`. -/
@[expose] def triangleOpenSide (i j : Fin 3) : Set Plane := openSegment ℝ (t.points i) (t.points j)

theorem triangleSide_def (i j : Fin 3) :
    triangleSide t i j = segment ℝ (t.points i) (t.points j) := rfl
theorem triangleOpenSide_def (i j : Fin 3) :
    triangleOpenSide t i j = openSegment ℝ (t.points i) (t.points j) := rfl

/-- `triangleSide t i j` is symmetric in the vertex indices `i` and `j`. -/
theorem triangleSide_symm (i j : Fin 3) : triangleSide t i j = triangleSide t j i :=
  segment_symm ℝ (t.points i) (t.points j)

/-- `triangleOpenSide t i j` is symmetric in the vertex indices `i` and `j`. -/
theorem triangleOpenSide_symm (i j : Fin 3) : triangleOpenSide t i j = triangleOpenSide t j i :=
  openSegment_symm ℝ (t.points i) (t.points j)

/-- The vertex `t.points i` belongs to `triangleSide t i j`. -/
theorem left_mem_triangleSide (i j : Fin 3) : t.points i ∈ triangleSide t i j :=
  left_mem_segment ℝ (t.points i) (t.points j)

/-- The vertex `t.points j` belongs to `triangleSide t i j`. -/
theorem right_mem_triangleSide (i j : Fin 3) : t.points j ∈ triangleSide t i j :=
  right_mem_segment ℝ (t.points i) (t.points j)

/-- Every open edge `triangleOpenSide t i j` is contained in `triangleSide t i j`. -/
theorem triangleOpenSide_subset_triangleSide (i j : Fin 3) :
    triangleOpenSide t i j ⊆ triangleSide t i j :=
  openSegment_subset_segment ℝ (t.points i) (t.points j)

/-- Every closed edge `triangleSide t i j` is contained in `triangleHull t`. -/
theorem triangleSide_subset_triangleHull (i j : Fin 3) : triangleSide t i j ⊆ triangleHull t :=
  segment_subset_convexHull (Set.mem_range_self i) (Set.mem_range_self j)

/-- Every open edge `triangleOpenSide t i j` is contained in `triangleHull t`. -/
theorem triangleOpenSide_subset_triangleHull (i j : Fin 3) :
    triangleOpenSide t i j ⊆ triangleHull t :=
  (triangleOpenSide_subset_triangleSide t i j).trans (triangleSide_subset_triangleHull t i j)

/-- Expresses `triangleSide t i j` as the image of `[0, 1]` under `AffineMap.lineMap`. -/
theorem triangleSide_eq_image_lineMap (i j : Fin 3) :
    triangleSide t i j = AffineMap.lineMap (t.points i) (t.points j) '' Set.Icc (0 : ℝ) 1 :=
  segment_eq_image_lineMap ℝ (t.points i) (t.points j)

/-- Expresses `triangleOpenSide t i j` as the image of `(0, 1)` under `AffineMap.lineMap`. -/
theorem triangleOpenSide_eq_image_lineMap (i j : Fin 3) :
    triangleOpenSide t i j = AffineMap.lineMap (t.points i) (t.points j) '' Set.Ioo (0 : ℝ) 1 :=
  openSegment_eq_image_lineMap ℝ (t.points i) (t.points j)

/-- For `x ∈ Set.Icc (0 : ℝ) 1`, `AffineMap.lineMap (t.points i) (t.points j) x` lies on
`triangleSide t i j`. -/
theorem lineMap_mem_triangleSide (i j : Fin 3) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap (t.points i) (t.points j) x ∈ triangleSide t i j :=
  lineMap_mem_segment ℝ (t.points i) (t.points j) hx

/-- For `x ∈ Set.Ioo (0 : ℝ) 1`, `AffineMap.lineMap (t.points i) (t.points j) x` lies on
`triangleOpenSide t i j`. -/
theorem lineMap_mem_triangleOpenSide (i j : Fin 3) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap (t.points i) (t.points j) x ∈ triangleOpenSide t i j :=
  lineMap_mem_openSegment ℝ (t.points i) (t.points j) hx

/-- Every closed edge `triangleSide t i j` is compact. -/
theorem isCompact_triangleSide (i j : Fin 3) : IsCompact (triangleSide t i j) := by
  rw [triangleSide_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- Every closed edge `triangleSide t i j` is closed. -/
theorem isClosed_triangleSide (i j : Fin 3) : IsClosed (triangleSide t i j) :=
  (isCompact_triangleSide t i j).isClosed

/-- The product of distances from a point `p` to the three vertices of `t`. -/
@[expose] def triDistProd (p : Plane) : ℝ :=
  dist p (t.points 0) * dist p (t.points 1) * dist p (t.points 2)

theorem triDistProd_def (p : Plane) :
    triDistProd t p = dist p (t.points 0) * dist p (t.points 1) * dist p (t.points 2) := rfl

/-- The distance product `triDistProd t p` is nonnegative for every `p : Plane`. -/
theorem triDistProd_nonneg (p : Plane) : 0 ≤ triDistProd t p := by unfold triDistProd; positivity

/-- `triDistProd t` vanishes at each vertex of `t`. -/
@[simp] theorem triDistProd_vertex (i : Fin 3) : triDistProd t (t.points i) = 0 := by
  unfold triDistProd; fin_cases i <;> simp

theorem triDistProd_eq_zero_iff (p : Plane) :
    triDistProd t p = 0 ↔ p = t.points 0 ∨ p = t.points 1 ∨ p = t.points 2 := by
  simp [triDistProd, mul_eq_zero, dist_eq_zero, or_assoc]
theorem triDistProd_pos_iff (p : Plane) :
    0 < triDistProd t p ↔ p ≠ t.points 0 ∧ p ≠ t.points 1 ∧ p ≠ t.points 2 := by
  rw [(triDistProd_nonneg t p).lt_iff_ne', ne_eq, triDistProd_eq_zero_iff]
  constructor
  · intro h; push Not at h; exact h
  · intro h; push Not; exact h

/-- `triDistProd t` is continuous on `Plane`. -/
theorem continuous_triDistProd : Continuous (triDistProd t) := by unfold triDistProd; fun_prop

/-- When `i`, `j`, and `k` are pairwise distinct, `triDistProd t p` factors as the product of
distances from `p` to `t.points i`, `t.points j`, and `t.points k`. -/
theorem triDistProd_eq_mul_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Plane) :
    triDistProd t p = dist p (t.points i) * dist p (t.points j) * dist p (t.points k) := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
          | exact triDistProd_def t p | (simp only [triDistProd]; ring)

/-- Reindexing the vertices of `t` leaves `triDistProd t p` unchanged. -/
@[simp] theorem triDistProd_reindex (e : Fin 3 ≃ Fin 3) (p : Plane) :
    triDistProd (t.reindex e) p = triDistProd t p := by
  unfold triDistProd
  have hprod : ∀ q : Fin 3 → Plane,
      dist p (q 0) * dist p (q 1) * dist p (q 2) = ∏ i : Fin 3, dist p (q i) :=
    fun q => by rw [Fin.prod_univ_three]
  rw [hprod, hprod]; exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

/-! ### Triangle angle predicates and trichotomy -/

private theorem not_collinear_points {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({t.points i, t.points j, t.points k} : Set Plane) := by
  let f : Fin 3 ↪ Fin 3 := ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hind : AffineIndependent ℝ ![t.points i, t.points j, t.points k] := by
    convert t.independent.comp_embedding f using 1; ext m; fin_cases m <;> rfl
  exact affineIndependent_iff_not_collinear_set.mp hind

/-- For pairwise distinct `i`, `j`, `k`, the interior angle of `t` at `j` is strictly
positive. -/
theorem angle_pos_of_triangle {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < ∠ (t.points i) (t.points j) (t.points k) :=
  EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_points t hij hik hjk)

/-- For pairwise distinct `i`, `j`, `k`, the interior angle of `t` at `j` is strictly less than
$\pi$. -/
theorem angle_lt_pi_of_triangle {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∠ (t.points i) (t.points j) (t.points k) < Real.pi :=
  EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_points t hij hik hjk)

private theorem angle_sum_eq_pi {i j : Fin 3} (k : Fin 3) (hij : i ≠ j) :
    ∠ (t.points i) (t.points j) (t.points k) + ∠ (t.points j) (t.points k) (t.points i) +
      ∠ (t.points k) (t.points i) (t.points j) = Real.pi :=
  EuclideanGeometry.angle_add_angle_add_angle_eq_pi (t.points k)
    (t.independent.injective.ne hij.symm)

private theorem exists_distinct_angle_iff (P : ℝ → Prop) :
    (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P (∠ (t.points i) (t.points j) (t.points k))) ↔
      P (∠ (t.points 0) (t.points 1) (t.points 2)) ∨
      P (∠ (t.points 1) (t.points 2) (t.points 0)) ∨
      P (∠ (t.points 2) (t.points 0) (t.points 1)) := by
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, h⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      rcases fin3_cases k with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
      | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
      | (rw [EuclideanGeometry.angle_comm] at h; tauto)
  · rintro (h | h | h)
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h⟩

private theorem exists_distinct_angle_reindex_iff (e : Fin 3 ≃ Fin 3) (P : ℝ → Prop) :
    (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        P (∠ ((t.reindex e).points i) ((t.reindex e).points j) ((t.reindex e).points k))) ↔
      (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P (∠ (t.points i) (t.points j) (t.points k))) := by
  constructor <;> rintro ⟨i, j, k, hij, hik, hjk, h⟩
  · exact ⟨e.symm i, e.symm j, e.symm k, e.symm.injective.ne hij,
      e.symm.injective.ne hik, e.symm.injective.ne hjk, h⟩
  · refine ⟨e i, e j, e k, e.injective.ne hij, e.injective.ne hik, e.injective.ne hjk, ?_⟩
    simpa [Affine.Simplex.reindex_points] using h

/-- A triangle is acute if all three interior angles are strictly less than $\pi / 2$. -/
@[expose] def IsAcuteTriangle : Prop := t.AcuteAngled

theorem isAcuteTriangle_def : IsAcuteTriangle t ↔ t.AcuteAngled := Iff.rfl
theorem isAcuteTriangle_iff_angle_lt : IsAcuteTriangle t ↔
    ∠ (t.points 0) (t.points 1) (t.points 2) < Real.pi / 2 ∧
    ∠ (t.points 1) (t.points 2) (t.points 0) < Real.pi / 2 ∧
    ∠ (t.points 2) (t.points 0) (t.points 1) < Real.pi / 2 :=
  Affine.Triangle.acuteAngled_iff_angle_lt
@[simp] theorem isAcuteTriangle_reindex_iff (e : Fin 3 ≃ Fin 3) :
    IsAcuteTriangle (t.reindex e) ↔ IsAcuteTriangle t := Affine.Simplex.acuteAngled_reindex_iff e

/-- A triangle is right if at least one interior angle equals $\pi / 2$. -/
@[expose] def IsRightTriangle : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∠ (t.points i) (t.points j) (t.points k) = Real.pi / 2

theorem isRightTriangle_def : IsRightTriangle t ↔ ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∠ (t.points i) (t.points j) (t.points k) = Real.pi / 2 := Iff.rfl
theorem isRightTriangle_iff_angle_eq : IsRightTriangle t ↔
    ∠ (t.points 0) (t.points 1) (t.points 2) = Real.pi / 2 ∨
    ∠ (t.points 1) (t.points 2) (t.points 0) = Real.pi / 2 ∨
    ∠ (t.points 2) (t.points 0) (t.points 1) = Real.pi / 2 :=
  exists_distinct_angle_iff t (· = Real.pi / 2)
@[simp] theorem isRightTriangle_reindex_iff (e : Fin 3 ≃ Fin 3) :
    IsRightTriangle (t.reindex e) ↔ IsRightTriangle t :=
  exists_distinct_angle_reindex_iff t e (· = Real.pi / 2)

/-- A triangle is obtuse if at least one interior angle exceeds $\pi / 2$. -/
@[expose] def IsObtuseTriangle : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Real.pi / 2 < ∠ (t.points i) (t.points j) (t.points k)

theorem isObtuseTriangle_def : IsObtuseTriangle t ↔ ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Real.pi / 2 < ∠ (t.points i) (t.points j) (t.points k) := Iff.rfl
theorem isObtuseTriangle_iff_angle_gt : IsObtuseTriangle t ↔
    Real.pi / 2 < ∠ (t.points 0) (t.points 1) (t.points 2) ∨
    Real.pi / 2 < ∠ (t.points 1) (t.points 2) (t.points 0) ∨
    Real.pi / 2 < ∠ (t.points 2) (t.points 0) (t.points 1) :=
  exists_distinct_angle_iff t (Real.pi / 2 < ·)
@[simp] theorem isObtuseTriangle_reindex_iff (e : Fin 3 ≃ Fin 3) :
    IsObtuseTriangle (t.reindex e) ↔ IsObtuseTriangle t :=
  exists_distinct_angle_reindex_iff t e (Real.pi / 2 < ·)

private theorem angle_other_two_lt {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Real.pi / 2 ≤ ∠ (t.points i) (t.points k) (t.points j)) :
    ∠ (t.points j) (t.points i) (t.points k) < Real.pi / 2 ∧
      ∠ (t.points i) (t.points j) (t.points k) < Real.pi / 2 := by
  have hsum := angle_sum_eq_pi t k hij
  have hi := angle_pos_of_triangle t hik.symm hjk.symm hij
  have hj := angle_pos_of_triangle t hij hik hjk
  rw [EuclideanGeometry.angle_comm (t.points i) (t.points k) (t.points j)] at h
  rw [EuclideanGeometry.angle_comm (t.points j) (t.points i) (t.points k)]
  exact ⟨by linarith, by linarith⟩

/-- For pairwise distinct `i`, `j`, `k`, if the angle of `t` at `k` exceeds $\pi / 2$, then the
angles at `i` and `j` are both strictly less than $\pi / 2$. -/
theorem isObtuseTriangle_unique_vertex {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j)) :
    ∠ (t.points j) (t.points i) (t.points k) < Real.pi / 2 ∧
      ∠ (t.points i) (t.points j) (t.points k) < Real.pi / 2 :=
  angle_other_two_lt t hij hik hjk h.le

/-- For pairwise distinct `i`, `j`, `k`, if the angle of `t` at `k` equals $\pi / 2$, then the
angles at `i` and `j` are both strictly less than $\pi / 2$. -/
theorem isRightTriangle_unique_vertex {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∠ (t.points i) (t.points k) (t.points j) = Real.pi / 2) :
    ∠ (t.points j) (t.points i) (t.points k) < Real.pi / 2 ∧
      ∠ (t.points i) (t.points j) (t.points k) < Real.pi / 2 :=
  angle_other_two_lt t hij hik hjk h.symm.le

end TriangleProps

/-- In an acute triangle `t`, every interior angle formed by pairwise distinct `i`, `j`, `k` is
strictly less than $\pi / 2$. -/
theorem IsAcuteTriangle.angle_lt {t : Affine.Triangle ℝ Plane} (ht : IsAcuteTriangle t)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∠ (t.points i) (t.points j) (t.points k) < Real.pi / 2 := ht i j k hij hik hjk

/-- Every equilateral triangle in `Plane` is acute. -/
theorem Equilateral.isAcuteTriangle {t : Affine.Triangle ℝ Plane} (he : t.Equilateral) :
    IsAcuteTriangle t := he.acuteAngled

/-- An acute triangle is not right. -/
theorem IsAcuteTriangle.not_isRightTriangle {t : Affine.Triangle ℝ Plane}
    (h : IsAcuteTriangle t) : ¬IsRightTriangle t := by
  rintro ⟨i, j, k, hij, hik, hjk, heq⟩; exact (h.angle_lt hij hik hjk).ne heq

/-- An acute triangle is not obtuse. -/
theorem IsAcuteTriangle.not_isObtuseTriangle {t : Affine.Triangle ℝ Plane}
    (h : IsAcuteTriangle t) : ¬IsObtuseTriangle t := by
  rintro ⟨i, j, k, hij, hik, hjk, hgt⟩; exact (h.angle_lt hij hik hjk).not_gt hgt

/-- A right triangle is not acute. -/
theorem IsRightTriangle.not_isAcuteTriangle {t : Affine.Triangle ℝ Plane}
    (h : IsRightTriangle t) : ¬IsAcuteTriangle t := fun ha => ha.not_isRightTriangle h

/-- An obtuse triangle is not acute. -/
theorem IsObtuseTriangle.not_isAcuteTriangle {t : Affine.Triangle ℝ Plane}
    (h : IsObtuseTriangle t) : ¬IsAcuteTriangle t := fun ha => ha.not_isObtuseTriangle h

/-- A right triangle is not obtuse. -/
theorem IsRightTriangle.not_isObtuseTriangle {t : Affine.Triangle ℝ Plane}
    (hr : IsRightTriangle t) : ¬IsObtuseTriangle t := by
  intro ho; rw [isRightTriangle_iff_angle_eq] at hr; rw [isObtuseTriangle_iff_angle_gt] at ho
  rcases hr with h012 | h120 | h201
  · have ⟨h201, h021⟩ := isRightTriangle_unique_vertex t (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) h012
    rw [EuclideanGeometry.angle_comm (t.points 0) (t.points 2) (t.points 1)] at h021
    rcases ho with ho | ho | ho <;> linarith
  · have ⟨h012, h102⟩ := isRightTriangle_unique_vertex t (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) h120
    rw [EuclideanGeometry.angle_comm (t.points 1) (t.points 0) (t.points 2)] at h102
    rcases ho with ho | ho | ho <;> linarith
  · have ⟨h120, h210⟩ := isRightTriangle_unique_vertex t (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) h201
    rw [EuclideanGeometry.angle_comm (t.points 2) (t.points 1) (t.points 0)] at h210
    rcases ho with ho | ho | ho <;> linarith

/-- An obtuse triangle is not right. -/
theorem IsObtuseTriangle.not_isRightTriangle {t : Affine.Triangle ℝ Plane}
    (ho : IsObtuseTriangle t) : ¬IsRightTriangle t := fun hr => hr.not_isObtuseTriangle ho

/-- Every triangle `t` is exclusively acute, right, or obtuse. -/
theorem triangle_angle_trichotomy (t : Affine.Triangle ℝ Plane) :
    (IsAcuteTriangle t ∧ ¬IsRightTriangle t ∧ ¬IsObtuseTriangle t) ∨
    (¬IsAcuteTriangle t ∧ IsRightTriangle t ∧ ¬IsObtuseTriangle t) ∨
    (¬IsAcuteTriangle t ∧ ¬IsRightTriangle t ∧ IsObtuseTriangle t) := by
  by_cases ha : IsAcuteTriangle t
  · exact Or.inl ⟨ha, ha.not_isRightTriangle, ha.not_isObtuseTriangle⟩
  · by_cases hr : IsRightTriangle t
    · exact Or.inr (Or.inl ⟨hr.not_isAcuteTriangle, hr, hr.not_isObtuseTriangle⟩)
    · refine Or.inr (Or.inr ⟨ha, hr, ?_⟩)
      rw [isAcuteTriangle_iff_angle_lt, not_and_or, not_and_or, not_lt, not_lt, not_lt] at ha
      rw [isRightTriangle_iff_angle_eq, not_or, not_or] at hr; rw [isObtuseTriangle_iff_angle_gt]
      rcases ha with h012 | h120 | h201
      · exact Or.inl (lt_of_le_of_ne h012 (Ne.symm hr.1))
      · exact Or.inr (Or.inl (lt_of_le_of_ne h120 (Ne.symm hr.2.1)))
      · exact Or.inr (Or.inr (lt_of_le_of_ne h201 (Ne.symm hr.2.2)))

/-! ### Adapted coordinate system -/

section AdaptedBase

variable (t : Affine.Triangle ℝ Plane)

/-- Side length `dist (t.points i) (t.points j)` used to rescale adapted coordinates. -/
@[expose] def adaptedScale (i j : Fin 3) : ℝ := dist (t.points i) (t.points j)

theorem adaptedScale_def (i j : Fin 3) : adaptedScale t i j = dist (t.points i) (t.points j) := rfl

/-- `adaptedScale t i j` is symmetric in `i` and `j`. -/
theorem adaptedScale_symm (i j : Fin 3) : adaptedScale t i j = adaptedScale t j i := dist_comm _ _

/-- For distinct vertex indices `i ≠ j`, `adaptedScale t i j` is strictly positive. -/
theorem adaptedScale_pos {i j : Fin 3} (hij : i ≠ j) : 0 < adaptedScale t i j :=
  dist_pos.mpr (t.independent.injective.ne hij)

private def adaptedE1 (i j : Fin 3) : Plane := (adaptedScale t i j)⁻¹ • (t.points j -ᵥ t.points i)
private def adaptedPerp (i j k : Fin 3) : Plane :=
  (t.points k -ᵥ t.points i) - ⟪t.points k -ᵥ t.points i, adaptedE1 t i j⟫ • adaptedE1 t i j
private def adaptedE2 (i j k : Fin 3) : Plane := ‖adaptedPerp t i j k‖⁻¹ • adaptedPerp t i j k

private theorem norm_adaptedE1 {i j : Fin 3} (hij : i ≠ j) : ‖adaptedE1 t i j‖ = 1 := by
  have hpos := adaptedScale_pos t hij
  rw [adaptedE1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    ← dist_eq_norm_vsub Plane, dist_comm]; exact inv_mul_cancel₀ hpos.ne'
private theorem inner_adaptedE1_self {i j : Fin 3} (hij : i ≠ j) :
    ⟪adaptedE1 t i j, adaptedE1 t i j⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_adaptedE1 t hij, one_pow]
private theorem adaptedPerp_ne_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    adaptedPerp t i j k ≠ 0 := by
  intro h0
  have hsub : (⟪t.points k -ᵥ t.points i, adaptedE1 t i j⟫ * (adaptedScale t i j)⁻¹) •
      (t.points j -ᵥ t.points i) = t.points k -ᵥ t.points i := by
    rw [mul_smul, ← adaptedE1, ← sub_eq_zero.mp h0]
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ t.points i).mp t.independent
  rw [linearIndependent_iff'] at hind
  let s : Finset {x : Fin 3 // x ≠ i} := {⟨j, hij.symm⟩, ⟨k, hik.symm⟩}
  let g : {x : Fin 3 // x ≠ i} → ℝ := fun m =>
    if m.1 = j then ⟪t.points k -ᵥ t.points i, adaptedE1 t i j⟫ * (adaptedScale t i j)⁻¹ else -1
  have hjk' : (⟨j, hij.symm⟩ : {x : Fin 3 // x ≠ i}) ≠ ⟨k, hik.symm⟩ :=
    fun h => hjk (congrArg Subtype.val h)
  have hsum : ∑ m ∈ s, g m • (t.points m.1 -ᵥ t.points i) = 0 := by
    rw [Finset.sum_pair hjk']; simp only [g, ↓reduceIte, hjk.symm, neg_smul, one_smul, hsub,
      add_neg_cancel]
  have h0' := hind s g hsum ⟨k, hik.symm⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp [g, hjk.symm] at h0'
private theorem norm_adaptedE2 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ‖adaptedE2 t i j k‖ = 1 := by
  have hne : ‖adaptedPerp t i j k‖ ≠ 0 := norm_ne_zero_iff.mpr (adaptedPerp_ne_zero t hij hik hjk)
  rw [adaptedE2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hne]
private theorem inner_adaptedE2_self {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪adaptedE2 t i j k, adaptedE2 t i j k⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_adaptedE2 t hij hik hjk, one_pow]
private theorem inner_adaptedE1_adaptedE2 {i j : Fin 3} (k : Fin 3) (hij : i ≠ j) :
    ⟪adaptedE1 t i j, adaptedE2 t i j k⟫ = 0 := by
  rw [adaptedE2, real_inner_smul_right, adaptedPerp, inner_sub_right, real_inner_smul_right,
    inner_adaptedE1_self t hij, mul_one, real_inner_comm (adaptedE1 t i j), sub_self, mul_zero]
private theorem inner_adaptedE2_adaptedE1 {i j : Fin 3} (k : Fin 3) (hij : i ≠ j) :
    ⟪adaptedE2 t i j k, adaptedE1 t i j⟫ = 0 := by
  rw [real_inner_comm, inner_adaptedE1_adaptedE2 t k hij]
private theorem inner_vsub_adaptedE2_pos {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : 0 < ⟪t.points k -ᵥ t.points i, adaptedE2 t i j k⟫ := by
  have hsplit : t.points k -ᵥ t.points i =
      ⟪t.points k -ᵥ t.points i, adaptedE1 t i j⟫ • adaptedE1 t i j + adaptedPerp t i j k := by
    simp [adaptedPerp]
  have hpos : 0 < ‖adaptedPerp t i j k‖ := norm_pos_iff.mpr (adaptedPerp_ne_zero t hij hik hjk)
  rw [hsplit, inner_add_left, real_inner_smul_left, inner_adaptedE1_adaptedE2 t k hij,
    mul_zero, zero_add, adaptedE2, real_inner_smul_right, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]; exact hpos
private theorem orthonormal_reconstruct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (u : Plane) :
    ⟪u, adaptedE1 t i j⟫ • adaptedE1 t i j + ⟪u, adaptedE2 t i j k⟫ • adaptedE2 t i j k = u := by
  let b : Fin 2 → Plane := ![adaptedE1 t i j, adaptedE2 t i j k]
  have hind : LinearIndependent ℝ b := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun m => ?_) (fun m n hmn => ?_)
    · fin_cases m
      · dsimp [b]; exact norm_ne_zero_iff.mp (by rw [norm_adaptedE1 t hij]; exact one_ne_zero)
      · dsimp [b]; exact norm_ne_zero_iff.mp
          (by rw [norm_adaptedE2 t hij hik hjk]; exact one_ne_zero)
    · fin_cases m <;> fin_cases n
      · exact absurd rfl hmn
      · exact inner_adaptedE1_adaptedE2 t k hij
      · exact inner_adaptedE2_adaptedE1 t k hij
      · exact absurd rfl hmn
  have htop : Submodule.span ℝ (Set.range b) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hind, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hmem : u - (⟪u, adaptedE1 t i j⟫ • adaptedE1 t i j +
      ⟪u, adaptedE2 t i j k⟫ • adaptedE2 t i j k) ∈ (Submodule.span ℝ (Set.range b))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    rw [Fin.sum_univ_two]; dsimp [b]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_adaptedE1_self t hij, inner_adaptedE2_self t hij hik hjk,
      inner_adaptedE1_adaptedE2 t k hij, inner_adaptedE2_adaptedE1 t k hij,
      real_inner_comm (adaptedE1 t i j) u, real_inner_comm (adaptedE2 t i j k) u]; ring
  rw [htop, Submodule.mem_orthogonal] at hmem
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hmem _ Submodule.mem_top))).symm

end AdaptedBase

section AdaptedCoords
variable (t : Affine.Triangle ℝ Plane) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

private def adaptedLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] Plane where
  toFun p :=
    (adaptedScale t i j * p.1) • adaptedE1 t i j + (adaptedScale t i j * p.2) • adaptedE2 t i j k
  invFun u :=
    ((adaptedScale t i j)⁻¹ * ⟪u, adaptedE1 t i j⟫, (adaptedScale t i j)⁻¹ * ⟪u, adaptedE2 t i j k⟫)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    ring_nf
  left_inv p := by
    have hL : adaptedScale t i j ≠ 0 := (adaptedScale_pos t hij).ne'
    ext <;> simp only [inner_add_left, real_inner_smul_left, inner_adaptedE1_self t hij,
        inner_adaptedE2_self t hij hik hjk, inner_adaptedE1_adaptedE2 t k hij,
        inner_adaptedE2_adaptedE1 t k hij, mul_zero, add_zero, zero_add, mul_one] <;>
      field_simp [hL]
  right_inv u := by
    have hL : adaptedScale t i j ≠ 0 := (adaptedScale_pos t hij).ne'
    simp only [← mul_assoc, mul_inv_cancel₀ hL, one_mul]
    exact orthonormal_reconstruct t hij hik hjk u

/-- The adapted affine equivalence `(ℝ × ℝ) ≃ᵃ[ℝ] Plane` sending `(0, 0) ↦ t.points i`,
`(1, 0) ↦ t.points j`, and `t.points k` into the upper half-plane `{ (a, b) | b > 0 }`. -/
def adaptedEquiv : (ℝ × ℝ) ≃ᵃ[ℝ] Plane :=
  (adaptedLinearEquiv t hij hik hjk).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (t.points i))

private theorem adaptedEquiv_apply_eq (p : ℝ × ℝ) :
    adaptedEquiv t hij hik hjk p =
      ((adaptedScale t i j * p.1) • adaptedE1 t i j +
        (adaptedScale t i j * p.2) • adaptedE2 t i j k) +ᵥ t.points i := rfl

/-- Homeomorphism underlying `adaptedEquiv`. -/
def adaptedHomeomorph : (ℝ × ℝ) ≃ₜ Plane where
  toEquiv := (adaptedEquiv t hij hik hjk).toEquiv
  continuous_toFun := by
    change Continuous fun p : ℝ × ℝ =>
      ((adaptedScale t i j * p.1) • adaptedE1 t i j +
        (adaptedScale t i j * p.2) • adaptedE2 t i j k) +ᵥ t.points i; fun_prop
  continuous_invFun := by
    change Continuous fun u : Plane =>
      ((adaptedScale t i j)⁻¹ * ⟪u -ᵥ t.points i, adaptedE1 t i j⟫,
        (adaptedScale t i j)⁻¹ * ⟪u -ᵥ t.points i, adaptedE2 t i j k⟫); fun_prop

private theorem adaptedHomeomorph_apply_eq (p : ℝ × ℝ) :
    adaptedHomeomorph t hij hik hjk p = adaptedEquiv t hij hik hjk p := rfl
private theorem adaptedHomeomorph_symm_apply_eq (u : Plane) :
    (adaptedHomeomorph t hij hik hjk).symm u = (adaptedEquiv t hij hik hjk).symm u := rfl
@[simp] theorem adaptedHomeomorph_apply (p : ℝ × ℝ) :
    adaptedHomeomorph t hij hik hjk p = adaptedEquiv t hij hik hjk p :=
  adaptedHomeomorph_apply_eq t hij hik hjk p
@[simp] theorem adaptedHomeomorph_symm_apply (u : Plane) :
    (adaptedHomeomorph t hij hik hjk).symm u = (adaptedEquiv t hij hik hjk).symm u :=
  adaptedHomeomorph_symm_apply_eq t hij hik hjk u
@[simp] theorem adaptedEquiv_zero_zero :
    adaptedEquiv t hij hik hjk (0, 0) = t.points i := by simp [adaptedEquiv_apply_eq]
@[simp] theorem adaptedEquiv_one_zero :
    adaptedEquiv t hij hik hjk (1, 0) = t.points j := by
  have hL : adaptedScale t i j ≠ 0 := (adaptedScale_pos t hij).ne'
  rw [adaptedEquiv_apply_eq]
  simp only [mul_one, mul_zero, zero_smul, add_zero, adaptedE1, smul_smul, mul_inv_cancel₀ hL,
    one_smul, vsub_vadd]

/-- First adapted coordinate `a` of the third vertex `t.points k`. -/
def adaptedA : ℝ := ((adaptedEquiv t hij hik hjk).symm (t.points k)).1

/-- Second adapted coordinate `b` of the third vertex `t.points k`. -/
def adaptedB : ℝ := ((adaptedEquiv t hij hik hjk).symm (t.points k)).2

/-- Definitional unfolding lemma for `adaptedA`. -/
theorem adaptedA_def :
    adaptedA t hij hik hjk = ((adaptedEquiv t hij hik hjk).symm (t.points k)).1 := by rfl

/-- Definitional unfolding lemma for `adaptedB`. -/
theorem adaptedB_def :
    adaptedB t hij hik hjk = ((adaptedEquiv t hij hik hjk).symm (t.points k)).2 := by rfl

private theorem adaptedB_eq :
    adaptedB t hij hik hjk =
      (adaptedScale t i j)⁻¹ * ⟪t.points k -ᵥ t.points i, adaptedE2 t i j k⟫ := rfl

/-- The second adapted coordinate `adaptedB t hij hik hjk` is strictly positive. -/
theorem adaptedB_pos : 0 < adaptedB t hij hik hjk := by
  rw [adaptedB_eq]
  exact mul_pos (inv_pos.mpr (adaptedScale_pos t hij)) (inner_vsub_adaptedE2_pos t hij hik hjk)

private theorem adaptedEquiv_symm_k_eq :
    (adaptedA t hij hik hjk, adaptedB t hij hik hjk) =
      (adaptedEquiv t hij hik hjk).symm (t.points k) := rfl

/-- `adaptedEquiv t hij hik hjk` maps `(adaptedA, adaptedB)` to the third vertex `t.points k`. -/
@[simp] theorem adaptedEquiv_adaptedA_adaptedB :
    adaptedEquiv t hij hik hjk (adaptedA t hij hik hjk, adaptedB t hij hik hjk) = t.points k := by
  rw [adaptedEquiv_symm_k_eq]; exact (adaptedEquiv t hij hik hjk).apply_symm_apply (t.points k)

private theorem adaptedEquiv_vsub_eq (p q : ℝ × ℝ) :
    adaptedEquiv t hij hik hjk p -ᵥ adaptedEquiv t hij hik hjk q =
      (adaptedScale t i j * (p.1 - q.1)) • adaptedE1 t i j +
        (adaptedScale t i j * (p.2 - q.2)) • adaptedE2 t i j k := by
  rw [adaptedEquiv_apply_eq, adaptedEquiv_apply_eq, vadd_vsub_vadd_cancel_right]
  simp only [mul_sub, sub_smul]; abel

private theorem inner_adaptedEquiv_vsub (p₁ q₁ p₂ q₂ : ℝ × ℝ) :
    ⟪adaptedEquiv t hij hik hjk p₁ -ᵥ adaptedEquiv t hij hik hjk q₁,
      adaptedEquiv t hij hik hjk p₂ -ᵥ adaptedEquiv t hij hik hjk q₂⟫ =
      (adaptedScale t i j) ^ 2 *
        ((p₁.1 - q₁.1) * (p₂.1 - q₂.1) + (p₁.2 - q₁.2) * (p₂.2 - q₂.2)) := by
  rw [adaptedEquiv_vsub_eq, adaptedEquiv_vsub_eq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_adaptedE1_self t hij, inner_adaptedE2_self t hij hik hjk,
    inner_adaptedE1_adaptedE2 t k hij, inner_adaptedE2_adaptedE1 t k hij]; ring

/-- `adaptedEquiv t hij hik hjk` scales Euclidean distances by `adaptedScale t i j`. -/
theorem dist_adaptedEquiv (p q : ℝ × ℝ) :
    dist (adaptedEquiv t hij hik hjk p) (adaptedEquiv t hij hik hjk q) =
      adaptedScale t i j * √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  have hsq : ‖adaptedEquiv t hij hik hjk p -ᵥ adaptedEquiv t hij hik hjk q‖ ^ 2 =
      (adaptedScale t i j * √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_adaptedEquiv_vsub, mul_pow,
      Real.sq_sqrt (by positivity)]; ring
  rw [dist_eq_norm_vsub Plane]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (adaptedScale_pos t hij).le (Real.sqrt_nonneg _))).mp hsq

/-- Along the horizontal axis `(x, 0)`, `adaptedEquiv t hij hik hjk` coincides with
`AffineMap.lineMap (t.points i) (t.points j) x`. -/
theorem adaptedEquiv_lineMap (x : ℝ) :
    adaptedEquiv t hij hik hjk (x, 0) = AffineMap.lineMap (t.points i) (t.points j) x := by
  have hL : adaptedScale t i j ≠ 0 := (adaptedScale_pos t hij).ne'
  rw [adaptedEquiv_apply_eq, AffineMap.lineMap_apply]
  simp only [mul_zero, zero_smul, add_zero, adaptedE1, smul_smul, mul_assoc,
    mul_comm (adaptedScale t i j) x, mul_inv_cancel₀ hL, mul_one]

end AdaptedCoords

/-- Squared distance-product polynomial in adapted coordinates. -/
@[expose] def coordPhiSq (a b x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2) * ((x - a) ^ 2 + (y - b) ^ 2)

/-- Distance-product function $\varphi$ in adapted coordinates. -/
@[expose] def coordPhi (a b x y : ℝ) : ℝ := √(coordPhiSq a b x y)

theorem coordPhiSq_def (a b x y : ℝ) : coordPhiSq a b x y =
    (x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2) * ((x - a) ^ 2 + (y - b) ^ 2) := rfl
theorem coordPhi_def (a b x y : ℝ) : coordPhi a b x y = √(coordPhiSq a b x y) := rfl

/-- `coordPhiSq a b x y` is nonnegative for all `a, b, x, y : ℝ`. -/
theorem coordPhiSq_nonneg (a b x y : ℝ) : 0 ≤ coordPhiSq a b x y := by unfold coordPhiSq; positivity

/-- `coordPhi a b x y` is nonnegative for all `a, b, x, y : ℝ`. -/
theorem coordPhi_nonneg (a b x y : ℝ) : 0 ≤ coordPhi a b x y := Real.sqrt_nonneg _

/-- `coordPhi a b` is continuous as a function on `ℝ × ℝ`. -/
theorem continuous_coordPhi (a b : ℝ) : Continuous (fun p : ℝ × ℝ => coordPhi a b p.1 p.2) := by
  unfold coordPhi coordPhiSq; fun_prop

/-- Explicit factorization of `coordPhi a b x 0` along the horizontal axis `y = 0`. -/
theorem coordPhi_zero (a b x : ℝ) :
    coordPhi a b x 0 = |x| * |x - 1| * √((x - a) ^ 2 + b ^ 2) := by
  rw [coordPhi_def, coordPhiSq_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub,
    even_two, Even.neg_pow]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs]

/-- Simplifies `coordPhi a b x 0` on the closed unit interval `0 ≤ x ≤ 1`. -/
theorem coordPhi_zero_of_mem_Icc (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    coordPhi a b x 0 = x * (1 - x) * √((x - a) ^ 2 + b ^ 2) := by
  rw [coordPhi_zero, abs_of_nonneg hx.1, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]

section AdaptedCoordsProps

variable (t : Affine.Triangle ℝ Plane) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

/-- Pulling `triDistProd t` back along `adaptedEquiv t hij hik hjk` scales
`coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)` by `(adaptedScale t i j) ^ 3`. -/
theorem triDistProd_adaptedEquiv (x y : ℝ) :
    triDistProd t (adaptedEquiv t hij hik hjk (x, y)) =
      (adaptedScale t i j) ^ 3 *
        coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) x y := by
  rw [triDistProd_eq_mul_of_distinct t hij hik hjk,
    ← adaptedEquiv_zero_zero t hij hik hjk, ← adaptedEquiv_one_zero t hij hik hjk,
    ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk,
    dist_adaptedEquiv, dist_adaptedEquiv, dist_adaptedEquiv]
  dsimp only; simp only [sub_zero]
  rw [coordPhi_def, coordPhiSq_def, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  ring

/-! ### Hull, interior, frontier, and edge membership in adapted coordinates -/

/-- Adapted-coordinate characterization of membership in `triangleHull t`. -/
theorem adaptedEquiv_mem_triangleHull_iff (x y : ℝ) :
    adaptedEquiv t hij hik hjk (x, y) ∈ triangleHull t ↔
      0 ≤ y ∧ adaptedA t hij hik hjk * y ≤ adaptedB t hij hik hjk * x ∧
        (1 - adaptedA t hij hik hjk) * y ≤ adaptedB t hij hik hjk * (1 - x) := by
  set E := adaptedEquiv t hij hik hjk
  set a := adaptedA t hij hik hjk; set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  let S : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ a * q.2 ≤ b * q.1 ∧ (1 - a) * q.2 ≤ b * (1 - q.1)}
  constructor
  · intro hp
    have hconv : Convex ℝ (E '' S) :=
      Convex.affine_image E.toAffineMap fun p hp q hq c₁ c₂ hc₁ hc₂ hc => by
        dsimp only [S, Set.mem_ofPred_eq] at hp hq ⊢
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hrange : Set.range t.points ⊆ E '' S := by
      rintro _ ⟨m, rfl⟩
      rcases (show m = i ∨ m = j ∨ m = k by
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases m with rfl | rfl | rfl <;>
          first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | decide) with
        rfl | rfl | rfl
      · exact ⟨(0, 0), ⟨le_rfl, by simp, by simp [hb.le]⟩, adaptedEquiv_zero_zero t hij hik hjk⟩
      · exact ⟨(1, 0), ⟨le_rfl, by simp [hb.le], by simp⟩, adaptedEquiv_one_zero t hij hik hjk⟩
      · exact ⟨(a, b), ⟨hb.le, le_of_eq (mul_comm a b), le_of_eq (mul_comm (1 - a) b)⟩,
          adaptedEquiv_adaptedA_adaptedB t hij hik hjk⟩
    obtain ⟨q, hq, hEq⟩ := convexHull_min hrange hconv hp
    rw [E.injective hEq] at hq; exact hq
  · rintro ⟨hy, h1, h2⟩
    rcases eq_or_lt_of_le (show y ≤ b by nlinarith) with hyb | hyb
    · subst hyb; have hxa : x = a := by nlinarith
      subst hxa; rw [adaptedEquiv_adaptedA_adaptedB]; exact points_mem_triangleHull t k
    · have hby : 0 < b - y := sub_pos.mpr hyb
      set w := y / b; set s := (b * x - a * y) / (b - y)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr h1) hby.le, (div_le_one hby).mpr (by linarith)⟩
      have hE : E (x, y) = AffineMap.lineMap (E (s, 0)) (t.points k) w := by
        have hxy : (x, y) = AffineMap.lineMap (s, 0) (a, b) w := by
          rw [AffineMap.lineMap_apply_module]
          ext <;> dsimp [w, s] <;> field_simp [hb.ne', hby.ne'] <;> ring
        change E.toAffineMap (x, y) = _; rw [hxy, AffineMap.apply_lineMap]
        simp only [AffineEquiv.coe_toAffineMap]; dsimp only [E]; rw [adaptedEquiv_adaptedA_adaptedB]
      rw [hE]; refine (convex_triangleHull t).segment_subset ?_ (points_mem_triangleHull t k)
        (lineMap_mem_segment ℝ (E (s, 0)) (t.points k)
          ⟨div_nonneg hy hb.le, (div_le_one hb).mpr hyb.le⟩)
      rw [adaptedEquiv_lineMap]
      exact triangleSide_subset_triangleHull t i j (lineMap_mem_triangleSide t i j hs)

/-- Preimage of `triangleHull t` under `adaptedEquiv t hij hik hjk`. -/
theorem adaptedEquiv_preimage_triangleHull :
    adaptedEquiv t hij hik hjk ⁻¹' triangleHull t =
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ adaptedA t hij hik hjk * q.2 ≤ adaptedB t hij hik hjk * q.1 ∧
        (1 - adaptedA t hij hik hjk) * q.2 ≤ adaptedB t hij hik hjk * (1 - q.1)} := by
  ext ⟨x, y⟩; exact adaptedEquiv_mem_triangleHull_iff t hij hik hjk x y

/-- Adapted-coordinate characterization of membership in `interior (triangleHull t)`. -/
theorem adaptedEquiv_mem_interior_triangleHull_iff (x y : ℝ) :
    adaptedEquiv t hij hik hjk (x, y) ∈ interior (triangleHull t) ↔
      0 < y ∧ adaptedA t hij hik hjk * y < adaptedB t hij hik hjk * x ∧
        (1 - adaptedA t hij hik hjk) * y < adaptedB t hij hik hjk * (1 - x) := by
  set a := adaptedA t hij hik hjk; set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  have hpre : adaptedEquiv t hij hik hjk (x, y) ∈ interior (triangleHull t) ↔
      (x, y) ∈ interior (adaptedEquiv t hij hik hjk ⁻¹' triangleHull t) := by
    rw [← adaptedHomeomorph_apply, ← Set.mem_preimage, Homeomorph.preimage_interior]; rfl
  rw [hpre, adaptedEquiv_preimage_triangleHull]
  set S : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ a * q.2 ≤ b * q.1 ∧ (1 - a) * q.2 ≤ b * (1 - q.1)}
  set U : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ a * q.2 < b * q.1 ∧ (1 - a) * q.2 < b * (1 - q.1)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt (continuous_const.mul continuous_snd) (continuous_const.mul continuous_fst)).inter
      (isOpen_lt (continuous_const.mul continuous_snd)
        (continuous_const.mul (continuous_const.sub continuous_fst))))
  have hUS : U ⊆ S := fun q h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  constructor
  · intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
    have hεp : 0 < ε / 2 := half_pos hε; have hε2 : ε / 2 < ε := half_lt_self hε
    have hmem' : ∀ u v : ℝ, |u - x| < ε → |v - y| < ε → (u, v) ∈ S :=
      fun u v hu hv => hball <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hu, hv⟩
    have hy0 := hmem' x (y - ε / 2) (by simpa using hε) (by simpa [abs_of_pos hεp] using hε2)
    have hx1 := hmem' (x - ε / 2) y (by simpa [abs_of_pos hεp] using hε2) (by simpa using hε)
    have hx2 := hmem' (x + ε / 2) y (by simpa [abs_of_pos hεp] using hε2) (by simpa using hε)
    exact ⟨by linarith [hy0.1], by nlinarith [hx1.2.1], by nlinarith [hx2.2.2]⟩
  · intro hU; exact (hU_open.subset_interior_iff.mpr hUS) hU

/-- Preimage of `interior (triangleHull t)` under `adaptedEquiv t hij hik hjk`. -/
theorem adaptedEquiv_preimage_interior_triangleHull :
    adaptedEquiv t hij hik hjk ⁻¹' interior (triangleHull t) =
      {q : ℝ × ℝ | 0 < q.2 ∧ adaptedA t hij hik hjk * q.2 < adaptedB t hij hik hjk * q.1 ∧
        (1 - adaptedA t hij hik hjk) * q.2 < adaptedB t hij hik hjk * (1 - q.1)} := by
  ext ⟨x, y⟩; exact adaptedEquiv_mem_interior_triangleHull_iff t hij hik hjk x y

private theorem adaptedEquiv_mem_image_lineMap_iff (I : Set ℝ) (x y : ℝ) :
    adaptedEquiv t hij hik hjk (x, y) ∈
        AffineMap.lineMap (t.points i) (t.points j) '' I ↔ y = 0 ∧ x ∈ I := by
  constructor
  · rintro ⟨s, hs, hsE⟩
    have hse : (s, 0) = (x, y) :=
      (adaptedEquiv t hij hik hjk).injective ((adaptedEquiv_lineMap t hij hik hjk s).trans hsE)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hse.symm; exact ⟨rfl, hs⟩
  · rintro ⟨rfl, hx⟩; exact ⟨x, hx, (adaptedEquiv_lineMap t hij hik hjk x).symm⟩

/-- Adapted-coordinate characterization of membership in `triangleSide t i j`. -/
theorem adaptedEquiv_mem_triangleSide_iff (x y : ℝ) :
    adaptedEquiv t hij hik hjk (x, y) ∈ triangleSide t i j ↔ y = 0 ∧ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [triangleSide_eq_image_lineMap]; exact adaptedEquiv_mem_image_lineMap_iff t hij hik hjk _ x y

/-- Adapted-coordinate characterization of membership in `triangleOpenSide t i j`. -/
theorem adaptedEquiv_mem_triangleOpenSide_iff (x y : ℝ) :
    adaptedEquiv t hij hik hjk (x, y) ∈ triangleOpenSide t i j ↔
      y = 0 ∧ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [triangleOpenSide_eq_image_lineMap]
  exact adaptedEquiv_mem_image_lineMap_iff t hij hik hjk _ x y

/-- Adapted-coordinate characterization of membership in `frontier (triangleHull t)`. -/
theorem adaptedEquiv_mem_frontier_triangleHull_iff (x y : ℝ) :
    adaptedEquiv t hij hik hjk (x, y) ∈ frontier (triangleHull t) ↔
      (0 ≤ y ∧ adaptedA t hij hik hjk * y ≤ adaptedB t hij hik hjk * x ∧
        (1 - adaptedA t hij hik hjk) * y ≤ adaptedB t hij hik hjk * (1 - x)) ∧
      (y = 0 ∨ adaptedA t hij hik hjk * y = adaptedB t hij hik hjk * x ∨
        (1 - adaptedA t hij hik hjk) * y = adaptedB t hij hik hjk * (1 - x)) := by
  rw [(isClosed_triangleHull t).frontier_eq, Set.mem_sdiff,
    adaptedEquiv_mem_triangleHull_iff t hij hik hjk x y,
    adaptedEquiv_mem_interior_triangleHull_iff t hij hik hjk x y]
  constructor
  · rintro ⟨hmem, hnot⟩; refine ⟨hmem, ?_⟩
    by_contra hne; push Not at hne
    exact hnot ⟨lt_of_le_of_ne hmem.1 hne.1.symm, lt_of_le_of_ne hmem.2.1 hne.2.1,
      lt_of_le_of_ne hmem.2.2 hne.2.2⟩
  · rintro ⟨hmem, heq⟩; refine ⟨hmem, fun ⟨hy, h1, h2⟩ => ?_⟩
    rcases heq with rfl | h1eq | h2eq <;> [exact hy.ne rfl; exact h1.ne h1eq; exact h2.ne h2eq]

private theorem lineMap_endpoints_coords {p₀ : ℝ × ℝ} {v : Plane}
    (hp₀ : adaptedEquiv t hij hik hjk p₀ = v) {s : ℝ} :
    adaptedEquiv t hij hik hjk
      (AffineMap.lineMap p₀ (adaptedA t hij hik hjk, adaptedB t hij hik hjk) s) =
      AffineMap.lineMap v (t.points k) s := by
  change (adaptedEquiv t hij hik hjk).toAffineMap _ = _
  rw [AffineMap.apply_lineMap]
  simp only [AffineEquiv.coe_toAffineMap, hp₀, adaptedEquiv_adaptedA_adaptedB]

private theorem lineMap_coords_mem_hull {x y x₀ s : ℝ} {p₀ : ℝ × ℝ} {v : Plane}
    (hp₀ : adaptedEquiv t hij hik hjk p₀ = v) (hp₀' : p₀ = (x₀, 0))
    (hse : AffineMap.lineMap v (t.points k) s = adaptedEquiv t hij hik hjk (x, y)) :
    x = (1 - s) * x₀ + s * adaptedA t hij hik hjk ∧ y = s * adaptedB t hij hik hjk := by
  have hxy : (x, y) = AffineMap.lineMap p₀ (adaptedA t hij hik hjk, adaptedB t hij hik hjk) s :=
    (adaptedEquiv t hij hik hjk).injective
      (hse.symm.trans (lineMap_endpoints_coords t hij hik hjk hp₀).symm)
  rw [hp₀', AffineMap.lineMap_apply_module] at hxy
  obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, zero_add] at hx hy; exact ⟨hx, hy⟩

private theorem mem_segment_to_k_of_coords {x y x₀ : ℝ} {p₀ : ℝ × ℝ} {v : Plane}
    (hp₀ : adaptedEquiv t hij hik hjk p₀ = v) (hp₀' : p₀ = (x₀, 0))
    (hy : 0 ≤ y) (hyb : y ≤ adaptedB t hij hik hjk)
    (hx : adaptedB t hij hik hjk * x =
      (adaptedB t hij hik hjk - y) * x₀ + y * adaptedA t hij hik hjk) :
    adaptedEquiv t hij hik hjk (x, y) ∈ segment ℝ v (t.points k) := by
  have hb := adaptedB_pos t hij hik hjk
  rw [segment_eq_image_lineMap]
  refine ⟨y / adaptedB t hij hik hjk, ⟨div_nonneg hy hb.le, (div_le_one hb).mpr hyb⟩,
    (lineMap_endpoints_coords t hij hik hjk hp₀).symm.trans (congrArg _ ?_)⟩
  rw [hp₀', AffineMap.lineMap_apply_module]
  ext <;> simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
    zero_add] <;> field_simp [hb.ne']; linarith

end AdaptedCoordsProps

private theorem frontier_triangleHull_eq_sides_of_distinct (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    frontier (triangleHull t) = triangleSide t i j ∪ triangleSide t j k ∪ triangleSide t k i := by
  set E := adaptedEquiv t hij hik hjk
  set a := adaptedA t hij hik hjk; set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  ext p; obtain ⟨⟨x, y⟩, rfl⟩ := E.surjective p
  rw [adaptedEquiv_mem_frontier_triangleHull_iff t hij hik hjk x y, Set.mem_union, Set.mem_union]
  constructor
  · rintro ⟨⟨hy, h1, h2⟩, heq⟩; have hyb : y ≤ b := by nlinarith
    rcases heq with rfl | h1eq | h2eq
    · left; left; rw [adaptedEquiv_mem_triangleSide_iff]; exact ⟨rfl, ⟨by nlinarith, by nlinarith⟩⟩
    · right; rw [triangleSide_symm]; exact mem_segment_to_k_of_coords t hij hik hjk
        (adaptedEquiv_zero_zero t hij hik hjk) rfl hy hyb (by linarith)
    · left; right; exact mem_segment_to_k_of_coords t hij hik hjk
        (adaptedEquiv_one_zero t hij hik hjk) rfl hy hyb (by linarith)
  · rintro ((hs | hs) | hs)
    · exact ⟨(adaptedEquiv_mem_triangleHull_iff t hij hik hjk x y).mp
        (triangleSide_subset_triangleHull t i j hs),
        Or.inl ((adaptedEquiv_mem_triangleSide_iff t hij hik hjk x y).mp hs).1⟩
    · have hp := (adaptedEquiv_mem_triangleHull_iff t hij hik hjk x y).mp
        (triangleSide_subset_triangleHull t j k hs)
      rw [triangleSide_eq_image_lineMap] at hs; obtain ⟨s, -, hse⟩ := hs
      obtain ⟨hx, hy⟩ := lineMap_coords_mem_hull t hij hik hjk
        (adaptedEquiv_one_zero t hij hik hjk) rfl hse
      exact ⟨hp, Or.inr (Or.inr (by rw [hx, hy]; ring))⟩
    · have hp := (adaptedEquiv_mem_triangleHull_iff t hij hik hjk x y).mp
        (triangleSide_subset_triangleHull t k i hs)
      rw [triangleSide_symm, triangleSide_eq_image_lineMap] at hs; obtain ⟨s, -, hse⟩ := hs
      obtain ⟨hx, hy⟩ := lineMap_coords_mem_hull t hij hik hjk
        (adaptedEquiv_zero_zero t hij hik hjk) rfl hse
      exact ⟨hp, Or.inr (Or.inl (by rw [hx, hy]; ring))⟩

section TriangleBoundary

variable (t : Affine.Triangle ℝ Plane)

/-- The topological frontier of `triangleHull t` equals the union of its three closed edges. -/
theorem frontier_triangleHull_eq :
    frontier (triangleHull t) = triangleSide t 0 1 ∪ triangleSide t 1 2 ∪ triangleSide t 2 0 :=
  frontier_triangleHull_eq_sides_of_distinct t (by decide) (by decide) (by decide)

/-- Membership in `frontier (triangleHull t)` decomposes across the three closed edges of `t`. -/
theorem mem_frontier_triangleHull_iff (p : Plane) : p ∈ frontier (triangleHull t) ↔
    p ∈ triangleSide t 0 1 ∨ p ∈ triangleSide t 1 2 ∨ p ∈ triangleSide t 2 0 := by
  rw [frontier_triangleHull_eq]; simp [or_assoc]

/-- Every closed edge `triangleSide t i j` is contained in `frontier (triangleHull t)`. -/
theorem triangleSide_subset_frontier (i j : Fin 3) :
    triangleSide t i j ⊆ frontier (triangleHull t) := by
  rw [frontier_triangleHull_eq]
  fin_cases i <;> fin_cases j <;> first
    | exact Set.subset_union_of_subset_left Set.subset_union_left _
    | exact Set.subset_union_of_subset_left Set.subset_union_right _
    | exact Set.subset_union_right
    | (rw [triangleSide_symm]; first
        | exact Set.subset_union_of_subset_left Set.subset_union_left _
        | exact Set.subset_union_of_subset_left Set.subset_union_right _
        | exact Set.subset_union_right)
    | simp [triangleSide, segment_same, left_mem_segment]

/-- Every open edge `triangleOpenSide t i j` is contained in `frontier (triangleHull t)`. -/
theorem triangleOpenSide_subset_frontier (i j : Fin 3) :
    triangleOpenSide t i j ⊆ frontier (triangleHull t) :=
  (triangleOpenSide_subset_triangleSide t i j).trans (triangleSide_subset_frontier t i j)

/-- The interior of `triangleHull t` is nonempty. -/
theorem interior_triangleHull_nonempty : (interior (triangleHull t)).Nonempty := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hb := adaptedB_pos t h01 h02 h12
  refine ⟨adaptedEquiv t h01 h02 h12
    ((1 + adaptedA t h01 h02 h12) / 3, adaptedB t h01 h02 h12 / 3), ?_⟩
  rw [adaptedEquiv_mem_interior_triangleHull_iff]; exact ⟨by linarith, by nlinarith, by nlinarith⟩

/-- No vertex of `t` belongs to `interior (triangleHull t)`. -/
theorem point_notMem_interior_triangleHull (i : Fin 3) :
    t.points i ∉ interior (triangleHull t) :=
  (disjoint_interior_frontier (s := triangleHull t)).notMem_of_mem_right
    (triangleSide_subset_frontier t i i (left_mem_triangleSide t i i))

/-- The interior of `triangleHull t` is disjoint from the vertex set of `t`. -/
theorem disjoint_interior_triangleHull_vertices :
    Disjoint (interior (triangleHull t)) (Set.range t.points) :=
  Set.disjoint_right.mpr fun _ ⟨i, hi⟩ => hi ▸ point_notMem_interior_triangleHull t i

/-- When `i ≠ j`, no vertex of `t` belongs to the open edge `triangleOpenSide t i j`. -/
theorem point_notMem_triangleOpenSide {i j : Fin 3} (hij : i ≠ j) (m : Fin 3) :
    t.points m ∉ triangleOpenSide t i j := by
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  intro hmem
  rcases (show m = i ∨ m = j ∨ m = k by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | decide) with
    rfl | rfl | rfl
  · rw [← adaptedEquiv_zero_zero t hij hik hjk,
      adaptedEquiv_mem_triangleOpenSide_iff t hij hik hjk] at hmem; exact hmem.2.1.ne rfl
  · rw [← adaptedEquiv_one_zero t hij hik hjk,
      adaptedEquiv_mem_triangleOpenSide_iff t hij hik hjk] at hmem; exact hmem.2.2.ne rfl
  · rw [← adaptedEquiv_adaptedA_adaptedB t hij hik hjk,
      adaptedEquiv_mem_triangleOpenSide_iff t hij hik hjk] at hmem
    exact (adaptedB_pos t hij hik hjk).ne' hmem.1

/-- When `i ≠ j`, the open edge `triangleOpenSide t i j` is disjoint from the vertices of `t`. -/
theorem triangleOpenSide_disjoint_vertices {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (triangleOpenSide t i j) (Set.range t.points) :=
  Set.disjoint_right.mpr fun _ ⟨m, hm⟩ => hm ▸ point_notMem_triangleOpenSide t hij m

/-- For pairwise distinct `i`, `j`, `k`, the open edges `triangleOpenSide t i j` and
`triangleOpenSide t j k` are disjoint. -/
theorem triangleOpenSide_disjoint_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : Disjoint (triangleOpenSide t i j) (triangleOpenSide t j k) := by
  refine Set.disjoint_left.mpr fun p hp1 hp2 => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (adaptedEquiv t hij hik hjk).surjective p
  rw [adaptedEquiv_mem_triangleOpenSide_iff t hij hik hjk x y] at hp1
  rw [triangleOpenSide_eq_image_lineMap] at hp2; obtain ⟨s, hs, hse⟩ := hp2
  obtain ⟨-, hy⟩ := lineMap_coords_mem_hull t hij hik hjk
    (adaptedEquiv_one_zero t hij hik hjk) rfl hse
  exact (hy ▸ mul_pos hs.1 (adaptedB_pos t hij hik hjk)).ne' hp1.1

/-- The three open edges of `t` are pairwise disjoint. -/
theorem triangleOpenSide_pairwise_disjoint :
    Disjoint (triangleOpenSide t 0 1) (triangleOpenSide t 1 2) ∧
    Disjoint (triangleOpenSide t 1 2) (triangleOpenSide t 2 0) ∧
    Disjoint (triangleOpenSide t 2 0) (triangleOpenSide t 0 1) :=
  ⟨triangleOpenSide_disjoint_of_distinct t (by decide) (by decide) (by decide),
   triangleOpenSide_disjoint_of_distinct t (by decide) (by decide) (by decide),
   triangleOpenSide_disjoint_of_distinct t (by decide) (by decide) (by decide)⟩

end TriangleBoundary

/-! ### Adapted-coordinate angle characterizations and local extremum transport -/

private theorem angle_lt_pi_div_two_iff_inner_pos {u v : Plane} :
    InnerProductGeometry.angle u v < Real.pi / 2 ↔ 0 < ⟪u, v⟫ := by
  rw [← not_le, ← not_le]
  exact not_congr InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.symm
private theorem sq_mul_neg_iff {L x : ℝ} (hL : 0 < L) : L ^ 2 * x < 0 ↔ x < 0 :=
  ⟨fun h => by nlinarith [sq_pos_of_pos hL], fun h => mul_neg_of_pos_of_neg (sq_pos_of_pos hL) h⟩

section AdaptedCoordsProps2

variable (t : Affine.Triangle ℝ Plane) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

private theorem inner_at_i :
    ⟪t.points j -ᵥ t.points i, t.points k -ᵥ t.points i⟫ =
      (adaptedScale t i j) ^ 2 * adaptedA t hij hik hjk := by
  rw [← adaptedEquiv_zero_zero t hij hik hjk, ← adaptedEquiv_one_zero t hij hik hjk,
    ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk, inner_adaptedEquiv_vsub]; ring
private theorem inner_at_j :
    ⟪t.points i -ᵥ t.points j, t.points k -ᵥ t.points j⟫ =
      (adaptedScale t i j) ^ 2 * (1 - adaptedA t hij hik hjk) := by
  rw [← adaptedEquiv_zero_zero t hij hik hjk, ← adaptedEquiv_one_zero t hij hik hjk,
    ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk, inner_adaptedEquiv_vsub]; ring
private theorem inner_at_k :
    ⟪t.points i -ᵥ t.points k, t.points j -ᵥ t.points k⟫ =
      (adaptedScale t i j) ^ 2 *
        ((adaptedB t hij hik hjk) ^ 2 - adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk)) := by
  rw [← adaptedEquiv_zero_zero t hij hik hjk, ← adaptedEquiv_one_zero t hij hik hjk,
    ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk, inner_adaptedEquiv_vsub]; ring

/-- The interior angle of `t` at `i` is less than $\pi / 2$ if and only if
`0 < adaptedA t hij hik hjk`. -/
theorem angle_at_i_lt_pi_div_two_iff :
    ∠ (t.points j) (t.points i) (t.points k) < Real.pi / 2 ↔ 0 < adaptedA t hij hik hjk := by
  rw [EuclideanGeometry.angle, angle_lt_pi_div_two_iff_inner_pos, inner_at_i t hij hik hjk]
  exact mul_pos_iff_of_pos_left (sq_pos_of_pos (adaptedScale_pos t hij))

/-- The interior angle of `t` at `i` equals $\pi / 2$ if and only if
`adaptedA t hij hik hjk = 0`. -/
theorem angle_at_i_eq_pi_div_two_iff :
    ∠ (t.points j) (t.points i) (t.points k) = Real.pi / 2 ↔ adaptedA t hij hik hjk = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    inner_at_i t hij hik hjk, mul_eq_zero]
  exact or_iff_right (sq_pos_of_pos (adaptedScale_pos t hij)).ne'

/-- The interior angle of `t` at `i` exceeds $\pi / 2$ if and only if
`adaptedA t hij hik hjk < 0`. -/
theorem angle_at_i_gt_pi_div_two_iff :
    Real.pi / 2 < ∠ (t.points j) (t.points i) (t.points k) ↔ adaptedA t hij hik hjk < 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle,
    inner_at_i t hij hik hjk]; exact sq_mul_neg_iff (adaptedScale_pos t hij)

/-- The interior angle of `t` at `j` is less than $\pi / 2$ if and only if
`adaptedA t hij hik hjk < 1`. -/
theorem angle_at_j_lt_pi_div_two_iff :
    ∠ (t.points i) (t.points j) (t.points k) < Real.pi / 2 ↔ adaptedA t hij hik hjk < 1 := by
  rw [EuclideanGeometry.angle, angle_lt_pi_div_two_iff_inner_pos, inner_at_j t hij hik hjk,
    mul_pos_iff_of_pos_left (sq_pos_of_pos (adaptedScale_pos t hij)), sub_pos]

/-- The interior angle of `t` at `j` equals $\pi / 2$ if and only if
`adaptedA t hij hik hjk = 1`. -/
theorem angle_at_j_eq_pi_div_two_iff :
    ∠ (t.points i) (t.points j) (t.points k) = Real.pi / 2 ↔ adaptedA t hij hik hjk = 1 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    inner_at_j t hij hik hjk, mul_eq_zero,
    or_iff_right (sq_pos_of_pos (adaptedScale_pos t hij)).ne', sub_eq_zero, eq_comm]

/-- The interior angle of `t` at `j` exceeds $\pi / 2$ if and only if
`1 < adaptedA t hij hik hjk`. -/
theorem angle_at_j_gt_pi_div_two_iff :
    Real.pi / 2 < ∠ (t.points i) (t.points j) (t.points k) ↔ 1 < adaptedA t hij hik hjk := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle,
    inner_at_j t hij hik hjk, sq_mul_neg_iff (adaptedScale_pos t hij), sub_neg]

/-- The interior angle of `t` at `k` is less than $\pi / 2$ if and only if
`adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk) < (adaptedB t hij hik hjk) ^ 2`. -/
theorem angle_at_k_lt_pi_div_two_iff :
    ∠ (t.points i) (t.points k) (t.points j) < Real.pi / 2 ↔
      adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk) < (adaptedB t hij hik hjk) ^ 2 := by
  rw [EuclideanGeometry.angle, angle_lt_pi_div_two_iff_inner_pos, inner_at_k t hij hik hjk,
    mul_pos_iff_of_pos_left (sq_pos_of_pos (adaptedScale_pos t hij)), sub_pos]

/-- The interior angle of `t` at `k` equals $\pi / 2$ if and only if
`adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk) = (adaptedB t hij hik hjk) ^ 2`. -/
theorem angle_at_k_eq_pi_div_two_iff :
    ∠ (t.points i) (t.points k) (t.points j) = Real.pi / 2 ↔
      adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk) = (adaptedB t hij hik hjk) ^ 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    inner_at_k t hij hik hjk, mul_eq_zero,
    or_iff_right (sq_pos_of_pos (adaptedScale_pos t hij)).ne', sub_eq_zero, eq_comm]

/-- The interior angle of `t` at `k` exceeds $\pi / 2$ if and only if
`(adaptedB t hij hik hjk) ^ 2 < adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk)`. -/
theorem angle_at_k_gt_pi_div_two_iff :
    Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j) ↔
      (adaptedB t hij hik hjk) ^ 2 < adaptedA t hij hik hjk * (1 - adaptedA t hij hik hjk) := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle,
    inner_at_k t hij hik hjk, sq_mul_neg_iff (adaptedScale_pos t hij), sub_neg]

private theorem isLocalFilter_transport (S : Set Plane) (q : ℝ × ℝ) (R : ℝ → ℝ → Prop)
    (hR : ∀ {c x y : ℝ}, 0 < c → (R (c * x) (c * y) ↔ R x y)) :
    (∀ᶠ y in nhdsWithin (adaptedEquiv t hij hik hjk q) S,
      R (triDistProd t y) (triDistProd t (adaptedEquiv t hij hik hjk q))) ↔
    (∀ᶠ p in nhdsWithin q (adaptedEquiv t hij hik hjk ⁻¹' S),
      R (coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) p.1 p.2)
        (coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) q.1 q.2)) := by
  have hc : 0 < (adaptedScale t i j) ^ 3 := pow_pos (adaptedScale_pos t hij) 3
  have ht1 : Filter.Tendsto (adaptedEquiv t hij hik hjk)
      (nhdsWithin q (adaptedEquiv t hij hik hjk ⁻¹' S))
      (nhdsWithin (adaptedEquiv t hij hik hjk q) S) :=
    ((adaptedHomeomorph t hij hik hjk).continuous.continuousWithinAt
      (s := adaptedEquiv t hij hik hjk ⁻¹' S) (x := q) |>.tendsto_nhdsWithin_image).mono_right
      (nhdsWithin_mono _ fun _ ⟨_, hx, h⟩ => h ▸ hx)
  have ht2 : Filter.Tendsto (adaptedEquiv t hij hik hjk).symm
      (nhdsWithin (adaptedEquiv t hij hik hjk q) S)
      (nhdsWithin q (adaptedEquiv t hij hik hjk ⁻¹' S)) := by
    have h0 := (adaptedHomeomorph t hij hik hjk).symm.continuous.continuousWithinAt
      (s := S) (x := adaptedEquiv t hij hik hjk q) |>.tendsto_nhdsWithin_image
    have hq : (adaptedHomeomorph t hij hik hjk).symm (adaptedEquiv t hij hik hjk q) = q := by
      rw [adaptedHomeomorph_symm_apply, (adaptedEquiv t hij hik hjk).symm_apply_apply]
    rw [hq] at h0
    exact h0.mono_right (nhdsWithin_mono _ fun _ ⟨y, hy, h⟩ => by
      rw [← h, adaptedHomeomorph_symm_apply]; simpa using hy)
  constructor
  · intro h; refine (ht1.eventually h).mono fun p hp => ?_
    rw [triDistProd_adaptedEquiv, triDistProd_adaptedEquiv] at hp; exact (hR hc).mp hp
  · intro h
    have h1 : ∀ᶠ p in nhdsWithin q (adaptedEquiv t hij hik hjk ⁻¹' S),
        R (triDistProd t (adaptedEquiv t hij hik hjk p))
          (triDistProd t (adaptedEquiv t hij hik hjk q)) :=
      h.mono fun p hp => by
        rw [triDistProd_adaptedEquiv, triDistProd_adaptedEquiv]; exact (hR hc).mpr hp
    refine (ht2.eventually h1).mono fun y hy => ?_
    rwa [AffineEquiv.apply_symm_apply] at hy

/-- Local maxima of `triDistProd t` on `S` at `adaptedEquiv t hij hik hjk q` correspond to
local maxima of `coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)` on
`adaptedEquiv t hij hik hjk ⁻¹' S` at `q`. -/
theorem isLocalMaxOn_triDistProd_iff_coordPhi (S : Set Plane) (q : ℝ × ℝ) :
    IsLocalMaxOn (triDistProd t) S (adaptedEquiv t hij hik hjk q) ↔
      IsLocalMaxOn
        (fun p : ℝ × ℝ => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) p.1 p.2)
        (adaptedEquiv t hij hik hjk ⁻¹' S) q :=
  isLocalFilter_transport t hij hik hjk S q (· ≤ ·) fun hc => mul_le_mul_iff_right₀ hc

/-- Local minima of `triDistProd t` on `S` at `adaptedEquiv t hij hik hjk q` correspond to
local minima of `coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)` on
`adaptedEquiv t hij hik hjk ⁻¹' S` at `q`. -/
theorem isLocalMinOn_triDistProd_iff_coordPhi (S : Set Plane) (q : ℝ × ℝ) :
    IsLocalMinOn (triDistProd t) S (adaptedEquiv t hij hik hjk q) ↔
      IsLocalMinOn
        (fun p : ℝ × ℝ => coordPhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) p.1 p.2)
        (adaptedEquiv t hij hik hjk ⁻¹' S) q :=
  isLocalFilter_transport t hij hik hjk S q (fun x y => y ≤ x) fun hc => mul_le_mul_iff_right₀ hc

end AdaptedCoordsProps2

end Papers.arxiv_2605_12985
