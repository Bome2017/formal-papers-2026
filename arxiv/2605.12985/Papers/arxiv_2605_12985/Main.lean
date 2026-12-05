module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommy Murphy, Kevin Tran, "An optimization
   problem for triangles", arXiv:2605.12985, https://arxiv.org/abs/2605.12985. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12985/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Euclidean.Triangle
public import Papers.arxiv_2605_12985.BoundaryExtrema
public import Papers.arxiv_2605_12985.EdgeCalculus

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Main Classification Theorem, Fermat Distance-Sum Remark, and Concrete Witnesses

This module assembles the boundary reduction from `BoundaryExtrema` and the one-dimensional edge
calculus from `EdgeCalculus` to establish the full classification of local extrema of
$\varphi(p) = |pA||pB||pC|$ on a planar triangle $\Delta$ and its boundary $\partial \Delta$, the
Fermat--Torricelli distance-sum maximum remark, and concrete intended-domain triangle witnesses for
Tommy Murphy and Kevin Tran, *An optimization problem for triangles* (`arXiv:2605.12985`).

## Main declarations

* `triangleLocalMaxSet`, `triangleLocalMinSet`, `boundaryLocalMaxSet`, `boundaryLocalMinSet`:
  sets of 2D local extrema on $\Delta$ (`triangleHull t`) and boundary local extrema on
  $\partial \Delta$ (`frontier (triangleHull t)`).
* `boundaryLocalMaxSet_eq_triangleLocalMaxSet`, `triangleLocalMinSet_eq_vertices`,
  `triangleLocalMinSet_ncard`, `triangleLocalMaxSet_ncard_eq_sum`,
  `boundaryLocalMinSet_ncard_eq_three_add_sum`, `triDistProd_extrema_crude_upper_bound`:
  correspondence, exact cardinality formulas, and the Section 2 crude upper bound.
* `main_theorem_acute`, `main_theorem_right`, `main_theorem_obtuse_boundary`,
  `main_theorem_obtuse_triangleHull`, `main_theorem_obtuse`, `main_theorem`,
  `obtuse_opposite_edge_two_critPts_unique_max`: full classification across acute, right, and
  obtuse triangles, plus the horizontal inflection remark when an opposite edge has two interior
  critical points.
* `triDistSum`, `convexOn_triDistSum`, `triDistSum_max_at_opposite_shortest_edge`: Section 1
  convexity and vertex-maximum remark for $\zeta(p) = |pA| + |pB| + |pC|$.
* `acuteWitnessTriangle`, `rightWitnessTriangle`, `obtuseCaseOneWitnessTriangle`,
  `obtuseCaseTwoWitnessTriangle`, `obtuse_case_two_not_2d_local_min_counterexample`: concrete
  triangles realizing every branch of the classification and demonstrating the boundary vs. 2D
  local-minimum distinction in obtuse case (ii).

## Source correspondence

* Section 1 (Fermat--Torricelli distance-sum maximum): `triDistSum`, `convexOn_triDistSum`,
  `triDistSum_max_at_opposite_shortest_edge`.
* Section 1 & Section 4 (Main Theorem and proof): `main_theorem_acute`, `main_theorem_right`,
  `main_theorem_obtuse_boundary`, `main_theorem_obtuse_triangleHull`, `main_theorem_obtuse`,
  `main_theorem`, `obtuse_opposite_edge_two_critPts_unique_max`.
* Section 2 (crude a priori upper bound): `triDistProd_extrema_crude_upper_bound`.
* Section 3 (concrete obtuse case (i) and case (ii) witnesses): `obtuseCaseOneWitnessTriangle`,
  `obtuseCaseTwoWitnessTriangle`.

## Formalization Notes

* In `arXiv:2605.12985` Section 1, the Main Theorem statement covers acute and obtuse triangles
  only, omitting right triangles; right triangles also have 3 local maxima and 3 local minima
  (`main_theorem_right`).
* In `arXiv:2605.12985` Section 1, the Main Theorem statement mentions $\varphi : \Delta \to
  \mathbb{R}$ without explicitly restricting to $\partial \Delta$, stating that obtuse case (ii)
  has 4 local maxima and 4 local minima. As the Section 4 proof clarifies, this holds on the
  boundary $\partial \Delta$ (`main_theorem_obtuse_boundary`), whereas on the full closed triangle
  $\Delta$ there are 4 local maxima and only 3 local minima (at the vertices), since any open-edge
  boundary local minimum decreases strictly inward
  (`obtuse_case_two_not_2d_local_min_counterexample`).
-/

public section

noncomputable section

open scoped Topology EuclideanGeometry

namespace Papers.arxiv_2605_12985

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

/-! ### Extrema sets on $\Delta$ and $\partial\Delta$, finiteness, and correspondence -/

/-- Set of 2D local maxima of `triDistProd t` on `triangleHull t`. -/
@[expose] def triangleLocalMaxSet (t : Affine.Triangle ℝ Plane) : Set Plane :=
  {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p}

/-- Set of 2D local minima of `triDistProd t` on `triangleHull t`. -/
@[expose] def triangleLocalMinSet (t : Affine.Triangle ℝ Plane) : Set Plane :=
  {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p}

/-- Set of boundary local maxima of `triDistProd t` on `frontier (triangleHull t)`. -/
@[expose] def boundaryLocalMaxSet (t : Affine.Triangle ℝ Plane) : Set Plane :=
  {p ∈ frontier (triangleHull t) | IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p}

/-- Set of boundary local minima of `triDistProd t` on `frontier (triangleHull t)`. -/
@[expose] def boundaryLocalMinSet (t : Affine.Triangle ℝ Plane) : Set Plane :=
  {p ∈ frontier (triangleHull t) | IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p}

theorem triangleLocalMaxSet_def (t : Affine.Triangle ℝ Plane) :
    triangleLocalMaxSet t =
      {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p} := rfl

theorem triangleLocalMinSet_def (t : Affine.Triangle ℝ Plane) :
    triangleLocalMinSet t =
      {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p} := rfl

theorem boundaryLocalMaxSet_def (t : Affine.Triangle ℝ Plane) :
    boundaryLocalMaxSet t =
      {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p} := rfl

theorem boundaryLocalMinSet_def (t : Affine.Triangle ℝ Plane) :
    boundaryLocalMinSet t =
      {p ∈ frontier (triangleHull t) |
        IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p} := rfl

/-- Boundary local maxima coincide with 2D local maxima on the closed triangle. -/
theorem boundaryLocalMaxSet_eq_triangleLocalMaxSet (t : Affine.Triangle ℝ Plane) :
    boundaryLocalMaxSet t = triangleLocalMaxSet t :=
  (localMaxSet_triangleHull_eq_frontier t).symm

/-- The 2D local minima on the closed triangle are precisely the three vertices. -/
theorem triangleLocalMinSet_eq_vertices (t : Affine.Triangle ℝ Plane) :
    triangleLocalMinSet t = Set.range t.points :=
  localMinSet_triangleHull_eq t

/-- For every planar triangle `t`, the set `triangleLocalMinSet t` of 2D local minima is finite. -/
theorem triangleLocalMinSet_finite (t : Affine.Triangle ℝ Plane) :
    (triangleLocalMinSet t).Finite := by
  rw [triangleLocalMinSet_eq_vertices]
  exact Set.finite_range t.points

/-- Every triangle has exactly three 2D local minima on `triangleHull t`. -/
theorem triangleLocalMinSet_ncard (t : Affine.Triangle ℝ Plane) :
    (triangleLocalMinSet t).ncard = 3 := by
  rw [triangleLocalMinSet_eq_vertices, Set.ncard_range_of_injective t.independent.injective,
    Nat.card_fin]

private theorem isLocalMaxOn_coordPhi_zero_iff (a b x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMaxOn (fun u => coordPhi a b u 0) (Set.Ioo (0 : ℝ) 1) x ↔
      IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x := by
  have heq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, edgePhi a b u = coordPhi a b u 0 :=
    fun _ hu => edgePhi_eq_coordPhi_zero a b ⟨hu.1.le, hu.2.le⟩
  constructor <;> intro h
  · filter_upwards [h, self_mem_nhdsWithin] with u hu hu_mem
    rwa [heq u hu_mem, heq x hx]
  · filter_upwards [h, self_mem_nhdsWithin] with u hu hu_mem
    rwa [← heq u hu_mem, ← heq x hx]

private theorem isLocalMinOn_coordPhi_zero_iff (a b x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMinOn (fun u => coordPhi a b u 0) (Set.Ioo (0 : ℝ) 1) x ↔
      IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x := by
  have heq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, edgePhi a b u = coordPhi a b u 0 :=
    fun _ hu => edgePhi_eq_coordPhi_zero a b ⟨hu.1.le, hu.2.le⟩
  constructor <;> intro h
  · filter_upwards [h, self_mem_nhdsWithin] with u hu hu_mem
    rwa [heq u hu_mem, heq x hx]
  · filter_upwards [h, self_mem_nhdsWithin] with u hu hu_mem
    rwa [← heq u hu_mem, ← heq x hx]

/-- `openSideLocalMaxSet` is the adapted-coordinate image of `edgeLocalMaxPts`. -/
theorem openSideLocalMaxSet_eq_image (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk =
      (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
        edgeLocalMaxPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) := by
  rw [openSideLocalMaxSet_def, edgeLocalMaxPts_def]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right (isLocalMaxOn_coordPhi_zero_iff _ _ x)

/-- `openSideLocalMinSet` is the adapted-coordinate image of `edgeLocalMinPts`. -/
theorem openSideLocalMinSet_eq_image (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMinSet t i j k hij hik hjk =
      (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
        edgeLocalMinPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) := by
  rw [openSideLocalMinSet_def, edgeLocalMinPts_def]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right (isLocalMinOn_coordPhi_zero_iff _ _ x)

/-- For every planar triangle `t` and distinct vertex indices `i`, `j`, `k`, the open-side local
maximum set `openSideLocalMaxSet t i j k hij hik hjk` is finite. -/
theorem openSideLocalMaxSet_finite (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (openSideLocalMaxSet t i j k hij hik hjk).Finite := by
  rw [openSideLocalMaxSet_eq_image]
  exact (edgeLocalMaxPts_finite (adaptedB_pos t hij hik hjk).ne').image _

/-- For every planar triangle `t` and distinct vertex indices `i`, `j`, `k`, the open-side local
minimum set `openSideLocalMinSet t i j k hij hik hjk` is finite. -/
theorem openSideLocalMinSet_finite (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (openSideLocalMinSet t i j k hij hik hjk).Finite := by
  rw [openSideLocalMinSet_eq_image]
  exact (edgeLocalMinPts_finite (adaptedB_pos t hij hik hjk).ne').image _

/-- The cardinality of `openSideLocalMaxSet t i j k hij hik hjk` equals that of the
corresponding 1D local-maximum set `edgeLocalMaxPts`. -/
theorem openSideLocalMaxSet_ncard (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (openSideLocalMaxSet t i j k hij hik hjk).ncard =
      (edgeLocalMaxPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard := by
  rw [openSideLocalMaxSet_eq_image,
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hij hik hjk)]

/-- The cardinality of `openSideLocalMinSet t i j k hij hik hjk` equals that of the
corresponding 1D local-minimum set `edgeLocalMinPts`. -/
theorem openSideLocalMinSet_ncard (t : Affine.Triangle ℝ Plane) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (openSideLocalMinSet t i j k hij hik hjk).ncard =
      (edgeLocalMinPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard := by
  rw [openSideLocalMinSet_eq_image,
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hij hik hjk)]

/-- For every planar triangle `t`, the set `triangleLocalMaxSet t` of 2D local maxima is finite. -/
theorem triangleLocalMaxSet_finite (t : Affine.Triangle ℝ Plane) :
    (triangleLocalMaxSet t).Finite := by
  rw [triangleLocalMaxSet_def, localMaxSet_triangleHull_eq]
  exact ((openSideLocalMaxSet_finite t 0 1 2 _ _ _).union
    (openSideLocalMaxSet_finite t 1 2 0 _ _ _)).union
    (openSideLocalMaxSet_finite t 2 0 1 _ _ _)

/-- For every planar triangle `t`, the boundary local-maximum set `boundaryLocalMaxSet t` is
finite. -/
theorem boundaryLocalMaxSet_finite (t : Affine.Triangle ℝ Plane) :
    (boundaryLocalMaxSet t).Finite := by
  rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet]
  exact triangleLocalMaxSet_finite t

/-- For every planar triangle `t`, the boundary local-minimum set `boundaryLocalMinSet t` is
finite. -/
theorem boundaryLocalMinSet_finite (t : Affine.Triangle ℝ Plane) :
    (boundaryLocalMinSet t).Finite := by
  rw [boundaryLocalMinSet_def, localMinSet_frontier_eq]
  exact (((Set.finite_range t.points).union
    (openSideLocalMinSet_finite t 0 1 2 _ _ _)).union
    (openSideLocalMinSet_finite t 1 2 0 _ _ _)).union
    (openSideLocalMinSet_finite t 2 0 1 _ _ _)

private theorem triangleLocalMaxSet_ncard_eq_sum_openSides (t : Affine.Triangle ℝ Plane) :
    (triangleLocalMaxSet t).ncard =
      (openSideLocalMaxSet t 0 1 2 (by decide) (by decide) (by decide)).ncard +
      (openSideLocalMaxSet t 1 2 0 (by decide) (by decide) (by decide)).ncard +
      (openSideLocalMaxSet t 2 0 1 (by decide) (by decide) (by decide)).ncard := by
  have hdisj := openSideLocalMaxSet_pairwise_disjoint t
  have hf0 := openSideLocalMaxSet_finite t 0 1 2 (by decide) (by decide) (by decide)
  have hf1 := openSideLocalMaxSet_finite t 1 2 0 (by decide) (by decide) (by decide)
  have hf2 := openSideLocalMaxSet_finite t 2 0 1 (by decide) (by decide) (by decide)
  rw [triangleLocalMaxSet_def, localMaxSet_triangleHull_eq,
    Set.ncard_union_eq (Disjoint.union_left hdisj.2.2.symm hdisj.2.1) (hf0.union hf1) hf2,
    Set.ncard_union_eq hdisj.1 hf0 hf1]

private theorem boundaryLocalMinSet_ncard_eq_three_add_openSides (t : Affine.Triangle ℝ Plane) :
    (boundaryLocalMinSet t).ncard = 3 +
      (openSideLocalMinSet t 0 1 2 (by decide) (by decide) (by decide)).ncard +
      (openSideLocalMinSet t 1 2 0 (by decide) (by decide) (by decide)).ncard +
      (openSideLocalMinSet t 2 0 1 (by decide) (by decide) (by decide)).ncard := by
  have hdisj := openSideLocalMinSet_pairwise_disjoint t
  have hv0 :=
    (openSideLocalMinSet_disjoint_vertices t 0 1 2 (by decide) (by decide) (by decide)).symm
  have hv1 :=
    (openSideLocalMinSet_disjoint_vertices t 1 2 0 (by decide) (by decide) (by decide)).symm
  have hv2 :=
    (openSideLocalMinSet_disjoint_vertices t 2 0 1 (by decide) (by decide) (by decide)).symm
  have hfv : (Set.range t.points).Finite := Set.finite_range t.points
  have hf0 := openSideLocalMinSet_finite t 0 1 2 (by decide) (by decide) (by decide)
  have hf1 := openSideLocalMinSet_finite t 1 2 0 (by decide) (by decide) (by decide)
  have hf2 := openSideLocalMinSet_finite t 2 0 1 (by decide) (by decide) (by decide)
  have hv_card : (Set.range t.points).ncard = 3 := by
    rw [Set.ncard_range_of_injective t.independent.injective, Nat.card_fin]
  rw [boundaryLocalMinSet_def, localMinSet_frontier_eq,
    Set.ncard_union_eq (Disjoint.union_left (Disjoint.union_left hv2 hdisj.2.2.symm) hdisj.2.1)
      ((hfv.union hf0).union hf1) hf2,
    Set.ncard_union_eq (Disjoint.union_left hv1 hdisj.1) (hfv.union hf0) hf1,
    Set.ncard_union_eq hv0 hfv hf0, hv_card]

/-- Exact formula for `(triangleLocalMaxSet t).ncard` as the sum of 1D open-edge maxima. -/
theorem triangleLocalMaxSet_ncard_eq_sum (t : Affine.Triangle ℝ Plane) :
    (triangleLocalMaxSet t).ncard =
      (edgeLocalMaxPts
        (adaptedA t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2))
        (adaptedB t (by decide : (0 : Fin 3) ≠ 1) (by decide)
          (by decide : (1 : Fin 3) ≠ 2))).ncard +
      (edgeLocalMaxPts
        (adaptedA t (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 0))
        (adaptedB t (by decide : (1 : Fin 3) ≠ 2) (by decide)
          (by decide : (2 : Fin 3) ≠ 0))).ncard +
      (edgeLocalMaxPts
        (adaptedA t (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide : (0 : Fin 3) ≠ 1))
        (adaptedB t (by decide : (2 : Fin 3) ≠ 0) (by decide)
          (by decide : (0 : Fin 3) ≠ 1))).ncard := by
  rw [triangleLocalMaxSet_ncard_eq_sum_openSides, openSideLocalMaxSet_ncard,
    openSideLocalMaxSet_ncard, openSideLocalMaxSet_ncard]

/-- Exact formula for `(boundaryLocalMaxSet t).ncard` as the sum of 1D open-edge maxima. -/
theorem boundaryLocalMaxSet_ncard_eq_sum (t : Affine.Triangle ℝ Plane) :
    (boundaryLocalMaxSet t).ncard =
      (edgeLocalMaxPts
        (adaptedA t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2))
        (adaptedB t (by decide : (0 : Fin 3) ≠ 1) (by decide)
          (by decide : (1 : Fin 3) ≠ 2))).ncard +
      (edgeLocalMaxPts
        (adaptedA t (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 0))
        (adaptedB t (by decide : (1 : Fin 3) ≠ 2) (by decide)
          (by decide : (2 : Fin 3) ≠ 0))).ncard +
      (edgeLocalMaxPts
        (adaptedA t (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide : (0 : Fin 3) ≠ 1))
        (adaptedB t (by decide : (2 : Fin 3) ≠ 0) (by decide)
          (by decide : (0 : Fin 3) ≠ 1))).ncard := by
  rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet, triangleLocalMaxSet_ncard_eq_sum]

/-- Exact formula for `(boundaryLocalMinSet t).ncard` as `3` plus 1D open-edge minima. -/
theorem boundaryLocalMinSet_ncard_eq_three_add_sum (t : Affine.Triangle ℝ Plane) :
    (boundaryLocalMinSet t).ncard = 3 +
      (edgeLocalMinPts
        (adaptedA t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2))
        (adaptedB t (by decide : (0 : Fin 3) ≠ 1) (by decide)
          (by decide : (1 : Fin 3) ≠ 2))).ncard +
      (edgeLocalMinPts
        (adaptedA t (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 0))
        (adaptedB t (by decide : (1 : Fin 3) ≠ 2) (by decide)
          (by decide : (2 : Fin 3) ≠ 0))).ncard +
      (edgeLocalMinPts
        (adaptedA t (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide : (0 : Fin 3) ≠ 1))
        (adaptedB t (by decide : (2 : Fin 3) ≠ 0) (by decide)
          (by decide : (0 : Fin 3) ≠ 1))).ncard := by
  rw [boundaryLocalMinSet_ncard_eq_three_add_openSides, openSideLocalMinSet_ncard,
    openSideLocalMinSet_ncard, openSideLocalMinSet_ncard]

private theorem edgeLocalExtrema_ncard_le {a b : ℝ} (hb : b ≠ 0) :
    (edgeLocalMaxPts a b).ncard ≤ 2 ∧ (edgeLocalMinPts a b).ncard ≤ 1 := by
  rcases edgePhi_localExtrema_dichotomy (a := a) hb with ⟨hmax, hmin, -⟩ | ⟨hmax, hmin, -⟩
  · exact ⟨by omega, by rw [hmin, Set.ncard_empty]; exact Nat.zero_le 1⟩
  · exact ⟨by omega, by omega⟩

/-- Crude a priori upper bound on local extrema counts for every triangle. -/
theorem triDistProd_extrema_crude_upper_bound (t : Affine.Triangle ℝ Plane) :
    (triangleLocalMaxSet t).ncard ≤ 6 ∧ (boundaryLocalMinSet t).ncard ≤ 6 ∧
      (boundaryLocalMaxSet t ∪ boundaryLocalMinSet t).ncard ≤ 12 := by
  have h0 := edgeLocalExtrema_ncard_le
    (a := adaptedA t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2))
    (adaptedB_pos t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2)).ne'
  have h1 := edgeLocalExtrema_ncard_le
    (a := adaptedA t (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 0))
    (adaptedB_pos t (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 0)).ne'
  have h2 := edgeLocalExtrema_ncard_le
    (a := adaptedA t (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide : (0 : Fin 3) ≠ 1))
    (adaptedB_pos t (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide : (0 : Fin 3) ≠ 1)).ne'
  have hmax : (triangleLocalMaxSet t).ncard ≤ 6 := by
    rw [triangleLocalMaxSet_ncard_eq_sum]; omega
  have hmin : (boundaryLocalMinSet t).ncard ≤ 6 := by
    rw [boundaryLocalMinSet_ncard_eq_three_add_sum]; omega
  have hunion : (boundaryLocalMaxSet t ∪ boundaryLocalMinSet t).ncard ≤ 12 := by
    have hle := Set.ncard_union_le (boundaryLocalMaxSet t) (boundaryLocalMinSet t)
    rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet] at hle ⊢
    omega
  exact ⟨hmax, hmin, hunion⟩

/-! ### Main Theorem across acute, right, and obtuse triangles -/

private theorem edgeExtrema_card_of_unique_max {a b x₀ : ℝ}
    (hmax : {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀})
    (hmin : {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅) :
    (edgeLocalMaxPts a b).ncard = 1 ∧ (edgeLocalMinPts a b).ncard = 0 := by
  rw [edgeLocalMaxPts_def, edgeLocalMinPts_def, hmax, hmin, Set.ncard_singleton, Set.ncard_empty]
  exact ⟨rfl, rfl⟩

private theorem not_isObtuseTriangle_edge_extrema (t : Affine.Triangle ℝ Plane)
    (ht : ¬IsObtuseTriangle t) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (edgeLocalMaxPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard = 1 ∧
      (edgeLocalMinPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard = 0 := by
  set a := adaptedA t hij hik hjk
  set b := adaptedB t hij hik hjk
  have hb : b ≠ 0 := (adaptedB_pos t hij hik hjk).ne'
  by_cases ha : a ≤ 0 ∨ 1 ≤ a
  · obtain ⟨_, _, _, hmax, hmin⟩ := prop_noninterior_opposite hb ha
    exact edgeExtrema_card_of_unique_max hmax hmin
  · rw [not_or, not_le, not_le] at ha
    have hnot : ¬Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j) := fun hgt =>
      ht ⟨i, k, j, hik, hij, hjk.symm, hgt⟩
    rw [angle_at_k_gt_pi_div_two_iff t hij hik hjk, not_lt] at hnot
    obtain ⟨_, _, _, hmax, hmin⟩ := prop_acute_or_right_opposite hb ha.1 ha.2 hnot
    exact edgeExtrema_card_of_unique_max hmax hmin

private theorem main_theorem_not_obtuse (t : Affine.Triangle ℝ Plane) (ht : ¬IsObtuseTriangle t) :
    ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∧ (triangleLocalMinSet t).ncard = 3) := by
  have h0 := not_isObtuseTriangle_edge_extrema t ht
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have h1 := not_isObtuseTriangle_edge_extrema t ht
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
  have h2 := not_isObtuseTriangle_edge_extrema t ht
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
  have htmax : (triangleLocalMaxSet t).ncard = 3 := by
    rw [triangleLocalMaxSet_ncard_eq_sum, h0.1, h1.1, h2.1]
  have hbmax : (boundaryLocalMaxSet t).ncard = 3 := by
    rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet, htmax]
  have hbmin : (boundaryLocalMinSet t).ncard = 3 := by
    rw [boundaryLocalMinSet_ncard_eq_three_add_sum, h0.2, h1.2, h2.2]
  exact ⟨⟨hbmax, hbmin⟩, ⟨htmax, triangleLocalMinSet_ncard t⟩⟩

/-- Main Theorem, acute case: every acute triangle has 3 local maxima and 3 local minima on both
its boundary $\partial\Delta$ and closed hull $\Delta$. -/
theorem main_theorem_acute (t : Affine.Triangle ℝ Plane) (ht : IsAcuteTriangle t) :
    ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∧ (triangleLocalMinSet t).ncard = 3) :=
  main_theorem_not_obtuse t ht.not_isObtuseTriangle

/-- Right-triangle counterpart (omitted from the source Main Theorem statement): every right
triangle also has 3 local maxima and 3 local minima on both $\partial\Delta$ and $\Delta$. -/
theorem main_theorem_right (t : Affine.Triangle ℝ Plane) (ht : IsRightTriangle t) :
    ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∧ (triangleLocalMinSet t).ncard = 3) :=
  main_theorem_not_obtuse t ht.not_isObtuseTriangle

private theorem triangleLocalMaxSet_ncard_eq_perm (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleLocalMaxSet t).ncard =
      (openSideLocalMaxSet t i j k hij hik hjk).ncard +
      (openSideLocalMaxSet t j k i hjk hij.symm hik.symm).ncard +
      (openSideLocalMaxSet t k i j hik.symm hjk.symm hij).ncard := by
  rw [triangleLocalMaxSet_ncard_eq_sum_openSides]
  simp only [openSideLocalMaxSet_eq_inter_triangleHull]
  have hs01 : triangleOpenSide t 1 0 = triangleOpenSide t 0 1 := triangleOpenSide_symm t 1 0
  have hs12 : triangleOpenSide t 2 1 = triangleOpenSide t 1 2 := triangleOpenSide_symm t 2 1
  have hs20 : triangleOpenSide t 0 2 = triangleOpenSide t 2 0 := triangleOpenSide_symm t 0 2
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | (simp only [hs01, hs12, hs20]; ring)
    | ring

private theorem boundaryLocalMinSet_ncard_eq_three_add_perm (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (boundaryLocalMinSet t).ncard = 3 +
      (openSideLocalMinSet t i j k hij hik hjk).ncard +
      (openSideLocalMinSet t j k i hjk hij.symm hik.symm).ncard +
      (openSideLocalMinSet t k i j hik.symm hjk.symm hij).ncard := by
  rw [boundaryLocalMinSet_ncard_eq_three_add_openSides]
  simp only [openSideLocalMinSet_eq_inter_frontier]
  have hs01 : triangleOpenSide t 1 0 = triangleOpenSide t 0 1 := triangleOpenSide_symm t 1 0
  have hs12 : triangleOpenSide t 2 1 = triangleOpenSide t 1 2 := triangleOpenSide_symm t 2 1
  have hs20 : triangleOpenSide t 0 2 = triangleOpenSide t 2 0 := triangleOpenSide_symm t 0 2
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | (simp only [hs01, hs12, hs20]; ring)
    | ring

private theorem obtuse_adjacent_sides_extrema (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j)) :
    (openSideLocalMaxSet t j k i hjk hij.symm hik.symm).ncard = 1 ∧
      (openSideLocalMinSet t j k i hjk hij.symm hik.symm).ncard = 0 ∧
    (openSideLocalMaxSet t k i j hik.symm hjk.symm hij).ncard = 1 ∧
      (openSideLocalMinSet t k i j hik.symm hjk.symm hij).ncard = 0 := by
  have hk_comm : Real.pi / 2 < ∠ (t.points j) (t.points k) (t.points i) := by
    rwa [EuclideanGeometry.angle_comm]
  have ha_jki : 1 < adaptedA t hjk hij.symm hik.symm :=
    (angle_at_j_gt_pi_div_two_iff t hjk hij.symm hik.symm).mp hk_comm
  obtain ⟨_, _, _, hmax1, hmin1⟩ :=
    prop_obtuse_opposite (adaptedB_pos t hjk hij.symm hik.symm).ne' (Or.inr ha_jki)
  have h1 := edgeExtrema_card_of_unique_max hmax1 hmin1
  have ha_kij : adaptedA t hik.symm hjk.symm hij < 0 :=
    (angle_at_i_gt_pi_div_two_iff t hik.symm hjk.symm hij).mp hk
  obtain ⟨_, _, _, hmax2, hmin2⟩ :=
    prop_obtuse_opposite (adaptedB_pos t hik.symm hjk.symm hij).ne' (Or.inl ha_kij)
  have h2 := edgeExtrema_card_of_unique_max hmax2 hmin2
  rw [openSideLocalMaxSet_ncard, openSideLocalMinSet_ncard,
    openSideLocalMaxSet_ncard, openSideLocalMinSet_ncard]
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Main Theorem, obtuse boundary case: on $\partial\Delta$, any obtuse triangle has either
(i) 3 local maxima and 3 local minima, or (ii) 4 local maxima and 4 local minima. -/
theorem main_theorem_obtuse_boundary (t : Affine.Triangle ℝ Plane) (ht : IsObtuseTriangle t) :
    ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∨
      ((boundaryLocalMaxSet t).ncard = 4 ∧ (boundaryLocalMinSet t).ncard = 4) := by
  obtain ⟨i, k, j, hik, hij, hkj, hk⟩ := ht
  have hadj := obtuse_adjacent_sides_extrema t hij hik hkj.symm hk
  rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet,
    triangleLocalMaxSet_ncard_eq_perm t hij hik hkj.symm,
    boundaryLocalMinSet_ncard_eq_three_add_perm t hij hik hkj.symm,
    openSideLocalMaxSet_ncard, openSideLocalMinSet_ncard]
  rcases edgePhi_localExtrema_dichotomy
      (a := adaptedA t hij hik hkj.symm) (adaptedB_pos t hij hik hkj.symm).ne' with
    ⟨hmax, hmin, -⟩ | ⟨hmax, hmin, -⟩
  · left
    have hmin_card :
        (edgeLocalMinPts (adaptedA t hij hik hkj.symm)
          (adaptedB t hij hik hkj.symm)).ncard = 0 := by
      rw [hmin, Set.ncard_empty]
    omega
  · right
    omega

/-- Main Theorem, obtuse 2D closed-triangle case: on $\Delta$, an obtuse triangle has 3 or 4
local maxima and always exactly 3 local minima (its three vertices). -/
theorem main_theorem_obtuse_triangleHull (t : Affine.Triangle ℝ Plane) (ht : IsObtuseTriangle t) :
    ((triangleLocalMaxSet t).ncard = 3 ∨ (triangleLocalMaxSet t).ncard = 4) ∧
      (triangleLocalMinSet t).ncard = 3 := by
  refine ⟨?_, triangleLocalMinSet_ncard t⟩
  rcases main_theorem_obtuse_boundary t ht with ⟨hmax, -⟩ | ⟨hmax, -⟩
  · left; rwa [← boundaryLocalMaxSet_eq_triangleLocalMaxSet]
  · right; rwa [← boundaryLocalMaxSet_eq_triangleLocalMaxSet]

/-- Combined obtuse-triangle classification for both $\partial\Delta$ and $\Delta$. -/
theorem main_theorem_obtuse (t : Affine.Triangle ℝ Plane) (ht : IsObtuseTriangle t) :
    (((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∨
      ((boundaryLocalMaxSet t).ncard = 4 ∧ (boundaryLocalMinSet t).ncard = 4)) ∧
    ((triangleLocalMaxSet t).ncard = 3 ∨ (triangleLocalMaxSet t).ncard = 4) ∧
    (triangleLocalMinSet t).ncard = 3 ∧
    triangleLocalMinSet t = Set.range t.points :=
  ⟨main_theorem_obtuse_boundary t ht, (main_theorem_obtuse_triangleHull t ht).1,
    (main_theorem_obtuse_triangleHull t ht).2, triangleLocalMinSet_eq_vertices t⟩

/-- Complete Main Theorem for all planar triangles (acute, right, and obtuse). -/
theorem main_theorem (t : Affine.Triangle ℝ Plane) :
    (IsAcuteTriangle t ∧
      ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∧ (triangleLocalMinSet t).ncard = 3)) ∨
    (IsRightTriangle t ∧
      ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∧ (triangleLocalMinSet t).ncard = 3)) ∨
    (IsObtuseTriangle t ∧
      (((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∨
        ((boundaryLocalMaxSet t).ncard = 4 ∧ (boundaryLocalMinSet t).ncard = 4)) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∨ (triangleLocalMaxSet t).ncard = 4) ∧
      (triangleLocalMinSet t).ncard = 3) := by
  rcases triangle_angle_trichotomy t with ⟨ha, -⟩ | ⟨-, hr, -⟩ | ⟨-, -, ho⟩
  · exact Or.inl ⟨ha, main_theorem_acute t ha⟩
  · exact Or.inr (Or.inl ⟨hr, main_theorem_right t hr⟩)
  · exact Or.inr (Or.inr ⟨ho, main_theorem_obtuse_boundary t ho,
      main_theorem_obtuse_triangleHull t ho⟩)

/-- Proof-of-Main-Theorem inflection remark: if the edge opposite the obtuse angle has exactly two
interior critical points, then the triangle lies in case (i) (3 local maxima and 3 local minima on
$\partial\Delta$), one critical point is the unique interior local maximum, and the other is a
horizontal inflection point. -/
theorem obtuse_opposite_edge_two_critPts_unique_max (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j))
    (hcard : (edgeCritPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard = 2) :
    ((boundaryLocalMaxSet t).ncard = 3 ∧ (boundaryLocalMinSet t).ncard = 3) ∧
      ((triangleLocalMaxSet t).ncard = 3 ∧ (triangleLocalMinSet t).ncard = 3) ∧
      ∃ x₀ x₁ : ℝ, x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ≠ x₁ ∧
        edgeCritPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) = {x₀, x₁} ∧
        edgeLocalMaxPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) = {x₀} ∧
        edgeLocalMinPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) = ∅ ∧
        ¬IsLocalMaxOn (edgePhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk))
          (Set.Ioo (0 : ℝ) 1) x₁ ∧
        ¬IsLocalMinOn (edgePhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk))
          (Set.Ioo (0 : ℝ) 1) x₁ ∧
        deriv (deriv (edgePhi (adaptedA t hij hik hjk) (adaptedB t hij hik hjk))) x₁ = 0 := by
  have hadj := obtuse_adjacent_sides_extrema t hij hik hjk hk
  obtain ⟨x₀, x₁, hx₀, hx₁, hne, hcrit, hmax, hmin, hnmax, hnmin, hinf⟩ :=
    edgePhi_two_critPts_inflection (adaptedB_pos t hij hik hjk).ne' hcard
  have htmax : (triangleLocalMaxSet t).ncard = 3 := by
    rw [triangleLocalMaxSet_ncard_eq_perm t hij hik hjk, openSideLocalMaxSet_ncard,
      hmax, Set.ncard_singleton, hadj.1, hadj.2.2.1]
  have hbmax : (boundaryLocalMaxSet t).ncard = 3 := by
    rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet, htmax]
  have hbmin : (boundaryLocalMinSet t).ncard = 3 := by
    rw [boundaryLocalMinSet_ncard_eq_three_add_perm t hij hik hjk, openSideLocalMinSet_ncard,
      hmin, Set.ncard_empty, hadj.2.1, hadj.2.2.2]
  exact ⟨⟨hbmax, hbmin⟩, ⟨htmax, triangleLocalMinSet_ncard t⟩,
    x₀, x₁, hx₀, hx₁, hne, hcrit, hmax, hmin, hnmax, hnmin, hinf⟩

/-! ### Section 1 Fermat--Torricelli distance-sum maximum remark -/

/-- Sum of Euclidean distances $\zeta(p) = |pA| + |pB| + |pC|$ to the three vertices of `t`. -/
@[expose] def triDistSum (t : Affine.Triangle ℝ Plane) (p : Plane) : ℝ :=
  dist p (t.points 0) + dist p (t.points 1) + dist p (t.points 2)

theorem triDistSum_def (t : Affine.Triangle ℝ Plane) (p : Plane) :
    triDistSum t p = dist p (t.points 0) + dist p (t.points 1) + dist p (t.points 2) := rfl

/-- `triDistSum t` is convex on the entire plane. -/
theorem convexOn_triDistSum (t : Affine.Triangle ℝ Plane) :
    ConvexOn ℝ Set.univ (triDistSum t) := by
  change ConvexOn ℝ Set.univ
    ((fun p => dist p (t.points 0)) + (fun p => dist p (t.points 1)) +
      (fun p => dist p (t.points 2)))
  exact ((convexOn_univ_dist (t.points 0)).add (convexOn_univ_dist (t.points 1))).add
    (convexOn_univ_dist (t.points 2))

private theorem triDistSum_vertex_add_opp (t : Affine.Triangle ℝ Plane)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triDistSum t (t.points a) + dist (t.points b) (t.points c) =
      dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
        dist (t.points 2) (t.points 0) := by
  rw [triDistSum_def]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | (simp only [dist_self]
       linarith [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 1),
         dist_comm (t.points 0) (t.points 2)])

private theorem exists_other_two_vertices (m : Fin 3) :
    ∃ a b : Fin 3, m ≠ a ∧ m ≠ b ∧ a ≠ b := by
  fin_cases m
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- `triDistSum t` achieves its global maximum on `triangleHull t` at the vertex opposite a
shortest edge of `t`. -/
theorem triDistSum_max_at_opposite_shortest_edge (t : Affine.Triangle ℝ Plane)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hshort : ∀ j k : Fin 3, j ≠ k →
      dist (t.points i₁) (t.points i₂) ≤ dist (t.points j) (t.points k)) :
    IsMaxOn (triDistSum t) (triangleHull t) (t.points i₀) := by
  intro p hp
  rw [Set.mem_ofPred_eq]
  obtain ⟨v, ⟨m, rfl⟩, hv⟩ :=
    (convexOn_triDistSum t).exists_ge_of_mem_convexHull (Set.subset_univ _) hp
  obtain ⟨j, k, hmj, hmk, hjk⟩ := exists_other_two_vertices m
  have hsum_m := triDistSum_vertex_add_opp t hmj hmk hjk
  have hsum_0 := triDistSum_vertex_add_opp t h01 h02 h12
  have hle : triDistSum t (t.points m) ≤ triDistSum t (t.points i₀) := by
    linarith [hshort j k hjk]
  exact hv.trans hle

/-! ### Concrete intended-domain witnesses and 2D local-min counterexample -/

private theorem dist_plane_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : Plane) !₂[x₂, y₂] = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- For any `a b : ℝ` with `b ≠ 0`, the three planar points `(0, 0)`, `(1, 0)`, and `(a, b)` are
affinely independent over `ℝ`. -/
theorem affineIndependent_stdTriangle (a b : ℝ) (hb : b ≠ 0) :
    AffineIndependent ℝ (![!₂[0, 0], !₂[1, 0], !₂[a, b]] : Fin 3 → Plane) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hsum m
  have hsum0 := congrArg (fun v : Plane => v 0) hsum
  have hsum1 := congrArg (fun v : Plane => v 1) hsum
  let m₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let m₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {m₁, m₂} := by
    ext ⟨x, hx⟩
    rcases fin3_cases x with rfl | rfl | rfl
    · exact absurd rfl hx
    · simp [m₁]
    · simp [m₂]
  rw [huniv, Finset.sum_pair (by decide : m₁ ≠ m₂)] at hsum0 hsum1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
    smul_eq_mul] at hsum0 hsum1
  change g m₁ * (1 - 0) + g m₂ * (a - 0) = 0 at hsum0
  change g m₁ * (0 - 0) + g m₂ * (b - 0) = 0 at hsum1
  have hg2 : g m₂ = 0 := by
    have hmul : g m₂ * b = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hb
  rw [hg2] at hsum0
  have hg1 : g m₁ = 0 := by linarith
  rcases m with ⟨x, hx⟩
  fin_cases x
  · exact absurd rfl hx
  · exact hg1
  · exact hg2

private theorem adaptedCoords_of_std {t : Affine.Triangle ℝ Plane} {a₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) (h0 : t.points 0 = !₂[0, 0]) (h1 : t.points 1 = !₂[1, 0])
    (h2 : t.points 2 = !₂[a₀, b₀]) :
    adaptedScale t 0 1 = 1 ∧
      adaptedA t (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2) = a₀ ∧
      adaptedB t (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2) = b₀ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  set a := adaptedA t h01 h02 h12
  set b := adaptedB t h01 h02 h12
  have hb : 0 < b := adaptedB_pos t h01 h02 h12
  have hL : adaptedScale t 0 1 = 1 := by
    rw [adaptedScale_def, h0, h1, dist_plane_vec2]
    norm_num
  have hd02 : √(a ^ 2 + b ^ 2) = √(a₀ ^ 2 + b₀ ^ 2) := by
    have h := dist_adaptedEquiv t h01 h02 h12 (0, 0) (a, b)
    rw [adaptedEquiv_zero_zero, adaptedEquiv_adaptedA_adaptedB, h0, h2, hL, one_mul,
      dist_plane_vec2] at h
    simpa [sub_zero, zero_sub, neg_sq] using h.symm
  have hd12 : √((1 - a) ^ 2 + b ^ 2) = √((1 - a₀) ^ 2 + b₀ ^ 2) := by
    have h := dist_adaptedEquiv t h01 h02 h12 (1, 0) (a, b)
    rw [adaptedEquiv_one_zero, adaptedEquiv_adaptedA_adaptedB, h1, h2, hL, one_mul,
      dist_plane_vec2] at h
    simpa [sub_zero, neg_sq] using h.symm
  have hsq02 : a ^ 2 + b ^ 2 = a₀ ^ 2 + b₀ ^ 2 := by
    have hsq := congrArg (· ^ 2) hd02
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hsq12 : (1 - a) ^ 2 + b ^ 2 = (1 - a₀) ^ 2 + b₀ ^ 2 := by
    have hsq := congrArg (· ^ 2) hd12
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have ha : a = a₀ := by linarith
  rw [ha] at hsq02
  have hb2 : b ^ 2 = b₀ ^ 2 := by linarith
  have hb_eq : b = b₀ := (sq_eq_sq₀ hb.le hb₀.le).mp hb2
  exact ⟨hL, ha, hb_eq⟩

private theorem adaptedEquiv_std {t : Affine.Triangle ℝ Plane} {a₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) (h0 : t.points 0 = !₂[0, 0]) (h1 : t.points 1 = !₂[1, 0])
    (h2 : t.points 2 = !₂[a₀, b₀]) (x y : ℝ) :
    adaptedEquiv t (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2) (x, y) = !₂[x, y] := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨_, ha, hb⟩ := adaptedCoords_of_std hb₀ h0 h1 h2
  set E := adaptedEquiv t h01 h02 h12
  let c₁ : ℝ := x - (y / b₀) * a₀
  let c₂ : ℝ := y / b₀
  have hpt : (x, y) = c₁ • ((1 : ℝ), (0 : ℝ)) + c₂ • (a₀, b₀) := by
    ext <;> dsimp [c₁, c₂] <;> field_simp [hb₀.ne'] <;> ring
  have hpt' : (x, y) =
      (c₁ • (((1 : ℝ), (0 : ℝ)) -ᵥ ((0 : ℝ), (0 : ℝ))) +
        c₂ • ((a₀, b₀) -ᵥ ((0 : ℝ), (0 : ℝ)))) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
    simpa [vsub_eq_sub, vadd_eq_add] using hpt
  rw [hpt', E.map_vadd]
  have hlin : ∀ u v : ℝ × ℝ, E.linear (u -ᵥ v) = E u -ᵥ E v := fun u v => by
    have h := E.map_vadd v (u -ᵥ v)
    rw [vsub_vadd] at h
    rw [h, vadd_vsub]
  rw [LinearEquiv.map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, hlin, hlin,
    adaptedEquiv_zero_zero, adaptedEquiv_one_zero, ← ha, ← hb,
    adaptedEquiv_adaptedA_adaptedB, h0, h1, h2]
  ext m
  fin_cases m <;> simp [c₁, c₂, vadd_eq_add, vsub_eq_sub]; field_simp [hb₀.ne']

private theorem acute_of_std {t : Affine.Triangle ℝ Plane} {a₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) (h0 : t.points 0 = !₂[0, 0]) (h1 : t.points 1 = !₂[1, 0])
    (h2 : t.points 2 = !₂[a₀, b₀])
    (ha0 : 0 < a₀) (ha1 : a₀ < 1) (hab : a₀ * (1 - a₀) < b₀ ^ 2) :
    IsAcuteTriangle t := by
  obtain ⟨_, ha, hb⟩ := adaptedCoords_of_std hb₀ h0 h1 h2
  rw [isAcuteTriangle_iff_angle_lt]
  have h012 : ∠ (t.points 0) (t.points 1) (t.points 2) < Real.pi / 2 :=
    (angle_at_j_lt_pi_div_two_iff t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)).mpr
      (by rwa [ha])
  have h021 : ∠ (t.points 0) (t.points 2) (t.points 1) < Real.pi / 2 :=
    (angle_at_k_lt_pi_div_two_iff t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)).mpr
      (by rwa [ha, hb])
  have h102 : ∠ (t.points 1) (t.points 0) (t.points 2) < Real.pi / 2 :=
    (angle_at_i_lt_pi_div_two_iff t (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)).mpr
      (by rwa [ha])
  rw [EuclideanGeometry.angle_comm] at h021 h102
  exact ⟨h012, h021, h102⟩

/-- Concrete acute witness triangle with vertices `(0, 0)`, `(1, 0)`, `(1/2, 1)`. -/
@[expose] def acuteWitnessTriangle : Affine.Triangle ℝ Plane :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1 / 2, 1]],
    affineIndependent_stdTriangle (1 / 2) 1 one_ne_zero⟩

/-- Explicit vertex coordinates of `acuteWitnessTriangle`. -/
@[simp] theorem acuteWitnessTriangle_points :
    acuteWitnessTriangle.points = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, 1]] := rfl

/-- `acuteWitnessTriangle` is an acute triangle. -/
theorem isAcuteTriangle_acuteWitnessTriangle : IsAcuteTriangle acuteWitnessTriangle :=
  acute_of_std one_pos rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- `acuteWitnessTriangle` has 3 local maxima and 3 local minima on both its boundary
$\partial\Delta$ and its closed hull $\Delta$. -/
theorem acuteWitnessTriangle_extrema_ncard :
    ((boundaryLocalMaxSet acuteWitnessTriangle).ncard = 3 ∧
      (boundaryLocalMinSet acuteWitnessTriangle).ncard = 3) ∧
    ((triangleLocalMaxSet acuteWitnessTriangle).ncard = 3 ∧
      (triangleLocalMinSet acuteWitnessTriangle).ncard = 3) :=
  main_theorem_acute acuteWitnessTriangle isAcuteTriangle_acuteWitnessTriangle

/-- Concrete right witness triangle with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
@[expose] def rightWitnessTriangle : Affine.Triangle ℝ Plane :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1]],
    affineIndependent_stdTriangle 0 1 one_ne_zero⟩

/-- Explicit vertex coordinates of `rightWitnessTriangle`. -/
@[simp] theorem rightWitnessTriangle_points :
    rightWitnessTriangle.points = ![!₂[0, 0], !₂[1, 0], !₂[0, 1]] := rfl

/-- `rightWitnessTriangle` is a right triangle. -/
theorem isRightTriangle_rightWitnessTriangle : IsRightTriangle rightWitnessTriangle := by
  obtain ⟨_, ha, _⟩ := adaptedCoords_of_std (t := rightWitnessTriangle) one_pos rfl rfl rfl
  rw [isRightTriangle_def]
  exact ⟨1, 0, 2, by decide, by decide, by decide,
    (angle_at_i_eq_pi_div_two_iff rightWitnessTriangle
      (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)).mpr ha⟩

/-- `rightWitnessTriangle` has 3 local maxima and 3 local minima on both its boundary
$\partial\Delta$ and its closed hull $\Delta$. -/
theorem rightWitnessTriangle_extrema_ncard :
    ((boundaryLocalMaxSet rightWitnessTriangle).ncard = 3 ∧
      (boundaryLocalMinSet rightWitnessTriangle).ncard = 3) ∧
    ((triangleLocalMaxSet rightWitnessTriangle).ncard = 3 ∧
      (triangleLocalMinSet rightWitnessTriangle).ncard = 3) :=
  main_theorem_right rightWitnessTriangle isRightTriangle_rightWitnessTriangle

private theorem obtuse_at_two_of_std {t : Affine.Triangle ℝ Plane} {a₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) (h0 : t.points 0 = !₂[0, 0]) (h1 : t.points 1 = !₂[1, 0])
    (h2 : t.points 2 = !₂[a₀, b₀]) (hab : b₀ ^ 2 < a₀ * (1 - a₀)) :
    Real.pi / 2 < ∠ (t.points 0) (t.points 2) (t.points 1) := by
  obtain ⟨_, ha, hb⟩ := adaptedCoords_of_std hb₀ h0 h1 h2
  exact (angle_at_k_gt_pi_div_two_iff t (by decide : (0 : Fin 3) ≠ 1) (by decide)
    (by decide)).mpr (by rwa [ha, hb])

/-- Concrete obtuse case (i) witness triangle with vertices `(0, 0)`, `(1, 0)`, `(1/2, 2/5)`. -/
@[expose] def obtuseCaseOneWitnessTriangle : Affine.Triangle ℝ Plane :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1 / 2, 2 / 5]],
    affineIndependent_stdTriangle (1 / 2) (2 / 5) (by norm_num)⟩

/-- Explicit vertex coordinates of `obtuseCaseOneWitnessTriangle`. -/
@[simp] theorem obtuseCaseOneWitnessTriangle_points :
    obtuseCaseOneWitnessTriangle.points = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, 2 / 5]] := rfl

/-- `obtuseCaseOneWitnessTriangle` is an obtuse triangle. -/
theorem isObtuseTriangle_obtuseCaseOneWitnessTriangle :
    IsObtuseTriangle obtuseCaseOneWitnessTriangle := by
  have hk := obtuse_at_two_of_std (t := obtuseCaseOneWitnessTriangle)
    (by norm_num) rfl rfl rfl (by norm_num)
  exact ⟨0, 2, 1, by decide, by decide, by decide, hk⟩

/-- `obtuseCaseOneWitnessTriangle` realizes obtuse case (i), having 3 local maxima and 3 local
minima on both its boundary $\partial\Delta$ and its closed hull $\Delta$. -/
theorem obtuseCaseOneWitnessTriangle_extrema_ncard :
    ((boundaryLocalMaxSet obtuseCaseOneWitnessTriangle).ncard = 3 ∧
      (boundaryLocalMinSet obtuseCaseOneWitnessTriangle).ncard = 3) ∧
    ((triangleLocalMaxSet obtuseCaseOneWitnessTriangle).ncard = 3 ∧
      (triangleLocalMinSet obtuseCaseOneWitnessTriangle).ncard = 3) := by
  set t := obtuseCaseOneWitnessTriangle
  have hk : Real.pi / 2 < ∠ (t.points 0) (t.points 2) (t.points 1) :=
    obtuse_at_two_of_std (by norm_num) rfl rfl rfl (by norm_num)
  have hadj := obtuse_adjacent_sides_extrema t (by decide : (0 : Fin 3) ≠ 1) (by decide)
    (by decide) hk
  obtain ⟨_, ha, hb⟩ := adaptedCoords_of_std (t := t) (by norm_num) rfl rfl rfl
  have h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ((2 / 5 : ℝ) ^ 2 - (x - 1 / 2) ^ 2) / ((x - 1 / 2) ^ 2 + (2 / 5) ^ 2) ^ 2 -
        (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0 := by
    intro x hx
    have hle := second_deriv_edgeLogPhi_le (1 / 2 : ℝ) (2 / 5) x
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.1.ne'
    have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_pos.mpr hx.2).ne'
    have hd : 0 < (x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2 := by positivity
    have hid : ((x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2) * (x ^ 2 + (1 - x) ^ 2) - x ^ 2 * (1 - x) ^ 2 =
        7 / 400 + 33 / 25 * (x - 1 / 2) ^ 2 + ((x - 1 / 2) ^ 2) ^ 2 := by ring
    have hnum : 0 < ((x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2) * (x ^ 2 + (1 - x) ^ 2) -
        x ^ 2 * (1 - x) ^ 2 := by rw [hid]; positivity
    have hdiff : 1 / x ^ 2 + 1 / (1 - x) ^ 2 - 1 / ((x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2) =
        (((x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2) * (x ^ 2 + (1 - x) ^ 2) - x ^ 2 * (1 - x) ^ 2) /
          (x ^ 2 * (1 - x) ^ 2 * ((x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2)) := by
      rw [div_add_div _ _ hx2.ne' h1x2.ne',
        div_sub_div _ _ (mul_ne_zero hx2.ne' h1x2.ne') hd.ne']; ring
    have hpos_diff : 0 < 1 / x ^ 2 + 1 / (1 - x) ^ 2 -
        1 / ((x - 1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2) := by
      rw [hdiff]; exact div_pos hnum (mul_pos (mul_pos hx2 h1x2) hd)
    linarith
  obtain ⟨_, _, _, _, _, _, hmax, hmin⟩ :=
    edgePhi_extrema_of_second_deriv_neg (by norm_num : (2 / 5 : ℝ) ≠ 0) h2
  have hside := edgeExtrema_card_of_unique_max hmax hmin
  have htmax : (triangleLocalMaxSet t).ncard = 3 := by
    rw [triangleLocalMaxSet_ncard_eq_sum, ha, hb, hside.1,
      ← openSideLocalMaxSet_ncard t 1 2 0 (by decide) (by decide) (by decide),
      ← openSideLocalMaxSet_ncard t 2 0 1 (by decide) (by decide) (by decide), hadj.1, hadj.2.2.1]
  have hbmax : (boundaryLocalMaxSet t).ncard = 3 := by
    rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet, htmax]
  have hbmin : (boundaryLocalMinSet t).ncard = 3 := by
    rw [boundaryLocalMinSet_ncard_eq_three_add_sum, ha, hb, hside.2,
      ← openSideLocalMinSet_ncard t 1 2 0 (by decide) (by decide) (by decide),
      ← openSideLocalMinSet_ncard t 2 0 1 (by decide) (by decide) (by decide),
      hadj.2.1, hadj.2.2.2]
  exact ⟨⟨hbmax, hbmin⟩, ⟨htmax, triangleLocalMinSet_ncard t⟩⟩

/-- Concrete obtuse case (ii) witness triangle with vertices `(0, 0)`, `(1, 0)`, `(1/2, 1/5)`. -/
@[expose] def obtuseCaseTwoWitnessTriangle : Affine.Triangle ℝ Plane :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1 / 2, 1 / 5]],
    affineIndependent_stdTriangle (1 / 2) (1 / 5) (by norm_num)⟩

/-- Explicit vertex coordinates of `obtuseCaseTwoWitnessTriangle`. -/
@[simp] theorem obtuseCaseTwoWitnessTriangle_points :
    obtuseCaseTwoWitnessTriangle.points = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, 1 / 5]] := rfl

/-- `obtuseCaseTwoWitnessTriangle` is an obtuse triangle. -/
theorem isObtuseTriangle_obtuseCaseTwoWitnessTriangle :
    IsObtuseTriangle obtuseCaseTwoWitnessTriangle := by
  have hk := obtuse_at_two_of_std (t := obtuseCaseTwoWitnessTriangle)
    (by norm_num) rfl rfl rfl (by norm_num)
  exact ⟨0, 2, 1, by decide, by decide, by decide, hk⟩

private theorem half_mem_edgeLocalMinPts_caseTwo :
    (1 / 2 : ℝ) ∈ edgeLocalMinPts (1 / 2) (1 / 5) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, nhdsWithin,
    Filter.mem_inf_principal, Metric.mem_nhds_iff]
  refine ⟨1 / 4, by norm_num, fun x hx_ball hx_ioo => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx_ball
  set u : ℝ := (x - 1 / 2) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu_lt : u < 1 / 16 := by dsimp [u]; nlinarith [hx_ball.1, hx_ball.2]
  have hpoly : 0 ≤ u * (17 / 400 - 23 / 50 * u + u ^ 2) :=
    mul_nonneg hu0 (by nlinarith [sq_nonneg u] : 0 ≤ 17 / 400 - 23 / 50 * u + u ^ 2)
  have hsq_half : (edgePhi (1 / 2) (1 / 5) (1 / 2)) ^ 2 = 1 / 400 := by
    rw [edgePhi_def, mul_pow, edgeDx_sq]; norm_num
  have hsq_x : (edgePhi (1 / 2) (1 / 5) x) ^ 2 = (1 / 4 - u) ^ 2 * (u + 1 / 25) := by
    rw [edgePhi_def, mul_pow, edgeDx_sq]
    have hx1 : x * (1 - x) = 1 / 4 - u := by dsimp [u]; ring
    have hx2 : (x - 1 / 2 : ℝ) ^ 2 + (1 / 5) ^ 2 = u + 1 / 25 := by dsimp [u]; ring
    rw [hx1, hx2]
  have hdiff : (edgePhi (1 / 2) (1 / 5) x) ^ 2 - (edgePhi (1 / 2) (1 / 5) (1 / 2)) ^ 2 =
      u * (17 / 400 - 23 / 50 * u + u ^ 2) := by rw [hsq_x, hsq_half]; ring
  have hsq_le : (edgePhi (1 / 2) (1 / 5) (1 / 2)) ^ 2 ≤ (edgePhi (1 / 2) (1 / 5) x) ^ 2 := by
    linarith
  exact (sq_le_sq₀ (edgePhi_nonneg _ _ ⟨by norm_num, by norm_num⟩)
    (edgePhi_nonneg _ _ ⟨hx_ioo.1.le, hx_ioo.2.le⟩)).mp hsq_le

/-- `obtuseCaseTwoWitnessTriangle` realizes obtuse case (ii), having 4 local maxima and 4 local
minima on its boundary $\partial\Delta$, versus 4 local maxima and 3 local minima on its closed
hull $\Delta$. -/
theorem obtuseCaseTwoWitnessTriangle_extrema_ncard :
    ((boundaryLocalMaxSet obtuseCaseTwoWitnessTriangle).ncard = 4 ∧
      (boundaryLocalMinSet obtuseCaseTwoWitnessTriangle).ncard = 4) ∧
    ((triangleLocalMaxSet obtuseCaseTwoWitnessTriangle).ncard = 4 ∧
      (triangleLocalMinSet obtuseCaseTwoWitnessTriangle).ncard = 3) := by
  set t := obtuseCaseTwoWitnessTriangle
  have hk : Real.pi / 2 < ∠ (t.points 0) (t.points 2) (t.points 1) :=
    obtuse_at_two_of_std (by norm_num) rfl rfl rfl (by norm_num)
  have hadj := obtuse_adjacent_sides_extrema t (by decide : (0 : Fin 3) ≠ 1) (by decide)
    (by decide) hk
  obtain ⟨_, ha, hb⟩ := adaptedCoords_of_std (t := t) (by norm_num) rfl rfl rfl
  have hside : (edgeLocalMaxPts (1 / 2 : ℝ) (1 / 5)).ncard = 2 ∧
      (edgeLocalMinPts (1 / 2 : ℝ) (1 / 5)).ncard = 1 := by
    rcases edgePhi_localExtrema_dichotomy (a := (1 / 2 : ℝ)) (by norm_num : (1 / 5 : ℝ) ≠ 0) with
      ⟨_, hmin_empty, -⟩ | ⟨hmax, hmin, -⟩
    · have hmem := half_mem_edgeLocalMinPts_caseTwo
      rw [hmin_empty] at hmem
      exact absurd hmem (Set.notMem_empty _)
    · exact ⟨hmax, hmin⟩
  have htmax : (triangleLocalMaxSet t).ncard = 4 := by
    rw [triangleLocalMaxSet_ncard_eq_sum, ha, hb, hside.1,
      ← openSideLocalMaxSet_ncard t 1 2 0 (by decide) (by decide) (by decide),
      ← openSideLocalMaxSet_ncard t 2 0 1 (by decide) (by decide) (by decide),
      hadj.1, hadj.2.2.1]
  have hbmax : (boundaryLocalMaxSet t).ncard = 4 := by
    rw [boundaryLocalMaxSet_eq_triangleLocalMaxSet, htmax]
  have hbmin : (boundaryLocalMinSet t).ncard = 4 := by
    rw [boundaryLocalMinSet_ncard_eq_three_add_sum, ha, hb, hside.2,
      ← openSideLocalMinSet_ncard t 1 2 0 (by decide) (by decide) (by decide),
      ← openSideLocalMinSet_ncard t 2 0 1 (by decide) (by decide) (by decide),
      hadj.2.1, hadj.2.2.2]
  exact ⟨⟨hbmax, hbmin⟩, ⟨htmax, triangleLocalMinSet_ncard t⟩⟩

/-- Genuine-carrier counterexample to 4 local minima on the closed triangle $\Delta$: for
`obtuseCaseTwoWitnessTriangle`, the midpoint `!₂[1 / 2, 0]` of the base is a boundary local minimum
in `boundaryLocalMinSet`, yet NOT a 2D local minimum on `triangleHull`, because moving strictly
inward along `!₂[1 / 2, y]` ($0 < y < 1 / 5$) stays inside `triangleHull` and strictly decreases
`triDistProd`. -/
theorem obtuse_case_two_not_2d_local_min_counterexample :
    let t := obtuseCaseTwoWitnessTriangle
    !₂[1 / 2, 0] ∈ boundaryLocalMinSet t ∧
      ¬IsLocalMinOn (triDistProd t) (triangleHull t) !₂[1 / 2, 0] ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 5),
        !₂[1 / 2, y] ∈ triangleHull t ∧
          triDistProd t !₂[1 / 2, y] < triDistProd t !₂[1 / 2, 0] := by
  intro t
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hL, ha, hb⟩ := adaptedCoords_of_std (t := t) (by norm_num) rfl rfl rfl
  have heq0 : adaptedEquiv t h01 h02 h12 (1 / 2, 0) = !₂[1 / 2, 0] :=
    adaptedEquiv_std (t := t) (by norm_num) rfl rfl rfl (1 / 2) 0
  have hmem_min : !₂[1 / 2, 0] ∈ boundaryLocalMinSet t := by
    rw [boundaryLocalMinSet_def, localMinSet_frontier_eq]
    refine Or.inl (Or.inl (Or.inr ?_))
    rw [openSideLocalMinSet_eq_image]
    refine ⟨1 / 2, ?_, heq0⟩
    rw [ha, hb]
    exact half_mem_edgeLocalMinPts_caseTwo
  have hnot_2d : ¬IsLocalMinOn (triDistProd t) (triangleHull t) !₂[1 / 2, 0] := by
    have hopen : !₂[1 / 2, 0] ∈ triangleOpenSide t 0 1 := by
      rw [← heq0, adaptedEquiv_mem_triangleOpenSide_iff]
      exact ⟨rfl, by norm_num, by norm_num⟩
    exact not_isLocalMinOn_triDistProd_triangleOpenSide t h01 hopen
  have hinward : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 5),
      !₂[1 / 2, y] ∈ triangleHull t ∧
        triDistProd t !₂[1 / 2, y] < triDistProd t !₂[1 / 2, 0] := by
    intro y hy
    have heqy : adaptedEquiv t h01 h02 h12 (1 / 2, y) = !₂[1 / 2, y] :=
      adaptedEquiv_std (t := t) (by norm_num) rfl rfl rfl (1 / 2) y
    have hy_hull : !₂[1 / 2, y] ∈ triangleHull t := by
      rw [← heqy, adaptedEquiv_mem_triangleHull_iff, ha, hb]
      exact ⟨hy.1.le, by linarith [hy.2], by linarith [hy.2]⟩
    have hy_lt : triDistProd t !₂[1 / 2, y] < triDistProd t !₂[1 / 2, 0] := by
      rw [← heqy, ← heq0, triDistProd_adaptedEquiv, triDistProd_adaptedEquiv, hL, ha, hb,
        one_pow, one_mul, one_mul, coordPhi_def, coordPhi_def]
      refine Real.sqrt_lt_sqrt (coordPhiSq_nonneg _ _ _ _) ?_
      rw [coordPhiSq_def, coordPhiSq_def]
      have hsub :
          ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) * (((1 / 2 : ℝ) - 1) ^ 2 + 0 ^ 2) *
            (((1 / 2 : ℝ) - 1 / 2) ^ 2 + (0 - 1 / 5) ^ 2) -
          ((1 / 2 : ℝ) ^ 2 + y ^ 2) * (((1 / 2 : ℝ) - 1) ^ 2 + y ^ 2) *
            (((1 / 2 : ℝ) - 1 / 2) ^ 2 + (y - 1 / 5) ^ 2) =
          ((1 / 4 : ℝ) * (1 / 5) - (1 / 4 + y ^ 2) * (1 / 5 - y)) *
            ((1 / 4 : ℝ) * (1 / 5) + (1 / 4 + y ^ 2) * (1 / 5 - y)) := by ring
      have hfac1 : 0 < (1 / 4 : ℝ) * (1 / 5) - (1 / 4 + y ^ 2) * (1 / 5 - y) := by
        have hfac_eq :
            (1 / 4 : ℝ) * (1 / 5) - (1 / 4 + y ^ 2) * (1 / 5 - y) =
              y * (1 / 4 - y / 5 + y ^ 2) := by ring
        rw [hfac_eq]
        exact mul_pos hy.1 (by nlinarith [hy.1, hy.2, sq_nonneg y])
      have hfac2 : 0 < (1 / 4 : ℝ) * (1 / 5) + (1 / 4 + y ^ 2) * (1 / 5 - y) := by
        nlinarith [hy.1, hy.2, sq_nonneg y]
      linarith [mul_pos hfac1 hfac2]
    exact ⟨hy_hull, hy_lt⟩
  exact ⟨hmem_min, hnot_2d, hinward⟩

end Papers.arxiv_2605_12985
