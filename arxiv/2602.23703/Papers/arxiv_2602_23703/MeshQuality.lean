module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, Wei Wang, "A Boundary
   Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703,
   https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v1),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2602_23703/README.md.
-/

public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import PaperLib.Geometry.Polygon.OrientedArea

/-!
# Planar Triangle Area, Weitzenböck's Inequality, and Knupp's Mesh Quality Metric

This module formalizes the geometric element-quality theory from Section 5 (`Mesh quality metric`)
of Zhengyu Wu, Jun Liu, and Wei Wang, *"A Boundary Integral-based Neural Operator for Mesh
Deformation"* (`arXiv:2602.23703v1`), on the canonical Euclidean plane
`EuclideanSpace ℝ (Fin 2)`:

* **Planar triangle Lebesgue area (`planarTriangleArea`)**: defined genuinely as the
  two-dimensional Lebesgue measure `MeasureTheory.volume.real (convexHull ℝ (Set.range p))` of the
  convex hull of any ordered vertex triple `p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. We establish
  nonnegativity, compatibility with `Affine.Simplex.volume` and
  `|T.toPolygon.signedArea stdPlaneOrientation|` for nondegenerate triangles
  `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, strict positivity on nondegenerate triangles,
  the unconditional $2 \times 2$ coordinate determinant formula
  `planarTriangleArea p = |(p 1 - p 0) 0 * (p 2 - p 0) 1 - (p 1 - p 0) 1 * (p 2 - p 0) 0| / 2`,
  Archimedes' squared-edge-length formula for `16 * planarTriangleArea p ^ 2`, vanishing criteria
  in terms of `¬ AffineIndependent ℝ p` and `Collinear ℝ (Set.range p)`, and invariance/scaling
  under vertex permutations, translations, Euclidean isometries, and scalar dilations.
* **Squared edge-length sum (`triangleEdgeSqSum`)**: the sum
  $\sum_{i=1}^3 l_i^2 = d(p_1, p_2)^2 + d(p_2, p_0)^2 + d(p_0, p_1)^2$, its cyclic sum
  representation, nonnegativity, triple-coincidence vanishing criterion, strict positivity on
  `Affine.Triangle`, and permutation, translation, isometry, and dilation laws.
* **Weitzenböck's inequality and exact equilateral defect identity**: the exact Finsler--Hadwiger /
  Weitzenböck algebraic defect identity
  $$\Bigl(\sum_{i=1}^3 l_i^2\Bigr)^2 - \bigl(4\sqrt{3}\,A\bigr)^2
    = 2\Bigl((l_1^2 - l_2^2)^2 + (l_2^2 - l_3^2)^2 + (l_3^2 - l_1^2)^2\Bigr)$$
  together with the coordinate sum-of-squares proof of Weitzenböck's inequality
  $4\sqrt{3}\,A(p) \le \sum_{i=1}^3 l_i(p)^2$ and its equality characterization.
* **Knupp's equilateral shape quality metric (`knuppQuality`, `triangleKnuppQuality`)**: the
  normalized ratio
  $$Q(p) = \frac{4\sqrt{3}\,A(p)}{\sum_{i=1}^3 l_i(p)^2},$$
  its sharp range $[0, 1]$ (and $(0, 1]$ on nondegenerate triangles), iff characterizations of
  $Q = 1$ (equilateral triangles) and $Q = 0$ (collinear / affinely dependent triples), the
  one-parameter sliver family `sliverVertices` satisfying $Q(\varepsilon) > 0$ for
  $\varepsilon \ne 0$ and $\lim_{\varepsilon \to 0} Q(\varepsilon) = 0$, invariance under vertex
  permutations, rigid motions / Euclidean isometries, translations, and nonzero similarities, and
  exact evaluations on `EuclideanGeometry.modelEquilateralTriangle` ($Q = 1$) and
  `EuclideanGeometry.rightIsoscelesTriangle` ($Q = \sqrt{3} / 2 \in (0, 1)$).

## Main declarations

* `Papers.arxiv_2602_23703.planarTriangleArea`,
  `Papers.arxiv_2602_23703.planarTriangleArea_points_eq_abs_signedArea`,
  `Papers.arxiv_2602_23703.planarTriangleArea_points_eq_volume`,
  `Papers.arxiv_2602_23703.planarTriangleArea_points_pos`,
  `Papers.arxiv_2602_23703.planarTriangleArea_eq_abs_det`,
  `Papers.arxiv_2602_23703.planarTriangleArea_eq_zero_iff_not_affineIndependent`,
  `Papers.arxiv_2602_23703.planarTriangleArea_eq_zero_iff_collinear`,
  `Papers.arxiv_2602_23703.planarTriangleArea_comp_perm`,
  `Papers.arxiv_2602_23703.planarTriangleArea_comp_isometry`,
  `Papers.arxiv_2602_23703.planarTriangleArea_smul`.
* `Papers.arxiv_2602_23703.triangleEdgeSqSum`,
  `Papers.arxiv_2602_23703.triangleEdgeSqSum_eq_sum`,
  `Papers.arxiv_2602_23703.triangleEdgeSqSum_eq_zero_iff`,
  `Papers.arxiv_2602_23703.triangleEdgeSqSum_points_pos`,
  `Papers.arxiv_2602_23703.triangleEdgeSqSum_comp_perm`,
  `Papers.arxiv_2602_23703.triangleEdgeSqSum_comp_isometry`,
  `Papers.arxiv_2602_23703.triangleEdgeSqSum_smul`.
* `Papers.arxiv_2602_23703.triangleEdgeSqSum_sq_sub_mul_planarTriangleArea_sq`,
  `Papers.arxiv_2602_23703.four_mul_sqrt_three_mul_planarTriangleArea_le`,
  `Papers.arxiv_2602_23703.four_mul_sqrt_three_mul_planarTriangleArea_eq_iff`.
* `Papers.arxiv_2602_23703.knuppQuality`, `Papers.arxiv_2602_23703.triangleKnuppQuality`,
  `Papers.arxiv_2602_23703.knuppQuality_mem_Icc`,
  `Papers.arxiv_2602_23703.triangleKnuppQuality_mem_Ioc`,
  `Papers.arxiv_2602_23703.knuppQuality_eq_one_iff`,
  `Papers.arxiv_2602_23703.triangleKnuppQuality_eq_one_iff`,
  `Papers.arxiv_2602_23703.knuppQuality_eq_zero_iff_planarTriangleArea_eq_zero`,
  `Papers.arxiv_2602_23703.knuppQuality_eq_zero_iff_not_affineIndependent`,
  `Papers.arxiv_2602_23703.knuppQuality_eq_zero_iff_collinear`.
* `Papers.arxiv_2602_23703.sliverVertices`,
  `Papers.arxiv_2602_23703.affineIndependent_sliverVertices`,
  `Papers.arxiv_2602_23703.knuppQuality_sliverVertices_pos`,
  `Papers.arxiv_2602_23703.tendsto_knuppQuality_sliverVertices`,
  `Papers.arxiv_2602_23703.knuppQuality_comp_perm`,
  `Papers.arxiv_2602_23703.knuppQuality_comp_isometry`,
  `Papers.arxiv_2602_23703.knuppQuality_smul`,
  `Papers.arxiv_2602_23703.knuppQuality_add_right`,
  `Papers.arxiv_2602_23703.knuppQuality_similarity`,
  `Papers.arxiv_2602_23703.triangleKnuppQuality_modelEquilateralTriangle`,
  `Papers.arxiv_2602_23703.triangleKnuppQuality_rightIsoscelesTriangle`.

## Source correspondence

* Section 5 (`Mesh quality metric`, Eq. (13)) of `arXiv:2602.23703v1`:
  - Element area $A$ and squared edge-length sum $\sum_{i=1}^3 l_i^2$:
    `planarTriangleArea`, `planarTriangleArea_eq_abs_det`, `triangleEdgeSqSum`,
    `triangleEdgeSqSum_eq_sum`.
  - Normalization constant $4\sqrt{3}$ and Eq. (13), $Q = 4\sqrt{3}\,A / \sum_{i=1}^3 l_i^2$:
    `four_mul_sqrt_three_mul_planarTriangleArea_le`, `knuppQuality`, `triangleKnuppQuality`.
  - Sharp $[0, 1]$ bounds, $Q = 1$ equilaterality, $Q = 0$ degeneracy, and $Q \to 0$ sliver
    asymptotics (line 204):
    `knuppQuality_mem_Icc`, `triangleKnuppQuality_mem_Ioc`,
    `triangleKnuppQuality_eq_one_iff`, `knuppQuality_eq_one_iff`,
    `knuppQuality_eq_zero_iff_collinear`, `sliverVertices`,
    `tendsto_knuppQuality_sliverVertices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23703

open EuclideanGeometry Filter MeasureTheory Module Set
open scoped EuclideanGeometry RealInnerProductSpace Topology

/-! ### Section 1: Planar Triangle Lebesgue Area -/

/-- Planar Lebesgue area of the (possibly degenerate) triangle spanned by an ordered vertex triple
`p : Fin 3 → EuclideanSpace ℝ (Fin 2)`, defined as the two-dimensional Lebesgue measure
`MeasureTheory.volume.real (convexHull ℝ (Set.range p))` of its convex hull. -/
noncomputable def planarTriangleArea (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  volume.real (convexHull ℝ (range p))

/-- Definitional unfolding of `planarTriangleArea`. -/
theorem planarTriangleArea_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea p = volume.real (convexHull ℝ (range p)) := by
  rfl

/-- The planar triangle area `planarTriangleArea p` is always nonnegative. -/
theorem planarTriangleArea_nonneg (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planarTriangleArea p :=
  measureReal_nonneg

/-- Vertex permutation invariance of `planarTriangleArea`. -/
@[simp, grind =]
theorem planarTriangleArea_comp_perm (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin 3)) :
    planarTriangleArea (p ∘ σ) = planarTriangleArea p := by
  rw [planarTriangleArea_def, planarTriangleArea_def, σ.surjective.range_comp]

/-- For a nondegenerate planar triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`,
`planarTriangleArea T.points` equals `|T.toPolygon.signedArea stdPlaneOrientation|`. -/
theorem planarTriangleArea_points_eq_abs_signedArea
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    planarTriangleArea T.points = |T.toPolygon.signedArea stdPlaneOrientation| :=
  T.measureReal_convexHull_eq_abs_signedArea

/-- For a nondegenerate planar triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`,
`planarTriangleArea T.points` agrees with `T.volume`. -/
@[simp, grind =]
theorem planarTriangleArea_points_eq_volume
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    planarTriangleArea T.points = T.volume := by
  rw [planarTriangleArea_points_eq_abs_signedArea, T.abs_signedArea_toPolygon_eq_volume]

/-- Every nondegenerate planar triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` has
strictly positive `planarTriangleArea T.points`. -/
theorem planarTriangleArea_points_pos
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < planarTriangleArea T.points := by
  rw [planarTriangleArea_points_eq_abs_signedArea]
  exact abs_pos.mpr (T.signedArea_toPolygon_ne_zero stdPlaneOrientation)

private lemma vec_three_eq_self (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ![p 0, p 1, p 2] = p := by
  ext i
  fin_cases i <;> rfl

/-- If `p : Fin 3 → EuclideanSpace ℝ (Fin 2)` is not affinely independent over `ℝ`, its convex hull
lies in a proper affine subspace of `ℝ²` and therefore has zero planar Lebesgue area. -/
private lemma planarTriangleArea_eq_zero_of_not_affineIndependent
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} (h : ¬ AffineIndependent ℝ p) :
    planarTriangleArea p = 0 := by
  have hcol : Collinear ℝ (range p) := collinear_iff_not_affineIndependent.mpr h
  have hdir : finrank ℝ (affineSpan ℝ (range p)).direction ≤ 1 := by
    rw [direction_affineSpan]
    exact collinear_iff_finrank_le_one.mp hcol
  have hne_top : affineSpan ℝ (range p) ≠ ⊤ := by
    intro htop
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
    omega
  have hnull : volume (convexHull ℝ (range p)) = 0 :=
    measure_mono_null (convexHull_subset_affineSpan (range p))
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ (range p)) hne_top)
  rw [planarTriangleArea_def, measureReal_def, hnull, ENNReal.toReal_zero]

/-- Expression of `planarTriangleArea p` via `stdPlaneOrientation.areaForm` holding unconditionally
for every ordered triple `p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem planarTriangleArea_eq_abs_areaForm (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea p = |stdPlaneOrientation.areaForm (p 1 - p 0) (p 2 - p 0)| / 2 := by
  by_cases hind : AffineIndependent ℝ p
  · let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨p, hind⟩
    have hT : planarTriangleArea p = |T.toPolygon.signedArea stdPlaneOrientation| :=
      planarTriangleArea_points_eq_abs_signedArea T
    rw [hT, Polygon.signedArea_three]
    have hpts : T.toPolygon 0 = p 0 ∧ T.toPolygon 1 = p 1 ∧ T.toPolygon 2 = p 2 := ⟨rfl, rfl, rfl⟩
    rw [hpts.1, hpts.2.1, hpts.2.2, vsub_eq_sub, vsub_eq_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    ring
  · rw [planarTriangleArea_eq_zero_of_not_affineIndependent hind]
    have hform : stdPlaneOrientation.areaForm (p 1 - p 0) (p 2 - p 0) = 0 := by
      by_contra hne
      apply hind
      rw [← vec_three_eq_self p, ← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
      exact hne
    rw [hform, abs_zero, zero_div]

/-- Unconditional $2 \times 2$ coordinate determinant formula for `planarTriangleArea p`, valid for
both nondegenerate and degenerate vertex triples `p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem planarTriangleArea_eq_abs_det (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea p =
      |(p 1 - p 0) 0 * (p 2 - p 0) 1 - (p 1 - p 0) 1 * (p 2 - p 0) 0| / 2 := by
  rw [planarTriangleArea_eq_abs_areaForm, stdPlaneOrientation_areaForm_apply]

/-- `planarTriangleArea p` vanishes if and only if `p` is not affinely independent over `ℝ`. -/
@[grind =]
theorem planarTriangleArea_eq_zero_iff_not_affineIndependent
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea p = 0 ↔ ¬ AffineIndependent ℝ p := by
  refine ⟨fun h0 hind ↦ ?_, planarTriangleArea_eq_zero_of_not_affineIndependent⟩
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨p, hind⟩
  exact (planarTriangleArea_points_pos T).ne' h0

/-- `planarTriangleArea p` is strictly positive if and only if `p` is affinely independent over
`ℝ`. -/
theorem planarTriangleArea_pos_iff_affineIndependent
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 < planarTriangleArea p ↔ AffineIndependent ℝ p := by
  rw [lt_iff_le_and_ne, and_iff_right (planarTriangleArea_nonneg p), ne_comm, Ne,
    planarTriangleArea_eq_zero_iff_not_affineIndependent, not_not]

/-- `planarTriangleArea p` vanishes if and only if the vertex set `Set.range p` is collinear over
`ℝ`. -/
@[grind =]
theorem planarTriangleArea_eq_zero_iff_collinear (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea p = 0 ↔ Collinear ℝ (range p) := by
  rw [planarTriangleArea_eq_zero_iff_not_affineIndependent, collinear_iff_not_affineIndependent]

private lemma dist_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Archimedes' identity expressing $16\,A(p)^2$ purely as a polynomial in the three squared edge
lengths of `p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem sixteen_mul_planarTriangleArea_sq_eq (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    16 * planarTriangleArea p ^ 2 =
      4 * dist (p 0) (p 1) ^ 2 * dist (p 2) (p 0) ^ 2 -
        (dist (p 0) (p 1) ^ 2 + dist (p 2) (p 0) ^ 2 - dist (p 1) (p 2) ^ 2) ^ 2 := by
  rw [planarTriangleArea_eq_abs_det, div_pow, sq_abs, dist_sq_fin_two, dist_sq_fin_two,
    dist_sq_fin_two]
  simp only [PiLp.sub_apply]
  ring

/-- Euclidean `Isometry` invariance of `planarTriangleArea`. -/
theorem planarTriangleArea_comp_isometry
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea (f ∘ p) = planarTriangleArea p := by
  have hsq : planarTriangleArea (f ∘ p) ^ 2 = planarTriangleArea p ^ 2 := by
    have h1 := sixteen_mul_planarTriangleArea_sq_eq (f ∘ p)
    have h2 := sixteen_mul_planarTriangleArea_sq_eq p
    simp only [Function.comp_apply, hf.dist_eq] at h1
    linarith
  exact (sq_eq_sq₀ (planarTriangleArea_nonneg _) (planarTriangleArea_nonneg _)).mp hsq

/-- Right translation invariance of `planarTriangleArea`. -/
@[simp]
theorem planarTriangleArea_add_right (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea (fun i ↦ p i + v) = planarTriangleArea p :=
  planarTriangleArea_comp_isometry (isometry_add_right v) p

/-- Left translation invariance of `planarTriangleArea`. -/
@[simp]
theorem planarTriangleArea_add_left (v : EuclideanSpace ℝ (Fin 2))
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea (fun i ↦ v + p i) = planarTriangleArea p :=
  planarTriangleArea_comp_isometry (isometry_add_left v) p

/-- Scalar dilation law for `planarTriangleArea`: scaling every vertex by `c : ℝ` multiplies the
area by `c ^ 2`. -/
@[simp]
theorem planarTriangleArea_smul (c : ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea (fun i ↦ c • p i) = c ^ 2 * planarTriangleArea p := by
  rw [planarTriangleArea_eq_abs_det, planarTriangleArea_eq_abs_det]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hfac :
      (c * p 1 0 - c * p 0 0) * (c * p 2 1 - c * p 0 1) -
        (c * p 1 1 - c * p 0 1) * (c * p 2 0 - c * p 0 0) =
      c ^ 2 * ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) := by
    ring
  rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg c), mul_div_assoc]

/-- A constant vertex triple has planar triangle area `0`. -/
@[simp]
theorem planarTriangleArea_const (x : EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea (fun _ ↦ x) = 0 := by
  rw [planarTriangleArea_eq_abs_det]
  simp

/-! ### Section 2: Sum of Squared Edge Lengths -/

/-- Sum of the three squared edge lengths
$\sum_{i=1}^3 l_i^2 = d(p_1, p_2)^2 + d(p_2, p_0)^2 + d(p_0, p_1)^2$ of a planar vertex triple
`p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def triangleEdgeSqSum (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (p 1) (p 2) ^ 2 + dist (p 2) (p 0) ^ 2 + dist (p 0) (p 1) ^ 2

/-- Definitional unfolding of `triangleEdgeSqSum`. -/
theorem triangleEdgeSqSum_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum p = dist (p 1) (p 2) ^ 2 + dist (p 2) (p 0) ^ 2 + dist (p 0) (p 1) ^ 2 := by
  rfl

/-- Cyclic `Fin 3` summation representation of `triangleEdgeSqSum`. -/
theorem triangleEdgeSqSum_eq_sum (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum p = ∑ i : Fin 3, dist (p i) (p (finRotate 3 i)) ^ 2 := by
  rw [triangleEdgeSqSum_def, Fin.sum_univ_three]
  have hrot : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
  rw [hrot.1, hrot.2.1, hrot.2.2]
  ring

/-- `triangleEdgeSqSum p` is always nonnegative. -/
theorem triangleEdgeSqSum_nonneg (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ triangleEdgeSqSum p := by
  rw [triangleEdgeSqSum_def]
  positivity

/-- `triangleEdgeSqSum p` vanishes if and only if all three vertices of `p` coincide. -/
@[grind =]
theorem triangleEdgeSqSum_eq_zero_iff (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum p = 0 ↔ p 0 = p 1 ∧ p 1 = p 2 := by
  rw [triangleEdgeSqSum_def]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ ↦ by rw [← h12, ← h01]; simp⟩
  have h01_sq : dist (p 0) (p 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (dist (p 1) (p 2)), sq_nonneg (dist (p 2) (p 0)),
      sq_nonneg (dist (p 0) (p 1))]
  have h12_sq : dist (p 1) (p 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (dist (p 1) (p 2)), sq_nonneg (dist (p 2) (p 0)),
      sq_nonneg (dist (p 0) (p 1))]
  exact ⟨dist_eq_zero.mp (sq_eq_zero_iff.mp h01_sq), dist_eq_zero.mp (sq_eq_zero_iff.mp h12_sq)⟩

/-- A constant vertex triple has `triangleEdgeSqSum` equal to `0`. -/
@[simp]
theorem triangleEdgeSqSum_const (x : EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum (fun _ ↦ x) = 0 := by
  simp [triangleEdgeSqSum_def]

/-- Every nondegenerate planar triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` has
strictly positive `triangleEdgeSqSum T.points`. -/
theorem triangleEdgeSqSum_points_pos
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < triangleEdgeSqSum T.points := by
  rw [triangleEdgeSqSum_def]
  have h01 : 0 < dist (T.points 0) (T.points 1) := T.dist_points_pos (by decide)
  positivity

private lemma two_mul_triangleEdgeSqSum_eq_double_sum (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    2 * triangleEdgeSqSum p = ∑ i : Fin 3, ∑ j : Fin 3, dist (p i) (p j) ^ 2 := by
  rw [triangleEdgeSqSum_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [dist_comm (p 1) (p 0), dist_comm (p 0) (p 2), dist_comm (p 2) (p 1)]
  ring

/-- Vertex permutation invariance of `triangleEdgeSqSum`. -/
@[simp, grind =]
theorem triangleEdgeSqSum_comp_perm (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin 3)) :
    triangleEdgeSqSum (p ∘ σ) = triangleEdgeSqSum p := by
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, dist (p (σ i)) (p (σ j)) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, dist (p i) (p j) ^ 2 := by
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, dist (p (σ i)) (p (σ j)) ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3, dist (p (σ i)) (p j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ dist (p (σ i)) (p j) ^ 2)
      _ = ∑ i : Fin 3, ∑ j : Fin 3, dist (p i) (p j) ^ 2 :=
          Equiv.sum_comp σ (fun i ↦ ∑ j : Fin 3, dist (p i) (p j) ^ 2)
  have h1 := two_mul_triangleEdgeSqSum_eq_double_sum (p ∘ σ)
  dsimp only [Function.comp_apply] at h1
  linarith [two_mul_triangleEdgeSqSum_eq_double_sum p]

/-- Euclidean `Isometry` invariance of `triangleEdgeSqSum`. -/
theorem triangleEdgeSqSum_comp_isometry
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum (f ∘ p) = triangleEdgeSqSum p := by
  simp only [triangleEdgeSqSum_def, Function.comp_apply, hf.dist_eq]

/-- Right translation invariance of `triangleEdgeSqSum`. -/
@[simp]
theorem triangleEdgeSqSum_add_right (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum (fun i ↦ p i + v) = triangleEdgeSqSum p := by
  simp only [triangleEdgeSqSum_def, dist_add_right]

/-- Left translation invariance of `triangleEdgeSqSum`. -/
@[simp]
theorem triangleEdgeSqSum_add_left (v : EuclideanSpace ℝ (Fin 2))
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum (fun i ↦ v + p i) = triangleEdgeSqSum p := by
  simp only [triangleEdgeSqSum_def, dist_add_left]

/-- Scalar dilation law for `triangleEdgeSqSum`: scaling every vertex by `c : ℝ` multiplies the
squared edge-length sum by `c ^ 2`. -/
@[simp]
theorem triangleEdgeSqSum_smul (c : ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum (fun i ↦ c • p i) = c ^ 2 * triangleEdgeSqSum p := by
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 2), dist (c • x) (c • y) ^ 2 = c ^ 2 * dist x y ^ 2 :=
    fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [triangleEdgeSqSum_def, triangleEdgeSqSum_def, hdist, hdist, hdist]
  ring

/-! ### Section 3: Weitzenböck's Inequality and Equilateral Defect Identity -/

/-- Exact Finsler--Hadwiger / Weitzenböck squared-defect identity:
$(\sum_{i=1}^3 l_i^2)^2 - (4\sqrt{3}\,A)^2 = 2((l_1^2 - l_2^2)^2 + (l_2^2 - l_3^2)^2 +
(l_3^2 - l_1^2)^2)$ for every planar vertex triple `p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem triangleEdgeSqSum_sq_sub_mul_planarTriangleArea_sq
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeSqSum p ^ 2 - (4 * Real.sqrt 3 * planarTriangleArea p) ^ 2 =
      2 * ((dist (p 1) (p 2) ^ 2 - dist (p 2) (p 0) ^ 2) ^ 2 +
        (dist (p 2) (p 0) ^ 2 - dist (p 0) (p 1) ^ 2) ^ 2 +
        (dist (p 0) (p 1) ^ 2 - dist (p 1) (p 2) ^ 2) ^ 2) := by
  have h16 := sixteen_mul_planarTriangleArea_sq_eq p
  have hsq3 : (4 * Real.sqrt 3 * planarTriangleArea p) ^ 2 =
      3 * (16 * planarTriangleArea p ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq3, h16, triangleEdgeSqSum_def]
  ring

/-- **Weitzenböck's inequality** for planar triangles:
$4\sqrt{3}\,A(p) \le \sum_{i=1}^3 l_i(p)^2$ for every ordered vertex triple
`p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem four_mul_sqrt_three_mul_planarTriangleArea_le
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    4 * Real.sqrt 3 * planarTriangleArea p ≤ triangleEdgeSqSum p := by
  let u := p 1 - p 0
  let v := p 2 - p 0
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hedge : triangleEdgeSqSum p =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (v 0 ^ 2 + v 1 ^ 2) + (u 0 ^ 2 + u 1 ^ 2) := by
    rw [triangleEdgeSqSum_def, dist_sq_fin_two, dist_sq_fin_two, dist_sq_fin_two]
    simp only [u, v, PiLp.sub_apply]
    ring
  have hsos : ∀ s : ℝ, s ^ 2 = 1 →
      triangleEdgeSqSum p - s * (2 * Real.sqrt 3 * (u 0 * v 1 - u 1 * v 0)) =
        2 * ((u 0 - v 0 / 2 - s * (Real.sqrt 3 / 2) * v 1) ^ 2 +
          (u 1 + s * (Real.sqrt 3 / 2) * v 0 - v 1 / 2) ^ 2) := by
    intro s hs
    rw [hedge]
    linear_combination -s ^ 2 * (v 0 ^ 2 + v 1 ^ 2) / 2 * h3 - 3 * (v 0 ^ 2 + v 1 ^ 2) / 2 * hs
  rw [planarTriangleArea_eq_abs_det]
  change 4 * Real.sqrt 3 * (|u 0 * v 1 - u 1 * v 0| / 2) ≤ triangleEdgeSqSum p
  rcases le_or_gt 0 (u 0 * v 1 - u 1 * v 0) with hdet | hdet
  · rw [abs_of_nonneg hdet]
    have hpos := hsos 1 (by norm_num)
    nlinarith [sq_nonneg (u 0 - v 0 / 2 - 1 * (Real.sqrt 3 / 2) * v 1),
      sq_nonneg (u 1 + 1 * (Real.sqrt 3 / 2) * v 0 - v 1 / 2)]
  · rw [abs_of_neg hdet]
    have hneg := hsos (-1) (by norm_num)
    nlinarith [sq_nonneg (u 0 - v 0 / 2 - (-1) * (Real.sqrt 3 / 2) * v 1),
      sq_nonneg (u 1 + (-1) * (Real.sqrt 3 / 2) * v 0 - v 1 / 2)]

/-- Equality holds in Weitzenböck's inequality $4\sqrt{3}\,A(p) = \sum_{i=1}^3 l_i(p)^2$ if and only
if all three side lengths of `p` are equal. -/
theorem four_mul_sqrt_three_mul_planarTriangleArea_eq_iff
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    4 * Real.sqrt 3 * planarTriangleArea p = triangleEdgeSqSum p ↔
      dist (p 0) (p 1) = dist (p 1) (p 2) ∧ dist (p 1) (p 2) = dist (p 2) (p 0) := by
  have hdef := triangleEdgeSqSum_sq_sub_mul_planarTriangleArea_sq p
  have hA_nonneg : 0 ≤ 4 * Real.sqrt 3 * planarTriangleArea p := by
    have := planarTriangleArea_nonneg p
    positivity
  refine ⟨fun heq ↦ ?_, fun ⟨h01, h12⟩ ↦ ?_⟩
  · rw [heq, sub_self] at hdef
    have h12_20 : dist (p 1) (p 2) ^ 2 = dist (p 2) (p 0) ^ 2 := by
      nlinarith [sq_nonneg (dist (p 1) (p 2) ^ 2 - dist (p 2) (p 0) ^ 2),
        sq_nonneg (dist (p 2) (p 0) ^ 2 - dist (p 0) (p 1) ^ 2),
        sq_nonneg (dist (p 0) (p 1) ^ 2 - dist (p 1) (p 2) ^ 2)]
    have h20_01 : dist (p 2) (p 0) ^ 2 = dist (p 0) (p 1) ^ 2 := by
      nlinarith [sq_nonneg (dist (p 1) (p 2) ^ 2 - dist (p 2) (p 0) ^ 2),
        sq_nonneg (dist (p 2) (p 0) ^ 2 - dist (p 0) (p 1) ^ 2),
        sq_nonneg (dist (p 0) (p 1) ^ 2 - dist (p 1) (p 2) ^ 2)]
    exact ⟨((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (h12_20.trans h20_01)).symm,
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h12_20⟩
  · have h20 : dist (p 2) (p 0) = dist (p 0) (p 1) := (h01.trans h12).symm
    rw [← h01, h20] at hdef
    have hsq : (4 * Real.sqrt 3 * planarTriangleArea p) ^ 2 = triangleEdgeSqSum p ^ 2 := by
      linarith
    exact (sq_eq_sq₀ hA_nonneg (triangleEdgeSqSum_nonneg p)).mp hsq

/-! ### Section 4: Knupp's Equilateral Shape Quality Metric $Q$ -/

/-- Knupp's equilateral shape quality metric
$Q(p) = \frac{4\sqrt{3}\,A(p)}{\sum_{i=1}^3 l_i(p)^2}$ for an ordered planar vertex triple
`p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def knuppQuality (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * Real.sqrt 3 * planarTriangleArea p / triangleEdgeSqSum p

/-- Definitional unfolding of `knuppQuality`. -/
theorem knuppQuality_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p = 4 * Real.sqrt 3 * planarTriangleArea p / triangleEdgeSqSum p := by
  rfl

/-- `knuppQuality p` is nonnegative for every planar vertex triple `p`. -/
theorem knuppQuality_nonneg (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ knuppQuality p := by
  rw [knuppQuality_def]
  have hA := planarTriangleArea_nonneg p
  have hL := triangleEdgeSqSum_nonneg p
  positivity

/-- `knuppQuality p` is bounded above by `1` for every planar vertex triple `p`. -/
theorem knuppQuality_le_one (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p ≤ 1 := by
  rw [knuppQuality_def]
  rcases eq_or_lt_of_le (triangleEdgeSqSum_nonneg p) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (four_mul_sqrt_three_mul_planarTriangleArea_le p)

/-- `knuppQuality p` lies in the closed unit interval `[0, 1]` for every planar vertex triple
`p : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem knuppQuality_mem_Icc (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p ∈ Icc 0 1 :=
  ⟨knuppQuality_nonneg p, knuppQuality_le_one p⟩

/-- A constant vertex triple has `knuppQuality` equal to `0`. -/
@[simp]
theorem knuppQuality_const (x : EuclideanSpace ℝ (Fin 2)) :
    knuppQuality (fun _ ↦ x) = 0 := by
  rw [knuppQuality_def, planarTriangleArea_const, mul_zero, zero_div]

/-- Raw-vertex equilateral characterization: `knuppQuality p = 1` if and only if all three pairwise
distances of `p` equal a common strictly positive side length `a > 0`. -/
@[grind =]
theorem knuppQuality_eq_one_iff (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p = 1 ↔
      ∃ a > 0, dist (p 0) (p 1) = a ∧ dist (p 1) (p 2) = a ∧ dist (p 2) (p 0) = a := by
  rw [knuppQuality_def]
  refine ⟨fun hq ↦ ?_, fun ⟨a, ha, h01, h12, h20⟩ ↦ ?_⟩
  · have hne : triangleEdgeSqSum p ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hq
      exact zero_ne_one hq
    have heq : 4 * Real.sqrt 3 * planarTriangleArea p = triangleEdgeSqSum p :=
      (div_eq_one_iff_eq hne).mp hq
    obtain ⟨h01, h12⟩ := (four_mul_sqrt_three_mul_planarTriangleArea_eq_iff p).mp heq
    have ha_pos : 0 < dist (p 0) (p 1) := by
      refine lt_of_le_of_ne dist_nonneg fun ha0 ↦ hne ?_
      rw [triangleEdgeSqSum_def, ← h12, ← h01, ← ha0]
      norm_num
    exact ⟨dist (p 0) (p 1), ha_pos, rfl, h01.symm, (h01.trans h12).symm⟩
  · have heq : 4 * Real.sqrt 3 * planarTriangleArea p = triangleEdgeSqSum p :=
      (four_mul_sqrt_three_mul_planarTriangleArea_eq_iff p).mpr
        ⟨h01.trans h12.symm, h12.trans h20.symm⟩
    have hpos : 0 < triangleEdgeSqSum p := by
      rw [triangleEdgeSqSum_def, h12, h20, h01]
      positivity
    exact (div_eq_one_iff_eq hpos.ne').mpr heq

/-- `knuppQuality p = 0` if and only if `planarTriangleArea p = 0`. -/
@[grind =]
theorem knuppQuality_eq_zero_iff_planarTriangleArea_eq_zero
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p = 0 ↔ planarTriangleArea p = 0 := by
  rw [knuppQuality_def, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun hA ↦ Or.inl (by rw [hA, mul_zero])⟩
  rcases h with hnum | hden
  · have h4 : (4 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hnum).resolve_left h4
  · have hle := four_mul_sqrt_three_mul_planarTriangleArea_le p
    rw [hden] at hle
    have hA0 := planarTriangleArea_nonneg p
    have h3 : 0 < (4 * Real.sqrt 3 : ℝ) := by positivity
    nlinarith

/-- `knuppQuality p = 0` if and only if `p` is not affinely independent over `ℝ`. -/
@[grind =]
theorem knuppQuality_eq_zero_iff_not_affineIndependent
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p = 0 ↔ ¬ AffineIndependent ℝ p := by
  rw [knuppQuality_eq_zero_iff_planarTriangleArea_eq_zero,
    planarTriangleArea_eq_zero_iff_not_affineIndependent]

/-- `knuppQuality p = 0` if and only if `Set.range p` is collinear over `ℝ`. -/
@[grind =]
theorem knuppQuality_eq_zero_iff_collinear (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality p = 0 ↔ Collinear ℝ (range p) := by
  rw [knuppQuality_eq_zero_iff_planarTriangleArea_eq_zero,
    planarTriangleArea_eq_zero_iff_collinear]

/-- `knuppQuality p` is strictly positive if and only if `p` is affinely independent over `ℝ`. -/
theorem knuppQuality_pos_iff_affineIndependent
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 < knuppQuality p ↔ AffineIndependent ℝ p := by
  rw [lt_iff_le_and_ne, and_iff_right (knuppQuality_nonneg p), ne_comm, Ne,
    knuppQuality_eq_zero_iff_not_affineIndependent, not_not]

/-- Every planar vertex triple with `knuppQuality p = 1` is affinely independent over `ℝ`. -/
theorem affineIndependent_of_knuppQuality_eq_one {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : knuppQuality p = 1) : AffineIndependent ℝ p :=
  (knuppQuality_pos_iff_affineIndependent p).mp (h ▸ zero_lt_one)

/-! ### Section 5: Geometric Symmetries of `knuppQuality` -/

/-- Vertex permutation invariance of `knuppQuality`. -/
@[simp, grind =]
theorem knuppQuality_comp_perm (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin 3)) :
    knuppQuality (p ∘ σ) = knuppQuality p := by
  rw [knuppQuality_def, knuppQuality_def, planarTriangleArea_comp_perm, triangleEdgeSqSum_comp_perm]

/-- Rigid-motion / Euclidean `Isometry` invariance of `knuppQuality`. -/
theorem knuppQuality_comp_isometry
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality (f ∘ p) = knuppQuality p := by
  rw [knuppQuality_def, knuppQuality_def, planarTriangleArea_comp_isometry hf,
    triangleEdgeSqSum_comp_isometry hf]

/-- Nonzero dilation invariance of `knuppQuality`: scaling all vertices by `c ≠ 0` preserves
$Q$. -/
theorem knuppQuality_smul {c : ℝ} (hc : c ≠ 0) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality (fun i ↦ c • p i) = knuppQuality p := by
  rw [knuppQuality_def, knuppQuality_def, planarTriangleArea_smul, triangleEdgeSqSum_smul,
    show 4 * Real.sqrt 3 * (c ^ 2 * planarTriangleArea p) =
      c ^ 2 * (4 * Real.sqrt 3 * planarTriangleArea p) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Right translation invariance of `knuppQuality`. -/
@[simp]
theorem knuppQuality_add_right (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    knuppQuality (fun i ↦ p i + v) = knuppQuality p :=
  knuppQuality_comp_isometry (isometry_add_right v) p

/-- Left translation invariance of `knuppQuality`. -/
@[simp]
theorem knuppQuality_add_left (v : EuclideanSpace ℝ (Fin 2))
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality (fun i ↦ v + p i) = knuppQuality p :=
  knuppQuality_comp_isometry (isometry_add_left v) p

/-- Full Euclidean similarity invariance of `knuppQuality`: composing any Euclidean `Isometry`
with nonzero scaling `c ≠ 0` and translation `v` leaves $Q$ invariant. -/
theorem knuppQuality_similarity {c : ℝ} (hc : c ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (v : EuclideanSpace ℝ (Fin 2)) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    knuppQuality (fun i ↦ c • f (p i) + v) = knuppQuality p := by
  rw [knuppQuality_add_right, knuppQuality_smul hc]
  exact knuppQuality_comp_isometry hf p

/-! ### Section 6: Bundled `Affine.Triangle` Interface -/

/-- Knupp's equilateral shape quality metric
$Q(T) = \frac{4\sqrt{3}\,A(T)}{\sum_{i=1}^3 l_i(T)^2}$ of a nondegenerate planar triangle
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def triangleKnuppQuality (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  knuppQuality T.points

/-- Definitional unfolding of `triangleKnuppQuality`. -/
theorem triangleKnuppQuality_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleKnuppQuality T = knuppQuality T.points := by
  rfl

/-- Explicit formula for `triangleKnuppQuality T` in terms of `T.volume` and
`triangleEdgeSqSum T.points`. -/
theorem triangleKnuppQuality_eq_div_volume (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleKnuppQuality T =
      4 * Real.sqrt 3 * T.volume / triangleEdgeSqSum T.points := by
  rw [triangleKnuppQuality_def, knuppQuality_def, planarTriangleArea_points_eq_volume]

/-- Every nondegenerate planar triangle `T` has strictly positive quality
`0 < triangleKnuppQuality T`. -/
theorem triangleKnuppQuality_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < triangleKnuppQuality T :=
  (knuppQuality_pos_iff_affineIndependent T.points).mpr T.independent

/-- Every nondegenerate planar triangle `T` satisfies `triangleKnuppQuality T ≤ 1`. -/
theorem triangleKnuppQuality_le_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleKnuppQuality T ≤ 1 :=
  knuppQuality_le_one T.points

/-- For every nondegenerate planar triangle `T`, `triangleKnuppQuality T` belongs to `(0, 1]`. -/
theorem triangleKnuppQuality_mem_Ioc (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleKnuppQuality T ∈ Ioc 0 1 :=
  ⟨triangleKnuppQuality_pos T, triangleKnuppQuality_le_one T⟩

/-- A nondegenerate planar triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` has
`triangleKnuppQuality T = 1` if and only if `T.Equilateral`. -/
@[grind =]
theorem triangleKnuppQuality_eq_one_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleKnuppQuality T = 1 ↔ T.Equilateral := by
  rw [triangleKnuppQuality_def, knuppQuality_eq_one_iff]
  refine ⟨fun ⟨a, _, h01, h12, h20⟩ ↦ ?_, fun hT ↦ ?_⟩
  · rw [T.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
    exact ⟨h01.trans (dist_comm (T.points 0) (T.points 2) ▸ h20.symm), h01.trans h12.symm⟩
  · obtain ⟨a, ha, hdist⟩ := hT.exists_pos_dist_eq
    exact ⟨a, ha, hdist 0 1 (by decide), hdist 1 2 (by decide), hdist 2 0 (by decide)⟩

/-- A nondegenerate planar triangle `T` satisfies `triangleKnuppQuality T < 1` if and only if it is
not equilateral. -/
theorem triangleKnuppQuality_lt_one_iff_not_equilateral
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleKnuppQuality T < 1 ↔ ¬ T.Equilateral := by
  rw [(triangleKnuppQuality_le_one T).lt_iff_ne, Ne, triangleKnuppQuality_eq_one_iff]

/-! ### Section 7: Sliver Family Asymptotics and Canonical Benchmark Evaluations -/

/-- Explicit one-parameter planar sliver vertex triple $((0, 0), (1, 0), (1 / 2, \varepsilon))$ in
`EuclideanSpace ℝ (Fin 2)` of unit base and altitude $|\varepsilon|$. -/
noncomputable def sliverVertices (ε : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, ε]]

/-- Definitional unfolding of `sliverVertices`. -/
theorem sliverVertices_def (ε : ℝ) :
    sliverVertices ε = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, ε]] := by
  rfl

/-- Vertex `0` of `sliverVertices ε` is `(0, 0)`. -/
@[simp, grind =]
theorem sliverVertices_zero (ε : ℝ) : sliverVertices ε 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `sliverVertices ε` is `(1, 0)`. -/
@[simp, grind =]
theorem sliverVertices_one (ε : ℝ) : sliverVertices ε 1 = !₂[1, 0] := by rfl

/-- Vertex `2` of `sliverVertices ε` is `(1 / 2, ε)`. -/
@[simp, grind =]
theorem sliverVertices_two (ε : ℝ) : sliverVertices ε 2 = !₂[1 / 2, ε] := by rfl

/-- Exact planar area of `sliverVertices ε`: `planarTriangleArea (sliverVertices ε) = |ε| / 2`. -/
@[simp, grind =]
theorem planarTriangleArea_sliverVertices (ε : ℝ) :
    planarTriangleArea (sliverVertices ε) = |ε| / 2 := by
  rw [planarTriangleArea_eq_abs_det]
  simp

/-- Exact squared edge-length sum of `sliverVertices ε`:
`triangleEdgeSqSum (sliverVertices ε) = 3 / 2 + 2 * ε ^ 2`. -/
@[simp, grind =]
theorem triangleEdgeSqSum_sliverVertices (ε : ℝ) :
    triangleEdgeSqSum (sliverVertices ε) = 3 / 2 + 2 * ε ^ 2 := by
  rw [triangleEdgeSqSum_def, dist_sq_fin_two, dist_sq_fin_two, dist_sq_fin_two]
  simp only [sliverVertices_zero, sliverVertices_one, sliverVertices_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Closed-form quality metric of `sliverVertices ε`:
$Q(\mathrm{sliverVertices}(\varepsilon)) = \frac{4\sqrt{3}\,|\varepsilon|}{3 + 4\varepsilon^2}$. -/
theorem knuppQuality_sliverVertices_eq (ε : ℝ) :
    knuppQuality (sliverVertices ε) = 4 * Real.sqrt 3 * |ε| / (3 + 4 * ε ^ 2) := by
  rw [knuppQuality_def, planarTriangleArea_sliverVertices, triangleEdgeSqSum_sliverVertices]
  have hden : (3 / 2 + 2 * ε ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : (3 + 4 * ε ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hden, hden2]
  ring

/-- `sliverVertices ε` is affinely independent over `ℝ` if and only if `ε ≠ 0`. -/
@[simp, grind =]
theorem affineIndependent_sliverVertices_iff (ε : ℝ) :
    AffineIndependent ℝ (sliverVertices ε) ↔ ε ≠ 0 := by
  rw [← planarTriangleArea_pos_iff_affineIndependent, planarTriangleArea_sliverVertices]
  exact ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ by positivity⟩

/-- For every nonzero altitude `ε ≠ 0`, `sliverVertices ε` is affinely independent over `ℝ`. -/
theorem affineIndependent_sliverVertices {ε : ℝ} (hε : ε ≠ 0) :
    AffineIndependent ℝ (sliverVertices ε) :=
  (affineIndependent_sliverVertices_iff ε).mpr hε

/-- For every nonzero altitude `ε ≠ 0`, `sliverVertices ε` has strictly positive Knupp quality. -/
theorem knuppQuality_sliverVertices_pos {ε : ℝ} (hε : ε ≠ 0) :
    0 < knuppQuality (sliverVertices ε) :=
  (knuppQuality_pos_iff_affineIndependent (sliverVertices ε)).mpr
    (affineIndependent_sliverVertices hε)

/-- At `ε = 0`, `sliverVertices 0` is collinear and has `knuppQuality (sliverVertices 0) = 0`. -/
@[simp, grind =]
theorem knuppQuality_sliverVertices_zero :
    knuppQuality (sliverVertices 0) = 0 := by
  rw [knuppQuality_sliverVertices_eq]
  simp

/-- **Sliver asymptotic vanishing**: as the altitude $\varepsilon \to 0$, the Knupp quality of the
nondegenerate sliver family `sliverVertices ε` converges to `0`. -/
theorem tendsto_knuppQuality_sliverVertices :
    Tendsto (fun ε ↦ knuppQuality (sliverVertices ε)) (nhds 0) (nhds 0) := by
  simp_rw [knuppQuality_sliverVertices_eq]
  have hcont : ContinuousAt (fun ε : ℝ ↦ 4 * Real.sqrt 3 * |ε| / (3 + 4 * ε ^ 2)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  simpa using hcont.tendsto

/-- Exact planar area $\frac{\sqrt{3}}{4} a^2$ of `modelEquilateralVertices a` for every `a : ℝ`. -/
@[simp, grind =]
theorem planarTriangleArea_modelEquilateralVertices (a : ℝ) :
    planarTriangleArea (modelEquilateralVertices a) = Real.sqrt 3 / 4 * a ^ 2 := by
  rw [planarTriangleArea_eq_abs_det]
  simp only [PiLp.sub_apply, modelEquilateralVertices_zero, modelEquilateralVertices_one,
    modelEquilateralVertices_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hprod : (0 - a / 2) * (0 - Real.sqrt 3 / 2 * a) -
      (0 - Real.sqrt 3 / 2 * a) * (a - a / 2) = Real.sqrt 3 / 2 * a ^ 2 := by
    ring
  rw [hprod, abs_of_nonneg (by positivity)]
  ring

/-- Exact squared edge-length sum $3 a^2$ of `modelEquilateralVertices a` for every `a : ℝ`. -/
@[simp, grind =]
theorem triangleEdgeSqSum_modelEquilateralVertices (a : ℝ) :
    triangleEdgeSqSum (modelEquilateralVertices a) = 3 * a ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [triangleEdgeSqSum_def, dist_sq_fin_two, dist_sq_fin_two, dist_sq_fin_two]
  simp only [modelEquilateralVertices_zero, modelEquilateralVertices_one,
    modelEquilateralVertices_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (a ^ 2 / 2) * h3

/-- For every nonzero scale `a ≠ 0`, `modelEquilateralVertices a` has Knupp quality `1`. -/
theorem knuppQuality_modelEquilateralVertices {a : ℝ} (ha : a ≠ 0) :
    knuppQuality (modelEquilateralVertices a) = 1 := by
  rw [knuppQuality_def, planarTriangleArea_modelEquilateralVertices,
    triangleEdgeSqSum_modelEquilateralVertices]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha2 : 3 * a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
  rw [div_eq_one_iff_eq ha2]
  linear_combination a ^ 2 * h3

/-- At `a = 0`, `modelEquilateralVertices 0` collapses to the origin and has Knupp quality `0`. -/
@[simp, grind =]
theorem knuppQuality_modelEquilateralVertices_zero :
    knuppQuality (modelEquilateralVertices 0) = 0 := by
  rw [knuppQuality_def, planarTriangleArea_modelEquilateralVertices]
  simp

/-- For every `a > 0`, the canonical planar equilateral triangle `modelEquilateralTriangle a ha`
achieves the maximum Knupp quality `triangleKnuppQuality (modelEquilateralTriangle a ha) = 1`. -/
@[simp, grind =]
theorem triangleKnuppQuality_modelEquilateralTriangle {a : ℝ} (ha : 0 < a) :
    triangleKnuppQuality (modelEquilateralTriangle a ha) = 1 :=
  (triangleKnuppQuality_eq_one_iff (modelEquilateralTriangle a ha)).mpr
    (equilateral_modelEquilateralTriangle ha)

/-- Exact planar area $1 / 2$ of the standard right-isosceles vertex triple
`rightIsoscelesVertices`. -/
@[simp, grind =]
theorem planarTriangleArea_rightIsoscelesVertices :
    planarTriangleArea rightIsoscelesVertices = 1 / 2 := by
  rw [planarTriangleArea_eq_abs_det]
  simp only [PiLp.sub_apply, rightIsoscelesVertices_zero, rightIsoscelesVertices_one,
    rightIsoscelesVertices_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Exact squared edge-length sum $4$ of the standard right-isosceles vertex triple
`rightIsoscelesVertices`. -/
@[simp, grind =]
theorem triangleEdgeSqSum_rightIsoscelesVertices :
    triangleEdgeSqSum rightIsoscelesVertices = 4 := by
  rw [triangleEdgeSqSum_def, dist_sq_fin_two, dist_sq_fin_two, dist_sq_fin_two]
  simp only [rightIsoscelesVertices_zero, rightIsoscelesVertices_one,
    rightIsoscelesVertices_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Knupp quality $\sqrt{3} / 2$ of the standard right-isosceles vertex triple
`rightIsoscelesVertices`. -/
@[simp, grind =]
theorem knuppQuality_rightIsoscelesVertices :
    knuppQuality rightIsoscelesVertices = Real.sqrt 3 / 2 := by
  rw [knuppQuality_def, planarTriangleArea_rightIsoscelesVertices,
    triangleEdgeSqSum_rightIsoscelesVertices]
  ring

/-- The standard planar right-isosceles triangle `rightIsoscelesTriangle` has Knupp quality
$\sqrt{3} / 2$. -/
@[simp, grind =]
theorem triangleKnuppQuality_rightIsoscelesTriangle :
    triangleKnuppQuality rightIsoscelesTriangle = Real.sqrt 3 / 2 := by
  rw [triangleKnuppQuality_def, rightIsoscelesTriangle_points,
    knuppQuality_rightIsoscelesVertices]

/-- The Knupp quality of `rightIsoscelesTriangle` lies strictly inside `(0, 1)`. -/
theorem triangleKnuppQuality_rightIsoscelesTriangle_mem_Ioo :
    triangleKnuppQuality rightIsoscelesTriangle ∈ Ioo 0 1 :=
  ⟨triangleKnuppQuality_pos rightIsoscelesTriangle,
    (triangleKnuppQuality_lt_one_iff_not_equilateral rightIsoscelesTriangle).mpr
      not_equilateral_rightIsoscelesTriangle⟩

end Papers.arxiv_2602_23703
