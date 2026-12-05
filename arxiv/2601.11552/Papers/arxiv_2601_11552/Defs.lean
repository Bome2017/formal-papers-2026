module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import PaperLib.Geometry.Euclidean.AcutePointSet
public import PaperLib.Geometry.Polygon.Basic
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Simplex

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Triangle, Acute, and Orthic Foundations (`arXiv:2601.11552`)

Core geometric definitions and structural lemmas for triangles, acute triangles, orthic feet, and
inscribed triangles in general real inner-product affine spaces (without finite-dimensionality
assumptions) for Triloki Nath and Manohar Choudhary, *Minimal Perimeter Triangle in Nonconvex
Quadrangle: Generalized Fagnano Problem* (`FNC_Final_Draft.tex`).

## Main declarations

* `Papers.arxiv_2601_11552.trianglePerimeter`: metric perimeter `dist A B + dist B C + dist C A`
  and its bridge `Papers.arxiv_2601_11552.toPolygon_perimeter_eq_trianglePerimeter`.
* `Papers.arxiv_2601_11552.triangleOfPoints`: constructing `Affine.Triangle ℝ P` from an affinely
  independent triple.
* `Papers.arxiv_2601_11552.IsAcuteTriangle`: acute-triangle predicate, symmetries,
  non-degeneracy, inner-product characterization `isAcuteTriangle_iff_inner_pos`, Mathlib bridge
  `isAcuteTriangle_iff_acuteAngled` (`Affine.Simplex.AcuteAngled`), and PaperLib bridge
  `isAcuteTriangle_iff_euclideanSpace` (`EuclideanSpace.IsAcuteTriangle`).
* `Papers.arxiv_2601_11552.orthicFoot`: orthogonal projection foot of a vertex onto the opposite
  line via `Submodule.starProjection`, altitude-foot bridges to `Affine.Simplex.altitudeFoot`,
  Pythagorean minimization, betweenness criteria, and `IsAcuteTriangle.orthic_affineIndependent`.
* `Papers.arxiv_2601_11552.IsInscribedInTriangle`: closed-side inscribed triangle predicate.

## Source correspondence

Formalizes the triangle-level notation and definitions of
`FNC_Final_Draft.tex` (Section 2, Theorem
`\label{classicalFagnanoTheorem}`, and Notation):
* Perimeter $\mathrm{per}(\triangle ABC)$: `trianglePerimeter`,
  `toPolygon_perimeter_eq_trianglePerimeter`.
* Acute triangle and orthic triangle: `IsAcuteTriangle`, `orthicFoot`, `IsInscribedInTriangle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

/-! ### Triangle Perimeter -/

section TrianglePerimeter

variable {P : Type*}

section PseudoMetric

variable [PseudoMetricSpace P]

/-- The metric perimeter `dist A B + dist B C + dist C A` of the triangle with vertices `A`, `B`,
`C`. -/
def trianglePerimeter (A B C : P) : ℝ :=
  dist A B + dist B C + dist C A

/-- Definitional unfolding of `trianglePerimeter`. -/
theorem trianglePerimeter_def (A B C : P) :
    trianglePerimeter A B C = dist A B + dist B C + dist C A := by rfl

/-- The perimeter of any triangle is nonnegative. -/
theorem trianglePerimeter_nonneg (A B C : P) : 0 ≤ trianglePerimeter A B C := by
  rw [trianglePerimeter_def]; positivity

/-- Swapping the second and third vertices preserves `trianglePerimeter`. -/
theorem trianglePerimeter_comm_right (A B C : P) :
    trianglePerimeter A C B = trianglePerimeter A B C := by
  simp only [trianglePerimeter_def, dist_comm A C, dist_comm C B, dist_comm B A]; ring

/-- Swapping the first and second vertices preserves `trianglePerimeter`. -/
theorem trianglePerimeter_comm_left (A B C : P) :
    trianglePerimeter B A C = trianglePerimeter A B C := by
  simp only [trianglePerimeter_def, dist_comm B A, dist_comm A C, dist_comm C B]; ring

/-- Cyclically rotating the vertices preserves `trianglePerimeter`. -/
theorem trianglePerimeter_rotate (A B C : P) :
    trianglePerimeter B C A = trianglePerimeter A B C := by
  simp only [trianglePerimeter_def]; ring

/-- Reversing the order of the vertices preserves `trianglePerimeter`. -/
theorem trianglePerimeter_rev (A B C : P) :
    trianglePerimeter A B C = trianglePerimeter C B A := by
  simp only [trianglePerimeter_def, dist_comm A B, dist_comm B C, dist_comm C A]; ring

end PseudoMetric

section Metric

variable [MetricSpace P]

/-- In a metric space, `trianglePerimeter A B C = 0` if and only if `A = B` and `B = C`. -/
theorem trianglePerimeter_eq_zero_iff {A B C : P} :
    trianglePerimeter A B C = 0 ↔ A = B ∧ B = C := by
  rw [trianglePerimeter_def]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hab : 0 ≤ dist A B := dist_nonneg
    have hbc : 0 ≤ dist B C := dist_nonneg
    have hca : 0 ≤ dist C A := dist_nonneg
    exact ⟨dist_eq_zero.mp (by linarith), dist_eq_zero.mp (by linarith)⟩
  · rintro ⟨rfl, rfl⟩; simp

end Metric

end TrianglePerimeter

/-- The polygon perimeter of `t.toPolygon` equals `trianglePerimeter` of its vertices. -/
theorem toPolygon_perimeter_eq_trianglePerimeter {V P : Type*} [PseudoMetricSpace P]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (t : Affine.Triangle ℝ P) :
    t.toPolygon.perimeter = trianglePerimeter (t.points 0) (t.points 1) (t.points 2) := by
  simp only [Polygon.perimeter_def, Fin.sum_univ_three, Polygon.edgeLength_def,
    trianglePerimeter_def]
  rfl

/-! ### Triangles from Affinely Independent Triples -/

section TriangleOfPoints

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Construct an `Affine.Triangle ℝ P` from three points `A`, `B`, `C` and a proof of affine
independence. -/
@[expose] def triangleOfPoints {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    Affine.Triangle ℝ P :=
  ⟨![A, B, C], h⟩

/-- Definitional unfolding of `triangleOfPoints`. -/
theorem triangleOfPoints_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    triangleOfPoints h = ⟨![A, B, C], h⟩ := rfl

/-- Vertex `0` of `triangleOfPoints h` is `A`. -/
@[simp] theorem triangleOfPoints_points_zero {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (triangleOfPoints h).points 0 = A := rfl

/-- Vertex `1` of `triangleOfPoints h` is `B`. -/
@[simp] theorem triangleOfPoints_points_one {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (triangleOfPoints h).points 1 = B := rfl

/-- Vertex `2` of `triangleOfPoints h` is `C`. -/
@[simp] theorem triangleOfPoints_points_two {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (triangleOfPoints h).points 2 = C := rfl

private lemma not_collinear_iff_affineIndependent_triple (A B C : P) :
    ¬ Collinear ℝ ({A, B, C} : Set P) ↔ AffineIndependent ℝ ![A, B, C] :=
  (affineIndependent_iff_not_collinear_set (k := ℝ)).symm

end TriangleOfPoints

/-! ### Acute Triangles -/

section AcuteTriangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma angle_lt_pi_div_two_iff_inner_pos (A B C : P) :
    ∠ A B C < π / 2 ↔ 0 < ⟪A -ᵥ B, C -ᵥ B⟫ := by
  rw [angle, ← not_le, ← not_le, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

/-- A triangle `(A, B, C)` is acute if all three interior angles `∠ B A C`, `∠ A B C`, and
`∠ A C B` are strictly less than `π / 2`. -/
def IsAcuteTriangle (A B C : P) : Prop :=
  ∠ B A C < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A C B < π / 2

/-- Definitional unfolding of `IsAcuteTriangle`. -/
theorem isAcuteTriangle_def (A B C : P) :
    IsAcuteTriangle A B C = (∠ B A C < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A C B < π / 2) := by rfl

/-- Equivalence unfolding of `IsAcuteTriangle`. -/
@[simp, grind =] theorem isAcuteTriangle_iff {A B C : P} :
    IsAcuteTriangle A B C ↔ ∠ B A C < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A C B < π / 2 := by rfl

/-- Swapping the second and third vertices preserves `IsAcuteTriangle`. -/
theorem IsAcuteTriangle.symm_right {A B C : P} (h : IsAcuteTriangle A B C) :
    IsAcuteTriangle A C B := ⟨by rw [angle_comm]; exact h.1, h.2.2, h.2.1⟩

/-- Swapping the first and second vertices preserves `IsAcuteTriangle`. -/
theorem IsAcuteTriangle.symm_left {A B C : P} (h : IsAcuteTriangle A B C) :
    IsAcuteTriangle B A C := ⟨h.2.1, h.1, by rw [angle_comm]; exact h.2.2⟩

/-- Cyclically rotating the vertices preserves `IsAcuteTriangle`. -/
theorem IsAcuteTriangle.rotate {A B C : P} (h : IsAcuteTriangle A B C) :
    IsAcuteTriangle B C A := h.symm_left.symm_right

/-- The first and second vertices of an acute triangle are distinct. -/
theorem IsAcuteTriangle.ne_ab {A B C : P} (h : IsAcuteTriangle A B C) : A ≠ B := by
  rintro rfl
  have hlt := (isAcuteTriangle_iff.mp h).1
  rw [angle_self_left] at hlt
  exact lt_irrefl _ hlt

/-- The second and third vertices of an acute triangle are distinct. -/
theorem IsAcuteTriangle.ne_bc {A B C : P} (h : IsAcuteTriangle A B C) : B ≠ C := h.rotate.ne_ab

/-- The third and first vertices of an acute triangle are distinct. -/
theorem IsAcuteTriangle.ne_ca {A B C : P} (h : IsAcuteTriangle A B C) : C ≠ A :=
  h.rotate.rotate.ne_ab

/-- The vertices of an acute triangle are not collinear. -/
theorem IsAcuteTriangle.not_collinear {A B C : P} (h : IsAcuteTriangle A B C) :
    ¬ Collinear ℝ ({A, B, C} : Set P) := by
  intro hcol
  have ⟨hA, hB, hC⟩ := isAcuteTriangle_iff.mp h
  rcases hcol.wbtw_or_wbtw_or_wbtw with hw | hw | hw
  · linarith [(Sbtw.angle₁₂₃_eq_pi ⟨hw, h.ne_ab.symm, h.ne_bc⟩), hB, Real.pi_pos]
  · have hpi : ∠ A C B = π := by
      rw [angle_comm]; exact Sbtw.angle₁₂₃_eq_pi ⟨hw, h.ne_bc.symm, h.ne_ca⟩
    linarith [hC, Real.pi_pos]
  · have hpi : ∠ B A C = π := by
      rw [angle_comm]; exact Sbtw.angle₁₂₃_eq_pi ⟨hw, h.ne_ca.symm, h.ne_ab⟩
    linarith [hA, Real.pi_pos]

/-- The vertices of an acute triangle are affinely independent. -/
theorem IsAcuteTriangle.affineIndependent {A B C : P} (h : IsAcuteTriangle A B C) :
    AffineIndependent ℝ ![A, B, C] :=
  (not_collinear_iff_affineIndependent_triple A B C).mp h.not_collinear

/-- The interior angle at `A` of an acute triangle is strictly positive. -/
theorem IsAcuteTriangle.angle_pos_A {A B C : P} (h : IsAcuteTriangle A B C) : 0 < ∠ B A C := by
  apply angle_pos_of_not_collinear
  rw [show ({B, A, C} : Set P) = {A, B, C} from Set.insert_comm B A {C}]; exact h.not_collinear

/-- The interior angle at `B` of an acute triangle is strictly positive. -/
theorem IsAcuteTriangle.angle_pos_B {A B C : P} (h : IsAcuteTriangle A B C) : 0 < ∠ A B C :=
  h.symm_left.angle_pos_A

/-- The interior angle at `C` of an acute triangle is strictly positive. -/
theorem IsAcuteTriangle.angle_pos_C {A B C : P} (h : IsAcuteTriangle A B C) : 0 < ∠ A C B :=
  h.rotate.rotate.angle_pos_A

/-- A triangle `(A, B, C)` is acute if and only if all three vertex inner products
`⟪B -ᵥ A, C -ᵥ A⟫`, `⟪A -ᵥ B, C -ᵥ B⟫`, and `⟪A -ᵥ C, B -ᵥ C⟫` are strictly positive. -/
theorem isAcuteTriangle_iff_inner_pos {A B C : P} :
    IsAcuteTriangle A B C ↔
      0 < ⟪B -ᵥ A, C -ᵥ A⟫ ∧ 0 < ⟪A -ᵥ B, C -ᵥ B⟫ ∧ 0 < ⟪A -ᵥ C, B -ᵥ C⟫ := by
  simp only [isAcuteTriangle_iff, angle_lt_pi_div_two_iff_inner_pos]

/-- Equivalence between `IsAcuteTriangle` and Mathlib's `Affine.Simplex.AcuteAngled` for
`triangleOfPoints h`. -/
theorem isAcuteTriangle_iff_acuteAngled {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    IsAcuteTriangle A B C ↔ (triangleOfPoints h).AcuteAngled := by
  rw [Affine.Triangle.acuteAngled_iff_angle_lt, isAcuteTriangle_iff]
  simp only [triangleOfPoints_points_zero, triangleOfPoints_points_one,
    triangleOfPoints_points_two]
  rw [angle_comm A C B, angle_comm C A B]
  tauto

/-- Any `IsAcuteTriangle A B C` satisfies Mathlib's `Affine.Simplex.AcuteAngled` on
`triangleOfPoints h.affineIndependent`. -/
theorem IsAcuteTriangle.acuteAngled {A B C : P} (h : IsAcuteTriangle A B C) :
    (triangleOfPoints h.affineIndependent).AcuteAngled :=
  (isAcuteTriangle_iff_acuteAngled h.affineIndependent).mp h

/-- Equivalence between `IsAcuteTriangle` and `EuclideanSpace.IsAcuteTriangle` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isAcuteTriangle_iff_euclideanSpace {n : ℕ} {A B C : EuclideanSpace ℝ (Fin n)} :
    IsAcuteTriangle A B C ↔ EuclideanSpace.IsAcuteTriangle A B C := by
  simp only [isAcuteTriangle_iff, EuclideanSpace.isAcuteTriangle_iff,
    EuclideanSpace.angle_lt_pi_div_two_iff_hasAcuteAngleAt]

end AcuteTriangle

/-! ### Orthic Foot and Altitudes -/

section OrthicFoot

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The orthogonal projection foot of `A` onto the affine line `line[ℝ, B, C]`, defined via
`Submodule.starProjection`. -/
noncomputable def orthicFoot (A B C : P) : P :=
  line[ℝ, B, C].direction.starProjection (A -ᵥ B) +ᵥ B

/-- Definitional unfolding of `orthicFoot`. -/
theorem orthicFoot_def (A B C : P) :
    orthicFoot A B C = line[ℝ, B, C].direction.starProjection (A -ᵥ B) +ᵥ B := by rfl

/-- The orthic foot `orthicFoot A B C` lies on the line `line[ℝ, B, C]`. -/
theorem orthicFoot_mem_line (A B C : P) : orthicFoot A B C ∈ line[ℝ, B, C] := by
  rw [orthicFoot_def]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _)
    (left_mem_affineSpan_pair ℝ B C)

/-- The vector `A -ᵥ orthicFoot A B C` is orthogonal to the direction of `line[ℝ, B, C]`. -/
theorem vsub_orthicFoot_mem_orthogonal (A B C : P) :
    A -ᵥ orthicFoot A B C ∈ line[ℝ, B, C].directionᗮ := by
  rw [orthicFoot_def, vsub_vadd_eq_vsub_sub]
  exact Submodule.sub_starProjection_mem_orthogonal _

private lemma direction_line_eq_span_singleton (B C : P) :
    (line[ℝ, B, C] : AffineSubspace ℝ P).direction = ℝ ∙ (C -ᵥ B) := by
  rw [_root_.direction_affineSpan, Set.pair_comm, vectorSpan_pair]

/-- Uniqueness characterization of `orthicFoot A B C`: `orthicFoot A B C = Q` if and only if
`Q ∈ line[ℝ, B, C]` and `A -ᵥ Q` is orthogonal to `line[ℝ, B, C].direction`. -/
theorem orthicFoot_eq_iff {A B C Q : P} :
    orthicFoot A B C = Q ↔ Q ∈ line[ℝ, B, C] ∧ A -ᵥ Q ∈ line[ℝ, B, C].directionᗮ := by
  refine ⟨fun h ↦ h ▸ ⟨orthicFoot_mem_line A B C, vsub_orthicFoot_mem_orthogonal A B C⟩,
    fun ⟨hQ, hperp⟩ ↦ ?_⟩
  have hQB : Q -ᵥ B ∈ line[ℝ, B, C].direction :=
    AffineSubspace.vsub_mem_direction hQ (left_mem_affineSpan_pair ℝ B C)
  have hsub : (A -ᵥ B) - (Q -ᵥ B) ∈ line[ℝ, B, C].directionᗮ := by
    rwa [vsub_sub_vsub_cancel_right]
  have hstar : line[ℝ, B, C].direction.starProjection (A -ᵥ B) = Q -ᵥ B :=
    Submodule.eq_starProjection_of_mem_orthogonal hQB hsub
  rw [orthicFoot_def, hstar, vsub_vadd]

/-- Symmetry of `orthicFoot` in the line endpoints `B` and `C`. -/
theorem orthicFoot_comm (A B C : P) : orthicFoot A B C = orthicFoot A C B := by
  refine orthicFoot_eq_iff.mpr ⟨?_, ?_⟩ <;>
    · rw [Set.pair_comm]
      first | exact orthicFoot_mem_line A C B | exact vsub_orthicFoot_mem_orthogonal A C B

/-- Explicit line-map formula for `orthicFoot A B C`:
`orthicFoot A B C = AffineMap.lineMap B C (⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2)`. -/
theorem orthicFoot_eq_lineMap (A B C : P) :
    orthicFoot A B C = AffineMap.lineMap B C (⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2) := by
  refine orthicFoot_eq_iff.mpr ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
  rw [direction_line_eq_span_singleton, Submodule.mem_orthogonal_singleton_iff_inner_left,
    AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, inner_sub_left, real_inner_smul_left]
  by_cases hbc : B = C
  · subst hbc; simp
  · have hnorm : ‖C -ᵥ B‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr (Ne.symm hbc)))
    rw [real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_self]

/-- The altitude vector `A -ᵥ orthicFoot A B C` is orthogonal to `C -ᵥ B`. -/
theorem inner_vsub_orthicFoot_eq_zero (A B C : P) :
    ⟪A -ᵥ orthicFoot A B C, C -ᵥ B⟫ = 0 := by
  have hmem := vsub_orthicFoot_mem_orthogonal A B C
  rw [direction_line_eq_span_singleton, Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
  exact hmem

/-- For every point `X ∈ line[ℝ, B, C]`, `X -ᵥ orthicFoot A B C` is orthogonal to
`A -ᵥ orthicFoot A B C`. -/
theorem inner_vsub_orthicFoot_of_mem_line {A B C X : P} (hX : X ∈ line[ℝ, B, C]) :
    ⟪X -ᵥ orthicFoot A B C, A -ᵥ orthicFoot A B C⟫ = 0 := by
  have hdir : X -ᵥ orthicFoot A B C ∈ line[ℝ, B, C].direction :=
    AffineSubspace.vsub_mem_direction hX (orthicFoot_mem_line A B C)
  exact Submodule.inner_right_of_mem_orthogonal (K := line[ℝ, B, C].direction)
    hdir (vsub_orthicFoot_mem_orthogonal A B C)

private lemma orthicFoot_eq_altitudeFoot_aux {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hcompl : ({i}ᶜ : Set (Fin 3)) = {j, k}) :
    orthicFoot ((triangleOfPoints h).points i) ((triangleOfPoints h).points j)
      ((triangleOfPoints h).points k) = (triangleOfPoints h).altitudeFoot i := by
  set T := triangleOfPoints h
  set f := T.altitudeFoot i
  refine orthicFoot_eq_iff.mpr ⟨?_, ?_⟩
  · have hf := T.altitudeFoot_mem_affineSpan_image_compl i
    rwa [hcompl, Set.image_pair] at hf
  · rw [direction_line_eq_span_singleton, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hj := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
    have hk := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik
    have hsub : T.points k -ᵥ T.points j = (T.points k -ᵥ f) - (T.points j -ᵥ f) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    dsimp only at hj hk
    rw [hsub, real_inner_comm, inner_sub_left, hk, hj, sub_zero]

/-- `orthicFoot A B C` coincides with `(triangleOfPoints h).altitudeFoot 0`. -/
theorem orthicFoot_eq_altitudeFoot_zero {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    orthicFoot A B C = (triangleOfPoints h).altitudeFoot 0 :=
  orthicFoot_eq_altitudeFoot_aux h 0 1 2 (by decide) (by decide) (by ext x; fin_cases x <;> simp)

/-- `orthicFoot B A C` coincides with `(triangleOfPoints h).altitudeFoot 1`. -/
theorem orthicFoot_eq_altitudeFoot_one {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    orthicFoot B A C = (triangleOfPoints h).altitudeFoot 1 :=
  orthicFoot_eq_altitudeFoot_aux h 1 0 2 (by decide) (by decide) (by ext x; fin_cases x <;> simp)

/-- `orthicFoot C A B` coincides with `(triangleOfPoints h).altitudeFoot 2`. -/
theorem orthicFoot_eq_altitudeFoot_two {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    orthicFoot C A B = (triangleOfPoints h).altitudeFoot 2 :=
  orthicFoot_eq_altitudeFoot_aux h 2 0 1 (by decide) (by decide) (by ext x; fin_cases x <;> simp)

/-- Combined identification of all three orthic feet with `(triangleOfPoints h).altitudeFoot` at
indices `0`, `1`, `2`. -/
theorem orthicFoot_eq_altitudeFoot {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    orthicFoot A B C = (triangleOfPoints h).altitudeFoot 0 ∧
      orthicFoot B A C = (triangleOfPoints h).altitudeFoot 1 ∧
      orthicFoot C A B = (triangleOfPoints h).altitudeFoot 2 :=
  ⟨orthicFoot_eq_altitudeFoot_zero h, orthicFoot_eq_altitudeFoot_one h,
    orthicFoot_eq_altitudeFoot_two h⟩

/-- Pythagorean identity for `orthicFoot A B C` and any point `X ∈ line[ℝ, B, C]`. -/
theorem dist_sq_eq_dist_orthicFoot_sq_add {A B C X : P} (hX : X ∈ line[ℝ, B, C]) :
    dist A X ^ 2 = dist A (orthicFoot A B C) ^ 2 + dist (orthicFoot A B C) X ^ 2 := by
  set H := orthicFoot A B C
  have hsplit : A -ᵥ X = (A -ᵥ H) + (H -ᵥ X) := (vsub_add_vsub_cancel A H X).symm
  have horth : ⟪A -ᵥ H, H -ᵥ X⟫ = 0 := by
    rw [real_inner_comm, ← neg_vsub_eq_vsub_rev X H, inner_neg_left,
      inner_vsub_orthicFoot_of_mem_line hX, neg_zero]
  rw [dist_eq_norm_vsub V A X, dist_eq_norm_vsub V A H, dist_eq_norm_vsub V H X,
    hsplit, norm_add_sq_real, horth]
  ring

/-- The orthic foot `orthicFoot A B C` minimizes distance from `A` to `line[ℝ, B, C]`. -/
theorem dist_orthicFoot_le {A B C X : P} (hX : X ∈ line[ℝ, B, C]) :
    dist A (orthicFoot A B C) ≤ dist A X := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_dist_orthicFoot_sq_add hX]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Strict distance minimization: for any `X ∈ line[ℝ, B, C]` distinct from `orthicFoot A B C`,
`dist A (orthicFoot A B C) < dist A X`. -/
theorem dist_orthicFoot_lt_of_ne {A B C X : P} (hX : X ∈ line[ℝ, B, C])
    (hne : X ≠ orthicFoot A B C) :
    dist A (orthicFoot A B C) < dist A X := by
  have hpos : 0 < dist (orthicFoot A B C) X ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
  have hsq : dist A (orthicFoot A B C) ^ 2 < dist A X ^ 2 := by
    rw [dist_sq_eq_dist_orthicFoot_sq_add hX]; linarith
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hsq

private lemma one_sub_orthic_ratio {A B C : P} (hbc : B ≠ C) :
    1 - ⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2 = ⟪B -ᵥ C, A -ᵥ C⟫ / ‖C -ᵥ B‖ ^ 2 := by
  have hpos : ‖C -ᵥ B‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hbc.symm))).ne'
  have hv : ⟪B -ᵥ C, A -ᵥ C⟫ = ‖C -ᵥ B‖ ^ 2 - ⟪A -ᵥ B, C -ᵥ B⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← neg_vsub_eq_vsub_rev C B,
      show A -ᵥ C = (A -ᵥ B) - (C -ᵥ B) from (vsub_sub_vsub_cancel_right A C B).symm,
      inner_neg_left, inner_sub_right, real_inner_comm (C -ᵥ B) (A -ᵥ B)]
    ring
  rw [hv, sub_div, div_self hpos]

/-- Characterization of when `orthicFoot A B C` lies weakly between `B` and `C` (for `B ≠ C`):
`Wbtw ℝ B (orthicFoot A B C) C` iff both `0 ≤ ⟪C -ᵥ B, A -ᵥ B⟫` and `0 ≤ ⟪B -ᵥ C, A -ᵥ C⟫`. -/
theorem wbtw_orthicFoot_iff_inner_nonneg {A B C : P} (hbc : B ≠ C) :
    Wbtw ℝ B (orthicFoot A B C) C ↔ 0 ≤ ⟪C -ᵥ B, A -ᵥ B⟫ ∧ 0 ≤ ⟪B -ᵥ C, A -ᵥ C⟫ := by
  rw [orthicFoot_eq_lineMap, wbtw_lineMap_iff, or_iff_right hbc, Set.mem_Icc]
  have hpos : 0 < ‖C -ᵥ B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hbc.symm))
  have hdiv : ∀ x : ℝ, 0 ≤ x / ‖C -ᵥ B‖ ^ 2 ↔ 0 ≤ x := fun x ↦
    ⟨fun hx ↦ by simpa [hpos.ne'] using mul_nonneg hx hpos.le, fun hx ↦ div_nonneg hx hpos.le⟩
  have hle : ⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2 ≤ 1 ↔ 0 ≤ ⟪B -ᵥ C, A -ᵥ C⟫ := by
    rw [← sub_nonneg, one_sub_orthic_ratio hbc, hdiv]
  rw [hle, hdiv, real_inner_comm (C -ᵥ B) (A -ᵥ B)]

/-- Characterization of when `orthicFoot A B C` lies strictly between `B` and `C` (for `B ≠ C`):
`Sbtw ℝ B (orthicFoot A B C) C` iff both `0 < ⟪C -ᵥ B, A -ᵥ B⟫` and `0 < ⟪B -ᵥ C, A -ᵥ C⟫`. -/
theorem sbtw_orthicFoot_iff_inner_pos {A B C : P} (hbc : B ≠ C) :
    Sbtw ℝ B (orthicFoot A B C) C ↔ 0 < ⟪C -ᵥ B, A -ᵥ B⟫ ∧ 0 < ⟪B -ᵥ C, A -ᵥ C⟫ := by
  rw [orthicFoot_eq_lineMap, sbtw_lineMap_iff, and_iff_right hbc, Set.mem_Ioo]
  have hpos : 0 < ‖C -ᵥ B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hbc.symm))
  have hlt : ⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2 < 1 ↔ 0 < ⟪B -ᵥ C, A -ᵥ C⟫ := by
    rw [← sub_pos, one_sub_orthic_ratio hbc, div_pos_iff_of_pos_right hpos]
  rw [hlt, div_pos_iff_of_pos_right hpos, real_inner_comm (C -ᵥ B) (A -ᵥ B)]

/-- In an acute triangle `(A, B, C)`, each orthic foot `orthicFoot A B C` lies strictly between
`B` and `C`. -/
theorem IsAcuteTriangle.sbtw_orthicFoot {A B C : P} (h : IsAcuteTriangle A B C) :
    Sbtw ℝ B (orthicFoot A B C) C := by
  rw [sbtw_orthicFoot_iff_inner_pos h.ne_bc]
  have hinner := isAcuteTriangle_iff_inner_pos.mp h
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm]; exact hinner.2.1
  · rw [real_inner_comm]; exact hinner.2.2

/-- Reflection of `A` across `line[ℝ, B, C]` expressed in terms of `orthicFoot A B C`. -/
theorem reflection_line_eq (A B C : P) :
    reflection line[ℝ, B, C] A = (orthicFoot A B C -ᵥ A) +ᵥ orthicFoot A B C := by
  rw [reflection_apply_of_mem _ _ (left_mem_affineSpan_pair ℝ B C), Submodule.reflection_apply]
  apply vsub_left_cancel (p := B)
  rw [vadd_vsub, vadd_vsub_assoc, orthicFoot_def, vadd_vsub, vadd_vsub_assoc,
    ← neg_vsub_eq_vsub_rev A B, two_smul]
  module

/-- `orthicFoot A B C` is the midpoint of `A` and its reflection across `line[ℝ, B, C]`. -/
theorem orthicFoot_eq_midpoint_reflection (A B C : P) :
    orthicFoot A B C = midpoint ℝ A (reflection line[ℝ, B, C] A) := by
  rw [reflection_line_eq, midpoint, AffineMap.lineMap_apply, invOf_eq_inv]
  apply vsub_left_cancel (p := A)
  rw [vadd_vsub, vadd_vsub_assoc, ← two_smul ℝ (orthicFoot A B C -ᵥ A), smul_smul]
  norm_num

end OrthicFoot

/-! ### Inscribed Triangles -/

section Inscribed

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- A triangle `(P₁, P₂, P₃)` is inscribed in `(A, B, C)` if `P₁` lies on segment `BC`, `P₂` on
`CA`, and `P₃` on `AB`. -/
def IsInscribedInTriangle (A B C P₁ P₂ P₃ : P) : Prop :=
  Wbtw ℝ B P₁ C ∧ Wbtw ℝ C P₂ A ∧ Wbtw ℝ A P₃ B

/-- Definitional unfolding of `IsInscribedInTriangle`. -/
theorem isInscribedInTriangle_def (A B C P₁ P₂ P₃ : P) :
    IsInscribedInTriangle A B C P₁ P₂ P₃ =
      (Wbtw ℝ B P₁ C ∧ Wbtw ℝ C P₂ A ∧ Wbtw ℝ A P₃ B) := by
  rfl

/-- Equivalence unfolding of `IsInscribedInTriangle`. -/
@[simp, grind =]
theorem isInscribedInTriangle_iff {A B C P₁ P₂ P₃ : P} :
    IsInscribedInTriangle A B C P₁ P₂ P₃ ↔
      Wbtw ℝ B P₁ C ∧ Wbtw ℝ C P₂ A ∧ Wbtw ℝ A P₃ B := by
  rfl

/-- Cyclically rotating `(A, B, C)` and `(P₁, P₂, P₃)` preserves `IsInscribedInTriangle`. -/
theorem IsInscribedInTriangle.rotate {A B C P₁ P₂ P₃ : P}
    (h : IsInscribedInTriangle A B C P₁ P₂ P₃) :
    IsInscribedInTriangle B C A P₂ P₃ P₁ :=
  ⟨h.2.1, h.2.2, h.1⟩

/-- Swapping `B` and `C` (and `P₂` and `P₃`) preserves `IsInscribedInTriangle`. -/
theorem IsInscribedInTriangle.symm {A B C P₁ P₂ P₃ : P}
    (h : IsInscribedInTriangle A B C P₁ P₂ P₃) :
    IsInscribedInTriangle A C B P₁ P₃ P₂ :=
  ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩

/-- Swapping `A` and `B` (and `P₁` and `P₂`) preserves `IsInscribedInTriangle`. -/
theorem IsInscribedInTriangle.symm_left {A B C P₁ P₂ P₃ : P}
    (h : IsInscribedInTriangle A B C P₁ P₂ P₃) :
    IsInscribedInTriangle B A C P₂ P₁ P₃ :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

private def finTwoEquivNeZero : Fin 2 ≃ {k : Fin 3 // k ≠ 0} :=
  ⟨fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun ⟨k, hk⟩ ↦ k.pred hk,
    fun j ↦ Fin.pred_succ j, fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.succ_pred k hk)⟩

private lemma linearIndependent_vsub_of_affineIndependent_triple {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0] at h
  have hcomp : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![A, B, C] k -ᵥ ![A, B, C] 0) ∘
      finTwoEquivNeZero) = ![B -ᵥ A, C -ᵥ A] := by
    ext j; fin_cases j <;> rfl
  exact hcomp ▸ h.comp finTwoEquivNeZero finTwoEquivNeZero.injective

/-- Any three points `P₁, P₂, P₃` strictly in the interiors of the three opposite sides of an
affinely independent triangle `(A, B, C)` are affinely independent. -/
theorem affineIndependent_of_sbtw_sides {A B C P₁ P₂ P₃ : P}
    (h : AffineIndependent ℝ ![A, B, C])
    (h₁ : Sbtw ℝ B P₁ C) (h₂ : Sbtw ℝ C P₂ A) (h₃ : Sbtw ℝ A P₃ B) :
    AffineIndependent ℝ ![P₁, P₂, P₃] := by
  obtain ⟨t₁, ht₁, ht₁eq⟩ := h₁.mem_image_Ioo
  obtain ⟨t₂, ht₂, ht₂eq⟩ := h₂.mem_image_Ioo
  obtain ⟨t₃, ht₃, ht₃eq⟩ := h₃.mem_image_Ioo
  rw [Set.mem_Ioo] at ht₁ ht₂ ht₃
  have hP₁ : P₁ -ᵥ A = (1 - t₁) • (B -ᵥ A) + t₁ • (C -ᵥ A) := by
    rw [← ht₁eq, AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A,
      smul_sub, sub_eq_add_neg, add_assoc]
    module
  have hP₂ : P₂ -ᵥ A = (1 - t₂) • (C -ᵥ A) := by
    rw [← ht₂eq, AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev C A, smul_neg]
    module
  have hP₃ : P₃ -ᵥ A = t₃ • (B -ᵥ A) := by
    rw [← ht₃eq, AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_self, add_zero]
  have hli := linearIndependent_vsub_of_affineIndependent_triple h
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![P₁, P₂, P₃] 0,
    ← linearIndependent_equiv finTwoEquivNeZero]
  have hcomp' : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![P₁, P₂, P₃] k -ᵥ ![P₁, P₂, P₃] 0) ∘
      finTwoEquivNeZero) = ![P₂ -ᵥ P₁, P₃ -ᵥ P₁] := by
    ext j; fin_cases j <;> rfl
  rw [hcomp', Fintype.linearIndependent_iff]
  intro c hc
  have hc' : (-(c 0 * (1 - t₁)) + c 1 * (t₃ - (1 - t₁))) • (B -ᵥ A) +
      (c 0 * ((1 - t₂) - t₁) - c 1 * t₁) • (C -ᵥ A) = 0 := by
    have hp21 : P₂ -ᵥ P₁ = (P₂ -ᵥ A) - (P₁ -ᵥ A) := (vsub_sub_vsub_cancel_right _ _ _).symm
    have hp31 : P₃ -ᵥ P₁ = (P₃ -ᵥ A) - (P₁ -ᵥ A) := (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [Fin.sum_univ_two] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [hp21, hp31, hP₁, hP₂, hP₃] at hc
    rw [← hc]
    module
  have hlin := Fintype.linearIndependent_iff.mp hli
    ![-(c 0 * (1 - t₁)) + c 1 * (t₃ - (1 - t₁)), c 0 * ((1 - t₂) - t₁) - c 1 * t₁]
    (by simpa [Fin.sum_univ_two] using hc')
  have h0 := hlin 0; have h1 := hlin 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hdet : 0 < (1 - t₁) * (1 - t₂) * (1 - t₃) + t₁ * t₂ * t₃ := by
    rcases ht₁ with ⟨_, ht1b⟩; rcases ht₂ with ⟨_, ht2b⟩; rcases ht₃ with ⟨_, ht3b⟩
    have := sub_pos.mpr ht1b; have := sub_pos.mpr ht2b; have := sub_pos.mpr ht3b
    positivity
  have hc0 : c 0 * ((1 - t₁) * (1 - t₂) * (1 - t₃) + t₁ * t₂ * t₃) = 0 := by
    linear_combination -t₁ * h0 - (t₃ - (1 - t₁)) * h1
  have hc1 : c 1 * ((1 - t₁) * (1 - t₂) * (1 - t₃) + t₁ * t₂ * t₃) = 0 := by
    linear_combination -((1 - t₂) - t₁) * h0 - (1 - t₁) * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet.ne'
  · exact (mul_eq_zero.mp hc1).resolve_right hdet.ne'

end Inscribed

section OrthicInscribed

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In an acute triangle `(A, B, C)`, the three orthic feet `orthicFoot A B C`, `orthicFoot B C A`,
`orthicFoot C A B` are affinely independent. -/
theorem IsAcuteTriangle.orthic_affineIndependent {A B C : P} (h : IsAcuteTriangle A B C) :
    AffineIndependent ℝ ![orthicFoot A B C, orthicFoot B C A, orthicFoot C A B] :=
  affineIndependent_of_sbtw_sides h.affineIndependent h.sbtw_orthicFoot h.rotate.sbtw_orthicFoot
    h.rotate.rotate.sbtw_orthicFoot

/-- In an acute triangle `(A, B, C)`, the orthic triangle is inscribed in `(A, B, C)`. -/
theorem IsAcuteTriangle.orthic_isInscribed {A B C : P} (h : IsAcuteTriangle A B C) :
    IsInscribedInTriangle A B C (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) :=
  ⟨h.sbtw_orthicFoot.wbtw, h.rotate.sbtw_orthicFoot.wbtw, h.rotate.rotate.sbtw_orthicFoot.wbtw⟩

end OrthicInscribed

end Papers.arxiv_2601_11552
