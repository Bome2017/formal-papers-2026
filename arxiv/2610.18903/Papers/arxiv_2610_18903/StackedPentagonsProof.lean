module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan McQuillan, "The Diagonal of a Regular
   Pentagon", arXiv:2610.18903 (v1), https://arxiv.org/abs/2610.18903. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18903.PentagonAnglesAndRatios
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Stacked-Pentagons Visual Proof of the Golden Ratio Diagonal

Coordinate-free Euclidean formalization under standard Lean axioms of Dan McQuillan's
stacked-pentagons proof (`arXiv:2610.18903v1`) that the diagonal of a unit regular pentagon
equals the golden ratio `(1 + √5) / 2`.

## Main declarations

* `pentagonFromEdge`, `upperStackedPentagon`: constructive builders placing a positively oriented
  regular pentagon on a prescribed directed edge `(a, b)` (as edge `(0, 1)` or edge `(2, 3)`),
  with `_def`, `_isPosRegular`, vertex evaluation, edge-vector, and edge-length APIs.
* `StackedPentagons`, `stackPentagons`: configuration pairing a lower unit regular pentagon
  with an upper regular pentagon built on its diagonal `(lower 1, lower 4)` so that
  `upper 2 = lower 1` and `upper 3 = lower 4`.
* `StackedPentagons.upper_edgeLength`, `StackedPentagons.upper_diagLength`,
  `StackedPentagons.upper_horizontal_diag`, `StackedPentagons.upper_slanted_diag`,
  `StackedPentagons.apex_sbtw_upper_diagonal`, `StackedPentagons.apex_sbtw_diagonal`,
  `StackedPentagons.blue_triangle_angles`, `StackedPentagons.blue_triangle_left_side`,
  `StackedPentagons.blue_triangle_right_side`, `StackedPentagons.blue_triangle_top_side`,
  `StackedPentagons.right_junction_angle`, `StackedPentagons.upper_left_angles`,
  `StackedPentagons.slanted_diagonal_split`, `StackedPentagons.diagonal_sq_eq_add_one`:
  metric, collinearity, and angle verification of the stacked-pentagons diagram, showing that
  the upper pentagon has side length `x` and diagonal length `x ^ 2`, that `lower 0` lies
  strictly between `upper 1` and `upper 3 = lower 4`, and that the blue isosceles triangle has
  angles `(π / 5, 2π / 5, 2π / 5)` and sides `(x, x, 1)`, yielding `x ^ 2 = x + 1`.
* `pos_sq_eq_add_one_iff_eq_goldenRatio`, `StackedPentagons.diagonal_eq_goldenRatio`: positive root
  characterization of `Real.goldenRatio` and deduction `x = Real.goldenRatio`.
* `canonicalUnitPentagon`, `canonicalStackedPentagons`, `canonicalUnitPentagon_diag`,
  `canonicalStackedPentagons_upper_edgeLength`, `canonicalStackedPentagons_upper_diag`,
  `canonicalStackedPentagons_apex_sbtw`: explicit intended-domain witnesses in
  `EuclideanSpace ℝ (Fin 2)`.
* `unit_regular_pentagon_diagonal_eq_goldenRatio`,
  `unit_regular_pentagon_dist_eq_goldenRatio`,
  `regular_pentagon_diagonal_eq_goldenRatio_mul_side`,
  `regular_pentagon_diagonal_div_side_eq_goldenRatio`,
  `euclideanSpace_unit_regular_pentagon_diagonal_eq_goldenRatio`: main theorems across arbitrary
  oriented two-dimensional Euclidean affine planes and `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Dan McQuillan, "The Diagonal of a Regular Pentagon", `arXiv:2610.18903v1`:
  - Construction of the stacked regular pentagon of side `x` on the diagonal of the unit regular
    pentagon: `pentagonFromEdge`, `upperStackedPentagon`, `StackedPentagons`, `stackPentagons`.
  - Side length `x` and diagonal lengths `x ^ 2` of the upper pentagon:
    `StackedPentagons.upper_edgeLength`, `StackedPentagons.upper_diagLength`,
    `StackedPentagons.upper_horizontal_diag`, `StackedPentagons.upper_slanted_diag`.
  - Collinearity of the slanted diagonal through the apex of the lower pentagon and angle/side
    identities of the blue isosceles triangle:
    `StackedPentagons.apex_sbtw_upper_diagonal`, `StackedPentagons.apex_sbtw_diagonal`,
    `StackedPentagons.blue_triangle_angles`, `StackedPentagons.blue_triangle_left_side`,
    `StackedPentagons.blue_triangle_right_side`, `StackedPentagons.blue_triangle_top_side`,
    `StackedPentagons.right_junction_angle`, `StackedPentagons.upper_left_angles`,
    `StackedPentagons.slanted_diagonal_split`.
  - Quadratic equation `x ^ 2 = x + 1` and equivalence with `Real.goldenRatio`:
    `StackedPentagons.diagonal_sq_eq_add_one`, `pos_sq_eq_add_one_iff_eq_goldenRatio`,
    `StackedPentagons.diagonal_eq_goldenRatio`, and the main theorems.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18903

open Module Real EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

/-! ### Section 1: Constructive Regular Pentagon Builders -/

section PentagonBuilders

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private theorem sin_pi_div_five_pos : 0 < Real.sin (Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem cos_pi_div_five_pos' : 0 < Real.cos (Real.pi / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem rotation_sub_rotation_neg (o : Orientation ℝ E (Fin 2)) (θ : ℝ) (x : E) :
    o.rotation (θ : Real.Angle) x - o.rotation ((-θ : ℝ) : Real.Angle) x =
      (2 * Real.sin θ) • o.rotation ((Real.pi / 2 : ℝ) : Real.Angle) x := by
  rw [o.rotation_pi_div_two]
  simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_neg, Real.sin_neg]
  module

section AffineBuilders

variable [AddTorsor E P]

/-- Construct a positively oriented regular pentagon in `(P, E, o)` having `a` as vertex `0`
and `b` as vertex `1`. -/
noncomputable def pentagonFromEdge (o : Orientation ℝ E (Fin 2)) (a b : P) : Polygon P 5 :=
  let v : E := (2 * Real.sin (Real.pi / 5))⁻¹ •
    o.rotation ((-7 * Real.pi / 10 : ℝ) : Real.Angle) (b -ᵥ a)
  let c : P := (-v) +ᵥ a
  ⟨fun k : Fin 5 ↦ o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) v +ᵥ c⟩

/-- Definitional expansion of `pentagonFromEdge`. -/
theorem pentagonFromEdge_def (o : Orientation ℝ E (Fin 2)) (a b : P) :
    pentagonFromEdge o a b =
      let v : E := (2 * Real.sin (Real.pi / 5))⁻¹ •
        o.rotation ((-7 * Real.pi / 10 : ℝ) : Real.Angle) (b -ᵥ a)
      let c : P := (-v) +ᵥ a
      ⟨fun k : Fin 5 ↦ o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) v +ᵥ c⟩ :=
  rfl

/-- Every pentagon constructed by `pentagonFromEdge` is positively oriented regular. -/
theorem pentagonFromEdge_isPosRegular (o : Orientation ℝ E (Fin 2)) (a b : P) :
    (pentagonFromEdge o a b).IsPosRegular o :=
  (Polygon.isPosRegular_iff).mpr ⟨_, _, fun _ ↦ rfl⟩

/-- Vertex `0` of `pentagonFromEdge o a b` is `a`. -/
@[simp]
theorem pentagonFromEdge_zero (o : Orientation ℝ E (Fin 2)) (a b : P) :
    pentagonFromEdge o a b 0 = a := by
  simp [pentagonFromEdge_def]

/-- Vertex `1` of `pentagonFromEdge o a b` is `b`. -/
@[simp]
theorem pentagonFromEdge_one (o : Orientation ℝ E (Fin 2)) (a b : P) :
    pentagonFromEdge o a b 1 = b := by
  rw [pentagonFromEdge_def]
  dsimp only
  set v : E := (2 * Real.sin (Real.pi / 5))⁻¹ •
    o.rotation ((-7 * Real.pi / 10 : ℝ) : Real.Angle) (b -ᵥ a)
  have h1 : ((2 * Real.pi * ((1 : Fin 5) : ℕ) / 5 : ℝ) : Real.Angle) =
      ((Real.pi / 5 : ℝ) : Real.Angle) + ((Real.pi / 5 : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_add]
    congr 1
    simp only [Fin.val_one, Nat.cast_one]
    ring
  have hsub : o.rotation ((2 * Real.pi * ((1 : Fin 5) : ℕ) / 5 : ℝ) : Real.Angle) v - v =
      b -ᵥ a := by
    have hrot := rotation_sub_rotation_neg o (Real.pi / 5)
      (o.rotation ((Real.pi / 5 : ℝ) : Real.Angle) v)
    rw [o.rotation_rotation, ← h1, o.rotation_rotation, ← Real.Angle.coe_add,
      neg_add_cancel, Real.Angle.coe_zero, o.rotation_zero] at hrot
    simp only [LinearIsometryEquiv.coe_refl, id_eq, o.rotation_rotation,
      ← Real.Angle.coe_add] at hrot
    have h7 : ((Real.pi / 2 + Real.pi / 5 : ℝ) : Real.Angle) =
        ((7 * Real.pi / 10 : ℝ) : Real.Angle) := by
      congr 1
      ring
    rw [h7] at hrot
    have hcancel : o.rotation ((7 * Real.pi / 10 : ℝ) : Real.Angle) v =
        (2 * Real.sin (Real.pi / 5))⁻¹ • (b -ᵥ a) := by
      rw [map_smul, o.rotation_rotation, ← Real.Angle.coe_add]
      have h0 : ((7 * Real.pi / 10 + -7 * Real.pi / 10 : ℝ) : Real.Angle) = 0 := by
        rw [← Real.Angle.coe_zero]
        congr 1
        ring
      rw [h0, o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq]
    have hsin : 2 * Real.sin (Real.pi / 5) ≠ 0 := by positivity [sin_pi_div_five_pos]
    rw [hrot, hcancel, smul_smul, mul_inv_cancel₀ hsin, one_smul]
  rw [vadd_vadd, ← sub_eq_add_neg, hsub, vsub_vadd]

/-- Edge vector `i` of `pentagonFromEdge o a b` is `b -ᵥ a` rotated by `2π * i / 5`. -/
theorem pentagonFromEdge_edgeVec (o : Orientation ℝ E (Fin 2)) (a b : P) (i : Fin 5) :
    (pentagonFromEdge o a b).edgeVec i =
      o.rotation ((2 * Real.pi * (i : ℕ) / 5 : ℝ) : Real.Angle) (b -ᵥ a) := by
  rw [Polygon.edgeVec_def, finRotate_apply,
    posRegular_pentagon_edgeVec_eq_rotation (pentagonFromEdge_isPosRegular o a b) i,
    pentagonFromEdge_one, pentagonFromEdge_zero]

/-- Construct a positively oriented regular pentagon in `(P, E, o)` having `p` as vertex `2`
and `q` as vertex `3`, placed directly above a lower pentagon sharing the segment `(p, q)`. -/
noncomputable def upperStackedPentagon (o : Orientation ℝ E (Fin 2)) (p q : P) : Polygon P 5 :=
  ⟨fun k ↦ pentagonFromEdge o p q (k - 2)⟩

/-- Definitional expansion of `upperStackedPentagon`. -/
theorem upperStackedPentagon_def (o : Orientation ℝ E (Fin 2)) (p q : P) :
    upperStackedPentagon o p q = ⟨fun k ↦ pentagonFromEdge o p q (k - 2)⟩ :=
  rfl

private theorem upperStackedPentagon_eq_rotate (o : Orientation ℝ E (Fin 2)) (p q : P) :
    upperStackedPentagon o p q = (pentagonFromEdge o p q).rotate.rotate.rotate := by
  ext k
  rw [upperStackedPentagon_def, Polygon.rotate_apply, Polygon.rotate_apply, Polygon.rotate_apply]
  dsimp only
  have hk : k - 2 = finRotate 5 (finRotate 5 (finRotate 5 k)) := by
    fin_cases k <;> rfl
  rw [hk]

/-- Vertex `2` of `upperStackedPentagon o p q` is `p`. -/
@[simp]
theorem upperStackedPentagon_two (o : Orientation ℝ E (Fin 2)) (p q : P) :
    upperStackedPentagon o p q 2 = p := by
  rw [upperStackedPentagon_def]
  simp

/-- Vertex `3` of `upperStackedPentagon o p q` is `q`. -/
@[simp]
theorem upperStackedPentagon_three (o : Orientation ℝ E (Fin 2)) (p q : P) :
    upperStackedPentagon o p q 3 = q := by
  rw [upperStackedPentagon_def]
  simp

/-- Every pentagon constructed by `upperStackedPentagon` is positively oriented regular. -/
theorem upperStackedPentagon_isPosRegular (o : Orientation ℝ E (Fin 2)) (p q : P) :
    (upperStackedPentagon o p q).IsPosRegular o := by
  rw [upperStackedPentagon_eq_rotate, Polygon.isPosRegular_rotate_iff,
    Polygon.isPosRegular_rotate_iff, Polygon.isPosRegular_rotate_iff]
  exact pentagonFromEdge_isPosRegular o p q

end AffineBuilders

section MetricBuilders

variable [MetricSpace P] [NormedAddTorsor E P]

/-- Every edge of `pentagonFromEdge o a b` has length `dist a b`. -/
@[simp]
theorem pentagonFromEdge_edgeLength (o : Orientation ℝ E (Fin 2)) (a b : P) (i : Fin 5) :
    (pentagonFromEdge o a b).edgeLength i = dist a b := by
  rw [Polygon.edgeLength_eq_norm_edgeVec, pentagonFromEdge_edgeVec,
    LinearIsometryEquiv.norm_map, ← dist_eq_norm_vsub E, dist_comm]

/-- Every edge of `upperStackedPentagon o p q` has length `dist p q`. -/
@[simp]
theorem upperStackedPentagon_edgeLength (o : Orientation ℝ E (Fin 2)) (p q : P) (i : Fin 5) :
    (upperStackedPentagon o p q).edgeLength i = dist p q := by
  rw [upperStackedPentagon_eq_rotate, Polygon.edgeLength_rotate, Polygon.edgeLength_rotate,
    Polygon.edgeLength_rotate, pentagonFromEdge_edgeLength]

end MetricBuilders

end PentagonBuilders

/-! ### Section 2: Stacked Pentagons Configuration -/

section StackedConfig

/-- A pair of positively oriented regular pentagons `(lower, upper)` in `(P, E, o)` where
`lower` has unit edge length and edge `(2, 3)` of `upper` coincides with the diagonal
`(lower 1, lower 4)` of `lower`. -/
@[ext]
structure StackedPentagons {E : Type*} (P : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) where
  /-- The lower unit regular pentagon. -/
  lower : Polygon P 5
  /-- The upper regular pentagon built on the diagonal `(lower 1, lower 4)`. -/
  upper : Polygon P 5
  /-- Positive regularity of `lower`. -/
  lower_isPosRegular : lower.IsPosRegular o
  /-- Unit edge-length condition on `lower`. -/
  lower_edgeLength : ∀ i : Fin 5, lower.edgeLength i = 1
  /-- Positive regularity of `upper`. -/
  upper_isPosRegular : upper.IsPosRegular o
  /-- Vertex `2` of `upper` coincides with vertex `1` of `lower`. -/
  upper_two_eq : upper 2 = lower 1
  /-- Vertex `3` of `upper` coincides with vertex `4` of `lower`. -/
  upper_three_eq : upper 3 = lower 4

/-- Construct a `StackedPentagons P o` configuration from any positively oriented unit regular
pentagon `lower` by placing `upperStackedPentagon o (lower 1) (lower 4)` on its diagonal. -/
noncomputable def stackPentagons {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} (lower : Polygon P 5) (hpos : lower.IsPosRegular o)
    (hunit : ∀ i : Fin 5, lower.edgeLength i = 1) : StackedPentagons P o where
  lower := lower
  upper := upperStackedPentagon o (lower 1) (lower 4)
  lower_isPosRegular := hpos
  lower_edgeLength := hunit
  upper_isPosRegular := upperStackedPentagon_isPosRegular o (lower 1) (lower 4)
  upper_two_eq := upperStackedPentagon_two o (lower 1) (lower 4)
  upper_three_eq := upperStackedPentagon_three o (lower 1) (lower 4)

/-- The lower pentagon of `stackPentagons lower hpos hunit` is `lower`. -/
@[simp]
theorem stackPentagons_lower {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} (lower : Polygon P 5) (hpos : lower.IsPosRegular o)
    (hunit : ∀ i : Fin 5, lower.edgeLength i = 1) :
    (stackPentagons lower hpos hunit).lower = lower :=
  rfl

/-- The upper pentagon of `stackPentagons lower hpos hunit` is
`upperStackedPentagon o (lower 1) (lower 4)`. -/
@[simp]
theorem stackPentagons_upper {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} (lower : Polygon P 5) (hpos : lower.IsPosRegular o)
    (hunit : ∀ i : Fin 5, lower.edgeLength i = 1) :
    (stackPentagons lower hpos hunit).upper = upperStackedPentagon o (lower 1) (lower 4) :=
  rfl

end StackedConfig

/-! ### Section 3: Geometric Proof of the Stacked Pentagons Diagram -/

section DiagramProof

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MetricSpace P] [NormedAddTorsor E P] {o : Orientation ℝ E (Fin 2)}

namespace StackedPentagons

/-- The lower pentagon of a `StackedPentagons` configuration is a unit regular pentagon. -/
theorem lower_isUnit (S : StackedPentagons P o) : IsUnitRegularPentagon o S.lower :=
  isUnitRegularPentagon_iff.mpr ⟨S.lower_isPosRegular.isRegular, S.lower_edgeLength⟩

/-- All five diagonals of `S.lower` have the same length `pentagonDiag S.lower 0`. -/
theorem lower_diag_eq (S : StackedPentagons P o) (i : Fin 5) :
    pentagonDiag S.lower i = pentagonDiag S.lower 0 :=
  pentagonDiag_eq_of_isRegular S.lower_isPosRegular.isRegular i 0

/-- Every edge of `S.upper` has length equal to the diagonal `pentagonDiag S.lower 0`. -/
theorem upper_edgeLength (S : StackedPentagons P o) (i : Fin 5) :
    S.upper.edgeLength i = pentagonDiag S.lower 0 := by
  rw [edgeLength_eq_of_isRegular S.upper_isPosRegular.isRegular i 2, Polygon.edgeLength_def,
    show finRotate 5 2 = 3 from rfl, S.upper_two_eq, S.upper_three_eq]
  exact dist_eq_pentagonDiag_of_isPentagonDiagIndex S.lower_isPosRegular.isRegular
    ((isPentagonDiagIndex_iff_add_two_or_add_three 1 4).mpr (Or.inr rfl))

private theorem upper_edgeLength_ne_zero (S : StackedPentagons P o) :
    S.upper.edgeLength 0 ≠ 0 := by
  rw [S.upper_edgeLength 0]
  exact (pentagonDiag_pos_of_unit S.lower_isPosRegular.isRegular (S.lower_edgeLength 0) 0).ne'

private theorem lower_edgeLength_ne_zero (S : StackedPentagons P o) :
    S.lower.edgeLength 0 ≠ 0 := by
  rw [S.lower_edgeLength 0]
  exact one_ne_zero

/-- Every diagonal of `S.upper` has length `pentagonDiag S.lower 0 ^ 2`. -/
theorem upper_diagLength (S : StackedPentagons P o) (i : Fin 5) :
    pentagonDiag S.upper i = pentagonDiag S.lower 0 ^ 2 := by
  rw [regular_pentagon_diag_eq_unit_diag_mul_side S.upper_isPosRegular.isRegular
    S.lower_isPosRegular.isRegular (S.lower_edgeLength 0) i 0, S.upper_edgeLength 0, sq]

/-- The horizontal diagonal `(S.upper 1, S.upper 4)` has length `pentagonDiag S.lower 0 ^ 2`. -/
theorem upper_horizontal_diag (S : StackedPentagons P o) :
    dist (S.upper 1) (S.upper 4) = pentagonDiag S.lower 0 ^ 2 := by
  rw [dist_eq_pentagonDiag_of_isPentagonDiagIndex S.upper_isPosRegular.isRegular
    ((isPentagonDiagIndex_iff_add_two_or_add_three 1 4).mpr (Or.inr rfl)), S.upper_diagLength 0]

/-- The slanted diagonal `(S.upper 1, S.upper 3)` has length `pentagonDiag S.lower 0 ^ 2`. -/
theorem upper_slanted_diag (S : StackedPentagons P o) :
    dist (S.upper 1) (S.upper 3) = pentagonDiag S.lower 0 ^ 2 := by
  rw [show (3 : Fin 5) = 1 + 2 from rfl, ← pentagonDiag_def, S.upper_diagLength 1]

private theorem upper_slanted_vsub_eq (S : StackedPentagons P o) :
    S.upper 1 -ᵥ S.upper 3 =
      (2 * Real.cos (Real.pi / 5)) ^ 2 • (S.lower 0 -ᵥ S.upper 3) := by
  have hlow := posRegular_pentagon_diag_vsub_eq S.lower_isPosRegular 4
  rw [show (4 : Fin 5) + 2 = 1 from rfl, show (4 : Fin 5) + 1 = 0 from rfl] at hlow
  have hed2 := posRegular_pentagon_edgeVec_eq_rotation S.upper_isPosRegular 2
  have hed1 := posRegular_pentagon_edgeVec_eq_rotation S.upper_isPosRegular 1
  rw [show (2 : Fin 5) + 1 = 3 from rfl] at hed2
  rw [show (1 : Fin 5) + 1 = 2 from rfl] at hed1
  have h21 : S.upper 2 -ᵥ S.upper 1 =
      o.rotation ((-2 * Real.pi / 5 : ℝ) : Real.Angle) (S.upper 3 -ᵥ S.upper 2) := by
    rw [hed2, hed1, o.rotation_rotation, ← Real.Angle.coe_add]
    congr 3
    simp only [Fin.val_two, Fin.val_one]
    push_cast
    ring
  have h32 : S.upper 3 -ᵥ S.upper 2 =
      -((2 * Real.cos (Real.pi / 5)) •
        o.rotation ((Real.pi / 5 : ℝ) : Real.Angle) (S.lower 0 -ᵥ S.lower 4)) := by
    rw [S.upper_three_eq, S.upper_two_eq, ← neg_vsub_eq_vsub_rev (S.lower 1) (S.lower 4), hlow]
  have hdiag := posRegular_pentagon_diag_vsub_eq S.upper_isPosRegular 1
  rw [show (1 : Fin 5) + 2 = 3 from rfl, show (1 : Fin 5) + 1 = 2 from rfl] at hdiag
  rw [← neg_vsub_eq_vsub_rev (S.upper 3) (S.upper 1), hdiag, h21, h32, map_neg, map_smul,
    map_neg, map_smul, smul_neg, neg_neg, smul_smul, o.rotation_rotation, o.rotation_rotation,
    ← Real.Angle.coe_add, ← Real.Angle.coe_add]
  have h0 : ((Real.pi / 5 + -2 * Real.pi / 5 + Real.pi / 5 : ℝ) : Real.Angle) = 0 := by
    rw [← Real.Angle.coe_zero]
    congr 1
    ring
  rw [h0, o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq, ← sq, S.upper_three_eq]

/-- The apex `S.lower 0` of the lower pentagon lies strictly between `S.upper 1` and
`S.upper 3`. -/
theorem apex_sbtw_upper_diagonal (S : StackedPentagons P o) :
    Sbtw ℝ (S.upper 1) (S.lower 0) (S.upper 3) := by
  set t : ℝ := (2 * Real.cos (Real.pi / 5)) ^ 2
  have hcos1 : 1 < 2 * Real.cos (Real.pi / 5) := by
    rw [← unit_regular_pentagon_diag_eq_two_mul_cos S.lower_isPosRegular.isRegular
      (S.lower_edgeLength 0) 0]
    exact one_lt_pentagonDiag_of_unit S.lower_isPosRegular.isRegular (S.lower_edgeLength 0) 0
  have ht1 : 1 < t := by
    dsimp [t]
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hinv_mem : t⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht1⟩
  have hline : AffineMap.lineMap (S.upper 3) (S.upper 1) t⁻¹ = S.lower 0 := by
    rw [AffineMap.lineMap_apply, upper_slanted_vsub_eq S, smul_smul, inv_mul_cancel₀ ht0.ne',
      one_smul, vsub_vadd]
  have hne : S.upper 3 ≠ S.upper 1 := by
    intro h
    have hd : dist (S.upper 1) (S.upper 3) = 0 := by rw [h, dist_self]
    rw [S.upper_slanted_diag] at hd
    have hpos := pentagonDiag_pos_of_unit S.lower_isPosRegular.isRegular (S.lower_edgeLength 0) 0
    exact (sq_pos_of_pos hpos).ne' hd
  exact (sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t⁻¹, hinv_mem, hline⟩, hne⟩).symm

/-- The apex `S.lower 0` of the lower pentagon lies strictly between `S.upper 1` and
`S.lower 4`. -/
theorem apex_sbtw_diagonal (S : StackedPentagons P o) :
    Sbtw ℝ (S.upper 1) (S.lower 0) (S.lower 4) :=
  S.upper_three_eq ▸ S.apex_sbtw_upper_diagonal

/-- The blue isosceles triangle `(S.upper 1, S.upper 2, S.lower 0)` has angles
`(dotAngle, 2 * dotAngle, 2 * dotAngle)`. -/
theorem blue_triangle_angles (S : StackedPentagons P o) :
    ∠ (S.upper 2) (S.upper 1) (S.lower 0) = dotAngle ∧
      ∠ (S.lower 0) (S.upper 2) (S.upper 1) = 2 * dotAngle ∧
      ∠ (S.upper 1) (S.lower 0) (S.upper 2) = 2 * dotAngle := by
  have h1 : ∠ (S.upper 2) (S.upper 1) (S.lower 0) = dotAngle := by
    rw [S.apex_sbtw_upper_diagonal.angle_eq_right (S.upper 2), angle_comm]
    have htri := (regular_pentagon_vertex_angle_trisection S.upper_isPosRegular.isRegular
      S.upper_edgeLength_ne_zero 1).2.2
    simpa [show (1 : Fin 5) + 2 = 3 from rfl, show (1 : Fin 5) + 1 = 2 from rfl] using htri
  have hpi_dot : Real.pi = 5 * dotAngle := by
    rw [dotAngle_def]
    ring
  have h3 : ∠ (S.upper 1) (S.lower 0) (S.upper 2) = 2 * dotAngle := by
    have hsupp := angle_add_angle_eq_pi_of_angle_eq_pi (S.lower 1)
      S.apex_sbtw_diagonal.angle₁₂₃_eq_pi
    have hint : ∠ (S.lower 4) (S.lower 0) (S.lower 1) = 3 * dotAngle := by
      have hi := regular_pentagon_interior_angle S.lower_isPosRegular.isRegular
        S.lower_edgeLength_ne_zero 0
      simpa [show (0 : Fin 5) - 1 = 4 from rfl, show (0 : Fin 5) + 1 = 1 from rfl] using hi
    rw [angle_comm (S.lower 1) (S.lower 0) (S.lower 4), hint,
      angle_comm (S.lower 1) (S.lower 0) (S.upper 1), ← S.upper_two_eq] at hsupp
    linarith
  have h2 : ∠ (S.lower 0) (S.upper 2) (S.upper 1) = 2 * dotAngle := by
    have hne : S.upper 2 ≠ S.upper 1 := by
      intro h
      have hd : S.upper.edgeLength 1 = 0 := by
        rw [Polygon.edgeLength_def, show finRotate 5 1 = 2 from rfl, h, dist_self]
      rw [S.upper_edgeLength 1] at hd
      exact (pentagonDiag_pos_of_unit S.lower_isPosRegular.isRegular
        (S.lower_edgeLength 0) 0).ne' hd
    have hsum := angle_add_angle_add_angle_eq_pi (S.lower 0) hne
    rw [angle_comm (S.upper 1) (S.upper 2) (S.lower 0),
      angle_comm (S.upper 2) (S.lower 0) (S.upper 1),
      angle_comm (S.lower 0) (S.upper 1) (S.upper 2)] at hsum
    linarith
  exact ⟨h1, h2, h3⟩

/-- The left side `(S.upper 1, S.upper 2)` of the blue triangle has length
`pentagonDiag S.lower 0`. -/
theorem blue_triangle_left_side (S : StackedPentagons P o) :
    dist (S.upper 1) (S.upper 2) = pentagonDiag S.lower 0 := by
  rw [show (2 : Fin 5) = finRotate 5 1 from rfl, ← Polygon.edgeLength_def, S.upper_edgeLength 1]

/-- The right side `(S.upper 1, S.lower 0)` of the blue triangle has length
`pentagonDiag S.lower 0`. -/
theorem blue_triangle_right_side (S : StackedPentagons P o) :
    dist (S.upper 1) (S.lower 0) = pentagonDiag S.lower 0 := by
  obtain ⟨h1, h2, h3⟩ := S.blue_triangle_angles
  have hbase : ∠ (S.upper 1) (S.upper 2) (S.lower 0) =
      ∠ (S.upper 1) (S.lower 0) (S.upper 2) := by
    rw [angle_comm, h2, h3]
  have hne_pi : ∠ (S.upper 2) (S.upper 1) (S.lower 0) ≠ Real.pi := by
    rw [h1, dotAngle_def]
    linarith [Real.pi_pos]
  rw [← dist_eq_of_angle_eq_angle_of_angle_ne_pi hbase hne_pi, S.blue_triangle_left_side]

/-- The top side `(S.upper 2, S.lower 0)` of the blue triangle has length `1`. -/
theorem blue_triangle_top_side (S : StackedPentagons P o) :
    dist (S.upper 2) (S.lower 0) = 1 := by
  rw [S.upper_two_eq, dist_comm, show (1 : Fin 5) = finRotate 5 0 from rfl,
    ← Polygon.edgeLength_def, S.lower_edgeLength 0]

/-- At the right junction vertex `S.upper 3 = S.lower 4`, the slanted diagonal divides the
interior angle of `S.upper` into `2 * dotAngle` and `dotAngle`. -/
theorem right_junction_angle (S : StackedPentagons P o) :
    ∠ (S.upper 4) (S.upper 3) (S.upper 1) = 2 * dotAngle ∧
      ∠ (S.upper 1) (S.upper 3) (S.upper 2) = dotAngle := by
  have hc := (regular_pentagon_central_triangle_angles S.upper_isPosRegular.isRegular
    S.upper_edgeLength_ne_zero 1).2.1
  have ht := (regular_pentagon_vertex_angle_trisection S.upper_isPosRegular.isRegular
    S.upper_edgeLength_ne_zero 3).1
  rw [show (1 : Fin 5) + 2 = 3 from rfl, show (1 : Fin 5) + 3 = 4 from rfl, angle_comm] at hc
  rw [show (3 : Fin 5) - 1 = 2 from rfl, show (3 : Fin 5) + 3 = 1 from rfl, angle_comm] at ht
  exact ⟨hc, ht⟩

/-- At the upper-left vertex `S.upper 1`, the two diagonals trisect the interior angle into
three `dotAngle` sectors. -/
theorem upper_left_angles (S : StackedPentagons P o) :
    ∠ (S.upper 0) (S.upper 1) (S.upper 4) = dotAngle ∧
      ∠ (S.upper 4) (S.upper 1) (S.upper 3) = dotAngle ∧
      ∠ (S.upper 3) (S.upper 1) (S.upper 2) = dotAngle := by
  have htri := regular_pentagon_vertex_angle_trisection S.upper_isPosRegular.isRegular
    S.upper_edgeLength_ne_zero 1
  simpa [show (1 : Fin 5) - 1 = 0 from rfl, show (1 : Fin 5) + 3 = 4 from rfl,
    show (1 : Fin 5) + 2 = 3 from rfl, show (1 : Fin 5) + 1 = 2 from rfl] using htri

/-- The slanted diagonal `(S.upper 1, S.upper 3)` splits at `S.lower 0` as the sum of
`dist (S.upper 1) (S.lower 0)` and `dist (S.lower 0) (S.upper 3)`. -/
theorem slanted_diagonal_split (S : StackedPentagons P o) :
    dist (S.upper 1) (S.upper 3) =
      dist (S.upper 1) (S.lower 0) + dist (S.lower 0) (S.upper 3) :=
  S.apex_sbtw_upper_diagonal.wbtw.dist_add_dist.symm

/-- The unit pentagon diagonal length `x = pentagonDiag S.lower 0` satisfies
`x ^ 2 = x + 1`. -/
theorem diagonal_sq_eq_add_one (S : StackedPentagons P o) :
    pentagonDiag S.lower 0 ^ 2 = pentagonDiag S.lower 0 + 1 := by
  have hsplit := S.slanted_diagonal_split
  have hlow40 : dist (S.lower 0) (S.upper 3) = 1 := by
    rw [S.upper_three_eq, dist_comm, show (0 : Fin 5) = finRotate 5 4 from rfl,
      ← Polygon.edgeLength_def, S.lower_edgeLength 4]
  rw [S.upper_slanted_diag, S.blue_triangle_right_side, hlow40] at hsplit
  exact hsplit

end StackedPentagons

end DiagramProof

/-! ### Section 4: Golden Ratio Equivalence, Main Theorems, and Witnesses -/

section MainTheorems

/-- A positive real number `x` satisfies `x ^ 2 = x + 1` if and only if `x = Real.goldenRatio`. -/
theorem pos_sq_eq_add_one_iff_eq_goldenRatio {x : ℝ} (hx : 0 < x) :
    x ^ 2 = x + 1 ↔ x = Real.goldenRatio := by
  refine ⟨fun hx2 ↦ ?_, fun hx_eq ↦ hx_eq ▸ Real.goldenRatio_sq⟩
  have hprod : (x - Real.goldenRatio) * (x + Real.goldenRatio - 1) = 0 := by
    linear_combination hx2 - Real.goldenRatio_sq
  have hpos : x + Real.goldenRatio - 1 ≠ 0 := by
    linarith [Real.one_lt_goldenRatio]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos)

/-- Every diagonal of the lower unit regular pentagon in `S : StackedPentagons P o` equals
`Real.goldenRatio`. -/
theorem StackedPentagons.diagonal_eq_goldenRatio {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} (S : StackedPentagons P o) (i : Fin 5) :
    pentagonDiag S.lower i = Real.goldenRatio := by
  rw [S.lower_diag_eq i]
  exact (pos_sq_eq_add_one_iff_eq_goldenRatio
    (pentagonDiag_pos_of_unit S.lower_isPosRegular.isRegular (S.lower_edgeLength 0) 0)).mp
    S.diagonal_sq_eq_add_one

/-- Canonical positively oriented unit regular pentagon in `EuclideanSpace ℝ (Fin 2)` with
top vertex at `(0, (2 * sin (π / 5))⁻¹)`. -/
noncomputable def canonicalUnitPentagon : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  Polygon.regular 5 0 (2 * Real.sin (Real.pi / 5))⁻¹ (Real.pi / 2)

/-- Definitional expansion of `canonicalUnitPentagon`. -/
theorem canonicalUnitPentagon_def :
    canonicalUnitPentagon = Polygon.regular 5 0 (2 * Real.sin (Real.pi / 5))⁻¹ (Real.pi / 2) :=
  rfl

/-- `canonicalUnitPentagon` is positively oriented regular with respect to
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem canonicalUnitPentagon_isPosRegular :
    canonicalUnitPentagon.IsPosRegular EuclideanGeometry.stdPlaneOrientation :=
  Polygon.isPosRegular_regular 5 0 (by positivity [sin_pi_div_five_pos]) (Real.pi / 2)

/-- Every edge of `canonicalUnitPentagon` has length `1`. -/
theorem canonicalUnitPentagon_edgeLength (i : Fin 5) :
    canonicalUnitPentagon.edgeLength i = 1 := by
  rw [canonicalUnitPentagon_def,
    Polygon.edgeLength_regular (by omega : 2 ≤ 5) 0 (by positivity [sin_pi_div_five_pos])
      (Real.pi / 2) i]
  have hsin : Real.sin (Real.pi / 5) ≠ 0 := sin_pi_div_five_pos.ne'
  norm_num
  field_simp

/-- Canonical stacked-pentagons configuration in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def canonicalStackedPentagons :
    StackedPentagons (EuclideanSpace ℝ (Fin 2)) EuclideanGeometry.stdPlaneOrientation :=
  stackPentagons canonicalUnitPentagon canonicalUnitPentagon_isPosRegular
    canonicalUnitPentagon_edgeLength

/-- Every diagonal of `canonicalUnitPentagon` equals `Real.goldenRatio`. -/
theorem canonicalUnitPentagon_diag (i : Fin 5) :
    pentagonDiag canonicalUnitPentagon i = Real.goldenRatio :=
  canonicalStackedPentagons.diagonal_eq_goldenRatio i

/-- Every edge of the upper pentagon in `canonicalStackedPentagons` equals `Real.goldenRatio`. -/
theorem canonicalStackedPentagons_upper_edgeLength (i : Fin 5) :
    canonicalStackedPentagons.upper.edgeLength i = Real.goldenRatio := by
  rw [canonicalStackedPentagons.upper_edgeLength i,
    canonicalStackedPentagons.diagonal_eq_goldenRatio 0]

/-- Every diagonal of the upper pentagon in `canonicalStackedPentagons` equals
`Real.goldenRatio ^ 2`. -/
theorem canonicalStackedPentagons_upper_diag (i : Fin 5) :
    pentagonDiag canonicalStackedPentagons.upper i = Real.goldenRatio ^ 2 := by
  rw [canonicalStackedPentagons.upper_diagLength i,
    canonicalStackedPentagons.diagonal_eq_goldenRatio 0]

/-- In `canonicalStackedPentagons`, the top vertex `lower 0` lies strictly between `upper 1`
and `lower 4`. -/
theorem canonicalStackedPentagons_apex_sbtw :
    Sbtw ℝ (canonicalStackedPentagons.upper 1) (canonicalStackedPentagons.lower 0)
      (canonicalStackedPentagons.lower 4) :=
  canonicalStackedPentagons.apex_sbtw_diagonal

/-- Every diagonal of any unit regular pentagon in any oriented two-dimensional Euclidean
affine plane equals `Real.goldenRatio`. -/
theorem unit_regular_pentagon_diagonal_eq_goldenRatio {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5} (h : poly.IsRegular o)
    (hside : poly.edgeLength 0 = 1) (i : Fin 5) :
    pentagonDiag poly i = Real.goldenRatio := by
  have hunit : IsUnitRegularPentagon o poly :=
    isUnitRegularPentagon_iff.mpr ⟨h, fun k ↦ (edgeLength_eq_of_isRegular h k 0).trans hside⟩
  exact (unit_regular_pentagon_diag_unique hunit canonicalStackedPentagons.lower_isUnit i 0).trans
    (canonicalUnitPentagon_diag 0)

/-- The distance between any two non-adjacent vertices `(i, j)` of any unit regular pentagon
in an oriented two-dimensional Euclidean affine plane equals `Real.goldenRatio`. -/
theorem unit_regular_pentagon_dist_eq_goldenRatio {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5} (h : poly.IsRegular o)
    (hside : poly.edgeLength 0 = 1) {i j : Fin 5} (hij : IsPentagonDiagIndex i j) :
    dist (poly i) (poly j) = Real.goldenRatio := by
  rw [dist_eq_pentagonDiag_of_isPentagonDiagIndex h hij,
    unit_regular_pentagon_diagonal_eq_goldenRatio h hside 0]

/-- In any regular pentagon in an oriented two-dimensional Euclidean affine plane, every
diagonal equals `Real.goldenRatio * poly.edgeLength j`. -/
theorem regular_pentagon_diagonal_eq_goldenRatio_mul_side {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5} (h : poly.IsRegular o) (i j : Fin 5) :
    pentagonDiag poly i = Real.goldenRatio * poly.edgeLength j := by
  rw [regular_pentagon_diag_eq_unit_diag_mul_side h canonicalUnitPentagon_isPosRegular.isRegular
    (canonicalUnitPentagon_edgeLength 0) i j, canonicalUnitPentagon_diag 0]

/-- In any regular pentagon with positive side length in an oriented two-dimensional Euclidean
affine plane, the ratio of any diagonal to any side equals `Real.goldenRatio`. -/
theorem regular_pentagon_diagonal_div_side_eq_goldenRatio {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5} (h : poly.IsRegular o) {j : Fin 5}
    (hpos : 0 < poly.edgeLength j) (i : Fin 5) :
    pentagonDiag poly i / poly.edgeLength j = Real.goldenRatio := by
  rw [regular_pentagon_diag_div_side_eq_unit_diag h hpos
    canonicalUnitPentagon_isPosRegular.isRegular (canonicalUnitPentagon_edgeLength 0) i,
    canonicalUnitPentagon_diag 0]

/-- Every diagonal of any unit regular pentagon in `EuclideanSpace ℝ (Fin 2)` equals
`Real.goldenRatio`. -/
theorem euclideanSpace_unit_regular_pentagon_diagonal_eq_goldenRatio
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (h : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hside : poly.edgeLength 0 = 1) (i : Fin 5) :
    pentagonDiag poly i = Real.goldenRatio :=
  unit_regular_pentagon_diagonal_eq_goldenRatio h hside i

end MainTheorems

end Papers.arxiv_2610_18903
