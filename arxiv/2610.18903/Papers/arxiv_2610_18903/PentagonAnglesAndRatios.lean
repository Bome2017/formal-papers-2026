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

public import PaperLib.Geometry.Polygon.EarClipping
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.Regular.Inradius
public import PaperLib.Geometry.Polygon.Regular.Isoperimetric
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Order.Prod.Lex.Basic

/-!
# Angles and Diagonal-to-Side Ratios of a Regular Pentagon

Coordinate-free Euclidean and complex-plane angle and metric properties of regular pentagons
for Dan McQuillan's geometric proof that the diagonal of a unit regular pentagon equals the
golden ratio (`arXiv:2610.18903v1`).

## Main declarations

* `dotAngle`, `pentagonDiag`, `IsPentagonDiagIndex`, `IsUnitRegularPentagon`: the elementary
  angle `π / 5` (`36°`), pentagon diagonal length, diagonal vertex-pair index predicate, and
  unit regular pentagon predicate, together with their `_def`, `_apply`/`_iff`, symmetry,
  rotation, and isometry APIs.
* `rotation_neg_add_rotation_self`, `add_rotation_two_mul`, `sum_rotation_two_pi_div_five`,
  `posRegular_pentagon_edgeVec_eq_rotation`, `posRegular_pentagon_diag_vsub_eq`: coordinate-free
  planar rotation and vector identities for positively oriented regular pentagons.
* `isEquilateral_of_isRegular`, `edgeLength_eq_of_isRegular`,
  `pentagonDiag_eq_two_mul_cos_mul_edgeLength`, `pentagonDiag_eq_of_isRegular`,
  `dist_eq_pentagonDiag_of_isPentagonDiagIndex`, `unit_regular_pentagon_diag_eq_two_mul_cos`,
  `one_lt_pentagonDiag_of_unit`, `unit_regular_pentagon_diag_unique`,
  `regular_pentagon_diag_eq_unit_diag_mul_side`,
  `regular_pentagon_diag_div_side_eq_unit_diag`: equality of all five sides and all five
  diagonals, trigonometric diagonal-to-side ratio `2 * cos (π / 5)`, strict lower bound `1 < x`
  on the unit diagonal, uniqueness of the unit diagonal across oriented Euclidean planes, and
  universal proportionality `diagonal = x * side`.
* `angle_smul_rotation_smul_rotation`, `regular_pentagon_interior_angle`,
  `regular_pentagon_outer_triangle_angles`, `regular_pentagon_central_triangle_angles`,
  `regular_pentagon_vertex_angle_trisection`,
  `complex_posRegular_pentagon_isPositivelyOriented`,
  `complex_posRegular_pentagon_sum_interiorAngle`,
  `complex_posRegular_pentagon_interiorAngle`: vertex angle trisection into three `π / 5` angles,
  outer `(3π/5, π/5, π/5)` and central `(π/5, 2π/5, 2π/5)` isosceles triangle angles, and
  complex-plane interior angle sum `3π` and individual interior angles `3π / 5`.

## Source correspondence

* Dan McQuillan, "The Diagonal of a Regular Pentagon", `arXiv:2610.18903v1`:
  - Paragraph 1 and the left pentagon diagram: `dotAngle`, `pentagonDiag`,
    `IsUnitRegularPentagon`, `regular_pentagon_interior_angle`,
    `regular_pentagon_outer_triangle_angles`, `regular_pentagon_central_triangle_angles`,
    `regular_pentagon_vertex_angle_trisection`, `complex_posRegular_pentagon_sum_interiorAngle`,
    `complex_posRegular_pentagon_interiorAngle`.
  - Paragraph 2 (proportionality of diagonal to side length across all regular pentagons):
    `pentagonDiag_eq_two_mul_cos_mul_edgeLength`, `pentagonDiag_eq_of_isRegular`,
    `unit_regular_pentagon_diag_eq_two_mul_cos`, `one_lt_pentagonDiag_of_unit`,
    `unit_regular_pentagon_diag_unique`, `regular_pentagon_diag_eq_unit_diag_mul_side`,
    `regular_pentagon_diag_div_side_eq_unit_diag`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18903

open Module Real EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

/-! ### Section 1: Elementary Angle, Pentagon Diagonals, and Unit Regular Pentagons -/

section Definitions

/-- The elementary angle `π / 5` (`36°`) occurring in a regular pentagon. -/
noncomputable def dotAngle : ℝ := Real.pi / 5

/-- Definitional unfolding of `dotAngle`. -/
theorem dotAngle_def : dotAngle = Real.pi / 5 := rfl

/-- `dotAngle` is strictly positive. -/
theorem dotAngle_pos : 0 < dotAngle := by
  rw [dotAngle_def]
  positivity

/-- `dotAngle` is strictly less than `π`. -/
theorem dotAngle_lt_pi : dotAngle < Real.pi := by
  rw [dotAngle_def]
  linarith [Real.pi_pos]

/-- `dotAngle` equals `36°` in radians (`36 * (π / 180)`). -/
theorem dotAngle_eq_thirtySix_deg : dotAngle = 36 * (Real.pi / 180) := by
  rw [dotAngle_def]
  ring

/-- The `i`-th diagonal length `dist (poly i) (poly (i + 2))` of a pentagon `poly`. -/
def pentagonDiag {P : Type*} [PseudoMetricSpace P] (poly : Polygon P 5) (i : Fin 5) : ℝ :=
  dist (poly i) (poly (i + 2))

/-- Definitional unfolding of `pentagonDiag`. -/
theorem pentagonDiag_def {P : Type*} [PseudoMetricSpace P] (poly : Polygon P 5) (i : Fin 5) :
    pentagonDiag poly i = dist (poly i) (poly (i + 2)) := rfl

/-- Evaluation of `pentagonDiag` at vertex index `i : Fin 5`. -/
@[simp, grind =]
theorem pentagonDiag_apply {P : Type*} [PseudoMetricSpace P] (poly : Polygon P 5) (i : Fin 5) :
    pentagonDiag poly i = dist (poly i) (poly (i + 2)) := rfl

/-- Every diagonal length of a pentagon is nonnegative. -/
theorem pentagonDiag_nonneg {P : Type*} [PseudoMetricSpace P] (poly : Polygon P 5) (i : Fin 5) :
    0 ≤ pentagonDiag poly i := dist_nonneg

/-- Cyclic relabelling shifts pentagon diagonal lengths along `finRotate 5`. -/
theorem pentagonDiag_rotate {P : Type*} [PseudoMetricSpace P] (poly : Polygon P 5) (i : Fin 5) :
    pentagonDiag poly.rotate i = pentagonDiag poly (finRotate 5 i) := by
  rw [pentagonDiag_def, pentagonDiag_def, Polygon.rotate_apply, Polygon.rotate_apply]
  have hrot : finRotate 5 (i + 2) = finRotate 5 i + 2 := by
    rw [finRotate_apply, finRotate_apply, add_right_comm]
  rw [hrot]

/-- Mapping a pentagon by an isometry preserves all diagonal lengths. -/
theorem pentagonDiag_map_isometry {P P' : Type*} [PseudoMetricSpace P] [PseudoMetricSpace P']
    {f : P → P'} (hf : Isometry f) (poly : Polygon P 5) (i : Fin 5) :
    pentagonDiag (poly.map f) i = pentagonDiag poly i := by
  simp only [pentagonDiag_def, Polygon.map_apply, hf.dist_eq]

private theorem pentagonDiag_reverse_sub {P : Type*} [PseudoMetricSpace P]
    (poly : Polygon P 5) (i : Fin 5) :
    pentagonDiag poly.reverse (-i - 2) = pentagonDiag poly i := by
  rw [pentagonDiag_def, pentagonDiag_def, Polygon.reverse_apply, Polygon.reverse_apply]
  have h1 : -(-i - 2 : Fin 5) = i + 2 := by rw [neg_sub, sub_neg_eq_add, add_comm]
  have h2 : -((-i - 2 : Fin 5) + 2) = i := by rw [sub_add_cancel, neg_neg]
  rw [h1, h2, dist_comm]

/-- Predicate asserting that `(i, j)` is a non-adjacent pair of distinct vertices of a pentagon,
so that `poly i` and `poly j` span a diagonal. -/
def IsPentagonDiagIndex (i j : Fin 5) : Prop :=
  i ≠ j ∧ j ≠ finRotate 5 i ∧ i ≠ finRotate 5 j

/-- Definitional unfolding of `IsPentagonDiagIndex`. -/
theorem isPentagonDiagIndex_def (i j : Fin 5) :
    IsPentagonDiagIndex i j ↔ i ≠ j ∧ j ≠ finRotate 5 i ∧ i ≠ finRotate 5 j := Iff.rfl

/-- Characterization of `IsPentagonDiagIndex`. -/
@[simp, grind =]
theorem isPentagonDiagIndex_iff {i j : Fin 5} :
    IsPentagonDiagIndex i j ↔ i ≠ j ∧ j ≠ finRotate 5 i ∧ i ≠ finRotate 5 j := Iff.rfl

/-- Symmetry of `IsPentagonDiagIndex`. -/
theorem IsPentagonDiagIndex.symm {i j : Fin 5} (h : IsPentagonDiagIndex i j) :
    IsPentagonDiagIndex j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

@[inherit_doc IsPentagonDiagIndex.symm]
alias isPentagonDiagIndex.symm := IsPentagonDiagIndex.symm

/-- Two vertex indices in `Fin 5` span a diagonal if and only if `j = i + 2` or `j = i + 3`. -/
theorem isPentagonDiagIndex_iff_add_two_or_add_three (i j : Fin 5) :
    IsPentagonDiagIndex i j ↔ j = i + 2 ∨ j = i + 3 := by
  rw [isPentagonDiagIndex_iff, finRotate_apply, finRotate_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Predicate asserting that `poly` is a unit regular pentagon in `(E, P, o)`. -/
def IsUnitRegularPentagon {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 5) : Prop :=
  poly.IsRegular o ∧ ∀ i : Fin 5, poly.edgeLength i = 1

/-- Definitional unfolding of `IsUnitRegularPentagon`. -/
theorem isUnitRegularPentagon_def {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 5) :
    IsUnitRegularPentagon o poly ↔ poly.IsRegular o ∧ ∀ i : Fin 5, poly.edgeLength i = 1 :=
  Iff.rfl

/-- Characterization of `IsUnitRegularPentagon`. -/
@[simp, grind =]
theorem isUnitRegularPentagon_iff {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5} :
    IsUnitRegularPentagon o poly ↔ poly.IsRegular o ∧ ∀ i : Fin 5, poly.edgeLength i = 1 :=
  Iff.rfl

end Definitions

/-! ### Section 2: Rotation and Vector Identities for Regular Pentagons -/

section RotationIdentities

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Summing opposite rotations `o.rotation (-θ) u` and `o.rotation θ u` yields `(2 * cos θ) • u`. -/
theorem rotation_neg_add_rotation_self (o : Orientation ℝ E (Fin 2)) (θ : ℝ) (u : E) :
    o.rotation ((-θ : ℝ) : Real.Angle) u + o.rotation (θ : Real.Angle) u =
      (2 * Real.cos θ) • u := by
  simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_neg, Real.sin_neg, neg_smul]
  module

/-- Adding `u` and `o.rotation (2 * θ) u` yields `(2 * cos θ) • o.rotation θ u`. -/
theorem add_rotation_two_mul (o : Orientation ℝ E (Fin 2)) (θ : ℝ) (u : E) :
    u + o.rotation ((2 * θ : ℝ) : Real.Angle) u =
      (2 * Real.cos θ) • o.rotation (θ : Real.Angle) u := by
  calc
    u + o.rotation ((2 * θ : ℝ) : Real.Angle) u
      = o.rotation ((-θ : ℝ) : Real.Angle) (o.rotation (θ : Real.Angle) u) +
          o.rotation (θ : Real.Angle) (o.rotation (θ : Real.Angle) u) := by
        simp [o.rotation_rotation, ← Real.Angle.coe_add, two_mul]
    _ = (2 * Real.cos θ) • o.rotation (θ : Real.Angle) u :=
        rotation_neg_add_rotation_self o θ (o.rotation (θ : Real.Angle) u)

private theorem fin5_angle_add (i k : Fin 5) :
    ((2 * Real.pi * ((i + k : Fin 5) : ℕ) / 5 : ℝ) : Real.Angle) =
      ((2 * Real.pi * (i : ℕ) / 5 : ℝ) : Real.Angle) +
        ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) := by
  let q : ℕ := ((i : ℕ) + (k : ℕ)) / 5
  have hdiv : (i : ℕ) + (k : ℕ) = ((i + k : Fin 5) : ℕ) + 5 * q := by
    rw [Fin.val_add]
    exact (Nat.div_add_mod _ 5).symm.trans (Nat.add_comm _ _)
  have hreal : 2 * Real.pi * (i : ℕ) / 5 + 2 * Real.pi * (k : ℕ) / 5 =
      2 * Real.pi * ((i + k : Fin 5) : ℕ) / 5 + (q : ℕ) * (2 * Real.pi) := by
    have hcast : ((i : ℕ) : ℝ) + ((k : ℕ) : ℝ) = (((i + k : Fin 5) : ℕ) : ℝ) + 5 * (q : ℝ) := by
      exact_mod_cast hdiv
    linear_combination (2 * Real.pi / 5) * hcast
  rw [← Real.Angle.coe_add, hreal, Real.Angle.coe_add, Real.Angle.natCast_mul_eq_nsmul,
    Real.Angle.coe_two_pi, smul_zero, add_zero]

/-- The sum of the five fifth-root-of-unity rotations of any vector vanishes. -/
theorem sum_rotation_two_pi_div_five (o : Orientation ℝ E (Fin 2)) (u : E) :
    ∑ k : Fin 5, o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) u = 0 := by
  set s : E := ∑ k : Fin 5, o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) u
  set α : Real.Angle := ((2 * Real.pi / 5 : ℝ) : Real.Angle)
  have hrot : o.rotation α s = s := by
    rw [map_sum]
    have hterm : ∀ k : Fin 5,
        o.rotation α (o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) u) =
          o.rotation ((2 * Real.pi * ((finRotate 5 k : Fin 5) : ℕ) / 5 : ℝ) : Real.Angle) u := by
      intro k
      rw [o.rotation_rotation, finRotate_apply]
      have h1 : α = ((2 * Real.pi * ((1 : Fin 5) : ℕ) / 5 : ℝ) : Real.Angle) := by simp [α]
      rw [h1, ← fin5_angle_add 1 k, add_comm (1 : Fin 5) k]
    simp_rw [hterm]
    exact Equiv.sum_comp (finRotate 5)
      (fun k : Fin 5 ↦ o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) u)
  have hne : α ≠ 0 := by
    intro h0
    have hcos := congrArg Real.Angle.cos h0
    rw [Real.Angle.cos_coe, Real.Angle.cos_zero] at hcos
    have hlt : Real.cos (2 * Real.pi / 5) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
    rw [Real.cos_zero] at hlt
    linarith
  exact (o.rotation_eq_self_iff s α).mp hrot |>.resolve_right hne

/-- In a positively oriented regular pentagon, edge `k` is the rotation of edge `0` by
`2π * k / 5`. -/
theorem posRegular_pentagon_edgeVec_eq_rotation [AddTorsor E P] {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (k : Fin 5) :
    poly (k + 1) -ᵥ poly k =
      o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) (poly 1 -ᵥ poly 0) := by
  obtain ⟨c, v, hv⟩ := (Polygon.isPosRegular_iff).mp h
  let α : Real.Angle := ((2 * Real.pi / 5 : ℝ) : Real.Angle)
  have hstep : ∀ j : Fin 5, poly (j + 1) -ᵥ poly j =
      o.rotation ((2 * Real.pi * (j : ℕ) / 5 : ℝ) : Real.Angle) (o.rotation α v - v) := by
    intro j
    rw [← vsub_sub_vsub_cancel_right (poly (j + 1)) (poly j) c, hv (j + 1), hv j,
      vadd_vsub, vadd_vsub]
    simp only [Nat.cast_ofNat]
    rw [fin5_angle_add j 1]
    have h1 : ((2 * Real.pi * ((1 : Fin 5) : ℕ) / 5 : ℝ) : Real.Angle) = α := by
      simp [α]
    rw [h1, ← o.rotation_rotation, map_sub]
  have h0 : poly 1 -ᵥ poly 0 = o.rotation α v - v := by
    have hs0 := hstep 0
    simpa using hs0
  rw [h0]
  exact hstep k

/-- In a positively oriented regular pentagon, the diagonal vector `poly (k + 2) -ᵥ poly k`
equals `(2 * cos (π / 5)) • o.rotation (π / 5) (poly (k + 1) -ᵥ poly k)`. -/
theorem posRegular_pentagon_diag_vsub_eq [AddTorsor E P] {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (k : Fin 5) :
    poly (k + 2) -ᵥ poly k =
      (2 * Real.cos (Real.pi / 5)) •
        o.rotation ((Real.pi / 5 : ℝ) : Real.Angle) (poly (k + 1) -ᵥ poly k) := by
  have hk2 : (k + 2 : Fin 5) = (k + 1) + 1 := by rw [add_assoc]; rfl
  have hsplit : poly (k + 2) -ᵥ poly k =
      (poly (k + 1) -ᵥ poly k) + (poly ((k + 1) + 1) -ᵥ poly (k + 1)) := by
    rw [hk2, ← vsub_add_vsub_cancel (poly ((k + 1) + 1)) (poly (k + 1)) (poly k), add_comm]
  have hnext : poly ((k + 1) + 1) -ᵥ poly (k + 1) =
      o.rotation ((2 * (Real.pi / 5) : ℝ) : Real.Angle) (poly (k + 1) -ᵥ poly k) := by
    rw [posRegular_pentagon_edgeVec_eq_rotation h (k + 1),
      posRegular_pentagon_edgeVec_eq_rotation h k, o.rotation_rotation, fin5_angle_add k 1,
      add_comm]
    congr 2
    simp [mul_div_assoc]
  rw [hsplit, hnext]
  exact add_rotation_two_mul o (Real.pi / 5) (poly (k + 1) -ᵥ poly k)

end RotationIdentities

/-! ### Section 3: Edge Lengths, Diagonal Lengths, and Diagonal-to-Side Ratio -/

section MetricRatios

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MetricSpace P] [NormedAddTorsor E P]

private theorem isEquilateral_of_isPosRegular {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsPosRegular o) : poly.IsEquilateral := by
  intro i j
  have hlen : ∀ k : Fin 5, poly.edgeLength k = ‖poly 1 -ᵥ poly 0‖ := by
    intro k
    rw [Polygon.edgeLength_def, finRotate_apply, dist_comm, dist_eq_norm_vsub E,
      posRegular_pentagon_edgeVec_eq_rotation h k, LinearIsometryEquiv.norm_map]
  rw [hlen i, hlen j]

/-- Every regular pentagon in an oriented two-dimensional Euclidean affine plane is equilateral. -/
theorem isEquilateral_of_isRegular {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsRegular o) : poly.IsEquilateral := by
  rcases (Polygon.isRegular_iff).mp h with hpos | hrev
  · exact isEquilateral_of_isPosRegular hpos
  · exact (Polygon.isEquilateral_reverse_iff poly).mp (isEquilateral_of_isPosRegular hrev)

/-- Any two sides of a regular pentagon have equal length. -/
theorem edgeLength_eq_of_isRegular {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsRegular o) (i j : Fin 5) : poly.edgeLength i = poly.edgeLength j :=
  isEquilateral_of_isRegular h i j

private theorem cos_pi_div_five_pos : 0 < Real.cos (Real.pi / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem pentagonDiag_eq_of_isPosRegular {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsPosRegular o) (i : Fin 5) :
    pentagonDiag poly i = (2 * Real.cos (Real.pi / 5)) * poly.edgeLength i := by
  rw [pentagonDiag_def, dist_comm, dist_eq_norm_vsub E, posRegular_pentagon_diag_vsub_eq h i,
    norm_smul, Real.norm_of_nonneg (by positivity [cos_pi_div_five_pos]),
    LinearIsometryEquiv.norm_map, ← dist_eq_norm_vsub E, dist_comm, ← finRotate_apply,
    ← Polygon.edgeLength_def]

/-- Every diagonal of a regular pentagon has length `(2 * cos (π / 5)) * poly.edgeLength j`. -/
theorem pentagonDiag_eq_two_mul_cos_mul_edgeLength {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsRegular o) (i j : Fin 5) :
    pentagonDiag poly i = (2 * Real.cos (Real.pi / 5)) * poly.edgeLength j := by
  rcases (Polygon.isRegular_iff).mp h with hpos | hrev
  · rw [pentagonDiag_eq_of_isPosRegular hpos i, edgeLength_eq_of_isRegular h i j]
  · rw [← pentagonDiag_reverse_sub poly i, pentagonDiag_eq_of_isPosRegular hrev (-i - 2),
      Polygon.edgeLength_reverse, edgeLength_eq_of_isRegular h _ j]

/-- All five diagonals of a regular pentagon have equal length. -/
theorem pentagonDiag_eq_of_isRegular {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsRegular o) (i j : Fin 5) : pentagonDiag poly i = pentagonDiag poly j := by
  rw [pentagonDiag_eq_two_mul_cos_mul_edgeLength h i 0,
    pentagonDiag_eq_two_mul_cos_mul_edgeLength h j 0]

/-- Every non-adjacent vertex pair `(i, j)` of a regular pentagon has distance equal to
`pentagonDiag poly 0`. -/
theorem dist_eq_pentagonDiag_of_isPentagonDiagIndex {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsRegular o) {i j : Fin 5} (hij : IsPentagonDiagIndex i j) :
    dist (poly i) (poly j) = pentagonDiag poly 0 := by
  rcases (isPentagonDiagIndex_iff_add_two_or_add_three i j).mp hij with rfl | rfl
  · rw [← pentagonDiag_def, pentagonDiag_eq_of_isRegular h i 0]
  · have h2 : (i + 3 : Fin 5) + 2 = i := by
      rw [add_assoc, show (3 : Fin 5) + 2 = 0 from rfl, add_zero]
    have hdist : dist (poly i) (poly (i + 3)) = pentagonDiag poly (i + 3) := by
      rw [pentagonDiag_def, h2, dist_comm]
    rw [hdist, pentagonDiag_eq_of_isRegular h (i + 3) 0]

/-- Every diagonal of a unit regular pentagon has length `2 * cos (π / 5)`. -/
theorem unit_regular_pentagon_diag_eq_two_mul_cos {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsRegular o) (hside : poly.edgeLength 0 = 1) (i : Fin 5) :
    pentagonDiag poly i = 2 * Real.cos (Real.pi / 5) := by
  rw [pentagonDiag_eq_two_mul_cos_mul_edgeLength h i 0, hside, mul_one]

/-- The diagonal length of a unit regular pentagon is strictly greater than `1`. -/
theorem one_lt_pentagonDiag_of_unit {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsRegular o) (hside : poly.edgeLength 0 = 1) (i : Fin 5) :
    1 < pentagonDiag poly i := by
  rw [unit_regular_pentagon_diag_eq_two_mul_cos h hside i]
  have hcos : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 5) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hcos
  linarith

/-- The diagonal length of a unit regular pentagon is strictly positive. -/
theorem pentagonDiag_pos_of_unit {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsRegular o) (hside : poly.edgeLength 0 = 1) (i : Fin 5) :
    0 < pentagonDiag poly i := by
  linarith [one_lt_pentagonDiag_of_unit h hside i]

/-- Any two unit regular pentagons (even in different oriented two-dimensional Euclidean affine
planes) have equal diagonal lengths. -/
theorem unit_regular_pentagon_diag_unique {E₁ P₁ E₂ P₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Fact (finrank ℝ E₁ = 2)]
    [MetricSpace P₁] [NormedAddTorsor E₁ P₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [Fact (finrank ℝ E₂ = 2)]
    [MetricSpace P₂] [NormedAddTorsor E₂ P₂]
    {o₁ : Orientation ℝ E₁ (Fin 2)} {o₂ : Orientation ℝ E₂ (Fin 2)}
    {poly₁ : Polygon P₁ 5} {poly₂ : Polygon P₂ 5}
    (h₁ : IsUnitRegularPentagon o₁ poly₁) (h₂ : IsUnitRegularPentagon o₂ poly₂) (i j : Fin 5) :
    pentagonDiag poly₁ i = pentagonDiag poly₂ j := by
  rw [unit_regular_pentagon_diag_eq_two_mul_cos h₁.1 (h₁.2 0) i,
    unit_regular_pentagon_diag_eq_two_mul_cos h₂.1 (h₂.2 0) j]

/-- For any regular pentagon `poly` and any unit regular pentagon `unitPoly`, every diagonal of
`poly` equals `pentagonDiag unitPoly 0 * poly.edgeLength j`. -/
theorem regular_pentagon_diag_eq_unit_diag_mul_side {E₁ P₁ E₂ P₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Fact (finrank ℝ E₁ = 2)]
    [MetricSpace P₁] [NormedAddTorsor E₁ P₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [Fact (finrank ℝ E₂ = 2)]
    [MetricSpace P₂] [NormedAddTorsor E₂ P₂]
    {o : Orientation ℝ E₁ (Fin 2)} {o' : Orientation ℝ E₂ (Fin 2)}
    {poly : Polygon P₁ 5} {unitPoly : Polygon P₂ 5}
    (h : poly.IsRegular o) (hunit : unitPoly.IsRegular o') (hside : unitPoly.edgeLength 0 = 1)
    (i j : Fin 5) :
    pentagonDiag poly i = pentagonDiag unitPoly 0 * poly.edgeLength j := by
  rw [pentagonDiag_eq_two_mul_cos_mul_edgeLength h i j,
    unit_regular_pentagon_diag_eq_two_mul_cos hunit hside 0]

/-- In any regular pentagon with positive side length, the ratio of any diagonal to any side
equals the diagonal length of any unit regular pentagon. -/
theorem regular_pentagon_diag_div_side_eq_unit_diag {E₁ P₁ E₂ P₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Fact (finrank ℝ E₁ = 2)]
    [MetricSpace P₁] [NormedAddTorsor E₁ P₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [Fact (finrank ℝ E₂ = 2)]
    [MetricSpace P₂] [NormedAddTorsor E₂ P₂]
    {o : Orientation ℝ E₁ (Fin 2)} {o' : Orientation ℝ E₂ (Fin 2)}
    {poly : Polygon P₁ 5} {unitPoly : Polygon P₂ 5}
    (h : poly.IsRegular o) {j : Fin 5} (hpos : 0 < poly.edgeLength j)
    (hunit : unitPoly.IsRegular o') (hside : unitPoly.edgeLength 0 = 1) (i : Fin 5) :
    pentagonDiag poly i / poly.edgeLength j = pentagonDiag unitPoly 0 := by
  rw [regular_pentagon_diag_eq_unit_diag_mul_side h hunit hside i j,
    mul_div_cancel_right₀ _ hpos.ne']

end MetricRatios

/-! ### Section 4: Angle Theorems (`• = π / 5 = 36°`) and Complex Interior Angles -/

section AngleTheorems

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Unoriented angle between two positively scaled rotations of a nonzero vector `u` by `θ₁`
and `θ₂` with `0 ≤ θ₂ - θ₁ ≤ π`. -/
theorem angle_smul_rotation_smul_rotation (o : Orientation ℝ E (Fin 2)) {u : E} (hu : u ≠ 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₂ - θ₁)
    (hpi : θ₂ - θ₁ ≤ Real.pi) :
    InnerProductGeometry.angle (r₁ • o.rotation (θ₁ : Real.Angle) u)
        (r₂ • o.rotation (θ₂ : Real.Angle) u) =
      θ₂ - θ₁ := by
  have h1 : o.rotation (θ₁ : Real.Angle) u ≠ 0 := by simp [hu]
  have h2 : o.rotation (θ₂ : Real.Angle) u ≠ 0 := by simp [hu]
  have hx : r₁ • o.rotation (θ₁ : Real.Angle) u ≠ 0 := smul_ne_zero hr₁.ne' h1
  have hy : r₂ • o.rotation (θ₂ : Real.Angle) u ≠ 0 := smul_ne_zero hr₂.ne' h2
  rw [o.angle_eq_abs_oangle_toReal hx hy, o.oangle_smul_left_of_pos _ _ hr₁,
    o.oangle_smul_right_of_pos _ _ hr₂, o.oangle_rotation_left hu h2,
    o.oangle_rotation_right hu hu, o.oangle_self, zero_add, ← Real.Angle.coe_sub]
  exact Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨h0, hpi⟩

section AffineAngles

variable [MetricSpace P] [NormedAddTorsor E P]

private theorem posRegular_pentagon_edgeVec_shift {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (i k : Fin 5) :
    poly (i + k + 1) -ᵥ poly (i + k) =
      o.rotation ((2 * Real.pi * (k : ℕ) / 5 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by
  rw [posRegular_pentagon_edgeVec_eq_rotation h (i + k),
    posRegular_pentagon_edgeVec_eq_rotation h i, o.rotation_rotation,
    fin5_angle_add i k, add_comm]

private theorem posRegular_pentagon_ray_three {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (i : Fin 5) :
    poly (i + 3) -ᵥ poly i =
      (2 * Real.cos (Real.pi / 5)) •
        o.rotation ((2 * Real.pi / 5 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by
  have h1 : poly (i + 3) -ᵥ poly i = -(poly ((i + 3) + 2) -ᵥ poly (i + 3)) := by
    rw [add_assoc, show (3 : Fin 5) + 2 = 0 from rfl, add_zero, neg_vsub_eq_vsub_rev]
  have h3 : (((3 : Fin 5) : ℕ) : ℝ) = 3 := by norm_num
  rw [h1, posRegular_pentagon_diag_vsub_eq h (i + 3),
    posRegular_pentagon_edgeVec_shift h i 3, h3, ← smul_neg,
    o.neg_rotation, o.rotation_rotation]
  congr 2
  simp only [← Real.Angle.coe_add]
  rw [show Real.pi + Real.pi / 5 + 2 * Real.pi * 3 / 5 = 2 * Real.pi / 5 + 2 * Real.pi by ring,
    Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

private theorem posRegular_pentagon_ray_prev {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (i : Fin 5) :
    poly (i - 1) -ᵥ poly i =
      o.rotation ((3 * Real.pi / 5 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by
  have h1 : poly (i - 1) -ᵥ poly i = -(poly ((i + 4) + 1) -ᵥ poly (i + 4)) := by
    rw [add_assoc, show (4 : Fin 5) + 1 = 0 from rfl, add_zero, sub_eq_add_neg,
      neg_vsub_eq_vsub_rev]
    rfl
  have h4 : (((4 : Fin 5) : ℕ) : ℝ) = 4 := by norm_num
  rw [h1, posRegular_pentagon_edgeVec_shift h i 4, h4, o.neg_rotation]
  congr 2
  simp only [← Real.Angle.coe_add]
  rw [show Real.pi + 2 * Real.pi * 4 / 5 = 3 * Real.pi / 5 + 2 * Real.pi by ring,
    Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

private theorem posRegular_edgeVec_ne_zero {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    poly (i + 1) -ᵥ poly i ≠ 0 := by
  have hne : poly.edgeLength i ≠ 0 := by
    rw [edgeLength_eq_of_isRegular h.isRegular i 0]
    exact hside
  rwa [Polygon.edgeLength_def, finRotate_apply, dist_comm, dist_eq_norm_vsub E,
    norm_ne_zero_iff] at hne

private theorem euclidean_angle_of_rays (o : Orientation ℝ E (Fin 2)) {p₁ p₂ p₃ : P} {u : E}
    (hu : u ≠ 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {θ₁ θ₂ : ℝ}
    (hp₁ : p₁ -ᵥ p₂ = r₁ • o.rotation (θ₁ : Real.Angle) u)
    (hp₃ : p₃ -ᵥ p₂ = r₂ • o.rotation (θ₂ : Real.Angle) u)
    (h0 : 0 ≤ θ₂ - θ₁) (hpi : θ₂ - θ₁ ≤ Real.pi) :
    ∠ p₁ p₂ p₃ = θ₂ - θ₁ := by
  change InnerProductGeometry.angle (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) = θ₂ - θ₁
  rw [hp₁, hp₃]
  exact angle_smul_rotation_smul_rotation o hu hr₁ hr₂ h0 hpi

private theorem posRegular_pentagon_vertex_angle_trisection {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly (i - 1)) (poly i) (poly (i + 3)) = dotAngle ∧
      ∠ (poly (i + 3)) (poly i) (poly (i + 2)) = dotAngle ∧
      ∠ (poly (i + 2)) (poly i) (poly (i + 1)) = dotAngle := by
  have hu : poly (i + 1) -ᵥ poly i ≠ 0 := posRegular_edgeVec_ne_zero h hside i
  have hr : 0 < 2 * Real.cos (Real.pi / 5) := mul_pos two_pos cos_pi_div_five_pos
  have h0_smul : poly (i + 1) -ᵥ poly i =
      (1 : ℝ) • o.rotation ((0 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by simp
  have hprev_smul : poly (i - 1) -ᵥ poly i =
      (1 : ℝ) • o.rotation ((3 * Real.pi / 5 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by
    rw [one_smul]
    exact posRegular_pentagon_ray_prev h i
  refine ⟨?_, ?_, ?_⟩
  · rw [angle_comm, euclidean_angle_of_rays o hu hr one_pos (posRegular_pentagon_ray_three h i)
      hprev_smul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), dotAngle_def]
    ring
  · rw [angle_comm, euclidean_angle_of_rays o hu hr hr (posRegular_pentagon_diag_vsub_eq h i)
      (posRegular_pentagon_ray_three h i) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      dotAngle_def]
    ring
  · rw [angle_comm, euclidean_angle_of_rays o hu one_pos hr h0_smul
      (posRegular_pentagon_diag_vsub_eq h i) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), dotAngle_def]
    ring

/-- The two diagonals from any vertex `i` of a regular pentagon trisect the interior angle at
vertex `i` into three equal angles of `dotAngle = π / 5`. -/
theorem regular_pentagon_vertex_angle_trisection {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly (i - 1)) (poly i) (poly (i + 3)) = dotAngle ∧
      ∠ (poly (i + 3)) (poly i) (poly (i + 2)) = dotAngle ∧
      ∠ (poly (i + 2)) (poly i) (poly (i + 1)) = dotAngle := by
  rcases (Polygon.isRegular_iff).mp h with hpos | hrev
  · exact posRegular_pentagon_vertex_angle_trisection hpos hside i
  · have hside_rev : poly.reverse.edgeLength 0 ≠ 0 := by
      rw [Polygon.edgeLength_reverse, edgeLength_eq_of_isRegular h _ 0]
      exact hside
    obtain ⟨h1, h2, h3⟩ := posRegular_pentagon_vertex_angle_trisection hrev hside_rev (-i)
    have hp1 : poly.reverse ((-i : Fin 5) - 1) = poly (i + 1) := by
      rw [Polygon.reverse_apply, sub_eq_add_neg, ← neg_add, neg_neg]
    have hp0 : poly.reverse (-i) = poly i := by
      rw [Polygon.reverse_apply, neg_neg]
    have hp3 : poly.reverse ((-i : Fin 5) + 3) = poly (i + 2) := by
      rw [Polygon.reverse_apply, show (3 : Fin 5) = -2 from rfl, ← neg_add, neg_neg]
    have hp2 : poly.reverse ((-i : Fin 5) + 2) = poly (i + 3) := by
      rw [Polygon.reverse_apply, show (2 : Fin 5) = -3 from rfl, ← neg_add, neg_neg]
    have hp4 : poly.reverse ((-i : Fin 5) + 1) = poly (i - 1) := by
      rw [Polygon.reverse_apply, show (1 : Fin 5) = -4 from rfl, ← neg_add, neg_neg,
        sub_eq_add_neg]
      rfl
    rw [hp1, hp0, hp3, angle_comm] at h1
    rw [hp3, hp0, hp2, angle_comm] at h2
    rw [hp2, hp0, hp4, angle_comm] at h3
    exact ⟨h3, h2, h1⟩

private theorem posRegular_pentagon_interior_angle {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly (i - 1)) (poly i) (poly (i + 1)) = 3 * dotAngle := by
  have hu : poly (i + 1) -ᵥ poly i ≠ 0 := posRegular_edgeVec_ne_zero h hside i
  have h0_smul : poly (i + 1) -ᵥ poly i =
      (1 : ℝ) • o.rotation ((0 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by simp
  have hprev_smul : poly (i - 1) -ᵥ poly i =
      (1 : ℝ) • o.rotation ((3 * Real.pi / 5 : ℝ) : Real.Angle) (poly (i + 1) -ᵥ poly i) := by
    rw [one_smul]
    exact posRegular_pentagon_ray_prev h i
  rw [angle_comm, euclidean_angle_of_rays o hu one_pos one_pos h0_smul hprev_smul
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), dotAngle_def]
  ring

/-- Every interior angle of a regular pentagon equals `3 * dotAngle` (`3π / 5`). -/
theorem regular_pentagon_interior_angle {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 5}
    (h : poly.IsRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly (i - 1)) (poly i) (poly (i + 1)) = 3 * dotAngle := by
  rcases (Polygon.isRegular_iff).mp h with hpos | hrev
  · exact posRegular_pentagon_interior_angle hpos hside i
  · have hside_rev : poly.reverse.edgeLength 0 ≠ 0 := by
      rw [Polygon.edgeLength_reverse, edgeLength_eq_of_isRegular h _ 0]
      exact hside
    have hi := posRegular_pentagon_interior_angle hrev hside_rev (-i)
    have hm1 : poly.reverse ((-i : Fin 5) - 1) = poly (i + 1) := by
      rw [Polygon.reverse_apply, sub_eq_add_neg, ← neg_add, neg_neg]
    have h0 : poly.reverse (-i) = poly i := by
      rw [Polygon.reverse_apply, neg_neg]
    have hp1 : poly.reverse ((-i : Fin 5) + 1) = poly (i - 1) := by
      rw [Polygon.reverse_apply, show (1 : Fin 5) = -4 from rfl, ← neg_add, neg_neg,
        sub_eq_add_neg]
      rfl
    rwa [hm1, h0, hp1, angle_comm] at hi

/-- The outer isosceles triangle `(poly i, poly (i + 1), poly (i + 2))` formed by two adjacent
sides and a diagonal of a regular pentagon has angles `(3 * dotAngle, dotAngle, dotAngle)`. -/
theorem regular_pentagon_outer_triangle_angles {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly i) (poly (i + 1)) (poly (i + 2)) = 3 * dotAngle ∧
      ∠ (poly (i + 1)) (poly i) (poly (i + 2)) = dotAngle ∧
      ∠ (poly (i + 1)) (poly (i + 2)) (poly i) = dotAngle := by
  have hint := regular_pentagon_interior_angle h hside (i + 1)
  rw [add_sub_cancel_right, show (i + 1 : Fin 5) + 1 = i + 2 by rw [add_assoc]; rfl] at hint
  have htri_i := (regular_pentagon_vertex_angle_trisection h hside i).2.2
  have htri_j := (regular_pentagon_vertex_angle_trisection h hside (i + 2)).1
  rw [show (i + 2 : Fin 5) - 1 = i + 1 by rw [add_sub_assoc]; rfl,
    show (i + 2 : Fin 5) + 3 = i by rw [add_assoc, show (2 : Fin 5) + 3 = 0 from rfl, add_zero]]
    at htri_j
  exact ⟨hint, by rwa [angle_comm], htri_j⟩

private theorem posRegular_pentagon_central_triangle_angles {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsPosRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly (i + 2)) (poly i) (poly (i + 3)) = dotAngle ∧
      ∠ (poly i) (poly (i + 2)) (poly (i + 3)) = 2 * dotAngle ∧
      ∠ (poly i) (poly (i + 3)) (poly (i + 2)) = 2 * dotAngle := by
  have h1 := (posRegular_pentagon_vertex_angle_trisection h hside i).2.1
  rw [angle_comm] at h1
  have hu2 : poly ((i + 2) + 1) -ᵥ poly (i + 2) ≠ 0 := posRegular_edgeVec_ne_zero h hside (i + 2)
  have hr : 0 < 2 * Real.cos (Real.pi / 5) := mul_pos two_pos cos_pi_div_five_pos
  have h0_2 : poly ((i + 2) + 1) -ᵥ poly (i + 2) =
      (1 : ℝ) • o.rotation ((0 : ℝ) : Real.Angle) (poly ((i + 2) + 1) -ᵥ poly (i + 2)) := by
    simp
  have h2 : ∠ (poly i) (poly (i + 2)) (poly (i + 3)) = 2 * dotAngle := by
    have hray := posRegular_pentagon_ray_three h (i + 2)
    rw [add_assoc, show (2 : Fin 5) + 3 = 0 from rfl, add_zero] at hray
    rw [angle_comm, show (i + 3 : Fin 5) = (i + 2) + 1 by rw [add_assoc]; rfl,
      euclidean_angle_of_rays o hu2 one_pos hr h0_2 hray (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]), dotAngle_def]
    ring
  have hu3 : poly ((i + 3) + 1) -ᵥ poly (i + 3) ≠ 0 := posRegular_edgeVec_ne_zero h hside (i + 3)
  have hprev_3 : poly ((i + 3) - 1) -ᵥ poly (i + 3) =
      (1 : ℝ) • o.rotation ((3 * Real.pi / 5 : ℝ) : Real.Angle)
        (poly ((i + 3) + 1) -ᵥ poly (i + 3)) := by
    rw [one_smul]
    exact posRegular_pentagon_ray_prev h (i + 3)
  have h3 : ∠ (poly i) (poly (i + 3)) (poly (i + 2)) = 2 * dotAngle := by
    have hdiag := posRegular_pentagon_diag_vsub_eq h (i + 3)
    rw [add_assoc, show (3 : Fin 5) + 2 = 0 from rfl, add_zero] at hdiag
    rw [show (i + 2 : Fin 5) = (i + 3) - 1 by rw [add_sub_assoc]; rfl,
      euclidean_angle_of_rays o hu3 hr one_pos hdiag hprev_3 (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]), dotAngle_def]
    ring
  exact ⟨h1, h2, h3⟩

/-- The central isosceles triangle `(poly i, poly (i + 2), poly (i + 3))` formed by two diagonals
and the opposite side of a regular pentagon has angles `(dotAngle, 2 * dotAngle, 2 * dotAngle)`. -/
theorem regular_pentagon_central_triangle_angles {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 5} (h : poly.IsRegular o) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    ∠ (poly (i + 2)) (poly i) (poly (i + 3)) = dotAngle ∧
      ∠ (poly i) (poly (i + 2)) (poly (i + 3)) = 2 * dotAngle ∧
      ∠ (poly i) (poly (i + 3)) (poly (i + 2)) = 2 * dotAngle := by
  rcases (Polygon.isRegular_iff).mp h with hpos | hrev
  · exact posRegular_pentagon_central_triangle_angles hpos hside i
  · have hside_rev : poly.reverse.edgeLength 0 ≠ 0 := by
      rw [Polygon.edgeLength_reverse, edgeLength_eq_of_isRegular h _ 0]
      exact hside
    obtain ⟨h1, h2, h3⟩ := posRegular_pentagon_central_triangle_angles hrev hside_rev (-i)
    have h0 : poly.reverse (-i) = poly i := by
      rw [Polygon.reverse_apply, neg_neg]
    have hp2 : poly.reverse ((-i : Fin 5) + 2) = poly (i + 3) := by
      rw [Polygon.reverse_apply, show (2 : Fin 5) = -3 from rfl, ← neg_add, neg_neg]
    have hp3 : poly.reverse ((-i : Fin 5) + 3) = poly (i + 2) := by
      rw [Polygon.reverse_apply, show (3 : Fin 5) = -2 from rfl, ← neg_add, neg_neg]
    rw [hp2, h0, hp3, angle_comm] at h1
    rw [h0, hp2, hp3] at h2 h3
    exact ⟨h1, h3, h2⟩

end AffineAngles

section ComplexPentagon

attribute [local instance] Complex.finrank_real_complex_fact

private theorem complex_posRegular_pentagon_isSimple {poly : Polygon ℂ 5}
    (hpos : poly.IsPosRegular Complex.orientation) (hside : poly.edgeLength 0 ≠ 0) :
    poly.IsSimple ℝ := by
  have hb : Complex.orthonormalBasisOneI.toBasis.orientation = Complex.orientation :=
    congrArg Basis.orientation Complex.toBasis_orthonormalBasisOneI
  obtain ⟨c, r, θ₀, hr, rfl⟩ := (Polygon.isPosRegular_iff_exists_regularOfBasis hb).mp hpos
  have hr_pos : 0 < r := by
    rcases hr.eq_or_lt with rfl | hr_pos
    · exfalso
      apply hside
      simpa using Polygon.edgeLength_regularOfBasis Complex.orthonormalBasisOneI
        (by omega : 2 ≤ 5) c le_rfl θ₀ 0
    · exact hr_pos
  exact (Polygon.isStrictlyPosConvex_regularOfBasis hb (by omega : 3 ≤ 5) c hr_pos θ₀).isSimple

private theorem complex_posRegular_pentagon_inVec_eq {poly : Polygon ℂ 5}
    (hpos : poly.IsPosRegular Complex.orientation) (i : Fin 5) :
    poly.inVec i = poly.outVec i * Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I) := by
  have hray := posRegular_pentagon_ray_prev hpos i
  rw [Complex.rotation, Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I] at hray
  have hin : poly.inVec i = poly (i - 1) -ᵥ poly i := by
    rw [Polygon.inVec_def, vsub_eq_sub]
    congr 2
    exact (finRotate 5).symm_apply_eq.mpr (by rw [finRotate_apply, sub_add_cancel])
  have hout : poly.outVec i = poly (i + 1) -ᵥ poly i := by
    rw [Polygon.outVec_def, finRotate_apply, vsub_eq_sub]
  rw [hin, hout, hray, mul_comm]

/-- Every positively oriented regular pentagon in `ℂ` with nonzero side length is positively
oriented in the sense of `Polygon.IsPositivelyOriented`. -/
theorem complex_posRegular_pentagon_isPositivelyOriented {poly : Polygon ℂ 5}
    (hpos : poly.IsPosRegular Complex.orientation) (hside : poly.edgeLength 0 ≠ 0) :
    poly.IsPositivelyOriented := by
  have hsimp : poly.IsSimple ℝ := complex_posRegular_pentagon_isSimple hpos hside
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin 5 ↦ toLex ((poly k).re, (poly k).im)) Finset.univ_nonempty
  have hmin : ∀ k : Fin 5, (poly i₀).re ≤ (poly k).re ∧
      ((poly k).re = (poly i₀).re → (poly i₀).im ≤ (poly k).im) := fun k ↦
    (Prod.Lex.le_iff.mp (hi₀ k (Finset.mem_univ k))).elim
      (fun hlt ↦ ⟨hlt.le, fun h ↦ absurd h hlt.ne'⟩)
      (fun ⟨heq, him⟩ ↦ ⟨heq.le, fun _ ↦ him⟩)
  refine (hsimp.isPositivelyOriented_iff_im_div_pos_at_lexMin hmin).mpr ?_
  have hout : poly.outVec i₀ ≠ 0 := hsimp.outVec_ne_zero i₀
  rw [complex_posRegular_pentagon_inVec_eq hpos i₀, mul_div_cancel_left₀ _ hout,
    Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- The sum of the interior angles of a positively oriented regular pentagon in `ℂ` is `3π`. -/
theorem complex_posRegular_pentagon_sum_interiorAngle {poly : Polygon ℂ 5}
    (hpos : poly.IsPosRegular Complex.orientation) (hside : poly.edgeLength 0 ≠ 0) :
    ∑ i : Fin 5, poly.interiorAngle i = 3 * Real.pi := by
  rw [(complex_posRegular_pentagon_isPositivelyOriented hpos hside).sum_interiorAngle_eq]
  norm_num

/-- Every interior angle of a positively oriented regular pentagon in `ℂ` equals
`3 * dotAngle` (`3π / 5`). -/
theorem complex_posRegular_pentagon_interiorAngle {poly : Polygon ℂ 5}
    (hpos : poly.IsPosRegular Complex.orientation) (hside : poly.edgeLength 0 ≠ 0) (i : Fin 5) :
    poly.interiorAngle i = 3 * dotAngle := by
  have hsimp : poly.IsSimple ℝ := complex_posRegular_pentagon_isSimple hpos hside
  rw [Polygon.interiorAngle_def,
    show poly.inVec i = (1 : ℝ) • (poly.outVec i * Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I))
      by rw [one_smul]; exact complex_posRegular_pentagon_inVec_eq hpos i,
    Polygon.ccwAngle_smul_mul_exp (hsimp.outVec_ne_zero i) one_pos (by positivity)
      (by linarith [Real.pi_pos]),
    dotAngle_def]
  ring

end ComplexPentagon

end AngleTheorems

end Papers.arxiv_2610_18903
