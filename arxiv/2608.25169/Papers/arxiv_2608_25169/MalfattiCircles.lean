module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_25169.TriangleFrame

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Malfatti Circles Existence, Uniqueness, and Jacobian Nonsingularity

This module formalizes the planar Euclidean geometry of Malfatti circles for an arbitrary
nondegenerate triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` in Lean with standard
axioms (building on the side frames and half-angle cotangents in
`Papers.arxiv_2608_25169.TriangleFrame`), together with the radius-to-side contact system, its
Fréchet derivative, nonsingularity of the three-by-three radius Jacobian matrix, and full linear
independence of the nine linearized tangency constraints at the Malfatti configuration.

## Main declarations

* `Papers.arxiv_2608_25169.IsTangentToSegment`, `IsMalfattiCircles`: segment tangency and the
  defining nine-tangency predicate for Malfatti circles of a triangle.
* `Papers.arxiv_2608_25169.malfattiRadius`, `malfattiCenter`, `malfattiSphere`: canonical
  Lob–Richmond quarter-angle Malfatti radii, centers on vertex-to-incenter segments, and spheres.
* `Papers.arxiv_2608_25169.isMalfattiCircles_malfattiSphere`,
  `Papers.arxiv_2608_25169.eq_malfattiSphere_of_isMalfattiCircles`,
  `Papers.arxiv_2608_25169.isMalfattiCircles_iff_eq_malfattiSphere`: unconditional existence and
  uniqueness of Malfatti circles for every nondegenerate planar triangle.
* `Papers.arxiv_2608_25169.malfattiSideMap`, `malfattiRadiusJacobian`,
  `det_malfattiRadiusJacobian_pos`, `hasFDerivAt_malfattiSideMap`: the nonlinear radius-to-side map
  and nonsingularity of its Jacobian at the Malfatti radii.
* `Papers.arxiv_2608_25169.eq_zero_of_malfatti_linearized_constraints`: triviality of the joint
  kernel of the six linearized line-circle constraints and three linearized circle-circle
  constraints at the Malfatti configuration.

## Source correspondence

* `IsMalfattiCircles`, `isMalfattiCircles_malfattiSphere`,
  `eq_malfattiSphere_of_isMalfattiCircles`: Section 1.3 (lines 81–96) of `arXiv:2608.25169`.
* `malfatti_sideAB_eq`, `malfatti_sideBC_eq`, `malfatti_sideCA_eq`, `malfattiSideMap`:
  Section 2.1, equations (2.1.3)–(2.1.5) (lines 353–392) of `arXiv:2608.25169`.
* `malfattiRadiusJacobian`, `malfattiRadiusJacobian_entries_pos`,
  `det_malfattiRadiusJacobian_eq`, `det_malfattiRadiusJacobian_pos`,
  `hasFDerivAt_malfattiSideMap`, `eq_zero_of_malfatti_linearized_constraints`:
  Section 2.1 (lines 393–460) of `arXiv:2608.25169`.
-/

public section

noncomputable section

open EuclideanGeometry
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_25169

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-! ### Part 1: Malfatti Circles Predicate, Lob–Richmond Construction, Existence & Uniqueness -/

/-- A Euclidean circle `S` is tangent to the closed line segment `[p, q]` if its affine side line
`affineSpan ℝ {p, q}` is tangent to `S` at some contact point belonging to `segment ℝ p q`. -/
def IsTangentToSegment (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ x ∈ segment ℝ p q, S.IsTangentAt x (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))))

lemma IsTangentToSegment_def (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    IsTangentToSegment S p q =
      ∃ x ∈ segment ℝ p q,
        S.IsTangentAt x (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) := by rfl

@[simp] lemma isTangentToSegment_iff {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    IsTangentToSegment S p q ↔
      ∃ x ∈ segment ℝ p q,
        S.IsTangentAt x (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) := by rfl

/-- Segment tangency is symmetric in the segment endpoints. -/
lemma IsTangentToSegment.symm {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (h : IsTangentToSegment S p q) :
    IsTangentToSegment S q p := by
  rcases h with ⟨x, hx, htan⟩
  exact ⟨x, segment_symm ℝ p q ▸ hx, Set.pair_comm p q ▸ htan⟩

/-- Three circles `C₁, C₂, C₃` of positive radii are Malfatti circles of a planar triangle `T` if
`C₁` and `C₂` are tangent to segment `AB`, `C₂` and `C₃` are tangent to segment `BC`, `C₃` and `C₁`
are tangent to segment `CA`, and `C₁, C₂, C₃` are mutually externally tangent. -/
def IsMalfattiCircles (C₁ C₂ C₃ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 < C₁.radius ∧ 0 < C₂.radius ∧ 0 < C₃.radius ∧
  IsTangentToSegment C₁ (T.points 0) (T.points 1) ∧
  IsTangentToSegment C₂ (T.points 0) (T.points 1) ∧
  IsTangentToSegment C₂ (T.points 1) (T.points 2) ∧
  IsTangentToSegment C₃ (T.points 1) (T.points 2) ∧
  IsTangentToSegment C₃ (T.points 2) (T.points 0) ∧
  IsTangentToSegment C₁ (T.points 2) (T.points 0) ∧
  C₁.IsExtTangent C₂ ∧ C₂.IsExtTangent C₃ ∧ C₃.IsExtTangent C₁

lemma IsMalfattiCircles_def (C₁ C₂ C₃ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :
    IsMalfattiCircles T C₁ C₂ C₃ =
      (0 < C₁.radius ∧ 0 < C₂.radius ∧ 0 < C₃.radius ∧
       IsTangentToSegment C₁ (T.points 0) (T.points 1) ∧
       IsTangentToSegment C₂ (T.points 0) (T.points 1) ∧
       IsTangentToSegment C₂ (T.points 1) (T.points 2) ∧
       IsTangentToSegment C₃ (T.points 1) (T.points 2) ∧
       IsTangentToSegment C₃ (T.points 2) (T.points 0) ∧
       IsTangentToSegment C₁ (T.points 2) (T.points 0) ∧
       C₁.IsExtTangent C₂ ∧ C₂.IsExtTangent C₃ ∧ C₃.IsExtTangent C₁) := by rfl

lemma isMalfattiCircles_iff {C₁ C₂ C₃ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))} :
    IsMalfattiCircles T C₁ C₂ C₃ ↔
      0 < C₁.radius ∧ 0 < C₂.radius ∧ 0 < C₃.radius ∧
      IsTangentToSegment C₁ (T.points 0) (T.points 1) ∧
      IsTangentToSegment C₂ (T.points 0) (T.points 1) ∧
      IsTangentToSegment C₂ (T.points 1) (T.points 2) ∧
      IsTangentToSegment C₃ (T.points 1) (T.points 2) ∧
      IsTangentToSegment C₃ (T.points 2) (T.points 0) ∧
      IsTangentToSegment C₁ (T.points 2) (T.points 0) ∧
      C₁.IsExtTangent C₂ ∧ C₂.IsExtTangent C₃ ∧ C₃.IsExtTangent C₁ := by rfl

/-- Canonical Malfatti radii of a planar triangle `T`, given by the Lob–Richmond quarter-angle
tangent formulas. -/
def malfattiRadius : Fin 3 → ℝ
  | 0 => T.inradius * ((1 + Real.tan (angleB T / 4)) * (1 + Real.tan (angleC T / 4))) /
      (2 * (1 + Real.tan (angleA T / 4)))
  | 1 => T.inradius * ((1 + Real.tan (angleC T / 4)) * (1 + Real.tan (angleA T / 4))) /
      (2 * (1 + Real.tan (angleB T / 4)))
  | 2 => T.inradius * ((1 + Real.tan (angleA T / 4)) * (1 + Real.tan (angleB T / 4))) /
      (2 * (1 + Real.tan (angleC T / 4)))

lemma malfattiRadius_def (i : Fin 3) :
    malfattiRadius T i = match i with
      | 0 => T.inradius * ((1 + Real.tan (angleB T / 4)) * (1 + Real.tan (angleC T / 4))) /
          (2 * (1 + Real.tan (angleA T / 4)))
      | 1 => T.inradius * ((1 + Real.tan (angleC T / 4)) * (1 + Real.tan (angleA T / 4))) /
          (2 * (1 + Real.tan (angleB T / 4)))
      | 2 => T.inradius * ((1 + Real.tan (angleA T / 4)) * (1 + Real.tan (angleB T / 4))) /
          (2 * (1 + Real.tan (angleC T / 4))) := by rfl

@[simp] lemma malfattiRadius_zero : malfattiRadius T 0 =
    T.inradius * ((1 + Real.tan (angleB T / 4)) * (1 + Real.tan (angleC T / 4))) /
      (2 * (1 + Real.tan (angleA T / 4))) := by rfl

@[simp] lemma malfattiRadius_one : malfattiRadius T 1 =
    T.inradius * ((1 + Real.tan (angleC T / 4)) * (1 + Real.tan (angleA T / 4))) /
      (2 * (1 + Real.tan (angleB T / 4))) := by rfl

@[simp] lemma malfattiRadius_two : malfattiRadius T 2 =
    T.inradius * ((1 + Real.tan (angleA T / 4)) * (1 + Real.tan (angleB T / 4))) /
      (2 * (1 + Real.tan (angleC T / 4))) := by rfl

private lemma malfattiRadius_cyc_zero :
    malfattiRadius (cycTriangle T) 0 = malfattiRadius T 1 := by simp
private lemma malfattiRadius_cyc_one :
    malfattiRadius (cycTriangle T) 1 = malfattiRadius T 2 := by simp
private lemma malfattiRadius_cyc_two :
    malfattiRadius (cycTriangle T) 2 = malfattiRadius T 0 := by simp

/-- Canonical Malfatti circle centers lying on the vertex-to-incenter segments. -/
def malfattiCenter (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap (T.points i) T.incenter (malfattiRadius T i / T.inradius)

lemma malfattiCenter_def (i : Fin 3) :
    malfattiCenter T i =
      AffineMap.lineMap (T.points i) T.incenter (malfattiRadius T i / T.inradius) := by rfl

@[simp] private lemma malfattiCenter_cyc_zero :
    malfattiCenter (cycTriangle T) 0 = malfattiCenter T 1 := by
  simp only [malfattiCenter, cycTriangle_points_zero, cycTriangle_incenter, cycTriangle_inradius,
    malfattiRadius_cyc_zero]

@[simp] private lemma malfattiCenter_cyc_one :
    malfattiCenter (cycTriangle T) 1 = malfattiCenter T 2 := by
  simp only [malfattiCenter, cycTriangle_points_one, cycTriangle_incenter, cycTriangle_inradius,
    malfattiRadius_cyc_one]

@[simp] private lemma malfattiCenter_cyc_two :
    malfattiCenter (cycTriangle T) 2 = malfattiCenter T 0 := by
  simp only [malfattiCenter, cycTriangle_points_two, cycTriangle_incenter, cycTriangle_inradius,
    malfattiRadius_cyc_two]

/-- Canonical Malfatti spheres of a planar triangle `T`. -/
def malfattiSphere (i : Fin 3) : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨malfattiCenter T i, malfattiRadius T i⟩

lemma malfattiSphere_def (i : Fin 3) :
    malfattiSphere T i = ⟨malfattiCenter T i, malfattiRadius T i⟩ := by rfl

@[simp] lemma malfattiSphere_center (i : Fin 3) :
    (malfattiSphere T i).center = malfattiCenter T i := by rfl

@[simp] lemma malfattiSphere_radius (i : Fin 3) :
    (malfattiSphere T i).radius = malfattiRadius T i := by rfl

@[simp] private lemma malfattiSphere_cyc_zero :
    malfattiSphere (cycTriangle T) 0 = malfattiSphere T 1 :=
  Sphere.ext (malfattiCenter_cyc_zero T) (malfattiRadius_cyc_zero T)

@[simp] private lemma malfattiSphere_cyc_one :
    malfattiSphere (cycTriangle T) 1 = malfattiSphere T 2 :=
  Sphere.ext (malfattiCenter_cyc_one T) (malfattiRadius_cyc_one T)

@[simp] private lemma malfattiSphere_cyc_two :
    malfattiSphere (cycTriangle T) 2 = malfattiSphere T 0 :=
  Sphere.ext (malfattiCenter_cyc_two T) (malfattiRadius_cyc_two T)

private lemma tan_quarter_bounds {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    0 < Real.tan (θ / 4) ∧ Real.tan (θ / 4) < 1 := by
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma one_sub_tan_mul_tan_add {x y : ℝ}
    (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0) (hxy : Real.cos (x + y) ≠ 0) :
    (1 - Real.tan x * Real.tan y) * Real.tan (x + y) = Real.tan x + Real.tan y := by
  simp only [Real.tan_eq_sin_div_cos]
  field_simp [hx, hy, hxy]
  rw [Real.sin_add, Real.cos_add]

private lemma quarter_tan_identity :
    let u := Real.tan (angleA T / 4)
    let v := Real.tan (angleB T / 4)
    let w := Real.tan (angleC T / 4)
    u + v + w + u * v + v * w + w * u - u * v * w = 1 := by
  dsimp only
  have hsum := angleA_add_angleB_add_angleC T
  obtain ⟨hA0, hA1⟩ := angleA_bounds T
  obtain ⟨hB0, hB1⟩ := angleB_bounds T
  obtain ⟨hC0, hC1⟩ := angleC_bounds T
  have hcA : Real.cos (angleA T / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcB : Real.cos (angleB T / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcC : Real.cos (angleC T / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcAB : Real.cos (angleA T / 4 + angleB T / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hpi4 : angleA T / 4 + angleB T / 4 + angleC T / 4 = Real.pi / 4 := by linarith
  have hcABC : Real.cos (angleA T / 4 + angleB T / 4 + angleC T / 4) ≠ 0 := by
    rw [hpi4]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have h1 := one_sub_tan_mul_tan_add hcA hcB hcAB
  have h2 := one_sub_tan_mul_tan_add hcAB hcC hcABC
  rw [hpi4, Real.tan_pi_div_four, mul_one] at h2
  linear_combination -((1 + Real.tan (angleC T / 4)) * h1) -
    (1 - Real.tan (angleA T / 4) * Real.tan (angleB T / 4)) * h2

private lemma cotHalf_eq_of_tan_quarter {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos (θ / 2) / Real.sin (θ / 2) =
      (1 - Real.tan (θ / 4) ^ 2) / (2 * Real.tan (θ / 4)) := by
  have h2 : θ / 2 = 2 * (θ / 4) := by ring
  have hs : Real.sin (θ / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : Real.cos (θ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h2sc : 2 * Real.sin (θ / 4) * Real.cos (θ / 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hs) hc
  rw [Real.tan_eq_sin_div_cos]
  conv_lhs => rw [h2, Real.cos_two_mul', Real.sin_two_mul]
  field_simp [hs, hc, h2sc]

/-- Every canonical Malfatti radius is strictly positive. -/
theorem malfattiRadius_pos (i : Fin 3) : 0 < malfattiRadius T i := by
  have hr := T.inradius_pos
  have hu := (tan_quarter_bounds (angleA_pos T) (angleA_lt_pi T)).1
  have hv := (tan_quarter_bounds (angleB_pos T) (angleB_lt_pi T)).1
  have hw := (tan_quarter_bounds (angleC_pos T) (angleC_lt_pi T)).1
  fin_cases i
  · change 0 < malfattiRadius T 0; rw [malfattiRadius_zero]; positivity
  · change 0 < malfattiRadius T 1; rw [malfattiRadius_one]; positivity
  · change 0 < malfattiRadius T 2; rw [malfattiRadius_two]; positivity

private lemma malfattiRadius_zero_lt_inradius : malfattiRadius T 0 < T.inradius := by
  have hr := T.inradius_pos
  obtain ⟨hu0, hu1⟩ := tan_quarter_bounds (angleA_pos T) (angleA_lt_pi T)
  obtain ⟨hv0, hv1⟩ := tan_quarter_bounds (angleB_pos T) (angleB_lt_pi T)
  obtain ⟨hw0, hw1⟩ := tan_quarter_bounds (angleC_pos T) (angleC_lt_pi T)
  have htan := quarter_tan_identity T
  dsimp only at htan
  rw [malfattiRadius_zero, div_lt_iff₀ (by positivity)]
  have hdiff : 2 * (1 + Real.tan (angleA T / 4)) -
      (1 + Real.tan (angleB T / 4)) * (1 + Real.tan (angleC T / 4)) =
      Real.tan (angleA T / 4) * (3 + Real.tan (angleB T / 4) + Real.tan (angleC T / 4) -
        Real.tan (angleB T / 4) * Real.tan (angleC T / 4)) := by linear_combination -htan
  have hpos_factor : 0 < 3 + Real.tan (angleB T / 4) + Real.tan (angleC T / 4) -
      Real.tan (angleB T / 4) * Real.tan (angleC T / 4) := by nlinarith
  have hlt : (1 + Real.tan (angleB T / 4)) * (1 + Real.tan (angleC T / 4)) <
      2 * (1 + Real.tan (angleA T / 4)) := by linarith [mul_pos hu0 hpos_factor]
  exact mul_lt_mul_of_pos_left hlt hr

/-- Every canonical Malfatti radius is strictly smaller than the triangle's inradius. -/
theorem malfattiRadius_lt_inradius (i : Fin 3) : malfattiRadius T i < T.inradius := by
  fin_cases i
  · exact malfattiRadius_zero_lt_inradius T
  · change malfattiRadius T 1 < T.inradius
    simpa only [malfattiRadius_cyc_zero, cycTriangle_inradius] using
      malfattiRadius_zero_lt_inradius (cycTriangle T)
  · change malfattiRadius T 2 < T.inradius
    simpa only [malfattiRadius_cyc_zero, malfattiRadius_cyc_one, cycTriangle_inradius] using
      malfattiRadius_zero_lt_inradius (cycTriangle (cycTriangle T))

private lemma sqrt_malfattiRadius_zero_mul_one :
    √(malfattiRadius T 0 * malfattiRadius T 1) =
      T.inradius * (1 + Real.tan (angleC T / 4)) / 2 := by
  have hr := T.inradius_pos
  have hu := (tan_quarter_bounds (angleA_pos T) (angleA_lt_pi T)).1
  have hv := (tan_quarter_bounds (angleB_pos T) (angleB_lt_pi T)).1
  have hw := (tan_quarter_bounds (angleC_pos T) (angleC_lt_pi T)).1
  have hprod : malfattiRadius T 0 * malfattiRadius T 1 =
      (T.inradius * (1 + Real.tan (angleC T / 4)) / 2) ^ 2 := by
    rw [malfattiRadius_zero, malfattiRadius_one]
    field_simp [(by positivity : 1 + Real.tan (angleA T / 4) ≠ 0),
      (by positivity : 1 + Real.tan (angleB T / 4) ≠ 0)]
  rw [hprod, Real.sqrt_sq (by positivity)]

/-- Contact-projection decomposition of side `AB` in terms of the canonical Malfatti radii. -/
theorem malfatti_sideAB_eq :
    malfattiRadius T 0 * cotHalfA T + 2 * √(malfattiRadius T 0 * malfattiRadius T 1) +
      malfattiRadius T 1 * cotHalfB T = sideAB T := by
  rw [← inradius_mul_cotHalf_AB, sqrt_malfattiRadius_zero_mul_one, malfattiRadius_zero,
    malfattiRadius_one, cotHalfA_def, cotHalfB_def,
    cotHalf_eq_of_tan_quarter (angleA_pos T) (angleA_lt_pi T),
    cotHalf_eq_of_tan_quarter (angleB_pos T) (angleB_lt_pi T)]
  set u := Real.tan (angleA T / 4)
  set v := Real.tan (angleB T / 4)
  set w := Real.tan (angleC T / 4)
  have hu : 0 < u := (tan_quarter_bounds (angleA_pos T) (angleA_lt_pi T)).1
  have hv : 0 < v := (tan_quarter_bounds (angleB_pos T) (angleB_lt_pi T)).1
  have htan : u + v + w + u * v + v * w + w * u - u * v * w = 1 := quarter_tan_identity T
  field_simp [(by positivity : u ≠ 0), (by positivity : v ≠ 0),
    (by positivity : 1 + u ≠ 0), (by positivity : 1 + v ≠ 0)]
  linear_combination T.inradius * (1 + u) * (1 + v) * (u + v) * htan

/-- Contact-projection decomposition of side `BC` in terms of the canonical Malfatti radii. -/
theorem malfatti_sideBC_eq :
    malfattiRadius T 1 * cotHalfB T + 2 * √(malfattiRadius T 1 * malfattiRadius T 2) +
      malfattiRadius T 2 * cotHalfC T = sideBC T := by
  simpa using malfatti_sideAB_eq (cycTriangle T)

/-- Contact-projection decomposition of side `CA` in terms of the canonical Malfatti radii. -/
theorem malfatti_sideCA_eq :
    malfattiRadius T 2 * cotHalfC T + 2 * √(malfattiRadius T 2 * malfattiRadius T 0) +
      malfattiRadius T 0 * cotHalfA T = sideCA T := by
  simpa using malfatti_sideBC_eq (cycTriangle T)

private lemma malfattiCenter_sub_point_eq (i : Fin 3) :
    malfattiCenter T i - T.points i =
      (malfattiRadius T i / T.inradius) • (T.incenter - T.points i) := by
  rw [malfattiCenter, AffineMap.lineMap_apply_module', add_sub_cancel_right]

/-- Decomposition of `malfattiCenter T 0 - T.points 0` in the `AB` orthonormal side frame. -/
theorem malfattiCenter_zero_sub_zero_eq :
    malfattiCenter T 0 - T.points 0 =
      (malfattiRadius T 0 * cotHalfA T) • unitDirAB T +
        (malfattiRadius T 0) • inwardNormalAB T := by
  have hr : T.inradius ≠ 0 := T.inradius_pos.ne'
  have h1 : malfattiRadius T 0 / T.inradius * (T.inradius * cotHalfA T) =
      malfattiRadius T 0 * cotHalfA T := by field_simp [hr]
  have h2 : malfattiRadius T 0 / T.inradius * T.inradius = malfattiRadius T 0 :=
    div_mul_cancel₀ _ hr
  rw [malfattiCenter_sub_point_eq, incenter_sub_zero_eq, smul_add, smul_smul, smul_smul, h1, h2]

/-- Decomposition of `malfattiCenter T 1 - T.points 1` in the `AB` orthonormal side frame. -/
theorem malfattiCenter_one_sub_one_eq_AB :
    malfattiCenter T 1 - T.points 1 =
      -(malfattiRadius T 1 * cotHalfB T) • unitDirAB T +
        (malfattiRadius T 1) • inwardNormalAB T := by
  have hr : T.inradius ≠ 0 := T.inradius_pos.ne'
  have h1 : malfattiRadius T 1 / T.inradius * -(T.inradius * cotHalfB T) =
      -(malfattiRadius T 1 * cotHalfB T) := by field_simp [hr]
  have h2 : malfattiRadius T 1 / T.inradius * T.inradius = malfattiRadius T 1 :=
    div_mul_cancel₀ _ hr
  rw [malfattiCenter_sub_point_eq, incenter_sub_one_eq_AB, smul_add, smul_smul, smul_smul, h1, h2]

/-- Signed distance of `malfattiCenter T 0` from side `AB` equals `malfattiRadius T 0`. -/
theorem inner_inwardNormalAB_malfattiCenter_zero :
    ⟪inwardNormalAB T, malfattiCenter T 0 - T.points 0⟫_ℝ = malfattiRadius T 0 := by
  rw [malfattiCenter_sub_point_eq, inner_smul_right, inner_inwardNormalAB_incenter,
    div_mul_cancel₀ _ T.inradius_pos.ne']

/-- Signed distance of `malfattiCenter T 0` from side `CA` equals `malfattiRadius T 0`. -/
theorem inner_inwardNormalCA_malfattiCenter_zero :
    ⟪inwardNormalCA T, malfattiCenter T 0 - T.points 0⟫_ℝ = malfattiRadius T 0 := by
  rw [malfattiCenter_sub_point_eq, inner_smul_right, inner_inwardNormalCA_incenter_zero,
    div_mul_cancel₀ _ T.inradius_pos.ne']

/-- Signed distance of `malfattiCenter T 1` from side `AB` equals `malfattiRadius T 1`. -/
theorem inner_inwardNormalAB_malfattiCenter_one :
    ⟪inwardNormalAB T, malfattiCenter T 1 - T.points 1⟫_ℝ = malfattiRadius T 1 := by
  rw [malfattiCenter_sub_point_eq, inner_smul_right, inner_inwardNormalAB_incenter_one,
    div_mul_cancel₀ _ T.inradius_pos.ne']

/-- Signed distance of `malfattiCenter T 1` from side `BC` equals `malfattiRadius T 1`. -/
theorem inner_inwardNormalBC_malfattiCenter_one :
    ⟪inwardNormalBC T, malfattiCenter T 1 - T.points 1⟫_ℝ = malfattiRadius T 1 := by
  simpa using inner_inwardNormalAB_malfattiCenter_zero (cycTriangle T)

/-- Signed distance of `malfattiCenter T 2` from side `BC` equals `malfattiRadius T 2`. -/
theorem inner_inwardNormalBC_malfattiCenter_two :
    ⟪inwardNormalBC T, malfattiCenter T 2 - T.points 2⟫_ℝ = malfattiRadius T 2 := by
  simpa using inner_inwardNormalAB_malfattiCenter_one (cycTriangle T)

/-- Signed distance of `malfattiCenter T 2` from side `CA` equals `malfattiRadius T 2`. -/
theorem inner_inwardNormalCA_malfattiCenter_two :
    ⟪inwardNormalCA T, malfattiCenter T 2 - T.points 2⟫_ℝ = malfattiRadius T 2 := by
  simpa using inner_inwardNormalBC_malfattiCenter_one (cycTriangle T)

/-- `malfattiCenter T 0` lies strictly on the inward side of opposite side `BC`. -/
theorem inner_inwardNormalBC_malfattiCenter_zero_pos :
    0 < ⟪inwardNormalBC T, malfattiCenter T 0 - T.points 1⟫_ℝ := by
  set t := malfattiRadius T 0 / T.inradius
  have ht0 : 0 < t := div_pos (malfattiRadius_pos T 0) T.inradius_pos
  have ht1 : t < 1 := (div_lt_one T.inradius_pos).mpr (malfattiRadius_lt_inradius T 0)
  have hrel : malfattiCenter T 0 - T.points 1 =
      (1 - t) • (T.points 0 - T.points 1) + t • (T.incenter - T.points 1) := by
    rw [show malfattiCenter T 0 = T.points 0 + (malfattiCenter T 0 - T.points 0) by abel,
      malfattiCenter_sub_point_eq]
    module
  rw [hrel, inner_add_right, inner_smul_right, inner_smul_right, inner_inwardNormalBC_incenter]
  nlinarith [inner_inwardNormalBC_opp_pos T, T.inradius_pos]

/-- `malfattiCenter T 1` lies strictly on the inward side of opposite side `CA`. -/
theorem inner_inwardNormalCA_malfattiCenter_one_pos :
    0 < ⟪inwardNormalCA T, malfattiCenter T 1 - T.points 2⟫_ℝ := by
  simpa using inner_inwardNormalBC_malfattiCenter_zero_pos (cycTriangle T)

/-- `malfattiCenter T 2` lies strictly on the inward side of opposite side `AB`. -/
theorem inner_inwardNormalAB_malfattiCenter_two_pos :
    0 < ⟪inwardNormalAB T, malfattiCenter T 2 - T.points 0⟫_ℝ := by
  simpa using inner_inwardNormalCA_malfattiCenter_one_pos (cycTriangle T)

/-- Decomposition of `malfattiCenter T 1 - malfattiCenter T 0` in the `AB` orthonormal frame. -/
theorem malfattiCenter_one_sub_zero :
    malfattiCenter T 1 - malfattiCenter T 0 =
      (2 * √(malfattiRadius T 0 * malfattiRadius T 1)) • unitDirAB T +
        (malfattiRadius T 1 - malfattiRadius T 0) • inwardNormalAB T := by
  rw [show malfattiCenter T 1 - malfattiCenter T 0 =
      (T.points 1 - T.points 0) + (malfattiCenter T 1 - T.points 1) -
        (malfattiCenter T 0 - T.points 0) by abel,
    ← sideAB_smul_unitDirAB, malfattiCenter_one_sub_one_eq_AB,
    malfattiCenter_zero_sub_zero_eq, ← malfatti_sideAB_eq]
  module

/-- Decomposition of `malfattiCenter T 2 - malfattiCenter T 1` in the `BC` orthonormal frame. -/
theorem malfattiCenter_two_sub_one :
    malfattiCenter T 2 - malfattiCenter T 1 =
      (2 * √(malfattiRadius T 1 * malfattiRadius T 2)) • unitDirBC T +
        (malfattiRadius T 2 - malfattiRadius T 1) • inwardNormalBC T := by
  simpa using malfattiCenter_one_sub_zero (cycTriangle T)

/-- Decomposition of `malfattiCenter T 0 - malfattiCenter T 2` in the `CA` orthonormal frame. -/
theorem malfattiCenter_zero_sub_two :
    malfattiCenter T 0 - malfattiCenter T 2 =
      (2 * √(malfattiRadius T 2 * malfattiRadius T 0)) • unitDirCA T +
        (malfattiRadius T 0 - malfattiRadius T 2) • inwardNormalCA T := by
  simpa using malfattiCenter_two_sub_one (cycTriangle T)

private lemma dist_malfattiCenter_zero_one :
    dist (malfattiCenter T 0) (malfattiCenter T 1) =
      malfattiRadius T 0 + malfattiRadius T 1 := by
  have hr0 := (malfattiRadius_pos T 0).le; have hr1 := (malfattiRadius_pos T 1).le
  rw [dist_comm, dist_eq_norm]
  have hsq : ‖malfattiCenter T 1 - malfattiCenter T 0‖ ^ 2 =
      (malfattiRadius T 0 + malfattiRadius T 1) ^ 2 := by
    rw [malfattiCenter_one_sub_zero, norm_add_sq_real, norm_smul, norm_smul, norm_unitDirAB,
      norm_inwardNormalAB, inner_smul_left, inner_smul_right, inner_unitDirAB_inwardNormalAB]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs, RCLike.conj_to_real]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hr0 hr1)]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Pairwise Euclidean distance between distinct canonical Malfatti centers equals the sum of their
radii. -/
theorem dist_malfattiCenter_eq {i j : Fin 3} (hij : i ≠ j) :
    dist (malfattiCenter T i) (malfattiCenter T j) =
      malfattiRadius T i + malfattiRadius T j := by
  have h12 : dist (malfattiCenter T 1) (malfattiCenter T 2) =
      malfattiRadius T 1 + malfattiRadius T 2 := by
    simpa using dist_malfattiCenter_zero_one (cycTriangle T)
  have h20 : dist (malfattiCenter T 2) (malfattiCenter T 0) =
      malfattiRadius T 2 + malfattiRadius T 0 := by
    simpa using dist_malfattiCenter_zero_one (cycTriangle (cycTriangle T))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact dist_malfattiCenter_zero_one T
  · change dist (malfattiCenter T 0) (malfattiCenter T 2) =
      malfattiRadius T 0 + malfattiRadius T 2
    rw [dist_comm, h20, add_comm]
  · change dist (malfattiCenter T 1) (malfattiCenter T 0) =
      malfattiRadius T 1 + malfattiRadius T 0
    rw [dist_comm, dist_malfattiCenter_zero_one, add_comm]
  · exact absurd rfl hij
  · exact h12
  · exact h20
  · change dist (malfattiCenter T 2) (malfattiCenter T 1) =
      malfattiRadius T 2 + malfattiRadius T 1
    rw [dist_comm, h12, add_comm]
  · exact absurd rfl hij

/-- Norm of the difference between distinct canonical Malfatti centers equals the sum of their
radii. -/
theorem norm_malfattiCenter_sub_eq {i j : Fin 3} (hij : i ≠ j) :
    ‖malfattiCenter T i - malfattiCenter T j‖ =
      malfattiRadius T i + malfattiRadius T j := by
  rw [← dist_eq_norm, dist_malfattiCenter_eq T hij]

/-- Distinct canonical Malfatti centers are unequal. -/
theorem malfattiCenter_ne {i j : Fin 3} (hij : i ≠ j) :
    malfattiCenter T i ≠ malfattiCenter T j := by
  intro heq
  have hd := dist_malfattiCenter_eq T hij
  rw [heq, dist_self] at hd
  linarith [malfattiRadius_pos T i, malfattiRadius_pos T j]

private lemma isTangentAt_lineAB_of_sub_eq {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hr : 0 < S.radius) (hx_mem : x ∈ lineAB T)
    (hx_sub : x - S.center = -(S.radius • inwardNormalAB T)) :
    S.IsTangentAt x (lineAB T) := by
  refine ⟨?_, hx_mem, fun y hy => ?_⟩
  · rw [EuclideanGeometry.mem_sphere, dist_eq_norm, hx_sub, norm_neg, norm_smul,
      norm_inwardNormalAB, Real.norm_eq_abs, mul_one, abs_of_pos hr]
  · rw [Sphere.mem_orthRadius_iff_inner_left]
    have hyx : y -ᵥ x ∈ (lineAB T).direction := AffineSubspace.vsub_mem_direction hy hx_mem
    rw [lineAB_def, direction_affineSpan, Set.pair_comm, vectorSpan_pair,
      Submodule.mem_span_singleton] at hyx
    rcases hyx with ⟨c, hc⟩
    change ⟪y -ᵥ x, x - S.center⟫_ℝ = 0
    have hcomm : ⟪T.points 1 - T.points 0, inwardNormalAB T⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_inwardNormalAB_sub_eq_zero]
    rw [← hc, vsub_eq_sub, hx_sub, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      hcomm, mul_zero, mul_zero, neg_zero]

private lemma isTangentToSegment_malfattiSphere_zero_AB :
    IsTangentToSegment (malfattiSphere T 0) (T.points 0) (T.points 1) := by
  set r₀ := malfattiRadius T 0; set r₁ := malfattiRadius T 1; set t := r₀ * cotHalfA T
  have ht_pos : 0 < t := mul_pos (malfattiRadius_pos T 0) (cotHalfA_pos T)
  have ht_lt : t < sideAB T := by
    have hmid : 0 < 2 * √(r₀ * r₁) + r₁ * cotHalfB T := by
      have := malfattiRadius_pos T 0; have := malfattiRadius_pos T 1; have := cotHalfB_pos T
      positivity
    linarith [malfatti_sideAB_eq T]
  let μ := t / sideAB T
  let x := AffineMap.lineMap (T.points 0) (T.points 1) μ
  have hmem_seg : x ∈ segment ℝ (T.points 0) (T.points 1) := by
    rw [segment_eq_image_lineMap]
    exact ⟨μ, ⟨div_nonneg ht_pos.le (sideAB_pos T).le, (div_le_one (sideAB_pos T)).mpr ht_lt.le⟩,
      rfl⟩
  have hx_line : x ∈ lineAB T := by
    rw [lineAB_def]
    exact AffineMap.lineMap_mem μ (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))
  refine ⟨x, hmem_seg, ?_⟩
  rw [← lineAB_def]
  refine isTangentAt_lineAB_of_sub_eq T (malfattiRadius_pos T 0) hx_line ?_
  have hx_sub : x - T.points 0 = t • unitDirAB T := by
    dsimp only [x, μ]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, ← sideAB_smul_unitDirAB,
      smul_smul, div_mul_cancel₀ _ (sideAB_pos T).ne']
  rw [malfattiSphere_center, malfattiSphere_radius,
    show x - malfattiCenter T 0 = (x - T.points 0) - (malfattiCenter T 0 - T.points 0) by abel,
    hx_sub, malfattiCenter_zero_sub_zero_eq]
  abel

private lemma isTangentToSegment_malfattiSphere_one_AB :
    IsTangentToSegment (malfattiSphere T 1) (T.points 0) (T.points 1) := by
  set r₀ := malfattiRadius T 0; set r₁ := malfattiRadius T 1; set t := r₁ * cotHalfB T
  have ht_pos : 0 < t := mul_pos (malfattiRadius_pos T 1) (cotHalfB_pos T)
  have ht_lt : t < sideAB T := by
    have hmid : 0 < r₀ * cotHalfA T + 2 * √(r₀ * r₁) := by
      have := malfattiRadius_pos T 0; have := malfattiRadius_pos T 1; have := cotHalfA_pos T
      positivity
    linarith [malfatti_sideAB_eq T]
  let μ := t / sideAB T
  let x := AffineMap.lineMap (T.points 1) (T.points 0) μ
  have hmem_seg : x ∈ segment ℝ (T.points 0) (T.points 1) := by
    rw [segment_symm, segment_eq_image_lineMap]
    exact ⟨μ, ⟨div_nonneg ht_pos.le (sideAB_pos T).le, (div_le_one (sideAB_pos T)).mpr ht_lt.le⟩,
      rfl⟩
  have hx_line : x ∈ lineAB T := by
    rw [lineAB_def]
    exact AffineMap.lineMap_mem μ (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))
  refine ⟨x, hmem_seg, ?_⟩
  rw [← lineAB_def]
  refine isTangentAt_lineAB_of_sub_eq T (malfattiRadius_pos T 1) hx_line ?_
  have hx_sub : x - T.points 1 = -(t • unitDirAB T) := by
    dsimp only [x, μ]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
      ← neg_sub (T.points 1) (T.points 0), ← sideAB_smul_unitDirAB, smul_neg, smul_smul,
      div_mul_cancel₀ _ (sideAB_pos T).ne']
  rw [malfattiSphere_center, malfattiSphere_radius,
    show x - malfattiCenter T 1 = (x - T.points 1) - (malfattiCenter T 1 - T.points 1) by abel,
    hx_sub, malfattiCenter_one_sub_one_eq_AB, neg_smul]
  abel

/-- **Existence of Malfatti Circles**: the three canonical Lob–Richmond spheres satisfy all nine
Malfatti tangency conditions. -/
theorem isMalfattiCircles_malfattiSphere :
    IsMalfattiCircles T (malfattiSphere T 0) (malfattiSphere T 1) (malfattiSphere T 2) := by
  refine ⟨malfattiRadius_pos T 0, malfattiRadius_pos T 1, malfattiRadius_pos T 2,
    isTangentToSegment_malfattiSphere_zero_AB T,
    isTangentToSegment_malfattiSphere_one_AB T,
    by simpa using isTangentToSegment_malfattiSphere_zero_AB (cycTriangle T),
    by simpa using isTangentToSegment_malfattiSphere_one_AB (cycTriangle T),
    by simpa using isTangentToSegment_malfattiSphere_zero_AB (cycTriangle (cycTriangle T)),
    by simpa using isTangentToSegment_malfattiSphere_one_AB (cycTriangle (cycTriangle T)),
    ?_, ?_, ?_⟩
  · rw [Sphere.isExtTangent_iff_dist_center]
    exact ⟨dist_malfattiCenter_eq T (by decide),
      (malfattiRadius_pos T 0).le, (malfattiRadius_pos T 1).le⟩
  · rw [Sphere.isExtTangent_iff_dist_center]
    exact ⟨dist_malfattiCenter_eq T (by decide),
      (malfattiRadius_pos T 1).le, (malfattiRadius_pos T 2).le⟩
  · rw [Sphere.isExtTangent_iff_dist_center]
    exact ⟨dist_malfattiCenter_eq T (by decide),
      (malfattiRadius_pos T 2).le, (malfattiRadius_pos T 0).le⟩

/-! ### Part 2: Radius-to-Side Map, Uniqueness, Jacobian Matrix & 9-Constraint Independence -/

/-- The nonlinear radius-to-side contact map sending a radius triple `(r₀, r₁, r₂)` to the three
side-length expressions `rᵢ cot(θᵢ / 2) + 2√(rᵢ rⱼ) + rⱼ cot(θⱼ / 2)`. -/
def malfattiSideMap (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![r 0 * cotHalfA T + 2 * √(r 0 * r 1) + r 1 * cotHalfB T,
    r 1 * cotHalfB T + 2 * √(r 1 * r 2) + r 2 * cotHalfC T,
    r 2 * cotHalfC T + 2 * √(r 2 * r 0) + r 0 * cotHalfA T]

lemma malfattiSideMap_def (r : Fin 3 → ℝ) :
    malfattiSideMap T r =
      ![r 0 * cotHalfA T + 2 * √(r 0 * r 1) + r 1 * cotHalfB T,
        r 1 * cotHalfB T + 2 * √(r 1 * r 2) + r 2 * cotHalfC T,
        r 2 * cotHalfC T + 2 * √(r 2 * r 0) + r 0 * cotHalfA T] := by rfl

@[simp] lemma malfattiSideMap_zero (r : Fin 3 → ℝ) :
    malfattiSideMap T r 0 = r 0 * cotHalfA T + 2 * √(r 0 * r 1) + r 1 * cotHalfB T := by rfl

@[simp] lemma malfattiSideMap_one (r : Fin 3 → ℝ) :
    malfattiSideMap T r 1 = r 1 * cotHalfB T + 2 * √(r 1 * r 2) + r 2 * cotHalfC T := by rfl

@[simp] lemma malfattiSideMap_two (r : Fin 3 → ℝ) :
    malfattiSideMap T r 2 = r 2 * cotHalfC T + 2 * √(r 2 * r 0) + r 0 * cotHalfA T := by rfl

@[simp] theorem malfattiSideMap_malfattiRadius :
    malfattiSideMap T (malfattiRadius T) = ![sideAB T, sideBC T, sideCA T] := by
  ext i; fin_cases i
  · exact malfatti_sideAB_eq T
  · exact malfatti_sideBC_eq T
  · exact malfatti_sideCA_eq T

private lemma lt_rev_of_side_expr_eq {α β x₁ y₁ x₂ y₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (heq : x₁ * α + 2 * √(x₁ * y₁) + y₁ * β = x₂ * α + 2 * √(x₂ * y₂) + y₂ * β)
    (hlt : x₁ < x₂) : y₂ < y₁ := by
  by_contra! hle
  have hsq : √(x₁ * y₁) < √(x₂ * y₂) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul hlt hle hy₁ (by linarith))
  nlinarith

/-- On the positive orthant `(0, ∞)³`, `malfattiSideMap T` attains `![sideAB T, sideBC T, sideCA T]`
uniquely at `malfattiRadius T`. -/
theorem malfattiSideMap_eq_iff {r : Fin 3 → ℝ} (hr : ∀ i, 0 < r i) :
    malfattiSideMap T r = ![sideAB T, sideBC T, sideCA T] ↔ r = malfattiRadius T := by
  refine ⟨fun h => ?_, fun h => h ▸ malfattiSideMap_malfattiRadius T⟩
  rw [← malfattiSideMap_malfattiRadius T] at h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [malfattiSideMap_zero, malfattiSideMap_one, malfattiSideMap_two] at h0 h1 h2
  have hA := cotHalfA_pos T; have hB := cotHalfB_pos T; have hC := cotHalfC_pos T
  have hm : ∀ i, 0 < malfattiRadius T i := malfattiRadius_pos T
  have hr0_eq : r 0 = malfattiRadius T 0 := by
    rcases lt_trichotomy (r 0) (malfattiRadius T 0) with hlt | heq | hgt
    · exact False.elim (lt_irrefl _ (hlt.trans (lt_rev_of_side_expr_eq hC hA (hr 2) (hr 0) h2
        (lt_rev_of_side_expr_eq hB hC (hm 1) (hm 2) h1.symm
          (lt_rev_of_side_expr_eq hA hB (hr 0) (hr 1) h0 hlt)))))
    · exact heq
    · exact False.elim (lt_irrefl _ (hgt.trans (lt_rev_of_side_expr_eq hC hA (hm 2) (hm 0) h2.symm
        (lt_rev_of_side_expr_eq hB hC (hr 1) (hr 2) h1
          (lt_rev_of_side_expr_eq hA hB (hm 0) (hm 1) h0.symm hgt)))))
  have hr1_eq : r 1 = malfattiRadius T 1 := by
    rcases lt_trichotomy (r 1) (malfattiRadius T 1) with hlt | heq | hgt
    · have hsq : √(r 0 * r 1) < √(malfattiRadius T 0 * malfattiRadius T 1) := by
        rw [hr0_eq]
        exact Real.sqrt_lt_sqrt (mul_nonneg (hm 0).le (hr 1).le)
          (mul_lt_mul_of_pos_left hlt (hm 0))
      nlinarith
    · exact heq
    · have hsq : √(malfattiRadius T 0 * malfattiRadius T 1) < √(r 0 * r 1) := by
        rw [hr0_eq]
        exact Real.sqrt_lt_sqrt (mul_nonneg (hm 0).le (hm 1).le)
          (mul_lt_mul_of_pos_left hgt (hm 0))
      nlinarith
  have hr2_eq : r 2 = malfattiRadius T 2 := by
    rcases lt_trichotomy (r 2) (malfattiRadius T 2) with hlt | heq | hgt
    · have hsq : √(r 2 * r 0) < √(malfattiRadius T 2 * malfattiRadius T 0) := by
        rw [hr0_eq]
        exact Real.sqrt_lt_sqrt (mul_nonneg (hr 2).le (hm 0).le)
          (mul_lt_mul_of_pos_right hlt (hm 0))
      nlinarith
    · exact heq
    · have hsq : √(malfattiRadius T 2 * malfattiRadius T 0) < √(r 2 * r 0) := by
        rw [hr0_eq]
        exact Real.sqrt_lt_sqrt (mul_nonneg (hm 2).le (hm 0).le)
          (mul_lt_mul_of_pos_right hgt (hm 0))
      nlinarith
  ext i; fin_cases i <;> assumption

private lemma center_sub_of_isTangentAt_pair
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {p q x u n : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0)
    (hdir : ∃ c : ℝ, c ≠ 0 ∧ u = c • (q - p))
    (htan : S.IsTangentAt x (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))))) :
    S.center - x = ⟪n, S.center - x⟫_ℝ • n ∧ ⟪n, S.center - x⟫_ℝ ^ 2 = S.radius ^ 2 := by
  rcases hdir with ⟨c, _, rfl⟩
  have h0 := htan.inner_left_eq_zero_of_mem (mem_affineSpan ℝ (by simp : p ∈ ({p, q} : Set _)))
  have h1 := htan.inner_left_eq_zero_of_mem (mem_affineSpan ℝ (by simp : q ∈ ({p, q} : Set _)))
  have hdiff : ⟪q - p, x - S.center⟫_ℝ = 0 := by
    rw [show q - p = (q -ᵥ x) - (p -ᵥ x) by simp [vsub_eq_sub], inner_sub_left]
    change ⟪q -ᵥ x, x -ᵥ S.center⟫_ℝ - ⟪p -ᵥ x, x -ᵥ S.center⟫_ℝ = 0; linarith
  have horth : ⟪c • (q - p), S.center - x⟫_ℝ = 0 := by
    rw [real_inner_smul_left, ← neg_sub x S.center, inner_neg_right, hdiff, neg_zero, mul_zero]
  have hnorm : ‖S.center - x‖ = S.radius := by
    rw [← dist_eq_norm, dist_comm]; exact EuclideanGeometry.mem_sphere.mp htan.mem_sphere
  have hexp := eq_inner_smul_add_inner_smul_of_orthonormal hu hn hun (S.center - x)
  have hnsq := norm_sq_eq_inner_sq_add_inner_sq_of_orthonormal hu hn hun (S.center - x)
  rw [horth, zero_smul, zero_add] at hexp
  rw [hnorm, horth] at hnsq
  exact ⟨hexp, by linarith⟩

private lemma center_of_isTangentToSegment_AB_CA
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))} (hr : 0 < S.radius)
    (hAB : IsTangentToSegment S (T.points 0) (T.points 1))
    (hCA : IsTangentToSegment S (T.points 2) (T.points 0)) :
    S.center - T.points 0 =
      (S.radius * cotHalfA T) • unitDirAB T + S.radius • inwardNormalAB T ∧
      S.radius * cotHalfA T ≤ sideAB T ∧ S.radius * cotHalfA T ≤ sideCA T := by
  rcases hAB with ⟨x₁, hx₁_seg, htan₁⟩
  rcases hCA.symm with ⟨x₂, hx₂_seg, htan₂⟩
  rw [segment_eq_image_lineMap] at hx₁_seg hx₂_seg
  rcases hx₁_seg with ⟨μ₁, ⟨hμ₁0, hμ₁1⟩, rfl⟩
  rcases hx₂_seg with ⟨μ₂, ⟨hμ₂0, hμ₂1⟩, rfl⟩
  set t₁ := μ₁ * sideAB T; set t₂ := μ₂ * sideCA T
  have ht₁0 : 0 ≤ t₁ := mul_nonneg hμ₁0 (sideAB_pos T).le
  have ht₁_le : t₁ ≤ sideAB T := mul_le_of_le_one_left (sideAB_pos T).le hμ₁1
  have ht₂0 : 0 ≤ t₂ := mul_nonneg hμ₂0 (sideCA_pos T).le
  have ht₂_le : t₂ ≤ sideCA T := mul_le_of_le_one_left (sideCA_pos T).le hμ₂1
  set x₁ := AffineMap.lineMap (T.points 0) (T.points 1) μ₁
  set x₂ := AffineMap.lineMap (T.points 0) (T.points 2) μ₂
  have hx₁_sub : x₁ - T.points 0 = t₁ • unitDirAB T := by
    dsimp only [x₁, t₁]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, ← sideAB_smul_unitDirAB, smul_smul]
  have hx₂_sub : x₂ - T.points 0 = -(t₂ • unitDirCA T) := by
    dsimp only [x₂, t₂]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
      ← neg_sub (T.points 0) (T.points 2), ← sideCA_smul_unitDirCA, smul_neg, smul_smul]
  obtain ⟨hc₁_x, hs₁_sq⟩ := center_sub_of_isTangentAt_pair
    (norm_unitDirAB T) (norm_inwardNormalAB T) (inner_unitDirAB_inwardNormalAB T)
    ⟨(sideAB T)⁻¹, inv_ne_zero (sideAB_pos T).ne', unitDirAB_def T⟩ htan₁
  obtain ⟨hc₂_x, hs₂_sq⟩ := center_sub_of_isTangentAt_pair
    (norm_unitDirCA T) (norm_inwardNormalCA T) (inner_unitDirCA_inwardNormalCA T)
    ⟨-(sideCA T)⁻¹, neg_ne_zero.mpr (inv_ne_zero (sideCA_pos T).ne'), by
      rw [unitDirCA_def, neg_smul, ← smul_neg, neg_sub]⟩ htan₂
  set d₁ := ⟪inwardNormalAB T, S.center - x₁⟫_ℝ
  set d₂ := ⟪inwardNormalCA T, S.center - x₂⟫_ℝ
  have hexp₁ : S.center - T.points 0 = t₁ • unitDirAB T + d₁ • inwardNormalAB T := by
    rw [show S.center - T.points 0 = (x₁ - T.points 0) + (S.center - x₁) by abel, hx₁_sub, hc₁_x]
  have hexp₂ : S.center - T.points 0 = -(t₂ • unitDirCA T) + d₂ • inwardNormalCA T := by
    rw [show S.center - T.points 0 = (x₂ - T.points 0) + (S.center - x₂) by abel, hx₂_sub, hc₂_x]
  have hip₁ : d₁ = t₂ * Real.sin (angleA T) - d₂ * Real.cos (angleA T) := by
    have h : ⟪inwardNormalAB T, t₁ • unitDirAB T + d₁ • inwardNormalAB T⟫_ℝ =
        ⟪inwardNormalAB T, -(t₂ • unitDirCA T) + d₂ • inwardNormalCA T⟫_ℝ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ⟪inwardNormalAB T, v⟫_ℝ)
        (hexp₁.symm.trans hexp₂)
    rw [inner_add_right, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_inwardNormalAB_unitDirAB,
      real_inner_self_eq_norm_sq, norm_inwardNormalAB, inner_inwardNormalAB_unitDirCA,
      inner_inwardNormalAB_inwardNormalCA] at h
    linarith
  have hip₂ : d₂ = t₁ * Real.sin (angleA T) - d₁ * Real.cos (angleA T) := by
    have h : ⟪inwardNormalCA T, -(t₂ • unitDirCA T) + d₂ • inwardNormalCA T⟫_ℝ =
        ⟪inwardNormalCA T, t₁ • unitDirAB T + d₁ • inwardNormalAB T⟫_ℝ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ⟪inwardNormalCA T, v⟫_ℝ)
        (hexp₂.symm.trans hexp₁)
    have hc1 : ⟪inwardNormalCA T, unitDirAB T⟫_ℝ = Real.sin (angleA T) := by
      rw [real_inner_comm, inner_unitDirAB_inwardNormalCA]
    have hc2 : ⟪inwardNormalCA T, inwardNormalAB T⟫_ℝ = -Real.cos (angleA T) := by
      rw [real_inner_comm, inner_inwardNormalAB_inwardNormalCA]
    rw [inner_add_right, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_inwardNormalCA_unitDirCA,
      real_inner_self_eq_norm_sq, norm_inwardNormalCA, hc1, hc2] at h
    linarith
  have hsin_pos : 0 < Real.sin (angleA T) :=
    Real.sin_pos_of_pos_of_lt_pi (angleA_pos T) (angleA_lt_pi T)
  have hcos_gt : -1 < Real.cos (angleA T) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (angleA_pos T).le le_rfl (angleA_lt_pi T)
  have hcos_lt : Real.cos (angleA T) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (angleA_lt_pi T).le (angleA_pos T)
  have hd_pos : d₁ = S.radius ∧ d₂ = S.radius := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs₁_sq with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs₂_sq with h2 | h2
    · exact ⟨h1, h2⟩
    · exfalso
      have hsum0 : (t₁ + t₂) * Real.sin (angleA T) = 0 := by
        rw [h1, h2] at hip₁ hip₂; linarith
      have ht0 : t₁ + t₂ = 0 := (mul_eq_zero.mp hsum0).resolve_right hsin_pos.ne'
      rw [show t₁ = 0 by linarith, h1, h2, zero_mul, zero_sub] at hip₂; nlinarith
    · exfalso
      have hsum0 : (t₁ + t₂) * Real.sin (angleA T) = 0 := by
        rw [h1, h2] at hip₁ hip₂; linarith
      have ht0 : t₁ + t₂ = 0 := (mul_eq_zero.mp hsum0).resolve_right hsin_pos.ne'
      rw [show t₁ = 0 by linarith, h1, h2, zero_mul, zero_sub] at hip₂; nlinarith
    · exfalso
      have hnonneg : 0 ≤ (t₁ + t₂) * Real.sin (angleA T) := by positivity
      rw [h1, h2] at hip₁ hip₂; nlinarith
  have ht₁_val : t₁ = S.radius * cotHalfA T := by
    rw [cotHalfA_def, ← one_add_cos_div_sin_eq_cotHalf (angleA_pos T) (angleA_lt_pi T)]
    apply mul_right_cancel₀ hsin_pos.ne'; field_simp [hsin_pos.ne']
    rw [hd_pos.1, hd_pos.2] at hip₂; linarith
  have ht₂_val : t₂ = S.radius * cotHalfA T := by
    rw [cotHalfA_def, ← one_add_cos_div_sin_eq_cotHalf (angleA_pos T) (angleA_lt_pi T)]
    apply mul_right_cancel₀ hsin_pos.ne'; field_simp [hsin_pos.ne']
    rw [hd_pos.1, hd_pos.2] at hip₁; linarith
  exact ⟨by rw [hexp₁, ht₁_val, hd_pos.1], ht₁_val ▸ ht₁_le, ht₂_val ▸ ht₂_le⟩

private lemma crossed_touchpoints_lt_side
    {α β γ X Y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hprod : α + β + γ = α * β * γ)
    (hX0 : 0 < X) (hX1 : X ≤ α + γ) (hX2 : X ≤ α + β)
    (hY0 : 0 < Y) (hY1 : Y ≤ β + γ) (hY2 : Y ≤ α + β) :
    X + Y - 2 * √(X * Y / (α * β)) < α + β := by
  set Xm := min (α + γ) (α + β); set Ym := min (β + γ) (α + β)
  have hXm_pos : 0 < Xm := lt_min (by positivity) (by positivity)
  have hYm_pos : 0 < Ym := lt_min (by positivity) (by positivity)
  have hX_le : X ≤ Xm := le_min hX1 hX2; have hY_le : Y ≤ Ym := le_min hY1 hY2
  have hcorner : Xm + Ym - (α + β) < 2 * √(Xm * Ym / (α * β)) := by
    by_cases hneg : Xm + Ym - (α + β) ≤ 0
    · exact hneg.trans_lt (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity)))
    push Not at hneg
    have hsq_lt : (Xm + Ym - (α + β)) ^ 2 * (α * β) < 4 * (Xm * Ym) := by
      rcases le_or_gt γ β with hγβ | hβγ <;> rcases le_or_gt γ α with hγα | hαγ
      · rw [show Xm = α + γ from min_eq_left (by linarith),
          show Ym = β + γ from min_eq_left (by linarith)]; nlinarith [hprod]
      · rw [show Xm = α + γ from min_eq_left (by linarith),
          show Ym = α + β from min_eq_right (by linarith)]
        have ha2b : α ^ 2 * β < α + β + γ := by nlinarith [hprod]
        have hlin : (α + γ) * (α * β) < 4 * (α + β) := by nlinarith [hprod]
        nlinarith
      · rw [show Xm = α + β from min_eq_right (by linarith),
          show Ym = β + γ from min_eq_left (by linarith)]
        have hb2a : α * β ^ 2 < α + β + γ := by nlinarith [hprod]
        have hlin : (β + γ) * (α * β) < 4 * (α + β) := by nlinarith [hprod]
        nlinarith
      · rw [show Xm = α + β from min_eq_right (by linarith),
          show Ym = α + β from min_eq_right (by linarith)]
        have hab3 : α * β < 3 := by nlinarith [hprod]
        nlinarith [sq_pos_of_pos (add_pos hα hβ)]
    have hdiv_lt : (Xm + Ym - (α + β)) ^ 2 < (2 * √(Xm * Ym / (α * β))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show (2 : ℝ) ^ 2 * (Xm * Ym / (α * β)) = 4 * (Xm * Ym) / (α * β) by ring,
        lt_div_iff₀ (mul_pos hα hβ)]
      exact hsq_lt
    exact (sq_lt_sq₀ hneg.le (by positivity)).mp hdiv_lt
  set t := √(X / Xm); set s := √(Y / Ym)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hXm_pos).mpr hX_le)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hYm_pos).mpr hY_le)
  have ht_sq : t ^ 2 * Xm = X := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hXm_pos.ne']
  have hs_sq : s ^ 2 * Ym = Y := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hYm_pos.ne']
  have hroot : √(X * Y / (α * β)) = t * s * √(Xm * Ym / (α * β)) := by
    rw [show X * Y / (α * β) = (t * s) ^ 2 * (Xm * Ym / (α * β)) by
      rw [← ht_sq, ← hs_sq]; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hYm_le_c : Ym ≤ α + β := min_le_right _ _
  have hXm_le_c : Xm ≤ α + β := min_le_right _ _
  have hstepY : Xm + Y - 2 * s * √(Xm * Ym / (α * β)) < α + β := by
    have hnonnegY : 0 ≤ s * (1 - s) * Ym :=
      mul_nonneg (mul_nonneg hs0.le (by linarith)) hYm_pos.le
    rw [← hs_sq, show Xm + s ^ 2 * Ym - 2 * s * √(Xm * Ym / (α * β)) =
        (1 - s) * Xm + s * (Xm + Ym - 2 * √(Xm * Ym / (α * β))) - s * (1 - s) * Ym by ring]
    nlinarith
  have hnonnegX : 0 ≤ t * (1 - t) * Xm :=
    mul_nonneg (mul_nonneg ht0.le (by linarith)) hXm_pos.le
  rw [hroot, ← ht_sq, show t ^ 2 * Xm + Y - 2 * (t * s * √(Xm * Ym / (α * β))) =
      (1 - t) * Y + t * (Xm + Y - 2 * s * √(Xm * Ym / (α * β))) - t * (1 - t) * Xm by ring]
  nlinarith

private lemma side_eq_of_malfatti_pair_AB
    {C₁ C₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hr₁ : 0 < C₁.radius) (hr₂ : 0 < C₂.radius)
    (h₁AB : IsTangentToSegment C₁ (T.points 0) (T.points 1))
    (h₁CA : IsTangentToSegment C₁ (T.points 2) (T.points 0))
    (h₂AB : IsTangentToSegment C₂ (T.points 0) (T.points 1))
    (h₂BC : IsTangentToSegment C₂ (T.points 1) (T.points 2))
    (hext : C₁.IsExtTangent C₂) :
    C₁.radius * cotHalfA T + 2 * √(C₁.radius * C₂.radius) + C₂.radius * cotHalfB T = sideAB T := by
  obtain ⟨hc₁, h₁_le_AB, h₁_le_CA⟩ := center_of_isTangentToSegment_AB_CA T hr₁ h₁AB h₁CA
  obtain ⟨hc₂_cyc, h₂_le_BC, h₂_le_AB⟩ :=
    center_of_isTangentToSegment_AB_CA (cycTriangle T) hr₂ h₂BC h₂AB
  simp only [cycTriangle_points_zero, cotHalfA_cyc, sideAB_cyc] at hc₂_cyc h₂_le_BC
  simp only [cotHalfA_cyc, sideCA_cyc] at h₂_le_AB
  have hc₂ : C₂.center - T.points 1 =
      -(C₂.radius * cotHalfB T) • unitDirAB T + C₂.radius • inwardNormalAB T := by
    apply eq_neg_cotHalfB_smul_add_smul_of_inner_eq T
    · let T_sw := T.reindex (Equiv.swap (0 : Fin 3) 1)
      have hp0_sw : T_sw.points 0 = T.points 1 := rfl
      have hsw := (center_of_isTangentToSegment_AB_CA T_sw hr₂ h₂AB.symm h₂BC.symm).1
      have hip := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ⟪inwardNormalAB T_sw, v⟫_ℝ) hsw
      simp only [inner_add_right, inner_smul_right, inner_inwardNormalAB_unitDirAB,
        real_inner_self_eq_norm_sq, norm_inwardNormalAB, one_pow, mul_one, mul_zero, zero_add]
        at hip
      rwa [inwardNormal_swap_AB, hp0_sw] at hip
    · have hip := congrArg
        (fun v : EuclideanSpace ℝ (Fin 2) => ⟪inwardNormalAB (cycTriangle T), v⟫_ℝ) hc₂_cyc
      simp only [inner_add_right, inner_smul_right, inner_inwardNormalAB_unitDirAB,
        real_inner_self_eq_norm_sq, norm_inwardNormalAB, one_pow, mul_one, mul_zero, zero_add]
        at hip
      rwa [inwardNormalAB_cyc] at hip
  have hdiff : C₂.center - C₁.center =
      (sideAB T - C₁.radius * cotHalfA T - C₂.radius * cotHalfB T) • unitDirAB T +
        (C₂.radius - C₁.radius) • inwardNormalAB T := by
    rw [show C₂.center - C₁.center =
        (T.points 1 - T.points 0) + (C₂.center - T.points 1) - (C₁.center - T.points 0) by abel,
      ← sideAB_smul_unitDirAB, hc₂, hc₁]; module
  have hdist : ‖C₂.center - C₁.center‖ = C₁.radius + C₂.radius := by
    rw [← dist_eq_norm, dist_comm, hext.dist_center]
  have hsq : (sideAB T - C₁.radius * cotHalfA T - C₂.radius * cotHalfB T) ^ 2 =
      (2 * √(C₁.radius * C₂.radius)) ^ 2 := by
    have hn := congrArg (· ^ 2) hdist
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, norm_unitDirAB, norm_inwardNormalAB,
      inner_smul_left, inner_smul_right, inner_unitDirAB_inwardNormalAB] at hn
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs, RCLike.conj_to_real] at hn
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_sign | hneg_sign
  · linarith
  · exfalso
    have hr := T.inradius_pos
    set X := C₁.radius * cotHalfA T / T.inradius
    set Y := C₂.radius * cotHalfB T / T.inradius
    have hX1 : X ≤ cotHalfA T + cotHalfC T := by
      rw [div_le_iff₀ hr, mul_comm _ T.inradius, add_comm, inradius_mul_cotHalf_CA]; exact h₁_le_CA
    have hX2 : X ≤ cotHalfA T + cotHalfB T := by
      rw [div_le_iff₀ hr, mul_comm _ T.inradius, inradius_mul_cotHalf_AB]; exact h₁_le_AB
    have hY1 : Y ≤ cotHalfB T + cotHalfC T := by
      rw [div_le_iff₀ hr, mul_comm _ T.inradius, inradius_mul_cotHalf_BC]; exact h₂_le_BC
    have hY2 : Y ≤ cotHalfA T + cotHalfB T := by
      rw [div_le_iff₀ hr, mul_comm _ T.inradius, inradius_mul_cotHalf_AB]; exact h₂_le_AB
    have hlt := crossed_touchpoints_lt_side (cotHalfA_pos T) (cotHalfB_pos T) (cotHalfC_pos T)
      (cotHalf_add_eq_mul T) (div_pos (mul_pos hr₁ (cotHalfA_pos T)) hr) hX1 hX2
      (div_pos (mul_pos hr₂ (cotHalfB_pos T)) hr) hY1 hY2
    have hroot : √(X * Y / (cotHalfA T * cotHalfB T)) = √(C₁.radius * C₂.radius) / T.inradius := by
      rw [show X * Y / (cotHalfA T * cotHalfB T) = (C₁.radius * C₂.radius) / T.inradius ^ 2 by
        dsimp only [X, Y]; field_simp [(cotHalfA_pos T).ne', (cotHalfB_pos T).ne', hr.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
    rw [hroot] at hlt
    have hscaled := mul_lt_mul_of_pos_left hlt hr
    have hAB := inradius_mul_cotHalf_AB T
    have hX_mul : T.inradius * X = C₁.radius * cotHalfA T := mul_div_cancel₀ _ hr.ne'
    have hY_mul : T.inradius * Y = C₂.radius * cotHalfB T := mul_div_cancel₀ _ hr.ne'
    have hR_mul : T.inradius * (2 * (√(C₁.radius * C₂.radius) / T.inradius)) =
        2 * √(C₁.radius * C₂.radius) := by field_simp [hr.ne']
    linarith

/-- **Uniqueness of Malfatti Circles**: any triple of circles `(C₁, C₂, C₃)` satisfying
`IsMalfattiCircles T C₁ C₂ C₃` coincides with `(malfattiSphere T 0, malfattiSphere T 1,
malfattiSphere T 2)`. -/
theorem eq_malfattiSphere_of_isMalfattiCircles
    {C₁ C₂ C₃ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (h : IsMalfattiCircles T C₁ C₂ C₃) :
    C₁ = malfattiSphere T 0 ∧ C₂ = malfattiSphere T 1 ∧ C₃ = malfattiSphere T 2 := by
  rcases h with ⟨hr₁, hr₂, hr₃, h₁AB, h₂AB, h₂BC, h₃BC, h₃CA, h₁CA, hext₁₂, hext₂₃, hext₃₁⟩
  have hsAB := side_eq_of_malfatti_pair_AB T hr₁ hr₂ h₁AB h₁CA h₂AB h₂BC hext₁₂
  have hsBC : C₂.radius * cotHalfB T + 2 * √(C₂.radius * C₃.radius) + C₃.radius * cotHalfC T =
      sideBC T := by
    simpa using side_eq_of_malfatti_pair_AB (cycTriangle T) hr₂ hr₃ h₂BC h₂AB h₃BC h₃CA hext₂₃
  have hsCA : C₃.radius * cotHalfC T + 2 * √(C₃.radius * C₁.radius) + C₁.radius * cotHalfA T =
      sideCA T := by
    simpa using side_eq_of_malfatti_pair_AB (cycTriangle (cycTriangle T))
      hr₃ hr₁ h₃CA h₃BC h₁CA h₁AB hext₃₁
  let r : Fin 3 → ℝ := ![C₁.radius, C₂.radius, C₃.radius]
  have hr_pos : ∀ i, 0 < r i := fun i => by fin_cases i <;> assumption
  have hmap : malfattiSideMap T r = ![sideAB T, sideBC T, sideCA T] := by
    ext i; fin_cases i <;> [exact hsAB; exact hsBC; exact hsCA]
  have hr_eq : r = malfattiRadius T := (malfattiSideMap_eq_iff T hr_pos).mp hmap
  have hr₁_eq : C₁.radius = malfattiRadius T 0 := congrFun hr_eq 0
  have hr₂_eq : C₂.radius = malfattiRadius T 1 := congrFun hr_eq 1
  have hr₃_eq : C₃.radius = malfattiRadius T 2 := congrFun hr_eq 2
  have hc₁_eq : C₁.center = malfattiCenter T 0 := by
    have hc := (center_of_isTangentToSegment_AB_CA T hr₁ h₁AB h₁CA).1
    rw [hr₁_eq] at hc; exact sub_left_inj.mp (hc.trans (malfattiCenter_zero_sub_zero_eq T).symm)
  have hc₂_eq : C₂.center = malfattiCenter T 1 := by
    have hc := (center_of_isTangentToSegment_AB_CA (cycTriangle T) hr₂ h₂BC h₂AB).1
    have hm := malfattiCenter_zero_sub_zero_eq (cycTriangle T)
    simp only [cycTriangle_points_zero, malfattiCenter_cyc_zero, malfattiRadius_cyc_zero] at hc hm
    rw [hr₂_eq] at hc; exact sub_left_inj.mp (hc.trans hm.symm)
  have hc₃_eq : C₃.center = malfattiCenter T 2 := by
    have hc :=
      (center_of_isTangentToSegment_AB_CA (cycTriangle (cycTriangle T)) hr₃ h₃CA h₃BC).1
    have hm := malfattiCenter_zero_sub_zero_eq (cycTriangle (cycTriangle T))
    simp only [cycTriangle_points_zero, cycTriangle_points_one, malfattiCenter_cyc_zero,
      malfattiCenter_cyc_one, malfattiRadius_cyc_zero, malfattiRadius_cyc_one] at hc hm
    rw [hr₃_eq] at hc; exact sub_left_inj.mp (hc.trans hm.symm)
  exact ⟨by ext <;> simp [hc₁_eq, hr₁_eq], by ext <;> simp [hc₂_eq, hr₂_eq],
    by ext <;> simp [hc₃_eq, hr₃_eq]⟩

/-- Complete characterization of Malfatti circles of a nondegenerate planar triangle `T`. -/
theorem isMalfattiCircles_iff_eq_malfattiSphere
    {C₁ C₂ C₃ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))} :
    IsMalfattiCircles T C₁ C₂ C₃ ↔
      C₁ = malfattiSphere T 0 ∧ C₂ = malfattiSphere T 1 ∧ C₃ = malfattiSphere T 2 :=
  ⟨eq_malfattiSphere_of_isMalfattiCircles T, fun ⟨h₁, h₂, h₃⟩ =>
    h₁ ▸ h₂ ▸ h₃ ▸ isMalfattiCircles_malfattiSphere T⟩

/-- The `3 × 3` Jacobian matrix of `malfattiSideMap T` evaluated at `malfattiRadius T`. -/
def malfattiRadiusJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![cotHalfA T + √(malfattiRadius T 1 / malfattiRadius T 0),
        cotHalfB T + √(malfattiRadius T 0 / malfattiRadius T 1), 0],
      ![0, cotHalfB T + √(malfattiRadius T 2 / malfattiRadius T 1),
        cotHalfC T + √(malfattiRadius T 1 / malfattiRadius T 2)],
      ![cotHalfA T + √(malfattiRadius T 2 / malfattiRadius T 0), 0,
        cotHalfC T + √(malfattiRadius T 0 / malfattiRadius T 2)]]

lemma malfattiRadiusJacobian_def :
    malfattiRadiusJacobian T =
      Matrix.of
        ![![cotHalfA T + √(malfattiRadius T 1 / malfattiRadius T 0),
            cotHalfB T + √(malfattiRadius T 0 / malfattiRadius T 1), 0],
          ![0, cotHalfB T + √(malfattiRadius T 2 / malfattiRadius T 1),
            cotHalfC T + √(malfattiRadius T 1 / malfattiRadius T 2)],
          ![cotHalfA T + √(malfattiRadius T 2 / malfattiRadius T 0), 0,
            cotHalfC T + √(malfattiRadius T 0 / malfattiRadius T 2)]] := by rfl

@[simp] lemma malfattiRadiusJacobian_zero_zero :
    malfattiRadiusJacobian T 0 0 = cotHalfA T + √(malfattiRadius T 1 / malfattiRadius T 0) := by
  rfl
@[simp] lemma malfattiRadiusJacobian_zero_one :
    malfattiRadiusJacobian T 0 1 = cotHalfB T + √(malfattiRadius T 0 / malfattiRadius T 1) := by
  rfl
@[simp] lemma malfattiRadiusJacobian_zero_two : malfattiRadiusJacobian T 0 2 = 0 := by rfl
@[simp] lemma malfattiRadiusJacobian_one_zero : malfattiRadiusJacobian T 1 0 = 0 := by rfl
@[simp] lemma malfattiRadiusJacobian_one_one :
    malfattiRadiusJacobian T 1 1 = cotHalfB T + √(malfattiRadius T 2 / malfattiRadius T 1) := by
  rfl
@[simp] lemma malfattiRadiusJacobian_one_two :
    malfattiRadiusJacobian T 1 2 = cotHalfC T + √(malfattiRadius T 1 / malfattiRadius T 2) := by
  rfl
@[simp] lemma malfattiRadiusJacobian_two_zero :
    malfattiRadiusJacobian T 2 0 = cotHalfA T + √(malfattiRadius T 2 / malfattiRadius T 0) := by
  rfl
@[simp] lemma malfattiRadiusJacobian_two_one : malfattiRadiusJacobian T 2 1 = 0 := by rfl
@[simp] lemma malfattiRadiusJacobian_two_two :
    malfattiRadiusJacobian T 2 2 = cotHalfC T + √(malfattiRadius T 0 / malfattiRadius T 2) := by
  rfl

/-- All six non-diagonal/cyclic entries of `malfattiRadiusJacobian T` are strictly positive. -/
theorem malfattiRadiusJacobian_entries_pos :
    0 < malfattiRadiusJacobian T 0 0 ∧ 0 < malfattiRadiusJacobian T 0 1 ∧
    0 < malfattiRadiusJacobian T 1 1 ∧ 0 < malfattiRadiusJacobian T 1 2 ∧
    0 < malfattiRadiusJacobian T 2 0 ∧ 0 < malfattiRadiusJacobian T 2 2 := by
  have := cotHalfA_pos T; have := cotHalfB_pos T; have := cotHalfC_pos T
  have := malfattiRadius_pos T 0; have := malfattiRadius_pos T 1; have := malfattiRadius_pos T 2
  simp only [malfattiRadiusJacobian_zero_zero, malfattiRadiusJacobian_zero_one,
    malfattiRadiusJacobian_one_one, malfattiRadiusJacobian_one_two,
    malfattiRadiusJacobian_two_zero, malfattiRadiusJacobian_two_two]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- Explicit two-term formula for the determinant of `malfattiRadiusJacobian T`. -/
theorem det_malfattiRadiusJacobian_eq :
    (malfattiRadiusJacobian T).det =
      malfattiRadiusJacobian T 0 0 * malfattiRadiusJacobian T 1 1 *
        malfattiRadiusJacobian T 2 2 +
      malfattiRadiusJacobian T 0 1 * malfattiRadiusJacobian T 1 2 *
        malfattiRadiusJacobian T 2 0 := by
  rw [Matrix.det_fin_three]
  simp only [malfattiRadiusJacobian_zero_two, malfattiRadiusJacobian_one_zero,
    malfattiRadiusJacobian_two_one]
  ring

/-- The Jacobian matrix `malfattiRadiusJacobian T` has strictly positive determinant. -/
theorem det_malfattiRadiusJacobian_pos : 0 < (malfattiRadiusJacobian T).det := by
  obtain ⟨_, _, _, _, _, _⟩ := malfattiRadiusJacobian_entries_pos T
  rw [det_malfattiRadiusJacobian_eq]; positivity

/-- Nonsingularity of `malfattiRadiusJacobian T` in kernel form: its matrix-vector product with `s`
vanishes if and only if `s = 0`. -/
theorem malfattiRadiusJacobian_mulVec_eq_zero_iff (s : Fin 3 → ℝ) :
    (malfattiRadiusJacobian T) *ᵥ s = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.mulVec_zero]⟩
  obtain ⟨_, h01, _, _, _, h22⟩ := malfattiRadiusJacobian_entries_pos T
  have hdet := det_malfattiRadiusJacobian_pos T
  rw [det_malfattiRadiusJacobian_eq] at hdet
  have eq0 := congrFun h 0; have eq1 := congrFun h 1; have eq2 := congrFun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply,
    malfattiRadiusJacobian_zero_two, malfattiRadiusJacobian_one_zero,
    malfattiRadiusJacobian_two_one, zero_mul, add_zero, zero_add] at eq0 eq1 eq2
  have hs0_det : (malfattiRadiusJacobian T 0 0 * malfattiRadiusJacobian T 1 1 *
      malfattiRadiusJacobian T 2 2 +
      malfattiRadiusJacobian T 0 1 * malfattiRadiusJacobian T 1 2 *
      malfattiRadiusJacobian T 2 0) * s 0 = 0 := by
    linear_combination
      malfattiRadiusJacobian T 1 1 * malfattiRadiusJacobian T 2 2 * eq0 -
      malfattiRadiusJacobian T 0 1 * malfattiRadiusJacobian T 2 2 * eq1 +
      malfattiRadiusJacobian T 0 1 * malfattiRadiusJacobian T 1 2 * eq2
  have hs0 : s 0 = 0 := (mul_eq_zero.mp hs0_det).resolve_left hdet.ne'
  rw [hs0, mul_zero, zero_add] at eq0 eq2
  have hs1 : s 1 = 0 := (mul_eq_zero.mp eq0).resolve_left h01.ne'
  have hs2 : s 2 = 0 := (mul_eq_zero.mp eq2).resolve_left h22.ne'
  ext i; fin_cases i <;> assumption

private lemma div_sqrt_mul_eq_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b / √(a * b) = √(b / a) := by
  have hsq : b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
  nth_rw 1 [hsq]
  rw [← Real.sqrt_div (by positivity)]
  congr 1; field_simp [ha.ne', hb.ne']

private lemma hasFDerivAt_side_row
    {r : Fin 3 → ℝ} (i j : Fin 3) (α β : ℝ) (hri : 0 < r i) (hrj : 0 < r j) :
    HasFDerivAt (fun x : Fin 3 → ℝ => x i * α + 2 * √(x i * x j) + x j * β)
      ((α + √(r j / r i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i +
       (β + √(r i / r j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) r := by
  let pi := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have hpi : HasFDerivAt (fun x : Fin 3 → ℝ => x i) pi r := pi.hasFDerivAt
  have hpj : HasFDerivAt (fun x : Fin 3 → ℝ => x j) pj r := pj.hasFDerivAt
  have hmul : HasFDerivAt (fun x : Fin 3 → ℝ => x i * x j) (r i • pj + r j • pi) r := hpi.mul hpj
  have hsqrt := hmul.sqrt (mul_pos hri hrj).ne'
  refine (((hpi.mul_const α).add (hsqrt.const_mul 2)).add (hpj.mul_const β)).congr_fderiv ?_
  ext v
  simp only [pi, pj, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h1 : r j / √(r i * r j) = √(r j / r i) := div_sqrt_mul_eq_sqrt_div hri hrj
  have h2 : r i / √(r i * r j) = √(r i / r j) := by
    rw [mul_comm (r i) (r j)]; exact div_sqrt_mul_eq_sqrt_div hrj hri
  have hroot_ne : √(r i * r j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hri hrj)).ne'
  rw [← h1, ← h2]; field_simp [hroot_ne]; ring

/-- **Fréchet Derivative Bridge**: `malfattiRadiusJacobian T` is the Fréchet derivative matrix of
`malfattiSideMap T` at the canonical Malfatti radius vector `malfattiRadius T`. -/
theorem hasFDerivAt_malfattiSideMap :
    HasFDerivAt (malfattiSideMap T)
      (malfattiRadiusJacobian T).mulVecLin.toContinuousLinearMap
      (malfattiRadius T) := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
  have hr0 := malfattiRadius_pos T 0
  have hr1 := malfattiRadius_pos T 1
  have hr2 := malfattiRadius_pos T 2
  let f' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![(cotHalfA T + √(malfattiRadius T 1 / malfattiRadius T 0)) • P 0 +
        (cotHalfB T + √(malfattiRadius T 0 / malfattiRadius T 1)) • P 1,
      (cotHalfB T + √(malfattiRadius T 2 / malfattiRadius T 1)) • P 1 +
        (cotHalfC T + √(malfattiRadius T 1 / malfattiRadius T 2)) • P 2,
      (cotHalfC T + √(malfattiRadius T 0 / malfattiRadius T 2)) • P 2 +
        (cotHalfA T + √(malfattiRadius T 2 / malfattiRadius T 0)) • P 0]
  have hpi_all : HasFDerivAt (malfattiSideMap T) (ContinuousLinearMap.pi f') (malfattiRadius T) :=
    hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hasFDerivAt_side_row 0 1 (cotHalfA T) (cotHalfB T) hr0 hr1
      · exact hasFDerivAt_side_row 1 2 (cotHalfB T) (cotHalfC T) hr1 hr2
      · exact hasFDerivAt_side_row 2 0 (cotHalfC T) (cotHalfA T) hr2 hr0
  refine hpi_all.congr_fderiv ?_
  ext v i
  fin_cases i
  · change (f' 0) v = ((malfattiRadiusJacobian T) *ᵥ v) 0
    simp only [P, f', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      malfattiRadiusJacobian_zero_zero, malfattiRadiusJacobian_zero_one,
      malfattiRadiusJacobian_zero_two]
    ring
  · change (f' 1) v = ((malfattiRadiusJacobian T) *ᵥ v) 1
    simp only [P, f', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      malfattiRadiusJacobian_one_zero, malfattiRadiusJacobian_one_one,
      malfattiRadiusJacobian_one_two]
    ring
  · change ((cotHalfC T + √(malfattiRadius T 0 / malfattiRadius T 2)) • P 2 +
      (cotHalfA T + √(malfattiRadius T 2 / malfattiRadius T 0)) • P 0) v =
      ((malfattiRadiusJacobian T) *ᵥ v) 2
    simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, malfattiRadiusJacobian_two_zero,
      malfattiRadiusJacobian_two_one, malfattiRadiusJacobian_two_two]
    ring

private lemma jacobian_row_zero_of_linearized_AB
    {p₀ p₁ : EuclideanSpace ℝ (Fin 2)} {s₀ s₁ : ℝ}
    (hLC0_AB : s₀ - ⟪inwardNormalAB T, p₀⟫_ℝ = 0)
    (hLC0_CA : s₀ - ⟪inwardNormalCA T, p₀⟫_ℝ = 0)
    (hLC1_AB : s₁ - ⟪inwardNormalAB T, p₁⟫_ℝ = 0)
    (hLC1_BC : s₁ - ⟪inwardNormalBC T, p₁⟫_ℝ = 0)
    (hCC01 : ⟪NormedSpace.normalize (malfattiCenter T 1 - malfattiCenter T 0),
        p₁ - p₀⟫_ℝ - s₀ - s₁ = 0) :
    malfattiRadiusJacobian T 0 0 * s₀ + malfattiRadiusJacobian T 0 1 * s₁ = 0 := by
  have hp₀ := eq_cotHalfA_smul_add_smul_of_inner_eq T
    (sub_eq_zero.mp hLC0_AB).symm (sub_eq_zero.mp hLC0_CA).symm
  have hp₁ := eq_neg_cotHalfB_smul_add_smul_of_inner_eq T
    (sub_eq_zero.mp hLC1_AB).symm (sub_eq_zero.mp hLC1_BC).symm
  have hdiff_p : p₁ - p₀ =
      -(s₀ * cotHalfA T + s₁ * cotHalfB T) • unitDirAB T + (s₁ - s₀) • inwardNormalAB T := by
    rw [hp₀, hp₁]; module
  set r₀ := malfattiRadius T 0; set r₁ := malfattiRadius T 1
  have hr₀ : 0 < r₀ := malfattiRadius_pos T 0; have hr₁ : 0 < r₁ := malfattiRadius_pos T 1
  have hu01 : NormedSpace.normalize (malfattiCenter T 1 - malfattiCenter T 0) =
      (r₀ + r₁)⁻¹ • ((2 * √(r₀ * r₁)) • unitDirAB T + (r₁ - r₀) • inwardNormalAB T) := by
    rw [NormedSpace.normalize, norm_malfattiCenter_sub_eq T (by decide), add_comm,
      malfattiCenter_one_sub_zero]
  rw [hu01, hdiff_p, real_inner_smul_left, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unitDirAB, real_inner_self_eq_norm_sq, norm_inwardNormalAB,
    inner_unitDirAB_inwardNormalAB, inner_inwardNormalAB_unitDirAB] at hCC01
  simp only [one_pow, mul_one, mul_zero, add_zero, zero_add] at hCC01
  have hscaled : -2 * √(r₀ * r₁) * (s₀ * cotHalfA T + s₁ * cotHalfB T) -
      2 * r₁ * s₀ - 2 * r₀ * s₁ = 0 := by
    have hmul := congrArg ((r₀ + r₁) * ·) hCC01
    simp only [mul_zero] at hmul
    field_simp [(by positivity : r₀ + r₁ ≠ 0)] at hmul
    linarith
  have hroot_ne : √(r₀ * r₁) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hr₀ hr₁)).ne'
  have h1 : r₁ / √(r₀ * r₁) = √(r₁ / r₀) := div_sqrt_mul_eq_sqrt_div hr₀ hr₁
  have h2 : r₀ / √(r₀ * r₁) = √(r₀ / r₁) := by
    rw [mul_comm r₀ r₁]; exact div_sqrt_mul_eq_sqrt_div hr₁ hr₀
  rw [malfattiRadiusJacobian_zero_zero, malfattiRadiusJacobian_zero_one, ← h1, ← h2]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hroot_ne)
  field_simp [hroot_ne]; linarith

/-- **Linear Independence of the Nine Linearized Contact Constraints**: if an infinitesimal
center perturbation `p : Fin 3 → EuclideanSpace ℝ (Fin 2)` and radius perturbation `s : Fin 3 → ℝ`
annihilate all six linearized line-circle contact constraints and all three linearized
circle-circle contact constraints at the Malfatti configuration, then `p = 0 ∧ s = 0`. -/
theorem eq_zero_of_malfatti_linearized_constraints
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {s : Fin 3 → ℝ}
    (hLC0_AB : s 0 - ⟪inwardNormalAB T, p 0⟫_ℝ = 0)
    (hLC0_CA : s 0 - ⟪inwardNormalCA T, p 0⟫_ℝ = 0)
    (hLC1_AB : s 1 - ⟪inwardNormalAB T, p 1⟫_ℝ = 0)
    (hLC1_BC : s 1 - ⟪inwardNormalBC T, p 1⟫_ℝ = 0)
    (hLC2_BC : s 2 - ⟪inwardNormalBC T, p 2⟫_ℝ = 0)
    (hLC2_CA : s 2 - ⟪inwardNormalCA T, p 2⟫_ℝ = 0)
    (hCC01 : ⟪NormedSpace.normalize (malfattiCenter T 1 - malfattiCenter T 0),
        p 1 - p 0⟫_ℝ - s 0 - s 1 = 0)
    (hCC12 : ⟪NormedSpace.normalize (malfattiCenter T 2 - malfattiCenter T 1),
        p 2 - p 1⟫_ℝ - s 1 - s 2 = 0)
    (hCC02 : ⟪NormedSpace.normalize (malfattiCenter T 2 - malfattiCenter T 0),
        p 2 - p 0⟫_ℝ - s 0 - s 2 = 0) :
    p = 0 ∧ s = 0 := by
  have hrow0 := jacobian_row_zero_of_linearized_AB T hLC0_AB hLC0_CA hLC1_AB hLC1_BC hCC01
  have hrow1 : malfattiRadiusJacobian T 1 1 * s 1 + malfattiRadiusJacobian T 1 2 * s 2 = 0 := by
    have h := jacobian_row_zero_of_linearized_AB (cycTriangle T)
      (by simpa using hLC1_BC) (by simpa using hLC1_AB)
      (by simpa using hLC2_BC) (by simpa using hLC2_CA) (by simpa using hCC12)
    simpa only [malfattiRadiusJacobian_zero_zero, malfattiRadiusJacobian_zero_one,
      cotHalfA_cyc, cotHalfB_cyc, malfattiRadius_cyc_zero, malfattiRadius_cyc_one,
      malfattiRadiusJacobian_one_one, malfattiRadiusJacobian_one_two] using h
  have hCC20 : ⟪NormedSpace.normalize (malfattiCenter T 0 - malfattiCenter T 2),
      p 0 - p 2⟫_ℝ - s 2 - s 0 = 0 := by
    rw [← neg_sub (malfattiCenter T 2) (malfattiCenter T 0), NormedSpace.normalize_neg,
      ← neg_sub (p 2) (p 0), inner_neg_neg]; linarith
  have hrow2 : malfattiRadiusJacobian T 2 0 * s 0 + malfattiRadiusJacobian T 2 2 * s 2 = 0 := by
    have h := jacobian_row_zero_of_linearized_AB (cycTriangle (cycTriangle T))
      (by simpa using hLC2_CA) (by simpa using hLC2_BC)
      (by simpa using hLC0_CA) (by simpa using hLC0_AB) (by simpa using hCC20)
    simp only [malfattiRadiusJacobian_zero_zero, malfattiRadiusJacobian_zero_one,
      cotHalfA_cyc, cotHalfB_cyc, cotHalfC_cyc, malfattiRadius_cyc_zero, malfattiRadius_cyc_one,
      malfattiRadius_cyc_two] at h
    rw [malfattiRadiusJacobian_two_zero, malfattiRadiusJacobian_two_two]; linarith
  have hmul : (malfattiRadiusJacobian T) *ᵥ s = 0 := by
    ext i
    fin_cases i
    · change ((malfattiRadiusJacobian T) *ᵥ s) 0 = 0
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        malfattiRadiusJacobian_zero_two, zero_mul, add_zero] using hrow0
    · change ((malfattiRadiusJacobian T) *ᵥ s) 1 = 0
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        malfattiRadiusJacobian_one_zero, zero_mul, zero_add] using hrow1
    · change ((malfattiRadiusJacobian T) *ᵥ s) 2 = 0
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        malfattiRadiusJacobian_two_one, zero_mul, add_zero] using hrow2
  have hs : s = 0 := (malfattiRadiusJacobian_mulVec_eq_zero_iff T s).mp hmul
  refine ⟨?_, hs⟩
  have hs0 : s 0 = 0 := congrFun hs 0
  have hs1 : s 1 = 0 := congrFun hs 1
  have hs2 : s 2 = 0 := congrFun hs 2
  have hp0 : p 0 = 0 := by
    have h := eq_cotHalfA_smul_add_smul_of_inner_eq T
      (sub_eq_zero.mp hLC0_AB).symm (sub_eq_zero.mp hLC0_CA).symm
    simpa [hs0] using h
  have hp1 : p 1 = 0 := by
    have h := eq_neg_cotHalfB_smul_add_smul_of_inner_eq T
      (sub_eq_zero.mp hLC1_AB).symm (sub_eq_zero.mp hLC1_BC).symm
    simpa [hs1] using h
  have hp2 : p 2 = 0 := by
    have h := eq_cotHalfA_smul_add_smul_of_inner_eq (cycTriangle (cycTriangle T))
      (by simpa using (sub_eq_zero.mp hLC2_CA).symm)
      (by simpa using (sub_eq_zero.mp hLC2_BC).symm)
    simpa [hs2] using h
  ext i j; fin_cases i <;> simp [hp0, hp1, hp2]

end Papers.arxiv_2608_25169
