module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommy Murphy, Kevin Tran, "An optimization
   problem for triangles", arXiv:2605.12985, https://arxiv.org/abs/2605.12985. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12985/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Papers.arxiv_2605_12985.BoundaryExtrema
public import Papers.arxiv_2605_12985.EdgeCalculus

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Isosceles Triangles, Equilateral Case, and Source Discrepancies

This module formalizes the complete classification of local extrema of the vertex-distance product
$\varphi(p) = |pA||pB||pC|$ on isosceles and equilateral triangles, together with genuine-carrier
counterexamples to the computational discrepancies in Tommy Murphy and Kevin Tran,
*An optimization problem for triangles* (`arXiv:2605.12985`).

## Main declarations

* `IsIsoscelesAt`, `isIsoscelesAt_iff_adaptedA_eq_half`, `tan_base_angle_of_isIsoscelesAt`,
  `adaptedB_gt_inv_sqrt_eight_iff_angle`, `adaptedB_lt_inv_sqrt_eight_implies_obtuse`:
  isosceles characterization in adapted coordinates and base-angle threshold at
  $\arctan(1/\sqrt{2})$.
* `eval_edgeCubic_half`, `isoscelesBaseCrit_ge`, `isoscelesLeftCrit`, `isoscelesRightCrit`,
  `second_deriv_edgePhi_isoscelesBase`, `second_deriv_edgePhi_half`, `isoscelesBaseCrit_lt`:
  complete analysis of the base side $a = 1/2$, repairing the missing factor $1/2$ in the second
  derivative at the two off-center maxima.
* `isIsoscelesAt_leg_coords`, `isoscelesLegCubic`, `eval_edgeCubic_of_leg_sq`,
  `isoscelesLeg_unique_critPt`, `isoscelesLegCubic_localMax_neg`: complete analysis of the two leg
  sides across the full geometric range $0 < a < 2$ with $b^2 = 2a - a^2$, repairing the
  leg-cubic $x^2$-coefficient and discriminant formula.
* `isosceles_triangle_classification`: full bifurcation of boundary and 2D local extrema for
  isosceles triangles across the $\arctan(1/\sqrt{2})$ base-angle threshold.
* `equilateral_triDistProd_midpoint`, `equilateral_triDistProd_le`,
  `equilateral_localMaxSet_eq`, `equilateral_isMaxOn_iff_midpoint`, `equilateralWitness`:
  answer to Holland's question for equilateral triangles of side length $l$.
* `isosceles_second_deriv_counterexample`, `isosceles_leg_coord_a_ge_one_counterexample`,
  `isosceles_paper_cubic_counterexample`, `electrostatic_log_rho_counterexample`: genuine-carrier
  errata counterexamples.

## Source correspondence

* Base-side and leg-side analysis (`arXiv:2605.12985`, Section 3): `IsIsoscelesAt`,
  `tan_base_angle_of_isIsoscelesAt`, `eval_edgeCubic_half`, `isoscelesBaseCrit_ge`,
  `isoscelesBaseCrit_lt`, `isIsoscelesAt_leg_coords`, `isoscelesLegCubic`,
  `isoscelesLeg_unique_critPt`, `isosceles_triangle_classification`.
* Equilateral triangle and Holland's question (`arXiv:2605.12985`, Section 1 and Section 3):
  `equilateral_triDistProd_midpoint`, `equilateral_triDistProd_le`,
  `equilateral_localMaxSet_eq`, `equilateral_isMaxOn_iff_midpoint`.
* Source discrepancies (`arXiv:2605.12985`, Section 1 and Section 3):
  `isosceles_second_deriv_counterexample`, `isosceles_leg_coord_a_ge_one_counterexample`,
  `isosceles_paper_cubic_counterexample`, `electrostatic_log_rho_counterexample`.

## Formalization Notes

* Section 3 (off-center second derivative on the base side): the paper gives
  $-3 d_{\tilde{x}}^{-1}(1 - 2\tilde{x})^2$, missing a factor of $1/2$; the true value is
  $-(3/2) d_{\tilde{x}}^{-1}(1 - 2\tilde{x})^2$, witnessed by
  `isosceles_second_deriv_counterexample`.
* Section 3 (adapted coordinate range on a leg): when the apex angle is obtuse or right, $a \ge 1$
  (indeed $0 < a < 2$ in general), witnessed by `isosceles_leg_coord_a_ge_one_counterexample`.
* Section 3 (leg-side cubic and local-maximum bound): the $x^2$-coefficient is $-(5a+2)/3$ rather
  than $-(5a+1)/3$ (and discriminant factor $25a^2 - 43a + 4$ rather than $25a^2 - 53a + 1$),
  witnessed by `isosceles_paper_cubic_counterexample`.
* Section 1 (electrostatic identity): $\ln \rho = -m \ln \varphi$ does not hold on $\Delta$,
  witnessed on the unit equilateral triangle at its centroid by
  `electrostatic_log_rho_counterexample`.
-/

public section

noncomputable section

open Polynomial
open scoped EuclideanGeometry Topology

namespace Papers.arxiv_2605_12985

/-! ### Helper calculus and geometric lemmas -/

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

private theorem strictMonoOn_edgePhi_of_eval_pos {a b u v : ℝ} (hb : b ≠ 0)
    (hpos : ∀ x ∈ Set.Ioo u v, 0 < (edgeCubic a b).eval x) :
    StrictMonoOn (edgePhi a b) (Set.Icc u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc u v) (continuous_edgePhi a b).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact (deriv_edgePhi_pos_iff hb x).mpr (hpos x hx)

private theorem strictAntiOn_edgePhi_of_eval_neg {a b u v : ℝ} (hb : b ≠ 0)
    (hneg : ∀ x ∈ Set.Ioo u v, (edgeCubic a b).eval x < 0) :
    StrictAntiOn (edgePhi a b) (Set.Icc u v) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc u v) (continuous_edgePhi a b).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact (deriv_edgePhi_neg_iff hb x).mpr (hneg x hx)

private theorem isLocalMaxOn_Ioo_of_mono_anti {f : ℝ → ℝ} {u x v : ℝ}
    (hm : StrictMonoOn f (Set.Icc u x)) (ha : StrictAntiOn f (Set.Icc x v))
    (hux : u < x) (hxv : x < v) : IsLocalMaxOn f (Set.Ioo (0 : ℝ) 1) x := by
  have hmem : Set.Ioo u v ∈ nhdsWithin x (Set.Ioo (0 : ℝ) 1) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hux, hxv⟩)
  refine Filter.Eventually.mono hmem fun y hy => ?_
  rcases le_or_gt y x with hyx | hxy
  · exact hm.monotoneOn ⟨hy.1.le, hyx⟩ ⟨hux.le, le_rfl⟩ hyx
  · exact ha.antitoneOn ⟨le_rfl, hxv.le⟩ ⟨hxy.le, hy.2.le⟩ hxy.le

private theorem isLocalMinOn_Ioo_of_anti_mono {f : ℝ → ℝ} {u x v : ℝ}
    (ha : StrictAntiOn f (Set.Icc u x)) (hm : StrictMonoOn f (Set.Icc x v))
    (hux : u < x) (hxv : x < v) : IsLocalMinOn f (Set.Ioo (0 : ℝ) 1) x := by
  simpa only [neg_neg] using (isLocalMaxOn_Ioo_of_mono_anti ha.neg hm.neg hux hxv).neg

private theorem hasDerivAt_edgeDx' {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (edgeDx a b) ((2 * (x - a) ^ (2 - 1) * 1) / (2 * √((x - a) ^ 2 + b ^ 2))) x := by
  have hrad : HasDerivAt (fun t : ℝ => (t - a) ^ 2 + b ^ 2) (2 * (x - a) ^ (2 - 1) * 1) x :=
    (((hasDerivAt_id x).sub_const a).pow 2).add_const (b ^ 2)
  have hrad_ne : (x - a) ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)).ne'
  have hfn : edgeDx a b = fun t => √((t - a) ^ 2 + b ^ 2) := funext (edgeDx_def a b)
  rw [hfn]
  exact hrad.sqrt hrad_ne

private theorem dist_plane_pair (a₁ b₁ a₂ b₂ : ℝ) :
    dist (!₂[a₁, b₁] : Plane) !₂[a₂, b₂] = √((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem triangle_of_upper_half {x₁ x₂ y₂ : ℝ} (hx₁ : x₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    AffineIndependent ℝ ![(!₂[0, 0] : Plane), !₂[x₁, 0], !₂[x₂, y₂]] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hsum
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hsum
  have hc1 := congrArg (fun v : Plane => v 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vsub_eq_sub,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, zero_add,
    sub_zero] at hc1
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp hc1).resolve_right hy₂
  have hc0 := congrArg (fun v : Plane => v 0) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vsub_eq_sub,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hg2, zero_mul, add_zero,
    sub_zero] at hc0
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hc0).resolve_right hx₁
  rintro ⟨m, hm⟩
  fin_cases m
  · exact absurd rfl hm
  · exact hg1
  · exact hg2

/-! ### Section 1: Isosceles predicate and adapted-coordinate identities -/

/-- A triangle `t` is isosceles with apex at vertex `k` if the two edges incident to `k` have
equal length. -/
@[expose] def IsIsoscelesAt (t : Affine.Triangle ℝ Plane) (k : Fin 3) : Prop :=
  ∀ i j : Fin 3, i ≠ k → j ≠ k → dist (t.points i) (t.points k) = dist (t.points j) (t.points k)

/-- Definitional unfolding of `IsIsoscelesAt`. -/
theorem isIsoscelesAt_def (t : Affine.Triangle ℝ Plane) (k : Fin 3) :
    IsIsoscelesAt t k ↔ ∀ i j : Fin 3, i ≠ k → j ≠ k →
      dist (t.points i) (t.points k) = dist (t.points j) (t.points k) :=
  Iff.rfl

/-- For distinct vertex indices `i`, `j`, `k`, `t` is isosceles at `k` iff the two edges
incident to `k` have equal length. -/
theorem isIsoscelesAt_iff_dist_eq (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsIsoscelesAt t k ↔ dist (t.points i) (t.points k) = dist (t.points j) (t.points k) := by
  refine ⟨fun hiso => hiso i j hik hjk, fun h a b hak hbk => ?_⟩
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
          | exact absurd rfl hak | exact absurd rfl hbk | rfl | exact h | exact h.symm

/-- For distinct vertex indices `i`, `j`, `k`, `t` is isosceles at `k` iff the adapted
abscissa `adaptedA t hij hik hjk` of `k` relative to the base `(i, j)` equals `1 / 2`. -/
theorem isIsoscelesAt_iff_adaptedA_eq_half (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsIsoscelesAt t k ↔ adaptedA t hij hik hjk = 1 / 2 := by
  rw [isIsoscelesAt_iff_dist_eq t hij hik hjk,
    ← adaptedEquiv_zero_zero t hij hik hjk, ← adaptedEquiv_one_zero t hij hik hjk,
    ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk, dist_adaptedEquiv, dist_adaptedEquiv]
  dsimp only
  rw [mul_left_cancel_iff_of_pos (adaptedScale_pos t hij),
    Real.sqrt_inj (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

private theorem cos_base_angle_of_isIsoscelesAt (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    Real.cos (∠ (t.points j) (t.points i) (t.points k)) =
      1 / (2 * √((1 / 2 : ℝ) ^ 2 + (adaptedB t hij hik hjk) ^ 2)) := by
  set a := adaptedA t hij hik hjk
  set b := adaptedB t hij hik hjk
  set L := adaptedScale t i j
  have ha : a = 1 / 2 := (isIsoscelesAt_iff_adaptedA_eq_half t hij hik hjk).mp hiso
  have hL : 0 < L := adaptedScale_pos t hij
  set r : ℝ := √((1 / 2 : ℝ) ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hji : dist (t.points j) (t.points i) = L := by
    dsimp [L]; rw [dist_comm, adaptedScale_def]
  have hki : dist (t.points k) (t.points i) = L * r := by
    rw [dist_comm, ← adaptedEquiv_zero_zero t hij hik hjk,
      ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk, dist_adaptedEquiv]
    simp [a, b, L, ha, r]
  have hjk_eq : dist (t.points j) (t.points k) = L * r := by
    rw [← hiso i j hik hjk, dist_comm, hki]
  have hlaw := EuclideanGeometry.law_cos (t.points j) (t.points i) (t.points k)
  rw [hjk_eq, hji, hki] at hlaw
  have hprod_ne : 2 * L * (L * r) ≠ 0 := by positivity
  calc
    Real.cos (∠ (t.points j) (t.points i) (t.points k)) =
        (L * L) / (2 * L * (L * r)) := eq_div_of_mul_eq hprod_ne (by linarith)
    _ = 1 / (2 * r) := by field_simp [hL.ne', hr.ne']

/-- For a triangle `t` isosceles at `k`, the tangent of the base angle at `i` equals
`2 * adaptedB t hij hik hjk`. -/
theorem tan_base_angle_of_isIsoscelesAt (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    Real.tan (∠ (t.points j) (t.points i) (t.points k)) = 2 * adaptedB t hij hik hjk := by
  set b := adaptedB t hij hik hjk
  have hb : 0 < b := adaptedB_pos t hij hik hjk
  set r : ℝ := √((1 / 2 : ℝ) ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 / 4 + b ^ 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  set θ := ∠ (t.points j) (t.points i) (t.points k)
  have hcos : Real.cos θ = 1 / (2 * r) := cos_base_angle_of_isIsoscelesAt t hij hik hjk hiso
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (angle_pos_of_triangle t hij.symm hjk hik) (angle_lt_pi_of_triangle t hij.symm hjk hik)
  have hsin_sq : (Real.sin θ) ^ 2 = (b / r) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h1
    have hbr : 1 - (1 / (2 * r)) ^ 2 = (b / r) ^ 2 := by
      have h4r : 4 * r ^ 2 - 1 = 4 * b ^ 2 := by linarith [hr_sq]
      field_simp [hr.ne']
      linarith
    linarith
  have hsin : Real.sin θ = b / r :=
    (sq_eq_sq₀ hsin_pos.le (div_nonneg hb.le hr.le)).mp hsin_sq
  rw [Real.tan_eq_sin_div_cos, hsin, hcos]
  field_simp [hr.ne']

/-- For a triangle `t` isosceles at `k`, the base angle at `i` equals
`Real.arctan (2 * adaptedB t hij hik hjk)`. -/
theorem base_angle_eq_arctan_of_isIsoscelesAt (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    ∠ (t.points j) (t.points i) (t.points k) = Real.arctan (2 * adaptedB t hij hik hjk) := by
  have ha : adaptedA t hij hik hjk = 1 / 2 :=
    (isIsoscelesAt_iff_adaptedA_eq_half t hij hik hjk).mp hiso
  have hlt : ∠ (t.points j) (t.points i) (t.points k) < Real.pi / 2 :=
    (angle_at_i_lt_pi_div_two_iff t hij hik hjk).mpr (by linarith)
  have hgt : -(Real.pi / 2) < ∠ (t.points j) (t.points i) (t.points k) :=
    lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) (angle_pos_of_triangle t hij.symm hjk hik)
  exact (Real.arctan_eq_of_tan_eq (tan_base_angle_of_isIsoscelesAt t hij hik hjk hiso)
    ⟨hgt, hlt⟩).symm

private theorem two_mul_inv_sqrt_eight : 2 * (1 / √8 : ℝ) = 1 / √2 := by
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

/-- For a triangle `t` isosceles at `k`, `1 / √8 < adaptedB t hij hik hjk` iff the base angle
at `i` exceeds `Real.arctan (1 / √2)`. -/
theorem adaptedB_gt_inv_sqrt_eight_iff_angle (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    1 / √8 < adaptedB t hij hik hjk ↔
      Real.arctan (1 / √2) < ∠ (t.points j) (t.points i) (t.points k) := by
  rw [base_angle_eq_arctan_of_isIsoscelesAt t hij hik hjk hiso, Real.arctan_lt_arctan_iff,
    ← two_mul_inv_sqrt_eight]; constructor <;> intro h <;> linarith

/-- For a triangle `t` isosceles at `k`, `adaptedB t hij hik hjk < 1 / √8` iff the base angle
at `i` is less than `Real.arctan (1 / √2)`. -/
theorem adaptedB_lt_inv_sqrt_eight_iff_angle (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    adaptedB t hij hik hjk < 1 / √8 ↔
      ∠ (t.points j) (t.points i) (t.points k) < Real.arctan (1 / √2) := by
  rw [base_angle_eq_arctan_of_isIsoscelesAt t hij hik hjk hiso, Real.arctan_lt_arctan_iff,
    ← two_mul_inv_sqrt_eight]; constructor <;> intro h <;> linarith

/-- For a triangle `t` isosceles at `k`, `adaptedB t hij hik hjk = 1 / √8` iff the base angle
at `i` equals `Real.arctan (1 / √2)`. -/
theorem adaptedB_eq_inv_sqrt_eight_iff_angle (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    adaptedB t hij hik hjk = 1 / √8 ↔
      ∠ (t.points j) (t.points i) (t.points k) = Real.arctan (1 / √2) := by
  rw [base_angle_eq_arctan_of_isIsoscelesAt t hij hik hjk hiso, Real.arctan_inj,
    ← two_mul_inv_sqrt_eight]; constructor <;> intro h <;> linarith

/-- For a triangle `t` isosceles at `k`, `1 / √8 ≤ adaptedB t hij hik hjk` iff the base angle
at `i` is at least `Real.arctan (1 / √2)`. -/
theorem inv_sqrt_eight_le_adaptedB_iff_angle (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    1 / √8 ≤ adaptedB t hij hik hjk ↔
      Real.arctan (1 / √2) ≤ ∠ (t.points j) (t.points i) (t.points k) := by
  rw [← not_lt, ← not_lt, adaptedB_lt_inv_sqrt_eight_iff_angle t hij hik hjk hiso]

/-- If `t` is isosceles at `k` with `adaptedB t hij hik hjk < 1 / √8`, then the apex angle at `k`
is obtuse (`Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j)`). -/
theorem adaptedB_lt_inv_sqrt_eight_implies_obtuse (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k)
    (hb : adaptedB t hij hik hjk < 1 / √8) :
    Real.pi / 2 < ∠ (t.points i) (t.points k) (t.points j) := by
  rw [angle_at_k_gt_pi_div_two_iff t hij hik hjk,
    (isIsoscelesAt_iff_adaptedA_eq_half t hij hik hjk).mp hiso]
  have hb0 := adaptedB_pos t hij hik hjk
  have hsq : (adaptedB t hij hik hjk) ^ 2 < (1 / √8 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hb
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

/-- If `t` is isosceles at `k` with `adaptedB t hij hik hjk < 1 / √8`, then `t` is an obtuse
triangle. -/
theorem isObtuseTriangle_of_isIsoscelesAt_lt (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k)
    (hb : adaptedB t hij hik hjk < 1 / √8) : IsObtuseTriangle t :=
  ⟨i, k, j, hik, hij, hjk.symm, adaptedB_lt_inv_sqrt_eight_implies_obtuse t hij hik hjk hiso hb⟩

/-! ### Section 2: Base side `a = 1 / 2` complete analysis -/

/-- Factorization of `(edgeCubic (1 / 2) b).eval x` separating the midpoint root `x = 1 / 2`
from the quadratic factor. -/
theorem eval_edgeCubic_half (b x : ℝ) :
    (edgeCubic (1 / 2) b).eval x =
      (1 - 2 * x) * (3 / 2 * x ^ 2 - 3 / 2 * x + (1 + 4 * b ^ 2) / 4) := by
  rw [eval_edgeCubic]; ring

private theorem eval_edgeCubic_half_factored (b x : ℝ) :
    (edgeCubic (1 / 2) b).eval x =
      -3 * (x - 1 / 2) * ((x - 1 / 2) ^ 2 + (8 * b ^ 2 - 1) / 12) := by
  rw [eval_edgeCubic_half]; ring

private theorem one_eighth_le_sq_of_ge {b : ℝ} (hb : 1 / √8 ≤ b) : 1 / 8 ≤ b ^ 2 := by
  have hsq : (1 / √8 : ℝ) ^ 2 ≤ b ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) < 1 / √8 by positivity]) hb
  rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq

/-- When `1 / √8 ≤ b`, the midpoint `1 / 2` is the unique interior critical point and local
maximum of `edgePhi (1 / 2) b` on `(0, 1)`, with no interior local minima. -/
theorem isoscelesBaseCrit_ge {b : ℝ} (hb : 1 / √8 ≤ b) :
    edgeCritPts (1 / 2) b = {1 / 2} ∧ edgeLocalMaxPts (1 / 2) b = {1 / 2} ∧
      edgeLocalMinPts (1 / 2) b = ∅ := by
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb8 : 1 / 8 ≤ b ^ 2 := one_eighth_le_sq_of_ge hb
  have hhalf_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcrit : edgeCritPts (1 / 2) b = {1 / 2} := by
    ext x
    simp only [edgeCritPts_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      deriv_edgePhi_eq_zero_iff_eval hb_pos.ne', eval_edgeCubic_half_factored]
    constructor
    · rintro ⟨-, hmul⟩
      rcases mul_eq_zero.mp hmul with hlin | hquad
      · rcases mul_eq_zero.mp hlin with h3 | hx
        · norm_num at h3
        · linarith
      · have hx0 : (x - 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1 / 2)]
        linarith [sq_eq_zero_iff.mp hx0]
    · rintro rfl; exact ⟨hhalf_ioo, by ring⟩
  have hm : StrictMonoOn (edgePhi (1 / 2) b) (Set.Icc 0 (1 / 2)) :=
    strictMonoOn_edgePhi_of_eval_pos hb_pos.ne' fun x hx => by
      rw [eval_edgeCubic_half_factored]
      exact mul_pos (by linarith [hx.2])
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)) (by linarith))
  have ha : StrictAntiOn (edgePhi (1 / 2) b) (Set.Icc (1 / 2) 1) :=
    strictAntiOn_edgePhi_of_eval_neg hb_pos.ne' fun x hx => by
      rw [eval_edgeCubic_half_factored]
      exact mul_neg_of_neg_of_pos (by linarith [hx.1])
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne')) (by linarith))
  have hmax_mem : (1 / 2 : ℝ) ∈ edgeLocalMaxPts (1 / 2) b :=
    ⟨hhalf_ioo, isLocalMaxOn_Ioo_of_mono_anti hm ha (by norm_num) (by norm_num)⟩
  have hmax : edgeLocalMaxPts (1 / 2) b = {1 / 2} := by
    ext x; simp only [Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun h => h ▸ hmax_mem⟩
    have hxc := edgeLocalMaxPts_subset_edgeCritPts (1 / 2) b hx
    rwa [hcrit, Set.mem_singleton_iff] at hxc
  have hmin : edgeLocalMinPts (1 / 2) b = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxc := edgeLocalMinPts_subset_edgeCritPts (1 / 2) b hx
    rw [hcrit, Set.mem_singleton_iff] at hxc
    subst hxc
    exact Set.disjoint_left.mp (edgeLocalMaxPts_disjoint_edgeLocalMinPts hb_pos.ne') hmax_mem hx
  exact ⟨hcrit, hmax, hmin⟩

/-- Left interior critical point on the isosceles base side when $0 < b < 1/\sqrt{8}$. -/
@[expose] def isoscelesLeftCrit (b : ℝ) : ℝ := 1 / 2 - √(1 / 4 - (1 + 4 * b ^ 2) / 6)

/-- Right interior critical point on the isosceles base side when $0 < b < 1/\sqrt{8}$. -/
@[expose] def isoscelesRightCrit (b : ℝ) : ℝ := 1 / 2 + √(1 / 4 - (1 + 4 * b ^ 2) / 6)

/-- Definitional unfolding of `isoscelesLeftCrit`. -/
theorem isoscelesLeftCrit_def (b : ℝ) :
    isoscelesLeftCrit b = 1 / 2 - √(1 / 4 - (1 + 4 * b ^ 2) / 6) := rfl

/-- Definitional unfolding of `isoscelesRightCrit`. -/
theorem isoscelesRightCrit_def (b : ℝ) :
    isoscelesRightCrit b = 1 / 2 + √(1 / 4 - (1 + 4 * b ^ 2) / 6) := rfl

private theorem isosceles_radicand_bounds {b : ℝ} (hb0 : 0 < b) (hb : b < 1 / √8) :
    0 < 1 / 4 - (1 + 4 * b ^ 2) / 6 ∧ 1 / 4 - (1 + 4 * b ^ 2) / 6 < 1 / 4 := by
  have hb_sq : b ^ 2 < 1 / 8 := by
    have h := sq_lt_sq' (by linarith) hb
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  constructor <;> linarith

/-- When `0 < b < 1 / √8`, the two off-center base critical points satisfy
`0 < isoscelesLeftCrit b < 1 / 2 < isoscelesRightCrit b < 1`. -/
theorem isoscelesBaseCrit_mem_Ioo {b : ℝ} (hb0 : 0 < b) (hb : b < 1 / √8) :
    0 < isoscelesLeftCrit b ∧ isoscelesLeftCrit b < 1 / 2 ∧
      1 / 2 < isoscelesRightCrit b ∧ isoscelesRightCrit b < 1 := by
  obtain ⟨hr_pos, hr_lt⟩ := isosceles_radicand_bounds hb0 hb
  set d := √(1 / 4 - (1 + 4 * b ^ 2) / 6)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hr_pos
  have hd_lt : d < 1 / 2 := (sq_lt_sq₀ hd_pos.le (by norm_num)).mp
    (by rw [Real.sq_sqrt hr_pos.le]; linarith)
  rw [isoscelesLeftCrit_def, isoscelesRightCrit_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem eval_edgeCubic_half_roots {b : ℝ} (hb0 : 0 < b) (hb : b < 1 / √8) (x : ℝ) :
    (edgeCubic (1 / 2) b).eval x =
      -3 * (x - isoscelesLeftCrit b) * (x - 1 / 2) * (x - isoscelesRightCrit b) := by
  obtain ⟨hr_pos, -⟩ := isosceles_radicand_bounds hb0 hb
  have hsq : (√(1 / 4 - (1 + 4 * b ^ 2) / 6)) ^ 2 = 1 / 4 - (1 + 4 * b ^ 2) / 6 :=
    Real.sq_sqrt hr_pos.le
  rw [eval_edgeCubic_half, isoscelesLeftCrit_def, isoscelesRightCrit_def]
  rw [show (1 - 2 * x) * (3 / 2 * x ^ 2 - 3 / 2 * x + (1 + 4 * b ^ 2) / 4) =
      -3 * (x - 1 / 2) * ((x - 1 / 2) ^ 2 - (√(1 / 4 - (1 + 4 * b ^ 2) / 6)) ^ 2) by
    rw [hsq]; ring]
  ring

private theorem isoscelesBase_second_deriv_at_root {b x : ℝ} (hb0 : 0 < b)
    (hroot : (edgeCubic (1 / 2) b).eval x = 0) :
    deriv (deriv (edgePhi (1 / 2) b)) x =
      (-2 * (3 / 2 * x ^ 2 - 3 / 2 * x + (1 + 4 * b ^ 2) / 4) - 3 / 2 * (1 - 2 * x) ^ 2) /
        edgeDx (1 / 2) b x := by
  let Q : ℝ → ℝ := fun t => 3 / 2 * t ^ 2 - 3 / 2 * t + (1 + 4 * b ^ 2) / 4
  let N : ℝ → ℝ := fun t => (1 - 2 * t) * Q t
  have hfun : deriv (edgePhi (1 / 2) b) = fun t => N t / edgeDx (1 / 2) b t := by
    ext t; rw [deriv_edgePhi hb0.ne' t, eval_edgeCubic_half]
  have hQ : HasDerivAt Q (3 * x - 3 / 2) x :=
    ((((hasDerivAt_id x).pow 2).const_mul (3 / 2 : ℝ)).sub
      ((hasDerivAt_id x).const_mul (3 / 2 : ℝ))).add_const _ |>.congr_deriv (by simp; ring)
  have hL : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x :=
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp)
  have hN : HasDerivAt N (-2 * Q x + (1 - 2 * x) * (3 * x - 3 / 2)) x := hL.mul hQ
  have hNx : N x = 0 := by dsimp [N, Q]; rw [← eval_edgeCubic_half b x]; exact hroot
  have hd_ne : edgeDx (1 / 2) b x ≠ 0 := edgeDx_ne_zero hb0.ne' x
  have hdiv := hN.fun_div (hasDerivAt_edgeDx' (a := 1 / 2) hb0.ne' x) hd_ne
  rw [hNx, zero_mul, sub_zero] at hdiv
  refine (hfun ▸ hdiv.congr_deriv ?_).deriv
  have hcoeff : -2 * Q x + (1 - 2 * x) * (3 * x - 3 / 2) =
      -2 * Q x - 3 / 2 * (1 - 2 * x) ^ 2 := by ring
  rw [hcoeff]; dsimp [Q]; field_simp [hd_ne]

/-- When `0 < b < 1 / √8`, the second derivative of `edgePhi (1 / 2) b` at either off-center
critical point `x` equals `-(3 / 2) * (edgeDx (1 / 2) b x)⁻¹ * (1 - 2 * x) ^ 2`, which is
strictly negative. -/
theorem second_deriv_edgePhi_isoscelesBase {b x : ℝ} (hb0 : 0 < b) (hb : b < 1 / √8)
    (hx : x = isoscelesLeftCrit b ∨ x = isoscelesRightCrit b) :
    deriv (deriv (edgePhi (1 / 2) b)) x =
        -(3 / 2) * (edgeDx (1 / 2) b x)⁻¹ * (1 - 2 * x) ^ 2 ∧
      deriv (deriv (edgePhi (1 / 2) b)) x < 0 := by
  obtain ⟨hr_pos, -⟩ := isosceles_radicand_bounds hb0 hb
  have hsq : (√(1 / 4 - (1 + 4 * b ^ 2) / 6)) ^ 2 = 1 / 4 - (1 + 4 * b ^ 2) / 6 :=
    Real.sq_sqrt hr_pos.le
  have hid_sub : ∀ u v : ℝ,
      3 / 2 * (1 / 2 - u) ^ 2 - 3 / 2 * (1 / 2 - u) + v = 3 / 2 * (u ^ 2 - 1 / 4) + v := by
    intro u v; ring
  have hid_add : ∀ u v : ℝ,
      3 / 2 * (1 / 2 + u) ^ 2 - 3 / 2 * (1 / 2 + u) + v = 3 / 2 * (u ^ 2 - 1 / 4) + v := by
    intro u v; ring
  have hQ0 : 3 / 2 * x ^ 2 - 3 / 2 * x + (1 + 4 * b ^ 2) / 4 = 0 := by
    rcases hx with rfl | rfl
    · rw [isoscelesLeftCrit_def, hid_sub, hsq]; ring
    · rw [isoscelesRightCrit_def, hid_add, hsq]; ring
  have hroot : (edgeCubic (1 / 2) b).eval x = 0 := by rw [eval_edgeCubic_half, hQ0, mul_zero]
  have heq : deriv (deriv (edgePhi (1 / 2) b)) x =
      -(3 / 2) * (edgeDx (1 / 2) b x)⁻¹ * (1 - 2 * x) ^ 2 := by
    rw [isoscelesBase_second_deriv_at_root hb0 hroot, hQ0]; ring
  have hx_ne : x ≠ 1 / 2 := by
    obtain ⟨_, h1, h2, _⟩ := isoscelesBaseCrit_mem_Ioo hb0 hb
    rcases hx with rfl | rfl <;> [exact h1.ne; exact h2.ne']
  have hsq_pos : 0 < (1 - 2 * x) ^ 2 := sq_pos_of_ne_zero (by intro h; exact hx_ne (by linarith))
  have hd_pos : 0 < (edgeDx (1 / 2) b x)⁻¹ := inv_pos.mpr (edgeDx_pos hb0.ne' x)
  exact ⟨heq, by rw [heq]; nlinarith [mul_pos hd_pos hsq_pos]⟩

/-- For `0 < b`, the second derivative of `edgePhi (1 / 2) b` at the midpoint `1 / 2` equals
`(1 - 8 * b ^ 2) / (4 * b)`. -/
theorem second_deriv_edgePhi_half {b : ℝ} (hb0 : 0 < b) :
    deriv (deriv (edgePhi (1 / 2) b)) (1 / 2) = (1 - 8 * b ^ 2) / (4 * b) := by
  have hroot : (edgeCubic (1 / 2) b).eval (1 / 2) = 0 := by rw [eval_edgeCubic_half]; ring
  rw [isoscelesBase_second_deriv_at_root hb0 hroot,
    show edgeDx (1 / 2) b (1 / 2) = b by
      rw [edgeDx_def, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hb0.le]]
  field_simp [hb0.ne']; ring

/-- When `0 < b < 1 / √8`, the second derivative of `edgePhi (1 / 2) b` at the midpoint `1 / 2`
is strictly positive. -/
theorem second_deriv_edgePhi_half_pos {b : ℝ} (hb0 : 0 < b) (hb : b < 1 / √8) :
    0 < deriv (deriv (edgePhi (1 / 2) b)) (1 / 2) := by
  rw [second_deriv_edgePhi_half hb0]
  have hsq : b ^ 2 < 1 / 8 := by
    have h := sq_lt_sq' (by linarith) hb
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
  exact div_pos (by linarith) (by linarith)

/-- When `0 < b < 1 / √8`, `edgePhi (1 / 2) b` has three interior critical points on `(0, 1)`:
local maxima at `isoscelesLeftCrit b` and `isoscelesRightCrit b`, and a local minimum at
`1 / 2`. -/
theorem isoscelesBaseCrit_lt {b : ℝ} (hb0 : 0 < b) (hb : b < 1 / √8) :
    edgeCritPts (1 / 2) b = {isoscelesLeftCrit b, 1 / 2, isoscelesRightCrit b} ∧
      edgeLocalMaxPts (1 / 2) b = {isoscelesLeftCrit b, isoscelesRightCrit b} ∧
      edgeLocalMinPts (1 / 2) b = {1 / 2} := by
  set x₁ := isoscelesLeftCrit b; set x₂ := isoscelesRightCrit b
  obtain ⟨hx1_0, hx1_half, hhalf_x2, hx2_1⟩ := isoscelesBaseCrit_mem_Ioo hb0 hb
  have hx1_ioo : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1_0, hx1_half.trans (by norm_num)⟩
  have hhalf_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx2_ioo : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hhalf_x2, hx2_1⟩
  have hcrit : edgeCritPts (1 / 2) b = {x₁, 1 / 2, x₂} := by
    ext x
    simp only [edgeCritPts_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      deriv_edgePhi_eq_zero_iff_eval hb0.ne', eval_edgeCubic_half_roots hb0 hb]
    constructor
    · rintro ⟨-, hmul⟩
      rcases mul_eq_zero.mp hmul with h12 | h3
      · rcases mul_eq_zero.mp h12 with h01 | hhalf
        · rcases mul_eq_zero.mp h01 with hneg3 | hx
          · norm_num at hneg3
          · exact Or.inl (sub_eq_zero.mp hx)
        · exact Or.inr (Or.inl (sub_eq_zero.mp hhalf))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    · rintro (rfl | rfl | rfl) <;> exact ⟨‹_›, by ring⟩
  have hm1 : StrictMonoOn (edgePhi (1 / 2) b) (Set.Icc 0 x₁) :=
    strictMonoOn_edgePhi_of_eval_pos hb0.ne' fun x hx => by
      rw [eval_edgeCubic_half_roots hb0 hb]
      nlinarith [mul_pos (sub_pos.mpr hx.2) (mul_pos (sub_pos.mpr (hx.2.trans hx1_half))
        (sub_pos.mpr (hx.2.trans (hx1_half.trans hhalf_x2))))]
  have ha1 : StrictAntiOn (edgePhi (1 / 2) b) (Set.Icc x₁ (1 / 2)) :=
    strictAntiOn_edgePhi_of_eval_neg hb0.ne' fun x hx => by
      rw [eval_edgeCubic_half_roots hb0 hb]
      nlinarith [mul_pos (sub_pos.mpr hx.1) (mul_pos (sub_pos.mpr hx.2)
        (sub_pos.mpr (hx.2.trans hhalf_x2)))]
  have hm2 : StrictMonoOn (edgePhi (1 / 2) b) (Set.Icc (1 / 2) x₂) :=
    strictMonoOn_edgePhi_of_eval_pos hb0.ne' fun x hx => by
      rw [eval_edgeCubic_half_roots hb0 hb]
      nlinarith [mul_pos (sub_pos.mpr (hx1_half.trans hx.1))
        (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))]
  have ha2 : StrictAntiOn (edgePhi (1 / 2) b) (Set.Icc x₂ 1) :=
    strictAntiOn_edgePhi_of_eval_neg hb0.ne' fun x hx => by
      rw [eval_edgeCubic_half_roots hb0 hb]
      nlinarith [mul_pos (sub_pos.mpr (hx1_half.trans (hhalf_x2.trans hx.1)))
        (mul_pos (sub_pos.mpr (hhalf_x2.trans hx.1)) (sub_pos.mpr hx.1))]
  have hx1_max : x₁ ∈ edgeLocalMaxPts (1 / 2) b :=
    ⟨hx1_ioo, isLocalMaxOn_Ioo_of_mono_anti hm1 ha1 hx1_0 hx1_half⟩
  have hhalf_min : (1 / 2 : ℝ) ∈ edgeLocalMinPts (1 / 2) b :=
    ⟨hhalf_ioo, isLocalMinOn_Ioo_of_anti_mono ha1 hm2 hx1_half hhalf_x2⟩
  have hx2_max : x₂ ∈ edgeLocalMaxPts (1 / 2) b :=
    ⟨hx2_ioo, isLocalMaxOn_Ioo_of_mono_anti hm2 ha2 hhalf_x2 hx2_1⟩
  have hdisj := edgeLocalMaxPts_disjoint_edgeLocalMinPts (a := 1 / 2) hb0.ne'
  have hmax : edgeLocalMaxPts (1 / 2) b = {x₁, x₂} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun h => h.elim (fun e => e ▸ hx1_max) (fun e => e ▸ hx2_max)⟩
    have hxc := edgeLocalMaxPts_subset_edgeCritPts (1 / 2) b hx
    rw [hcrit] at hxc
    rcases hxc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx (Set.disjoint_right.mp hdisj hhalf_min)
    · exact Or.inr rfl
  have hmin : edgeLocalMinPts (1 / 2) b = {1 / 2} := by
    ext x; simp only [Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun h => h ▸ hhalf_min⟩
    have hxc := edgeLocalMinPts_subset_edgeCritPts (1 / 2) b hx
    rw [hcrit] at hxc
    rcases hxc with rfl | rfl | rfl
    · exact absurd hx (Set.disjoint_left.mp hdisj hx1_max)
    · rfl
    · exact absurd hx (Set.disjoint_left.mp hdisj hx2_max)
  exact ⟨hcrit, hmax, hmin⟩

/-! ### Section 3: Leg sides `AB` and `BC` complete analysis -/

/-- For a triangle `t` isosceles at `k`, the adapted coordinates `(a, b)` of `j` relative to the
leg `(i, k)` satisfy `0 < a < 2` and `b ^ 2 = 2 * a - a ^ 2`. -/
theorem isIsoscelesAt_leg_coords (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    0 < adaptedA t hik hij hjk.symm ∧ adaptedA t hik hij hjk.symm < 2 ∧
      (adaptedB t hik hij hjk.symm) ^ 2 =
        2 * adaptedA t hik hij hjk.symm - (adaptedA t hik hij hjk.symm) ^ 2 := by
  set a := adaptedA t hik hij hjk.symm
  set b := adaptedB t hik hij hjk.symm
  set L := adaptedScale t i k
  have hL : 0 < L := adaptedScale_pos t hik
  have hb : 0 < b := adaptedB_pos t hik hij hjk.symm
  have h_ik : dist (t.points i) (t.points k) = L := adaptedScale_def t i k
  have h_jk : dist (t.points j) (t.points k) = L * √((a - 1) ^ 2 + b ^ 2) := by
    rw [← adaptedEquiv_one_zero t hik hij hjk.symm,
      ← adaptedEquiv_adaptedA_adaptedB t hik hij hjk.symm, dist_adaptedEquiv]
    simp [a, b, L]
  have hdist : dist (t.points i) (t.points k) = dist (t.points j) (t.points k) :=
    hiso i j hik hjk
  rw [h_ik, h_jk] at hdist
  have hsqrt : √((a - 1) ^ 2 + b ^ 2) = 1 :=
    mul_left_cancel₀ hL.ne' (by rw [mul_one]; exact hdist.symm)
  have hsq : (a - 1) ^ 2 + b ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hsqrt; rwa [one_pow, Real.sq_sqrt (by positivity)] at h
  have hb_eq : b ^ 2 = 2 * a - a ^ 2 := by linarith
  have hprod : 0 < a * (2 - a) := by nlinarith [sq_pos_of_pos hb]
  rcases mul_pos_iff.mp hprod with ⟨ha0, ha2⟩ | ⟨ha0, ha2⟩
  · exact ⟨ha0, by linarith, hb_eq⟩
  · exfalso; linarith

/-- Corrected leg-side critical-point cubic $x^3 - \frac{5a+2}{3}x^2 + \frac{7a}{3}x - \frac{2a}{3}$
for an isosceles triangle along a leg with adapted opposite vertex $(a, b)$. -/
@[expose] def isoscelesLegCubic (a : ℝ) : Polynomial ℝ :=
  X ^ 3 - C ((5 * a + 2) / 3) * X ^ 2 + C (7 * a / 3) * X - C (2 * a / 3)

/-- Definitional unfolding of `isoscelesLegCubic`. -/
theorem isoscelesLegCubic_def (a : ℝ) :
    isoscelesLegCubic a =
      X ^ 3 - C ((5 * a + 2) / 3) * X ^ 2 + C (7 * a / 3) * X - C (2 * a / 3) := rfl

/-- Explicit evaluation formula for `(isoscelesLegCubic a).eval x`. -/
theorem eval_isoscelesLegCubic (a x : ℝ) :
    (isoscelesLegCubic a).eval x =
      x ^ 3 - (5 * a + 2) / 3 * x ^ 2 + 7 * a / 3 * x - 2 * a / 3 := by
  simp only [isoscelesLegCubic_def, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- Under the leg constraint `b ^ 2 = 2 * a - a ^ 2`, `edgeCubic a b` evaluates to
`-3 * (isoscelesLegCubic a).eval x`. -/
theorem eval_edgeCubic_of_leg_sq {a b : ℝ} (h : b ^ 2 = 2 * a - a ^ 2) (x : ℝ) :
    (edgeCubic a b).eval x = -3 * (isoscelesLegCubic a).eval x := by
  rw [eval_edgeCubic, eval_isoscelesLegCubic, h]; ring

/-- For any leg parameters `0 < a < 2` and `b > 0` satisfying `b ^ 2 = 2 * a - a ^ 2`,
`edgePhi a b` has a unique critical point and unique local maximum on `(0, 1)`, and no interior
local minima. -/
theorem isoscelesLeg_unique_critPt {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2) (hb : 0 < b)
    (h : b ^ 2 = 2 * a - a ^ 2) :
    (∃! x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0) ∧
      (edgeLocalMaxPts a b).ncard = 1 ∧ edgeLocalMinPts a b = ∅ := by
  obtain ⟨x₀, hx₀, huniq, hmax, hmin⟩ :
      ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀) ∧
        {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
        {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ := by
    by_cases ha1 : a < 1
    · exact prop_acute_or_right_opposite hb.ne' ha.1 ha1 (by nlinarith [ha.1])
    · rw [not_lt] at ha1; exact prop_noninterior_opposite hb.ne' (Or.inr ha1)
  refine ⟨⟨x₀, ⟨hx₀, (huniq x₀ hx₀).mpr rfl⟩, fun y hy => (huniq y hy.1).mp hy.2⟩, ?_, ?_⟩
  · rw [edgeLocalMaxPts_def, hmax, Set.ncard_singleton]
  · rw [edgeLocalMinPts_def, hmin]

/-- When `0 < a < 1` and `25 * a ^ 2 - 43 * a + 4 > 0`, `isoscelesLegCubic a` is strictly
negative at its local maximum `(5 * a + 2 - √(25 * a ^ 2 - 43 * a + 4)) / 9`. -/
theorem isoscelesLegCubic_localMax_neg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hdisc : 0 < 25 * a ^ 2 - 43 * a + 4) :
    (isoscelesLegCubic a).eval ((5 * a + 2 - √(25 * a ^ 2 - 43 * a + 4)) / 9) < 0 := by
  have ha10 : a < 1 / 10 := by
    by_contra hge; rw [not_lt] at hge
    have hid : 2 * (25 * a ^ 2 - 43 * a + 4) = (10 * a - 1) * (5 * a - 8) - a := by ring
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 10 * a - 1)
      (by linarith : 5 * a - 8 ≤ 0)]
  set D : ℝ := 25 * a ^ 2 - 43 * a + 4; set s : ℝ := √D
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hdisc.le
  have hs_lt : s < 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    (by rw [hs_sq]; nlinarith [mul_pos ha0 (by linarith : 0 < 43 - 25 * a)])
  have heval : 729 * (isoscelesLegCubic a).eval ((5 * a + 2 - s) / 9) =
      2 * D * s - 250 * a ^ 3 + 645 * a ^ 2 - 228 * a - 16 := by
    rw [eval_isoscelesLegCubic]
    have hpow3 : s ^ 3 = D * s := by rw [pow_succ, hs_sq]
    have hid : 729 * (((5 * a + 2 - s) / 9) ^ 3 - (5 * a + 2) / 3 * ((5 * a + 2 - s) / 9) ^ 2 +
          7 * a / 3 * ((5 * a + 2 - s) / 9) - 2 * a / 3) =
        (3 * (25 * a ^ 2 - 43 * a + 4)) * s - s ^ 3 +
          (-250 * a ^ 3 + 645 * a ^ 2 - 228 * a - 16) := by ring
    rw [hid, hpow3]; dsimp [D]; ring
  have hbound : 729 * (isoscelesLegCubic a).eval ((5 * a + 2 - s) / 9) <
      -a * (250 * a ^ 2 - 745 * a + 400) := by
    have h2ds : 2 * D * s < 4 * D := by nlinarith [hdisc]
    rw [heval]; dsimp [D] at h2ds ⊢; linarith
  have hquad : 0 < 250 * a ^ 2 - 745 * a + 400 := by
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 250) (sq_pos_of_pos ha0)]
  nlinarith

/-! ### Section 4: Complete Isosceles Characterization Theorem -/

private theorem coordPhi_edgePhi_Ioo_congr (a b x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (IsLocalMaxOn (fun u => coordPhi a b u 0) (Set.Ioo 0 1) x ↔
      IsLocalMaxOn (edgePhi a b) (Set.Ioo 0 1) x) ∧
    (IsLocalMinOn (fun u => coordPhi a b u 0) (Set.Ioo 0 1) x ↔
      IsLocalMinOn (edgePhi a b) (Set.Ioo 0 1) x) := by
  have hfun : ∀ y ∈ Set.Ioo (0 : ℝ) 1, coordPhi a b y 0 = edgePhi a b y :=
    fun y hy => (edgePhi_eq_coordPhi_zero _ _ (Set.Ioo_subset_Icc_self hy)).symm
  constructor <;> constructor <;> intro h <;>
  · filter_upwards [h, self_mem_nhdsWithin] with y hy hy_mem
    first | rwa [← hfun y hy_mem, ← hfun x hx] | rwa [hfun y hy_mem, hfun x hx]

private theorem openSideLocalMaxSet_eq_image (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk =
      (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
        edgeLocalMaxPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) := by
  rw [openSideLocalMaxSet_def, edgeLocalMaxPts_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hx => (coordPhi_edgePhi_Ioo_congr _ _ x hx).1

private theorem openSideLocalMinSet_eq_image (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMinSet t i j k hij hik hjk =
      (fun x : ℝ => adaptedEquiv t hij hik hjk (x, 0)) ''
        edgeLocalMinPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk) := by
  rw [openSideLocalMinSet_def, edgeLocalMinPts_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hx => (coordPhi_edgePhi_Ioo_congr _ _ x hx).2

private theorem openSides_union_eq_of_distinct (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangleOpenSide t i j ∪ triangleOpenSide t i k ∪ triangleOpenSide t j k =
      triangleOpenSide t 0 1 ∪ triangleOpenSide t 1 2 ∪ triangleOpenSide t 2 0 := by
  have h01 : triangleOpenSide t 1 0 = triangleOpenSide t 0 1 := triangleOpenSide_symm t 1 0
  have h12 : triangleOpenSide t 2 1 = triangleOpenSide t 1 2 := triangleOpenSide_symm t 2 1
  have h02 : triangleOpenSide t 0 2 = triangleOpenSide t 2 0 := triangleOpenSide_symm t 0 2
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | ((try rw [h01]); (try rw [h12]); (try rw [h02]); first | done | ac_rfl)

private theorem openSide_pairwise_disjoint (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (triangleOpenSide t i j) (triangleOpenSide t i k) ∧
      Disjoint (triangleOpenSide t i j) (triangleOpenSide t j k) ∧
      Disjoint (triangleOpenSide t i k) (triangleOpenSide t j k) :=
  ⟨by
      rw [triangleOpenSide_symm t i j]
      exact triangleOpenSide_disjoint_of_distinct t hij.symm hjk hik,
   triangleOpenSide_disjoint_of_distinct t hij hik hjk,
   by
      rw [triangleOpenSide_symm t j k]
      exact triangleOpenSide_disjoint_of_distinct t hik hij hjk.symm⟩

private theorem ncard_localMaxSet_of_distinct (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p}.ncard =
      (edgeLocalMaxPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard +
      (edgeLocalMaxPts (adaptedA t hik hij hjk.symm) (adaptedB t hik hij hjk.symm)).ncard +
      (edgeLocalMaxPts (adaptedA t hjk hij.symm hik.symm)
        (adaptedB t hjk hij.symm hik.symm)).ncard := by
  have hset : {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p} =
      openSideLocalMaxSet t i j k hij hik hjk ∪
        openSideLocalMaxSet t i k j hik hij hjk.symm ∪
        openSideLocalMaxSet t j k i hjk hij.symm hik.symm := by
    rw [localMaxSet_frontier_eq]
    simp only [openSideLocalMaxSet_eq_inter_frontier, ← Set.union_inter_distrib_right,
      openSides_union_eq_of_distinct t hij hik hjk]
  obtain ⟨h01, h02, h12⟩ := openSide_pairwise_disjoint t hij hik hjk
  have hs0 := openSideLocalMaxSet_subset_triangleOpenSide t i j k hij hik hjk
  have hs1 := openSideLocalMaxSet_subset_triangleOpenSide t i k j hik hij hjk.symm
  have hs2 := openSideLocalMaxSet_subset_triangleOpenSide t j k i hjk hij.symm hik.symm
  have hf : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (openSideLocalMaxSet t a b c hab hac hbc).Finite := fun {a b c} hab hac hbc => by
    rw [openSideLocalMaxSet_eq_image]
    exact (edgeLocalMaxPts_finite (adaptedB_pos t hab hac hbc).ne').image _
  rw [hset, Set.ncard_union_eq ((h02.mono hs0 hs2).union_left (h12.mono hs1 hs2))
      ((hf hij hik hjk).union (hf hik hij hjk.symm)) (hf hjk hij.symm hik.symm),
    Set.ncard_union_eq (h01.mono hs0 hs1) (hf hij hik hjk) (hf hik hij hjk.symm),
    openSideLocalMaxSet_eq_image, openSideLocalMaxSet_eq_image, openSideLocalMaxSet_eq_image,
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hij hik hjk),
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hik hij hjk.symm),
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hjk hij.symm hik.symm)]

private theorem ncard_localMinSet_frontier_of_distinct (t : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {p ∈ frontier (triangleHull t) |
        IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p}.ncard =
      3 +
      (edgeLocalMinPts (adaptedA t hij hik hjk) (adaptedB t hij hik hjk)).ncard +
      (edgeLocalMinPts (adaptedA t hik hij hjk.symm) (adaptedB t hik hij hjk.symm)).ncard +
      (edgeLocalMinPts (adaptedA t hjk hij.symm hik.symm)
        (adaptedB t hjk hij.symm hik.symm)).ncard := by
  have hset : {p ∈ frontier (triangleHull t) |
        IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p} =
      Set.range t.points ∪
        openSideLocalMinSet t i j k hij hik hjk ∪
        openSideLocalMinSet t i k j hik hij hjk.symm ∪
        openSideLocalMinSet t j k i hjk hij.symm hik.symm := by
    rw [localMinSet_frontier_eq]
    simp only [openSideLocalMinSet_eq_inter_frontier, Set.union_assoc (Set.range t.points),
      ← Set.union_inter_distrib_right, openSides_union_eq_of_distinct t hij hik hjk]
  obtain ⟨h01, h02, h12⟩ := openSide_pairwise_disjoint t hij hik hjk
  have hs0 := openSideLocalMinSet_subset_triangleOpenSide t i j k hij hik hjk
  have hs1 := openSideLocalMinSet_subset_triangleOpenSide t i k j hik hij hjk.symm
  have hs2 := openSideLocalMinSet_subset_triangleOpenSide t j k i hjk hij.symm hik.symm
  have hf : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (openSideLocalMinSet t a b c hab hac hbc).Finite := fun {a b c} hab hac hbc => by
    rw [openSideLocalMinSet_eq_image]
    exact (edgeLocalMinPts_finite (adaptedB_pos t hab hac hbc).ne').image _
  have hfv : (Set.range t.points).Finite := Set.finite_range t.points
  have hdv0 := (openSideLocalMinSet_disjoint_vertices t i j k hij hik hjk).symm
  have hdv1 := (openSideLocalMinSet_disjoint_vertices t i k j hik hij hjk.symm).symm
  have hdv2 := (openSideLocalMinSet_disjoint_vertices t j k i hjk hij.symm hik.symm).symm
  have hnv : (Set.range t.points).ncard = 3 :=
    (Set.ncard_range_of_injective t.independent.injective).trans (Nat.card_fin 3)
  rw [hset, Set.ncard_union_eq ((hdv2.union_left (h02.mono hs0 hs2)).union_left
      (h12.mono hs1 hs2)) ((hfv.union (hf hij hik hjk)).union (hf hik hij hjk.symm))
      (hf hjk hij.symm hik.symm),
    Set.ncard_union_eq (hdv1.union_left (h01.mono hs0 hs1)) (hfv.union (hf hij hik hjk))
      (hf hik hij hjk.symm),
    Set.ncard_union_eq hdv0 hfv (hf hij hik hjk), hnv,
    openSideLocalMinSet_eq_image, openSideLocalMinSet_eq_image, openSideLocalMinSet_eq_image,
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hij hik hjk),
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hik hij hjk.symm),
    Set.ncard_image_of_injective _ (adaptedEquiv_edge_injective t hjk hij.symm hik.symm)]

/-- Complete bifurcation of boundary and 2D local extrema on an isosceles triangle `t` with
apex `k`, at the base-angle threshold `arctan (1 / √2)` (equivalently `b = 1 / √8`). -/
theorem isosceles_triangle_classification (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiso : IsIsoscelesAt t k) :
    ((1 / √8 ≤ adaptedB t hij hik hjk ↔
        Real.arctan (1 / √2) ≤ ∠ (t.points j) (t.points i) (t.points k)) ∧
      (adaptedB t hij hik hjk < 1 / √8 ↔
        ∠ (t.points j) (t.points i) (t.points k) < Real.arctan (1 / √2))) ∧
    (1 / √8 ≤ adaptedB t hij hik hjk →
      {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p}.ncard = 3 ∧
      {p ∈ frontier (triangleHull t) |
        IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p}.ncard = 3 ∧
      {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p}.ncard = 3 ∧
      {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p}.ncard = 3) ∧
    (adaptedB t hij hik hjk < 1 / √8 →
      {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p}.ncard = 4 ∧
      {p ∈ frontier (triangleHull t) |
        IsLocalMinOn (triDistProd t) (frontier (triangleHull t)) p}.ncard = 4 ∧
      {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p}.ncard = 4 ∧
      {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p} =
        Set.range t.points ∧
      {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p}.ncard = 3) := by
  have ha_base : adaptedA t hij hik hjk = 1 / 2 :=
    (isIsoscelesAt_iff_adaptedA_eq_half t hij hik hjk).mp hiso
  obtain ⟨ha1_0, ha1_2, hb1_sq⟩ := isIsoscelesAt_leg_coords t hij hik hjk hiso
  obtain ⟨-, hmax1, hmin1⟩ := isoscelesLeg_unique_critPt ⟨ha1_0, ha1_2⟩
    (adaptedB_pos t hik hij hjk.symm) hb1_sq
  obtain ⟨ha2_0, ha2_2, hb2_sq⟩ := isIsoscelesAt_leg_coords t hij.symm hjk hik hiso
  obtain ⟨-, hmax2, hmin2⟩ := isoscelesLeg_unique_critPt ⟨ha2_0, ha2_2⟩
    (adaptedB_pos t hjk hij.symm hik.symm) hb2_sq
  have hmin_hull : {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p} =
      Set.range t.points := localMinSet_triangleHull_eq t
  have hmin_hull_card : {p ∈ triangleHull t |
      IsLocalMinOn (triDistProd t) (triangleHull t) p}.ncard = 3 := by
    rw [hmin_hull, (Set.ncard_range_of_injective t.independent.injective).trans (Nat.card_fin 3)]
  refine ⟨⟨inv_sqrt_eight_le_adaptedB_iff_angle t hij hik hjk hiso,
      adaptedB_lt_inv_sqrt_eight_iff_angle t hij hik hjk hiso⟩, ?_, ?_⟩
  · intro hb_ge
    obtain ⟨-, hmax_base, hmin_base⟩ := isoscelesBaseCrit_ge hb_ge
    have hfr_max : {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p}.ncard = 3 := by
      rw [ncard_localMaxSet_of_distinct t hij hik hjk, ha_base, hmax_base, Set.ncard_singleton,
        hmax1, hmax2]
    exact ⟨hfr_max,
      by rw [ncard_localMinSet_frontier_of_distinct t hij hik hjk, ha_base, hmin_base,
          hmin1, hmin2, Set.ncard_empty],
      by rwa [localMaxSet_triangleHull_eq_frontier], hmin_hull_card⟩
  · intro hb_lt
    have hb0 := adaptedB_pos t hij hik hjk
    obtain ⟨-, hmax_base, hmin_base⟩ := isoscelesBaseCrit_lt hb0 hb_lt
    obtain ⟨_, hx1_half, hhalf_x2, _⟩ := isoscelesBaseCrit_mem_Ioo hb0 hb_lt
    have hne : isoscelesLeftCrit (adaptedB t hij hik hjk) ≠
        isoscelesRightCrit (adaptedB t hij hik hjk) := (hx1_half.trans hhalf_x2).ne
    have hfr_max : {p ∈ frontier (triangleHull t) |
        IsLocalMaxOn (triDistProd t) (frontier (triangleHull t)) p}.ncard = 4 := by
      rw [ncard_localMaxSet_of_distinct t hij hik hjk, ha_base, hmax_base, Set.ncard_pair hne,
        hmax1, hmax2]
    exact ⟨hfr_max,
      by rw [ncard_localMinSet_frontier_of_distinct t hij hik hjk, ha_base, hmin_base,
          Set.ncard_singleton, hmin1, hmin2, Set.ncard_empty],
      by rwa [localMaxSet_triangleHull_eq_frontier], hmin_hull, hmin_hull_card⟩

/-! ### Section 5: Equilateral triangle and Holland's question -/

private theorem inv_sqrt_eight_le_half_sqrt_three : (1 / √8 : ℝ) ≤ √3 / 2 := by
  have hsq : (1 / √8 : ℝ) ^ 2 ≤ (√3 / 2 : ℝ) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private theorem adaptedEquiv_half_zero_eq_midpoint (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    adaptedEquiv t hij hik hjk (1 / 2, 0) = midpoint ℝ (t.points i) (t.points j) := by
  rw [adaptedEquiv_lineMap, midpoint, show (⅟(2 : ℝ)) = 1 / 2 by norm_num]

private theorem equilateral_adapted_coords {t : Affine.Triangle ℝ Plane} {l : ℝ}
    (hl : ∀ i j : Fin 3, i ≠ j → dist (t.points i) (t.points j) = l)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < l ∧ adaptedScale t i j = l ∧
      adaptedA t hij hik hjk = 1 / 2 ∧ adaptedB t hij hik hjk = √3 / 2 := by
  have hL : adaptedScale t i j = l := by rw [adaptedScale_def, hl i j hij]
  have hl_pos : 0 < l := hL ▸ adaptedScale_pos t hij
  have hiso : IsIsoscelesAt t k := (isIsoscelesAt_iff_dist_eq t hij hik hjk).mpr
    (by rw [hl i k hik, hl j k hjk])
  have ha : adaptedA t hij hik hjk = 1 / 2 :=
    (isIsoscelesAt_iff_adaptedA_eq_half t hij hik hjk).mp hiso
  have hb_pos : 0 < adaptedB t hij hik hjk := adaptedB_pos t hij hik hjk
  have hik_dist : dist (t.points i) (t.points k) =
      l * √((1 / 2 : ℝ) ^ 2 + (adaptedB t hij hik hjk) ^ 2) := by
    rw [← adaptedEquiv_zero_zero t hij hik hjk,
      ← adaptedEquiv_adaptedA_adaptedB t hij hik hjk, dist_adaptedEquiv]
    simp [hL, ha]
  rw [hl i k hik] at hik_dist
  have hsqrt : √((1 / 2 : ℝ) ^ 2 + (adaptedB t hij hik hjk) ^ 2) = 1 :=
    mul_left_cancel₀ hl_pos.ne' (by rw [mul_one]; exact hik_dist.symm)
  have hsq : (adaptedB t hij hik hjk) ^ 2 = (√3 / 2 : ℝ) ^ 2 := by
    have h := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt (by positivity), one_pow] at h
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact ⟨hl_pos, hL, ha, (sq_eq_sq₀ hb_pos.le (by positivity)).mp hsq⟩

private theorem edgePhi_equilateral_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edgePhi (1 / 2) (√3 / 2) x ≤ √3 / 8 := by
  have h8 : 1 / 8 ≤ (√3 / 2 : ℝ) ^ 2 := one_eighth_le_sq_of_ge inv_sqrt_eight_le_half_sqrt_three
  have hm : StrictMonoOn (edgePhi (1 / 2) (√3 / 2)) (Set.Icc 0 (1 / 2)) :=
    strictMonoOn_edgePhi_of_eval_pos (by positivity) fun u hu => by
      rw [eval_edgeCubic_half_factored]
      exact mul_pos (by linarith [hu.2])
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.2.ne)) (by linarith))
  have ha : StrictAntiOn (edgePhi (1 / 2) (√3 / 2)) (Set.Icc (1 / 2) 1) :=
    strictAntiOn_edgePhi_of_eval_neg (by positivity) fun u hu => by
      rw [eval_edgeCubic_half_factored]
      exact mul_neg_of_neg_of_pos (by linarith [hu.1])
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.1.ne')) (by linarith))
  have hval : edgePhi (1 / 2) (√3 / 2) (1 / 2) = √3 / 8 := by
    rw [edgePhi_def, edgeDx_def, sub_self, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by positivity)]
    ring
  rw [← hval]
  rcases le_total x (1 / 2) with hx1 | hx2
  · exact hm.monotoneOn ⟨hx.1, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
  · exact ha.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hx2, hx.2⟩ hx2

/-- If all side lengths of `t` equal `l`, then `triDistProd t` evaluates to `(√3 / 8) * l ^ 3`
at the midpoint of any edge `(i, j)`. -/
theorem equilateral_triDistProd_midpoint {t : Affine.Triangle ℝ Plane} {l : ℝ}
    (hl : ∀ i j : Fin 3, i ≠ j → dist (t.points i) (t.points j) = l)
    {i j : Fin 3} (hij : i ≠ j) :
    triDistProd t (midpoint ℝ (t.points i) (t.points j)) = (√3 / 8) * l ^ 3 := by
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  obtain ⟨_, hL, ha, hb⟩ := equilateral_adapted_coords hl hij hik hjk
  rw [← adaptedEquiv_half_zero_eq_midpoint t hij hik hjk,
    triDistProd_adaptedEquiv, hL, ha, hb,
    ← edgePhi_eq_coordPhi_zero _ _ ⟨by norm_num, by norm_num⟩,
    edgePhi_def, edgeDx_def, sub_self, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (by positivity)]
  ring

/-- If all side lengths of `t` equal `l`, then `triDistProd t p ≤ (√3 / 8) * l ^ 3` for every
point `p ∈ triangleHull t`. -/
theorem equilateral_triDistProd_le {t : Affine.Triangle ℝ Plane} {l : ℝ}
    (hl : ∀ i j : Fin 3, i ≠ j → dist (t.points i) (t.points j) = l)
    {p : Plane} (hp : p ∈ triangleHull t) :
    triDistProd t p ≤ (√3 / 8) * l ^ 3 := by
  obtain ⟨p₀, hp₀_fr, hp₀_max⟩ := exists_mem_frontier_isMaxOn_triDistProd t
  have hle_p₀ : triDistProd t p ≤ triDistProd t p₀ := hp₀_max hp
  have hp₀_edge : ∀ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      p₀ ∈ triangleSide t i j → triDistProd t p₀ ≤ (√3 / 8) * l ^ 3 := by
    intro i j k hij hik hjk hs
    obtain ⟨⟨x, y⟩, rfl⟩ := (adaptedEquiv t hij hik hjk).surjective p₀
    rw [adaptedEquiv_mem_triangleSide_iff] at hs
    rcases hs with ⟨rfl, hx⟩
    obtain ⟨hl_pos, hL, ha, hb⟩ := equilateral_adapted_coords hl hij hik hjk
    rw [triDistProd_adaptedEquiv, hL, ha, hb, ← edgePhi_eq_coordPhi_zero _ _ hx]
    calc
      l ^ 3 * edgePhi (1 / 2) (√3 / 2) x ≤ l ^ 3 * (√3 / 8) :=
        mul_le_mul_of_nonneg_left (edgePhi_equilateral_le x hx) (pow_nonneg hl_pos.le 3)
      _ = (√3 / 8) * l ^ 3 := mul_comm _ _
  rw [mem_frontier_triangleHull_iff] at hp₀_fr
  rcases hp₀_fr with h01 | h12 | h20
  · exact hle_p₀.trans (hp₀_edge 0 1 2 (by decide) (by decide) (by decide) h01)
  · exact hle_p₀.trans (hp₀_edge 1 2 0 (by decide) (by decide) (by decide) h12)
  · exact hle_p₀.trans (hp₀_edge 2 0 1 (by decide) (by decide) (by decide) h20)

private theorem equilateral_openSideLocalMaxSet {t : Affine.Triangle ℝ Plane} {l : ℝ}
    (hl : ∀ i j : Fin 3, i ≠ j → dist (t.points i) (t.points j) = l)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    openSideLocalMaxSet t i j k hij hik hjk = {midpoint ℝ (t.points i) (t.points j)} := by
  obtain ⟨_, _, ha, hb⟩ := equilateral_adapted_coords hl hij hik hjk
  obtain ⟨-, hmax, -⟩ := isoscelesBaseCrit_ge inv_sqrt_eight_le_half_sqrt_three
  rw [openSideLocalMaxSet_eq_image, ha, hb, hmax, Set.image_singleton,
    adaptedEquiv_half_zero_eq_midpoint]

/-- For an equilateral triangle `t`, the set of local maxima of `triDistProd t` on
`triangleHull t` consists precisely of the three edge midpoints. -/
theorem equilateral_localMaxSet_eq {t : Affine.Triangle ℝ Plane} (he : t.Equilateral) :
    {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p} =
      {midpoint ℝ (t.points 0) (t.points 1), midpoint ℝ (t.points 1) (t.points 2),
        midpoint ℝ (t.points 2) (t.points 0)} := by
  obtain ⟨l, hl⟩ := he
  rw [localMaxSet_triangleHull_eq,
    equilateral_openSideLocalMaxSet hl (by decide) (by decide) (by decide),
    equilateral_openSideLocalMaxSet hl (by decide) (by decide) (by decide),
    equilateral_openSideLocalMaxSet hl (by decide) (by decide) (by decide)]
  ext p; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto

/-- An equilateral triangle `t` has exactly `3` local maxima of `triDistProd t` on
`triangleHull t`. -/
theorem equilateral_localMaxSet_ncard {t : Affine.Triangle ℝ Plane} (he : t.Equilateral) :
    {p ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) p}.ncard = 3 := by
  have hiso : IsIsoscelesAt t 2 := (isIsoscelesAt_iff_dist_eq t (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)).mpr (he.dist_eq (by decide) (by decide))
  obtain ⟨l, hl⟩ := he
  obtain ⟨_, _, _, hb⟩ := equilateral_adapted_coords hl
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  exact (isosceles_triangle_classification t (by decide) (by decide) (by decide) hiso).2.1
    (hb ▸ inv_sqrt_eight_le_half_sqrt_three) |>.2.2.1

/-- For any triangle `t`, the local minima of `triDistProd t` on `triangleHull t` are precisely
its three vertices, so there are `3` such local minima. -/
theorem equilateral_localMinSet_ncard (t : Affine.Triangle ℝ Plane) :
    {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p} = Set.range t.points ∧
      {p ∈ triangleHull t | IsLocalMinOn (triDistProd t) (triangleHull t) p}.ncard = 3 :=
  ⟨localMinSet_triangleHull_eq t, by
    rw [localMinSet_triangleHull_eq,
      (Set.ncard_range_of_injective t.independent.injective).trans (Nat.card_fin 3)]⟩

/-- Answer to Holland's question for equilateral triangles: global maxima of `triDistProd t` on
`triangleHull t` occur precisely at the three edge midpoints. -/
theorem equilateral_isMaxOn_iff_midpoint {t : Affine.Triangle ℝ Plane} (he : t.Equilateral)
    {p : Plane} (hp : p ∈ triangleHull t) :
    IsMaxOn (triDistProd t) (triangleHull t) p ↔
      p = midpoint ℝ (t.points 0) (t.points 1) ∨
      p = midpoint ℝ (t.points 1) (t.points 2) ∨
      p = midpoint ℝ (t.points 2) (t.points 0) := by
  obtain ⟨l, hl⟩ := he; have he' : t.Equilateral := ⟨l, hl⟩
  constructor
  · intro hmax
    have hloc : p ∈ {q ∈ triangleHull t | IsLocalMaxOn (triDistProd t) (triangleHull t) q} :=
      ⟨hp, hmax.isLocalMaxOn⟩
    rw [equilateral_localMaxSet_eq he'] at hloc; simpa [or_assoc] using hloc
  · rintro (rfl | rfl | rfl) q hq <;>
    · rw [Set.mem_ofPred_eq, equilateral_triDistProd_midpoint hl (by decide)]
      exact equilateral_triDistProd_le hl hq

/-- Explicit equilateral triangle of side length `l > 0` in `Plane`. -/
def equilateralWitness (l : ℝ) (hl : 0 < l) : Affine.Triangle ℝ Plane where
  points := ![!₂[0, 0], !₂[l, 0], !₂[l / 2, √3 / 2 * l]]
  independent := triangle_of_upper_half hl.ne' (by positivity)

/-- Vertex coordinates of `equilateralWitness l hl`. -/
@[simp] theorem equilateralWitness_points (l : ℝ) (hl : 0 < l) :
    (equilateralWitness l hl).points = ![!₂[0, 0], !₂[l, 0], !₂[l / 2, √3 / 2 * l]] := by rfl

private theorem sq_half_add_sq_half_sqrt_three (l : ℝ) :
    (l / 2) ^ 2 + (√3 / 2 * l) ^ 2 = l ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (l / 2) ^ 2 + (√3 / 2 * l) ^ 2 = (1 / 4 + (√3) ^ 2 / 4) * l ^ 2 by ring, h3]; ring

/-- Every pair of distinct vertices of `equilateralWitness l hl` has distance `l`. -/
theorem dist_equilateralWitness {l : ℝ} (hl : 0 < l) {i j : Fin 3} (hij : i ≠ j) :
    dist ((equilateralWitness l hl).points i) ((equilateralWitness l hl).points j) = l := by
  have hd01 : dist (!₂[0, 0] : Plane) !₂[l, 0] = l := by
    rw [dist_plane_pair]
    simp [zero_sub, sub_self, Real.sqrt_sq hl.le]
  have hd02 : dist (!₂[0, 0] : Plane) !₂[l / 2, √3 / 2 * l] = l := by
    rw [dist_plane_pair, show (0 - l / 2) ^ 2 + (0 - √3 / 2 * l) ^ 2 =
      (l / 2) ^ 2 + (√3 / 2 * l) ^ 2 by ring, sq_half_add_sq_half_sqrt_three, Real.sqrt_sq hl.le]
  have hd12 : dist (!₂[l, 0] : Plane) !₂[l / 2, √3 / 2 * l] = l := by
    rw [dist_plane_pair, show (l - l / 2) ^ 2 + (0 - √3 / 2 * l) ^ 2 =
      (l / 2) ^ 2 + (√3 / 2 * l) ^ 2 by ring, sq_half_add_sq_half_sqrt_three, Real.sqrt_sq hl.le]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij | exact hd01 | (rw [dist_comm]; exact hd01)
    | exact hd02 | (rw [dist_comm]; exact hd02) | exact hd12 | (rw [dist_comm]; exact hd12)

/-- `equilateralWitness l hl` is an equilateral triangle for every `l > 0`. -/
theorem equilateral_equilateralWitness {l : ℝ} (hl : 0 < l) :
    (equilateralWitness l hl).Equilateral :=
  ⟨l, fun _ _ hij => dist_equilateralWitness hl hij⟩

/-! ### Section 6: Genuine-carrier errata counterexamples -/

/-- Counterexample showing the base-side second derivative at the off-center maximum `x₁` when
`b = 1 / 5 < 1 / √8` differs by a factor of `1 / 2` from `-3 * (edgeDx ... )⁻¹ * (1 - 2*x₁)^2`. -/
theorem isosceles_second_deriv_counterexample :
    (1 / 5 : ℝ) < 1 / √8 ∧ isoscelesLeftCrit (1 / 5) ∈ edgeCritPts (1 / 2) (1 / 5) ∧
      deriv (deriv (edgePhi (1 / 2) (1 / 5))) (isoscelesLeftCrit (1 / 5)) ≠
        -3 * (edgeDx (1 / 2) (1 / 5) (isoscelesLeftCrit (1 / 5)))⁻¹ *
          (1 - 2 * isoscelesLeftCrit (1 / 5)) ^ 2 := by
  have hb0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hb_lt : (1 / 5 : ℝ) < 1 / √8 := (sq_lt_sq₀ hb0.le (by positivity)).mp
    (by rw [div_pow, one_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  obtain ⟨hcrit, _, _⟩ := isoscelesBaseCrit_lt hb0 hb_lt
  obtain ⟨heq, _⟩ := second_deriv_edgePhi_isoscelesBase hb0 hb_lt (Or.inl rfl)
  obtain ⟨_, hx1_half, _, _⟩ := isoscelesBaseCrit_mem_Ioo hb0 hb_lt
  refine ⟨hb_lt, hcrit ▸ Set.mem_insert _ _, fun h => ?_⟩
  rw [heq] at h
  have hpos1 : 0 < (edgeDx (1 / 2) (1 / 5) (isoscelesLeftCrit (1 / 5)))⁻¹ :=
    inv_pos.mpr (edgeDx_pos hb0.ne' _)
  have hpos2 : 0 < (1 - 2 * isoscelesLeftCrit (1 / 5)) ^ 2 := sq_pos_of_ne_zero (by linarith)
  nlinarith [mul_pos hpos1 hpos2]

/-- Explicit obtuse isosceles triangle `t` with `|AB| = |BC| = 1` and `a = 3 / 2 > 1` in
adapted coordinates to the leg `AB`. -/
def obtuseIsoscelesWitness : Affine.Triangle ℝ Plane where
  points := ![!₂[0, 0], !₂[1, 0], !₂[3 / 2, √3 / 2]]
  independent := triangle_of_upper_half one_ne_zero (by positivity)

/-- Vertex coordinates of `obtuseIsoscelesWitness`. -/
@[simp] theorem obtuseIsoscelesWitness_points :
    obtuseIsoscelesWitness.points = ![!₂[0, 0], !₂[1, 0], !₂[3 / 2, √3 / 2]] := by rfl

/-- Counterexample showing that for an obtuse isosceles triangle `|AB| = |BC| = 1`, the adapted
leg coordinate `a` can satisfy `a ≥ 1` (specifically `a = 3 / 2`). -/
theorem isosceles_leg_coord_a_ge_one_counterexample :
    IsIsoscelesAt obtuseIsoscelesWitness 1 ∧
      adaptedA obtuseIsoscelesWitness (by decide : (0 : Fin 3) ≠ 1)
        (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) = 3 / 2 ∧
      ¬(adaptedA obtuseIsoscelesWitness (by decide : (0 : Fin 3) ≠ 1)
        (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) < 1) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hd01 : dist (obtuseIsoscelesWitness.points 0) (obtuseIsoscelesWitness.points 1) = 1 := by
    change dist (!₂[0, 0] : Plane) !₂[1, 0] = 1; rw [dist_plane_pair]; norm_num
  have hd21 : dist (obtuseIsoscelesWitness.points 2) (obtuseIsoscelesWitness.points 1) = 1 := by
    change dist (!₂[3 / 2, √3 / 2] : Plane) !₂[1, 0] = 1
    rw [dist_plane_pair, show (3 / 2 - 1 : ℝ) ^ 2 + (√3 / 2 - 0) ^ 2 =
      (1 / 2 : ℝ) ^ 2 + (√3 / 2 * 1) ^ 2 by ring, sq_half_add_sq_half_sqrt_three,
      one_pow, Real.sqrt_one]
  have hd02 : dist (obtuseIsoscelesWitness.points 0) (obtuseIsoscelesWitness.points 2) = √3 := by
    change dist (!₂[0, 0] : Plane) !₂[3 / 2, √3 / 2] = √3
    rw [dist_plane_pair, show (0 - 3 / 2 : ℝ) ^ 2 + (0 - √3 / 2) ^ 2 = 9 / 4 + (√3) ^ 2 / 4 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hiso : IsIsoscelesAt obtuseIsoscelesWitness 1 :=
    (isIsoscelesAt_iff_dist_eq obtuseIsoscelesWitness h02 h01 h12.symm).mpr (hd01.trans hd21.symm)
  set a := adaptedA obtuseIsoscelesWitness h01 h02 h12
  set b := adaptedB obtuseIsoscelesWitness h01 h02 h12
  have hL : adaptedScale obtuseIsoscelesWitness 0 1 = 1 := by rw [adaptedScale_def, hd01]
  have hsq1 : a ^ 2 + b ^ 2 = 3 := by
    have h := hd02
    rw [← adaptedEquiv_zero_zero obtuseIsoscelesWitness h01 h02 h12,
      ← adaptedEquiv_adaptedA_adaptedB obtuseIsoscelesWitness h01 h02 h12,
      dist_adaptedEquiv, hL, one_mul] at h
    have h2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at h2
    simpa [a, b] using h2
  have hsq2 : (1 - a) ^ 2 + b ^ 2 = 1 := by
    have h := hd21
    rw [dist_comm, ← adaptedEquiv_one_zero obtuseIsoscelesWitness h01 h02 h12,
      ← adaptedEquiv_adaptedA_adaptedB obtuseIsoscelesWitness h01 h02 h12,
      dist_adaptedEquiv, hL, one_mul] at h
    have h2 := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by positivity), one_pow] at h2
    simpa [a, b] using h2
  have ha : a = 3 / 2 := by linarith
  exact ⟨hiso, ha, by linarith⟩

/-- Counterexample showing `x = 1 / 2` is a root of the true leg-side cubic `isoscelesLegCubic`
at `a = 1 / 2` (equilateral leg), while the `-(5*a + 1)/3` cubic evaluates to `1 / 12 ≠ 0`. -/
theorem isosceles_paper_cubic_counterexample :
    (1 / 2 : ℝ) ∈ edgeCritPts (1 / 2) (√3 / 2) ∧
      deriv (edgePhi (1 / 2) (√3 / 2)) (1 / 2) = 0 ∧
      (isoscelesLegCubic (1 / 2)).eval (1 / 2) = 0 ∧
      (1 / 2 : ℝ) ^ 3 - (5 * (1 / 2) + 1) / 3 * (1 / 2) ^ 2 +
          7 * (1 / 2) * (1 / 2) / 3 - 2 * (1 / 2) / 3 = 1 / 12 ∧
      (1 / 2 : ℝ) ^ 3 - (5 * (1 / 2) + 1) / 3 * (1 / 2) ^ 2 +
          7 * (1 / 2) * (1 / 2) / 3 - 2 * (1 / 2) / 3 ≠ 0 := by
  have hcubic : (edgeCubic (1 / 2) (√3 / 2)).eval (1 / 2) = 0 := by rw [eval_edgeCubic_half]; ring
  have hderiv : deriv (edgePhi (1 / 2) (√3 / 2)) (1 / 2) = 0 :=
    (deriv_edgePhi_eq_zero_iff_eval (by positivity) (1 / 2)).mpr hcubic
  exact ⟨⟨⟨by norm_num, by norm_num⟩, hderiv⟩, hderiv,
    by rw [eval_isoscelesLegCubic]; norm_num, by norm_num, by norm_num⟩

/-- Counterexample on the unit equilateral triangle at its centroid showing `log ρ ≠ -m * log φ`
for `m = 2`. -/
theorem electrostatic_log_rho_counterexample :
    let t := equilateralWitness 1 one_pos
    let p := t.centroid
    p ∈ interior (triangleHull t) ∧ p ∈ triangleHull t ∧ p ∉ Set.range t.points ∧
      Real.log (∑ i : Fin 3, (2 : ℝ) / dist p (t.points i)) ≠
        -(2 : ℝ) * Real.log (triDistProd t p) := by
  intro t p
  have hp_eq : p = !₂[1 / 2, √3 / 6] := by
    have hc := t.centroid_vsub_eq (0 : Plane); rw [vsub_eq_sub, sub_zero] at hc
    ext m; change t.centroid.ofLp m = (!₂[1 / 2, √3 / 6] : Plane).ofLp m
    rw [hc, Fin.sum_univ_three]; fin_cases m <;> [(simp [t]; norm_num); (simp [t]; ring)]
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt13 : √(1 / 3 : ℝ) = 1 / √3 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hdist : ∀ i : Fin 3, dist p (t.points i) = 1 / √3 := by
    intro i; rw [hp_eq]
    fin_cases i <;>
    · first
      | change dist (!₂[1 / 2, √3 / 6] : Plane) !₂[0, 0] = 1 / √3
      | change dist (!₂[1 / 2, √3 / 6] : Plane) !₂[1, 0] = 1 / √3
      | change dist (!₂[1 / 2, √3 / 6] : Plane) !₂[1 / 2, √3 / 2 * 1] = 1 / √3
      rw [dist_plane_pair, ← hsqrt13]; congr 1; ring_nf; rw [h3]; norm_num
  have hp_int : p ∈ interior (triangleHull t) := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    obtain ⟨_, _, ha, hb⟩ := equilateral_adapted_coords
      (fun _ _ hij => dist_equilateralWitness one_pos hij) h01 h02 h12
    have hpc : adaptedEquiv t h01 h02 h12 (1 / 2, √3 / 6) = p := by
      have hw : ∑ i : Fin 3, (Finset.univ : Finset (Fin 3)).centroidWeights ℝ i = 1 :=
        Finset.sum_centroidWeights_eq_one_of_nonempty _ _ (by simp)
      have hcent : (1 / 2, √3 / 6) =
          Finset.univ.centroid ℝ ![(0 : ℝ × ℝ), (1, 0), (1 / 2, √3 / 2)] := by
        rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hw]
        ext <;> simp [Fin.sum_univ_three] <;> ring
      rw [hcent, Finset.centroid_def]
      change (adaptedEquiv t h01 h02 h12).toAffineMap
        (Finset.univ.affineCombination ℝ ![(0, 0), (1, 0), (1 / 2, √3 / 2)]
          (fun i => (Finset.univ : Finset (Fin 3)).centroidWeights ℝ i)) = p
      rw [Finset.univ.map_affineCombination ![(0, 0), (1, 0), (1 / 2, √3 / 2)] _ hw
        (adaptedEquiv t h01 h02 h12).toAffineMap,
        Finset.univ.affineCombination_congr (fun _ _ => rfl) (p₂ := t.points) fun m _ => ?_]
      · exact rfl
      · fin_cases m
        · exact adaptedEquiv_zero_zero t h01 h02 h12
        · exact adaptedEquiv_one_zero t h01 h02 h12
        · rw [← ha, ← hb]; exact adaptedEquiv_adaptedA_adaptedB t h01 h02 h12
    rw [← hpc, adaptedEquiv_mem_interior_triangleHull_iff, ha, hb]
    have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨by positivity, by nlinarith, by nlinarith⟩
  have hneq : Real.log (∑ i : Fin 3, (2 : ℝ) / dist p (t.points i)) ≠
      -(2 : ℝ) * Real.log (triDistProd t p) := by
    have hsum : ∑ i : Fin 3, (2 : ℝ) / dist p (t.points i) = 6 * √3 := by
      rw [Fin.sum_univ_three, hdist 0, hdist 1, hdist 2]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
    have hprod : triDistProd t p = 1 / (3 * √3) := by
      rw [triDistProd_def, hdist 0, hdist 1, hdist 2,
        show (1 / √3 : ℝ) * (1 / √3) * (1 / √3) = 1 / ((√3 * √3) * √3) by ring,
        Real.mul_self_sqrt (by norm_num)]
    rw [hsum, hprod, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]
    have hsq27 : (3 * √3 : ℝ) * (3 * √3) = 27 := by
      rw [show (3 * √3 : ℝ) * (3 * √3) = 9 * (√3) ^ 2 by ring, h3]; norm_num
    rw [show -(2 : ℝ) * -Real.log (3 * √3) = Real.log (3 * √3) + Real.log (3 * √3) by ring,
      ← Real.log_mul (by positivity) (by positivity), hsq27]
    intro heq
    have hsq := congrArg (· ^ 2) (Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by norm_num)) heq)
    rw [show (6 * √3 : ℝ) ^ 2 = 36 * (√3) ^ 2 by ring, h3] at hsq
    norm_num at hsq
  exact ⟨hp_int, interior_subset hp_int,
    (disjoint_interior_triangleHull_vertices t).notMem_of_mem_left hp_int, hneq⟩

end Papers.arxiv_2605_12985
