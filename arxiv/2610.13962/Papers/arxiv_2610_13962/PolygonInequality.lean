module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.Data.Set.Card

import PaperLib.Geometry.Polygon.InteriorSector
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Outward Edge Normals, Exterior Angles, Containing-Polygon Area Bound, and Half-Plane Polygons

This module develops the planar convex-polygon geometry underlying the power-cell local area
inequality and half-plane cell polygonization in `EuclideanSpace ℝ (Fin 2)`:

* **Outward unit edge normals and turning exterior angles**: for a planar polygon
  `poly : Polygon (EuclideanSpace ℝ (Fin 2)) m`, `outwardEdgeNormal` rotates each directed
  edge vector `poly.edgeVec j` clockwise by $\pi / 2$ and normalizes it, while
  `exteriorAngle` measures the turning angle between consecutive directed edges at vertex
  `j`. When `poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation`, the outward normals
  have unit norm, carve out `poly.hull ℝ` as the intersection of supporting half-planes
  $\{x \mid \langle u_j, x \rangle \le \langle u_j, p_j \rangle\}$, realize the exterior angles
  with $\beta_j \in (0, \pi)$ and $\sum_{j} \beta_j = 2\pi$, and satisfy supplementary-angle and
  orthogonal-corner identities.
* **Containing-polygon area inequality**: if a strictly positively convex $m$-gon contains a closed
  disk of radius $r > 0$, inscribing the tangential $m$-gon with the same outward unit normals
  yields $r^2 \sum_{j} \tan(\beta_j / 2) \le \mathrm{volume.real}(\mathrm{hull}(P))$.
* **Half-plane intersection polygonization**: any compact planar intersection of $N$ closed
  half-planes with nonempty interior is the convex hull of a strictly positively convex $m$-gon
  with $3 \le m \le N$ whose outward unit edge normals are unit normalizations of $m$ distinct
  defining half-plane normals.

## Main declarations

* `outwardEdgeNormal`, `exteriorAngle`, `norm_outwardEdgeNormal`,
  `hull_eq_iInter_outwardEdgeNormal`,
  `exteriorAngle_eq_angle_outwardEdgeNormal`,
  `cos_exteriorAngle_eq_inner_outwardEdgeNormal`,
  `sin_exteriorAngle_eq_areaForm_outwardEdgeNormal`,
  `exteriorAngle_pos`, `exteriorAngle_lt_pi`, `sum_exteriorAngle`,
  `interiorAngle_eq_pi_sub_exteriorAngle`, `sum_pi_sub_exteriorAngle`,
  `exteriorAngle_eq_pi_div_two_of_inner_outwardEdgeNormal_eq_zero`,
  `exteriorAngle_add_eq_pi_of_outwardEdgeNormal`,
  `ncard_extremePoints_hull`.
* `mul_sum_tan_half_exteriorAngle_le_volume_real_hull`.
* `exists_strictlyPosConvex_polygon_of_iInter_halfPlane`.

## Source correspondence

* Section `\label{sec:upper-proof}` (`sections/proof.tex`):
  - Exterior angles and half-plane side-count reduction (`\label{eq:m-range}`):
    `outwardEdgeNormal`, `exteriorAngle`, `exteriorAngle_pos`,
    `exteriorAngle_lt_pi`, `sum_exteriorAngle`,
    `interiorAngle_eq_pi_sub_exteriorAngle`,
    `exists_strictlyPosConvex_polygon_of_iInter_halfPlane`.
  - Containing-polygon inequality (`\label{lem:polygon}`, `\label{eq:polygon-area}`):
    `mul_sum_tan_half_exteriorAngle_le_volume_real_hull`.
  - Square-corner and boundary-transition exterior-angle relations (`\label{sec:upper-proof}`):
    `exteriorAngle_eq_pi_div_two_of_inner_outwardEdgeNormal_eq_zero`,
    `exteriorAngle_add_eq_pi_of_outwardEdgeNormal`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry MeasureTheory Module Polygon Set
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Private planar and complex-angle helpers -/

section PrivateHelpers

private abbrev P2 := EuclideanSpace ℝ (Fin 2)
private def toC (u : P2) : ℂ := ⟨u 0, u 1⟩
private lemma toC_neg (u : P2) : toC (-u) = -toC u := Complex.ext rfl rfl

private lemma inner_p2 (u v : P2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_p2 (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_p2]; ring

private lemma toC_normSq (u : P2) : Complex.normSq (toC u) = ‖u‖ ^ 2 := by
  rw [Complex.normSq_apply, toC, norm_sq_p2]; ring

private lemma norm_toC (u : P2) : ‖toC u‖ = ‖u‖ := by
  rw [Complex.norm_def, toC_normSq, Real.sqrt_sq (norm_nonneg u)]

private lemma toC_ne_zero {u : P2} (hu : u ≠ 0) : toC u ≠ 0 := fun h0 ↦ hu <| by
  have hn : ‖toC u‖ = 0 := by rw [h0, norm_zero]
  rw [norm_toC] at hn; exact norm_eq_zero.mp hn

private lemma toC_ne_zero_of_norm {u : P2} (hu : ‖u‖ = 1) : toC u ≠ 0 :=
  toC_ne_zero (fun h ↦ by simp [h] at hu)

private lemma toC_injective : Function.Injective toC := fun _ _ huv ↦ by
  ext i; fin_cases i <;> [exact congrArg Complex.re huv; exact congrArg Complex.im huv]

private lemma div_toC_re (u v : P2) : (toC v / toC u).re = ⟪u, v⟫ / ‖u‖ ^ 2 := by
  rw [Complex.div_re, toC_normSq, toC, toC, inner_p2, ← add_div]; ring

private lemma div_toC_im (u v : P2) :
    (toC v / toC u).im = stdPlaneOrientation.areaForm u v / ‖u‖ ^ 2 := by
  rw [Complex.div_im, toC_normSq, toC, toC, stdPlaneOrientation_areaForm_apply, ← sub_div]; ring

private lemma rightAngleRotation_zero (u : P2) :
    stdPlaneOrientation.rightAngleRotation u 0 = -u 1 := by
  have h := stdPlaneOrientation.inner_rightAngleRotation_left u !₂[1, 0]
  rw [inner_p2, stdPlaneOrientation_areaForm_apply] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h; linarith

private lemma rightAngleRotation_one (u : P2) :
    stdPlaneOrientation.rightAngleRotation u 1 = u 0 := by
  have h := stdPlaneOrientation.inner_rightAngleRotation_left u !₂[0, 1]
  rw [inner_p2, stdPlaneOrientation_areaForm_apply] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h; linarith

private lemma areaForm_rightAngleRotation_left (u v : P2) :
    stdPlaneOrientation.areaForm (stdPlaneOrientation.rightAngleRotation u) v = -⟪u, v⟫ := by
  rw [← stdPlaneOrientation.inner_rightAngleRotation_left,
    stdPlaneOrientation.rightAngleRotation_rightAngleRotation, inner_neg_left]

private lemma areaForm_rightAngleRotation_right (u v : P2) :
    stdPlaneOrientation.areaForm u (stdPlaneOrientation.rightAngleRotation v) = ⟪u, v⟫ := by
  rw [stdPlaneOrientation.areaForm_swap, areaForm_rightAngleRotation_left, neg_neg, real_inner_comm]

private lemma ortho_decomp_unit {u w : P2} (hu : ‖u‖ = 1) :
    w = ⟪u, w⟫ • u + (stdPlaneOrientation.areaForm u w) •
      stdPlaneOrientation.rightAngleRotation u := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_p2, hu, one_pow]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_p2, stdPlaneOrientation_areaForm_apply, rightAngleRotation_zero]
    linear_combination -w 0 * hu2
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_p2, stdPlaneOrientation_areaForm_apply, rightAngleRotation_one]
    linear_combination -w 1 * hu2

private lemma exp_ofReal_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma exp_ofReal_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma exp_ccwAngle_unit {u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Complex.exp ((Polygon.ccwAngle (toC u) (toC v) : ℂ) * Complex.I) = toC v / toC u := by
  have h := Polygon.norm_mul_exp_ccwAngle_mul_I (toC u) (toC v)
  rwa [norm_div, norm_toC, norm_toC, hu, hv, div_one, Complex.ofReal_one, one_mul] at h

private lemma eq_of_ccwAngle_eq_unit {u v w : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (heq : Polygon.ccwAngle (toC u) (toC v) = Polygon.ccwAngle (toC u) (toC w)) : v = w := by
  have h1 := exp_ccwAngle_unit hu hv; have h2 := exp_ccwAngle_unit hu hw; rw [heq, h2] at h1
  have hu0 : toC u ≠ 0 := toC_ne_zero_of_norm hu
  exact toC_injective (by
    calc toC v = (toC v / toC u) * toC u := (div_mul_cancel₀ _ hu0).symm
      _ = (toC w / toC u) * toC u := by rw [h1]
      _ = toC w := div_mul_cancel₀ _ hu0)

private lemma eq_of_ccwAngle_eq_zero_unit {u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h0 : Polygon.ccwAngle (toC u) (toC v) = 0) : v = u :=
  eq_of_ccwAngle_eq_unit hu hv hu (h0.trans (Polygon.ccwAngle_self (toC u)).symm)

private lemma ccwAngle_eq_angle_of_areaForm_nonneg {u v : P2} (hu : u ≠ 0) (hv : v ≠ 0)
    (harea : 0 ≤ stdPlaneOrientation.areaForm u v) :
    Polygon.ccwAngle (toC u) (toC v) = InnerProductGeometry.angle u v := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have him : 0 ≤ (toC v / toC u).im := by rw [div_toC_im]; exact div_nonneg harea (sq_nonneg _)
  have hccw_le_pi : Polygon.ccwAngle (toC u) (toC v) ≤ π := by
    simp [Polygon.ccwAngle_def, Complex.arg_nonneg_iff.mpr him, Complex.arg_le_pi]
  have hexp := congrArg Complex.re (Polygon.norm_mul_exp_ccwAngle_mul_I (toC u) (toC v))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    exp_ofReal_mul_I_re, norm_div, norm_toC, norm_toC, div_toC_re] at hexp
  have hcos : Real.cos (Polygon.ccwAngle (toC u) (toC v)) =
      Real.cos (InnerProductGeometry.angle u v) := by
    rw [InnerProductGeometry.cos_angle]
    have hmul : ‖v‖ / ‖u‖ * Real.cos (Polygon.ccwAngle (toC u) (toC v)) = ⟪u, v⟫ / ‖u‖ ^ 2 := hexp
    field_simp [hnu.ne', hnv.ne'] at hmul ⊢; linarith
  exact Real.strictAntiOn_cos.injOn ⟨Polygon.ccwAngle_nonneg _ _, hccw_le_pi⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcos

private lemma inner_unit_eq_cos_ccwAngle {u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ = Real.cos (Polygon.ccwAngle (toC u) (toC v)) := by
  have hexp := congrArg Complex.re (exp_ccwAngle_unit hu hv)
  rw [exp_ofReal_mul_I_re, div_toC_re, hu, one_pow, div_one] at hexp; exact hexp.symm

private lemma areaForm_unit_eq_sin_ccwAngle {u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    stdPlaneOrientation.areaForm u v = Real.sin (Polygon.ccwAngle (toC u) (toC v)) := by
  have hexp := congrArg Complex.im (exp_ccwAngle_unit hu hv)
  rw [exp_ofReal_mul_I_im, div_toC_im, hu, one_pow, div_one] at hexp; exact hexp.symm

private lemma inner_unit_eq_cos_sub_ccwAngle {u₀ u v : P2}
    (hu₀ : ‖u₀‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ = Real.cos (Polygon.ccwAngle (toC u₀) (toC u) - Polygon.ccwAngle (toC u₀) (toC v)) := by
  have hu₀_ne : toC u₀ ≠ 0 := toC_ne_zero_of_norm hu₀
  have hquot : toC u / toC v =
      Complex.exp (((Polygon.ccwAngle (toC u₀) (toC u) -
        Polygon.ccwAngle (toC u₀) (toC v) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, exp_ccwAngle_unit hu₀ hu,
      exp_ccwAngle_unit hu₀ hv, div_div_div_cancel_right₀ hu₀_ne]
  have hre := congrArg Complex.re hquot
  rwa [div_toC_re, hv, one_pow, div_one, real_inner_comm, exp_ofReal_mul_I_re] at hre

private lemma exists_pos_comb_of_ccwAngle_lt {u v w : P2}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv_lt : Polygon.ccwAngle (toC u) (toC v) < π)
    (huw_pos : 0 < Polygon.ccwAngle (toC u) (toC w))
    (hwv_lt : Polygon.ccwAngle (toC u) (toC w) < Polygon.ccwAngle (toC u) (toC v)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ w = a • u + b • v := by
  have hD : 0 < stdPlaneOrientation.areaForm u v := by
    rw [areaForm_unit_eq_sin_ccwAngle hu hv]
    exact Real.sin_pos_of_pos_of_lt_pi (lt_trans huw_pos hwv_lt) huv_lt
  have hnb : 0 < stdPlaneOrientation.areaForm u w := by
    rw [areaForm_unit_eq_sin_ccwAngle hu hw]
    exact Real.sin_pos_of_pos_of_lt_pi huw_pos (hwv_lt.trans huv_lt)
  have hwv_sum := Polygon.ccwAngle_add_ccwAngle (toC_ne_zero_of_norm hu) (toC_ne_zero_of_norm hv)
    (toC_ne_zero_of_norm hw) hwv_lt.le
  have hna : 0 < stdPlaneOrientation.areaForm w v := by
    rw [areaForm_unit_eq_sin_ccwAngle hw hv]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set D := stdPlaneOrientation.areaForm u v
  refine ⟨stdPlaneOrientation.areaForm w v / D, stdPlaneOrientation.areaForm u w / D,
    div_pos hna hD, div_pos hnb hD, ?_⟩
  have hD0 : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    have hD' : D ≠ 0 := hD.ne'
    rwa [show D = u 0 * v 1 - u 1 * v 0 from stdPlaneOrientation_areaForm_apply u v] at hD'
  have hcoord : ∀ j : Fin 2, w j =
      stdPlaneOrientation.areaForm w v / D * u j + stdPlaneOrientation.areaForm u w / D * v j := by
    intro j; rw [show D = u 0 * v 1 - u 1 * v 0 from stdPlaneOrientation_areaForm_apply u v,
      stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply]
    apply mul_right_cancel₀ hD0
    rw [add_mul, mul_right_comm _ (u j) _, div_mul_cancel₀ _ hD0,
      mul_right_comm _ (v j) _, div_mul_cancel₀ _ hD0]
    fin_cases j <;> dsimp <;> ring
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact hcoord i

private lemma exists_nonneg_comb_of_ccwAngle_le {u v w : P2}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv_lt : Polygon.ccwAngle (toC u) (toC v) < π)
    (hwv_le : Polygon.ccwAngle (toC u) (toC w) ≤ Polygon.ccwAngle (toC u) (toC v)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧ w = a • u + b • v := by
  have hu_c : toC u ≠ 0 := toC_ne_zero_of_norm hu
  have hv_c : toC v ≠ 0 := toC_ne_zero_of_norm hv
  have hw_c : toC w ≠ 0 := toC_ne_zero_of_norm hw
  rcases eq_or_lt_of_le (Polygon.ccwAngle_nonneg (toC u) (toC w)) with h0 | hpos
  · exact ⟨1, 0, zero_le_one, le_rfl, Or.inl zero_lt_one, by
      rw [one_smul, zero_smul, add_zero]; exact eq_of_ccwAngle_eq_zero_unit hu hw h0.symm⟩
  · rcases eq_or_lt_of_le hwv_le with heq | hlt
    · have h0 : Polygon.ccwAngle (toC v) (toC w) = 0 := by
        linarith [Polygon.ccwAngle_add_ccwAngle hu_c hw_c hv_c heq.ge]
      exact ⟨0, 1, le_rfl, zero_le_one, Or.inr zero_lt_one, by
        rw [zero_smul, one_smul, zero_add]; exact eq_of_ccwAngle_eq_zero_unit hv hw h0⟩
    · obtain ⟨a, b, ha, hb, hcomb⟩ := exists_pos_comb_of_ccwAngle_lt hu hv hw huv_lt hpos hlt
      exact ⟨a, b, ha.le, hb.le, Or.inl ha, hcomb⟩

private lemma cos_lt_cos_of_mem_Ioo_two_pi {γ α : ℝ} (hγ0 : 0 < γ) (hγ_pi : γ < π / 2)
    (h1 : γ < α) (h2 : α < 2 * π - γ) : Real.cos α < Real.cos γ := by
  rcases le_or_gt α π with hle | hgt
  · exact Real.strictAntiOn_cos ⟨hγ0.le, by linarith⟩ ⟨by linarith, hle⟩ h1
  · have hsymm : Real.cos α = Real.cos (2 * π - α) := by linarith [Real.cos_two_pi_sub α]
    rw [hsymm]
    exact Real.strictAntiOn_cos ⟨hγ0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma finRotate_ne_self_of_three_le {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    finRotate m j ≠ j := by
  have : NeZero m := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_ne_self (by omega) j

private lemma finRotate_finRotate_ne_self_of_three_le {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    finRotate m (finRotate m j) ≠ j := by
  have : NeZero m := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hm j

end PrivateHelpers

/-! ### Section 1: Outward Edge Normals and Exterior Angles -/


section NormalsAndAngles

variable {m : ℕ}

/-- The outward unit normal vector to edge `j` (`poly j` to `poly (finRotate m j)`) of a planar
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) m`, obtained by rotating `poly.edgeVec j`
clockwise by $\pi / 2$ and normalizing by `‖poly.edgeVec j‖`. -/
noncomputable def outwardEdgeNormal (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  -‖poly.edgeVec j‖⁻¹ • stdPlaneOrientation.rightAngleRotation (poly.edgeVec j)

/-- Definitional expansion of `outwardEdgeNormal`. -/
theorem outwardEdgeNormal_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    outwardEdgeNormal poly j =
      -‖poly.edgeVec j‖⁻¹ • stdPlaneOrientation.rightAngleRotation (poly.edgeVec j) := by
  rfl

/-- First coordinate `(poly.edgeVec j) 1 / ‖poly.edgeVec j‖` of `outwardEdgeNormal`. -/
@[simp, grind =]
theorem outwardEdgeNormal_apply_zero (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    outwardEdgeNormal poly j 0 = ‖poly.edgeVec j‖⁻¹ * poly.edgeVec j 1 := by
  rw [outwardEdgeNormal_def, neg_smul, PiLp.neg_apply, PiLp.smul_apply, rightAngleRotation_zero,
    smul_eq_mul]
  ring

/-- Second coordinate `-(poly.edgeVec j) 0 / ‖poly.edgeVec j‖` of `outwardEdgeNormal`. -/
@[simp, grind =]
theorem outwardEdgeNormal_apply_one (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    outwardEdgeNormal poly j 1 = -‖poly.edgeVec j‖⁻¹ * poly.edgeVec j 0 := by
  rw [outwardEdgeNormal_def, neg_smul, PiLp.neg_apply, PiLp.smul_apply, rightAngleRotation_one,
    smul_eq_mul]
  ring

/-- Cyclic relabelling shifts `outwardEdgeNormal` along `finRotate m`. -/
@[simp, grind =]
theorem outwardEdgeNormal_rotate (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    outwardEdgeNormal poly.rotate j = outwardEdgeNormal poly (finRotate m j) := by
  rw [outwardEdgeNormal_def, outwardEdgeNormal_def, edgeVec_rotate]

/-- The exterior turning angle at vertex `j` of `poly : Polygon (EuclideanSpace ℝ (Fin 2)) m`,
defined as the angle between the incoming edge vector `poly.edgeVec ((finRotate m).symm j)` and
the outgoing edge vector `poly.edgeVec j`. -/
noncomputable def exteriorAngle (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) : ℝ :=
  InnerProductGeometry.angle (poly.edgeVec ((finRotate m).symm j)) (poly.edgeVec j)

/-- Definitional expansion of `exteriorAngle`. -/
theorem exteriorAngle_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    exteriorAngle poly j =
      InnerProductGeometry.angle (poly.edgeVec ((finRotate m).symm j)) (poly.edgeVec j) := by
  rfl

/-- Cyclic relabelling shifts `exteriorAngle` along `finRotate m`. -/
@[simp, grind =]
theorem exteriorAngle_rotate (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    exteriorAngle poly.rotate j = exteriorAngle poly (finRotate m j) := by
  rw [exteriorAngle_def, exteriorAngle_def, edgeVec_rotate, edgeVec_rotate,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private lemma edgeVec_ne_zero_of_strictlyPosConvex
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    poly.edgeVec j ≠ 0 := by
  rw [edgeVec_def, vsub_ne_zero]
  exact (h.isWeaklyPosConvex.hasNondegenerateEdges j).symm

private lemma inner_outwardEdgeNormal_eq_neg_areaForm
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪outwardEdgeNormal poly j, w⟫ =
      -‖poly.edgeVec j‖⁻¹ * stdPlaneOrientation.areaForm (poly.edgeVec j) w := by
  rw [outwardEdgeNormal_def, neg_smul, inner_neg_left, real_inner_smul_left,
    stdPlaneOrientation.inner_rightAngleRotation_left]
  ring

/-- Every outward edge normal of a strictly positively convex planar polygon has Euclidean norm
`1`. -/
theorem norm_outwardEdgeNormal {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    ‖outwardEdgeNormal poly j‖ = 1 := by
  have hpos : 0 < ‖poly.edgeVec j‖ := norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j)
  rw [outwardEdgeNormal_def, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), LinearIsometryEquiv.norm_map,
    inv_mul_cancel₀ hpos.ne']

/-- The convex hull of a strictly positively convex planar polygon equals the intersection of the
supporting closed half-planes determined by its outward unit edge normals. -/
theorem hull_eq_iInter_outwardEdgeNormal {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    poly.hull ℝ =
      ⋂ j : Fin m, {x | ⟪outwardEdgeNormal poly j, x⟫ ≤ ⟪outwardEdgeNormal poly j, poly j⟫} := by
  rw [h.hull_eq_iInter_closedEdgeHalfPlane]
  refine iInter_congr fun j ↦ ?_
  ext x
  have hpos : 0 < ‖poly.edgeVec j‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j))
  simp_rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub, mem_ofPred_eq]
  rw [← sub_nonpos (a := ⟪outwardEdgeNormal poly j, x⟫), ← inner_sub_right,
    inner_outwardEdgeNormal_eq_neg_areaForm, neg_mul, neg_nonpos]
  exact (mul_nonneg_iff_of_pos_left hpos).symm

/-- The exterior angle at vertex `j` of a strictly positively convex planar polygon equals the
angle between the consecutive outward unit normals at `(finRotate m).symm j` and `j`. -/
theorem exteriorAngle_eq_angle_outwardEdgeNormal {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    exteriorAngle poly j =
      InnerProductGeometry.angle (outwardEdgeNormal poly ((finRotate m).symm j))
        (outwardEdgeNormal poly j) := by
  set j' := (finRotate m).symm j
  have hp1 : 0 < ‖poly.edgeVec j'‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j'))
  have hp2 : 0 < ‖poly.edgeVec j‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j))
  rw [exteriorAngle_def, outwardEdgeNormal_def, outwardEdgeNormal_def, neg_smul, neg_smul,
    InnerProductGeometry.angle_neg_neg,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hp1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hp2]
  exact (stdPlaneOrientation.rightAngleRotation.toLinearIsometry.angle_map _ _).symm

/-- The cosine of the exterior angle at vertex `j` of a strictly positively convex planar polygon
equals the inner product of the incoming and outgoing outward unit normals. -/
theorem cos_exteriorAngle_eq_inner_outwardEdgeNormal {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    Real.cos (exteriorAngle poly j) =
      ⟪outwardEdgeNormal poly ((finRotate m).symm j), outwardEdgeNormal poly j⟫ := by
  rw [exteriorAngle_eq_angle_outwardEdgeNormal h j, InnerProductGeometry.cos_angle,
    norm_outwardEdgeNormal h, norm_outwardEdgeNormal h, mul_one, div_one]

/-- The sine of the exterior angle at vertex `j` of a strictly positively convex planar polygon
equals the oriented area form of the incoming and outgoing outward unit normals. -/
theorem sin_exteriorAngle_eq_areaForm_outwardEdgeNormal
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    Real.sin (exteriorAngle poly j) =
      stdPlaneOrientation.areaForm (outwardEdgeNormal poly ((finRotate m).symm j))
        (outwardEdgeNormal poly j) := by
  set j' := (finRotate m).symm j
  have hrot : finRotate m j' = j := Equiv.apply_symm_apply _ j
  have hpos_area : 0 < stdPlaneOrientation.areaForm (poly.edgeVec j') (poly.edgeVec j) := by
    simpa [hrot] using h.areaForm_edgeVec_pos j'
  have hp1 : 0 < ‖poly.edgeVec j'‖ := norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j')
  have hp2 : 0 < ‖poly.edgeVec j‖ := norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j)
  have hnorm_area : stdPlaneOrientation.areaForm (outwardEdgeNormal poly j')
      (outwardEdgeNormal poly j) =
      stdPlaneOrientation.areaForm (poly.edgeVec j') (poly.edgeVec j) /
        (‖poly.edgeVec j'‖ * ‖poly.edgeVec j‖) := by
    rw [stdPlaneOrientation_areaForm_apply, outwardEdgeNormal_apply_zero,
      outwardEdgeNormal_apply_one, outwardEdgeNormal_apply_zero, outwardEdgeNormal_apply_one,
      stdPlaneOrientation_areaForm_apply]
    field_simp [hp1.ne', hp2.ne']; ring
  have habs := stdPlaneOrientation.abs_areaForm_eq_norm_mul_norm_mul_sin_angle
    (poly.edgeVec j') (poly.edgeVec j)
  rw [abs_of_pos hpos_area, ← exteriorAngle_def] at habs
  rw [hnorm_area, habs]
  field_simp [hp1.ne', hp2.ne']

private lemma sin_exteriorAngle_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    0 < Real.sin (exteriorAngle poly j) := by
  rw [sin_exteriorAngle_eq_areaForm_outwardEdgeNormal h j]
  set j' := (finRotate m).symm j
  have hrot : finRotate m j' = j := Equiv.apply_symm_apply _ j
  have hp1 : 0 < ‖poly.edgeVec j'‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j'))
  have hp2 : 0 < ‖poly.edgeVec j‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j))
  have harea : stdPlaneOrientation.areaForm (outwardEdgeNormal poly j')
      (outwardEdgeNormal poly j) =
      ‖poly.edgeVec j'‖⁻¹ * ‖poly.edgeVec j‖⁻¹ *
        stdPlaneOrientation.areaForm (poly.edgeVec j') (poly.edgeVec j) := by
    rw [stdPlaneOrientation_areaForm_apply, outwardEdgeNormal_apply_zero,
      outwardEdgeNormal_apply_one, outwardEdgeNormal_apply_zero, outwardEdgeNormal_apply_one,
      stdPlaneOrientation_areaForm_apply]; ring
  rw [harea]
  exact mul_pos (mul_pos hp1 hp2) (by simpa [hrot] using h.areaForm_edgeVec_pos j')

/-- Every exterior angle of a strictly positively convex planar polygon is strictly positive. -/
theorem exteriorAngle_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    0 < exteriorAngle poly j :=
  (InnerProductGeometry.angle_nonneg _ _).lt_of_ne' fun h0 ↦ by
    have hs := sin_exteriorAngle_pos h j
    rw [← exteriorAngle_def] at h0; rw [h0, Real.sin_zero] at hs; exact lt_irrefl 0 hs

/-- Every exterior angle of a strictly positively convex planar polygon is strictly less than
`Real.pi`. -/
theorem exteriorAngle_lt_pi {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    exteriorAngle poly j < Real.pi :=
  (InnerProductGeometry.angle_le_pi _ _).lt_of_ne fun hpi ↦ by
    have hs := sin_exteriorAngle_pos h j
    rw [← exteriorAngle_def] at hpi; rw [hpi, Real.sin_pi] at hs; exact lt_irrefl 0 hs

private lemma inner_outwardEdgeNormal_vertex_le {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j r : Fin m) :
    ⟪outwardEdgeNormal poly j, poly r⟫ ≤ ⟪outwardEdgeNormal poly j, poly j⟫ := by
  have hmem := poly.apply_mem_hull ℝ r
  rw [hull_eq_iInter_outwardEdgeNormal h] at hmem
  exact mem_iInter.mp hmem j

private lemma inner_outwardEdgeNormal_finRotate_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (j : Fin m) :
    ⟪outwardEdgeNormal poly j, poly (finRotate m j)⟫ = ⟪outwardEdgeNormal poly j, poly j⟫ := by
  rw [← sub_eq_zero, ← inner_sub_right, ← vsub_eq_sub, ← edgeVec_def,
    inner_outwardEdgeNormal_eq_neg_areaForm, stdPlaneOrientation.areaForm_apply_self, mul_zero]

private lemma inner_outwardEdgeNormal_vertex_lt {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j r : Fin m}
    (hrj : r ≠ j) (hrr : r ≠ finRotate m j) :
    ⟪outwardEdgeNormal poly j, poly r⟫ < ⟪outwardEdgeNormal poly j, poly j⟫ := by
  have hopen := mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane j r hrj hrr)
  have hp : 0 < ‖poly.edgeVec j‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (edgeVec_ne_zero_of_strictlyPosConvex h j))
  rw [← sub_neg, ← inner_sub_right, ← vsub_eq_sub, inner_outwardEdgeNormal_eq_neg_areaForm]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hopen

private lemma outwardEdgeNormal_injective {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    Function.Injective (outwardEdgeNormal poly) := by
  intro j k hjk
  by_contra hne
  by_cases hkr : k = finRotate m j
  · subst hkr
    have hlt := inner_outwardEdgeNormal_vertex_lt h
      (finRotate_finRotate_ne_self_of_three_le h.three_le j)
      (finRotate_ne_self_of_three_le h.three_le _)
    have hge : ⟪outwardEdgeNormal poly (finRotate m j), poly j⟫ ≤
        ⟪outwardEdgeNormal poly (finRotate m j), poly (finRotate m (finRotate m j))⟫ := by
      rw [inner_outwardEdgeNormal_finRotate_eq]; exact inner_outwardEdgeNormal_vertex_le h _ j
    rw [hjk] at hlt; linarith
  · have hlt := inner_outwardEdgeNormal_vertex_lt h (Ne.symm hne) hkr
    have hge := inner_outwardEdgeNormal_vertex_le h k j
    rw [hjk] at hlt; linarith

private lemma not_outwardEdgeNormal_eq_pos_comb {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j k : Fin m} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    outwardEdgeNormal poly j ≠
      a • outwardEdgeNormal poly k + b • outwardEdgeNormal poly (finRotate m k) := by
  intro heq
  set k' := finRotate m k
  have hk_le : ∀ r : Fin m, ⟪outwardEdgeNormal poly k, poly r - poly k'⟫ ≤ 0 := fun r ↦ by
    rw [inner_sub_right, inner_outwardEdgeNormal_finRotate_eq]
    linarith [inner_outwardEdgeNormal_vertex_le h k r]
  have hk'_le : ∀ r : Fin m, ⟪outwardEdgeNormal poly k', poly r - poly k'⟫ ≤ 0 := fun r ↦ by
    rw [inner_sub_right]; linarith [inner_outwardEdgeNormal_vertex_le h k' r]
  have hj_ge : 0 ≤ ⟪outwardEdgeNormal poly j, poly j - poly k'⟫ := by
    rw [inner_sub_right]; linarith [inner_outwardEdgeNormal_vertex_le h j k']
  have hj'_ge : 0 ≤ ⟪outwardEdgeNormal poly j, poly (finRotate m j) - poly k'⟫ := by
    rw [inner_sub_right, inner_outwardEdgeNormal_finRotate_eq]
    linarith [inner_outwardEdgeNormal_vertex_le h j k']
  rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hj_ge hj'_ge
  by_cases hjk' : j = k'
  · have hlt : ⟪outwardEdgeNormal poly k, poly (finRotate m j) - poly k'⟫ < 0 := by
      rw [inner_sub_right, inner_outwardEdgeNormal_finRotate_eq]
      refine sub_neg.mpr (inner_outwardEdgeNormal_vertex_lt h ?_ ?_)
      · rw [hjk']; exact finRotate_finRotate_ne_self_of_three_le h.three_le k
      · rw [hjk']; exact finRotate_ne_self_of_three_le h.three_le k'
    nlinarith [hk'_le (finRotate m j)]
  · have hlt : ⟪outwardEdgeNormal poly k', poly j - poly k'⟫ < 0 := by
      by_cases hjk : j = k
      · rw [inner_sub_right]
        refine sub_neg.mpr (inner_outwardEdgeNormal_vertex_lt h ?_ ?_)
        · rw [hjk]; exact (finRotate_ne_self_of_three_le h.three_le k).symm
        · rw [hjk]; exact (finRotate_finRotate_ne_self_of_three_le h.three_le k).symm
      · by_cases hj_k'' : j = finRotate m k'
        · have hlt_k : ⟪outwardEdgeNormal poly k, poly j - poly k'⟫ < 0 := by
            rw [inner_sub_right, inner_outwardEdgeNormal_finRotate_eq]
            exact sub_neg.mpr (inner_outwardEdgeNormal_vertex_lt h hjk hjk')
          nlinarith [hk'_le j]
        · rw [inner_sub_right]
          exact sub_neg.mpr (inner_outwardEdgeNormal_vertex_lt h hjk' hj_k'')
    nlinarith [hk_le j]

private lemma exteriorAngle_eq_ccwAngle_outwardEdgeNormal
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin m) :
    exteriorAngle poly j =
      Polygon.ccwAngle (toC (outwardEdgeNormal poly ((finRotate m).symm j)))
        (toC (outwardEdgeNormal poly j)) := by
  have hu1 : outwardEdgeNormal poly ((finRotate m).symm j) ≠ 0 := fun h0 ↦ by
    have h1 := norm_outwardEdgeNormal h ((finRotate m).symm j)
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hu2 : outwardEdgeNormal poly j ≠ 0 := fun h0 ↦ by
    have h1 := norm_outwardEdgeNormal h j
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have harea : 0 ≤ stdPlaneOrientation.areaForm
      (outwardEdgeNormal poly ((finRotate m).symm j)) (outwardEdgeNormal poly j) := by
    rw [← sin_exteriorAngle_eq_areaForm_outwardEdgeNormal h j]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (exteriorAngle_pos h j).le (exteriorAngle_lt_pi h j).le
  rw [ccwAngle_eq_angle_of_areaForm_nonneg hu1 hu2 harea,
    exteriorAngle_eq_angle_outwardEdgeNormal h]

private lemma ccwAngle_outwardEdgeNormal_step {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (i₀ k : Fin m)
    (hk' : finRotate m k ≠ i₀) :
    Polygon.ccwAngle (toC (outwardEdgeNormal poly i₀))
        (toC (outwardEdgeNormal poly (finRotate m k))) =
      Polygon.ccwAngle (toC (outwardEdgeNormal poly i₀)) (toC (outwardEdgeNormal poly k)) +
        exteriorAngle poly (finRotate m k) := by
  set u := outwardEdgeNormal poly
  have hc_ne : ∀ r : Fin m, toC (u r) ≠ 0 := fun r ↦
    toC_ne_zero_of_norm (norm_outwardEdgeNormal h r)
  have hstep_ccw : Polygon.ccwAngle (toC (u k)) (toC (u (finRotate m k))) =
      exteriorAngle poly (finRotate m k) := by
    have h1 := exteriorAngle_eq_ccwAngle_outwardEdgeNormal h (finRotate m k)
    rw [Equiv.symm_apply_apply] at h1; exact h1.symm
  by_cases hk0 : k = i₀
  · subst hk0; rw [Polygon.ccwAngle_self, zero_add, hstep_ccw]
  · have hθk_pos : 0 < Polygon.ccwAngle (toC (u i₀)) (toC (u k)) :=
      (Polygon.ccwAngle_nonneg _ _).lt_of_ne' fun h0 ↦ hk0 (outwardEdgeNormal_injective h
        (eq_of_ccwAngle_eq_zero_unit (norm_outwardEdgeNormal h i₀)
          (norm_outwardEdgeNormal h k) h0))
    by_cases hle : Polygon.ccwAngle (toC (u i₀)) (toC (u k)) ≤
        Polygon.ccwAngle (toC (u i₀)) (toC (u (finRotate m k)))
    · have hadd := Polygon.ccwAngle_add_ccwAngle (hc_ne i₀) (hc_ne (finRotate m k)) (hc_ne k) hle
      linarith [hstep_ccw]
    · exfalso
      have hgt := not_le.mp hle
      have hadd := Polygon.ccwAngle_add_ccwAngle (hc_ne i₀) (hc_ne k)
        (hc_ne (finRotate m k)) hgt.le
      have hsymm1 := Polygon.ccwAngle_add_symm (hc_ne k) (hc_ne (finRotate m k))
        (by rw [hstep_ccw]; exact (exteriorAngle_pos h _).ne')
      have hsymm0 := Polygon.ccwAngle_add_symm (hc_ne i₀) (hc_ne k) hθk_pos.ne'
      have hθk'_pos : 0 < Polygon.ccwAngle (toC (u i₀)) (toC (u (finRotate m k))) :=
        (Polygon.ccwAngle_nonneg _ _).lt_of_ne' fun h0 ↦ hk' (outwardEdgeNormal_injective h
          (eq_of_ccwAngle_eq_zero_unit (norm_outwardEdgeNormal h i₀)
            (norm_outwardEdgeNormal h (finRotate m k)) h0))
      have hki0_pos : 0 < Polygon.ccwAngle (toC (u k)) (toC (u i₀)) := by
        linarith [Polygon.ccwAngle_lt_two_pi (toC (u i₀)) (toC (u k))]
      have hki0_lt : Polygon.ccwAngle (toC (u k)) (toC (u i₀)) <
          Polygon.ccwAngle (toC (u k)) (toC (u (finRotate m k))) := by linarith
      obtain ⟨a, b, ha, hb, hcomb⟩ := exists_pos_comb_of_ccwAngle_lt
        (norm_outwardEdgeNormal h k) (norm_outwardEdgeNormal h (finRotate m k))
        (norm_outwardEdgeNormal h i₀)
        (by rw [hstep_ccw]; exact exteriorAngle_lt_pi h _) hki0_pos hki0_lt
      exact not_outwardEdgeNormal_eq_pos_comb h ha hb hcomb

private lemma ccwAngle_outwardEdgeNormal_wrap {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (i₀ : Fin m) :
    Polygon.ccwAngle (toC (outwardEdgeNormal poly i₀))
        (toC (outwardEdgeNormal poly ((finRotate m).symm i₀))) +
      exteriorAngle poly i₀ = 2 * Real.pi := by
  set u := outwardEdgeNormal poly
  set k := (finRotate m).symm i₀
  have hc_ne : ∀ r : Fin m, toC (u r) ≠ 0 := fun r ↦
    toC_ne_zero_of_norm (norm_outwardEdgeNormal h r)
  have hk_ne : k ≠ i₀ := fun heq ↦ by
    have h1 := congrArg (finRotate m) heq
    rw [Equiv.apply_symm_apply] at h1
    exact finRotate_ne_self_of_three_le h.three_le i₀ h1.symm
  have hθ_ne : Polygon.ccwAngle (toC (u i₀)) (toC (u k)) ≠ 0 := fun h0 ↦ hk_ne <|
    outwardEdgeNormal_injective h
      (eq_of_ccwAngle_eq_zero_unit (norm_outwardEdgeNormal h i₀) (norm_outwardEdgeNormal h k) h0)
  rw [exteriorAngle_eq_ccwAngle_outwardEdgeNormal h i₀]
  exact Polygon.ccwAngle_add_symm (hc_ne i₀) (hc_ne k) hθ_ne

/-- The sum of the exterior angles of any strictly positively convex planar $m$-gon equals
$2\pi$. -/
theorem sum_exteriorAngle {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ∑ j : Fin m, exteriorAngle poly j = 2 * Real.pi := by
  classical
  have hm3 : 3 ≤ m := h.three_le
  let i₀ : Fin m := ⟨0, by omega⟩
  let θ : Fin m → ℝ := fun k ↦
    Polygon.ccwAngle (toC (outwardEdgeNormal poly i₀)) (toC (outwardEdgeNormal poly k))
  have hθ0 : θ i₀ = 0 := Polygon.ccwAngle_self _
  have hterm : ∀ k : Fin m,
      exteriorAngle poly (finRotate m k) =
        (θ (finRotate m k) - θ k) + if finRotate m k = i₀ then 2 * Real.pi else 0 := fun k ↦ by
    split_ifs with hk
    · rw [hk, hθ0]
      have hk_eq : k = (finRotate m).symm i₀ := (finRotate m).eq_symm_apply.mpr hk
      subst hk_eq; linarith [ccwAngle_outwardEdgeNormal_wrap h i₀]
    · rw [add_zero]; linarith [ccwAngle_outwardEdgeNormal_step h i₀ k hk]
  rw [← Equiv.sum_comp (finRotate m) (exteriorAngle poly)]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate m) θ, sub_self, zero_add]
  have hite : ∑ k : Fin m, (if finRotate m k = i₀ then 2 * Real.pi else 0) =
      ∑ j : Fin m, (if j = i₀ then 2 * Real.pi else 0) :=
    Equiv.sum_comp (finRotate m) (fun j ↦ if j = i₀ then 2 * Real.pi else 0)
  rw [hite, Finset.sum_ite_eq' Finset.univ i₀]; simp

/-- At every vertex `j` of a planar polygon, the unoriented interior angle between
`poly ((finRotate m).symm j) - poly j` and `poly (finRotate m j) - poly j` equals
`Real.pi - exteriorAngle poly j`. -/
theorem interiorAngle_eq_pi_sub_exteriorAngle
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (j : Fin m) :
    InnerProductGeometry.angle
        (poly ((finRotate m).symm j) - poly j) (poly (finRotate m j) - poly j) =
      Real.pi - exteriorAngle poly j := by
  have hin : poly ((finRotate m).symm j) - poly j = -poly.edgeVec ((finRotate m).symm j) := by
    rw [edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub, neg_sub]
  have hout : poly (finRotate m j) - poly j = poly.edgeVec j := by
    rw [edgeVec_def, vsub_eq_sub]
  rw [hin, hout, InnerProductGeometry.angle_neg_left, exteriorAngle_def]

/-- For a strictly positively convex planar $m$-gon, the sum of the supplementary interior angles
`Real.pi - exteriorAngle poly j` over all $m$ vertices equals `(m - 2) * Real.pi`. -/
theorem sum_pi_sub_exteriorAngle {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ∑ j : Fin m, (Real.pi - exteriorAngle poly j) = ((m : ℝ) - 2) * Real.pi := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    sum_exteriorAngle h]; ring

/-- If the incoming and outgoing outward unit normals at vertex `j` of a strictly positively
convex planar polygon are orthogonal, then `exteriorAngle poly j = Real.pi / 2`. -/
theorem exteriorAngle_eq_pi_div_two_of_inner_outwardEdgeNormal_eq_zero
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j : Fin m}
    (h0 : ⟪outwardEdgeNormal poly ((finRotate m).symm j), outwardEdgeNormal poly j⟫ = 0) :
    exteriorAngle poly j = Real.pi / 2 := by
  rw [exteriorAngle_eq_angle_outwardEdgeNormal h j]
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp h0

/-- At a simple wall transition between two strictly positively convex planar polygons sharing a
wall outward normal `u_w` and opposite interior bisector normals `u` and `-u`, so that `poly₁`
has consecutive normals `(u_w, u)` at `j₁` and `poly₂` has consecutive normals `(-u, u_w)` at `j₂`,
their exterior angles at `j₁` and `j₂` sum to `Real.pi`. -/
theorem exteriorAngle_add_eq_pi_of_outwardEdgeNormal {m₁ m₂ : ℕ}
    {poly₁ : Polygon (EuclideanSpace ℝ (Fin 2)) m₁}
    {poly₂ : Polygon (EuclideanSpace ℝ (Fin 2)) m₂}
    (h₁ : poly₁.IsStrictlyPosConvex stdPlaneOrientation)
    (h₂ : poly₂.IsStrictlyPosConvex stdPlaneOrientation)
    {j₁ : Fin m₁} {j₂ : Fin m₂} {u_w u : EuclideanSpace ℝ (Fin 2)}
    (h1_in : outwardEdgeNormal poly₁ ((finRotate m₁).symm j₁) = u_w)
    (h1_out : outwardEdgeNormal poly₁ j₁ = u)
    (h2_in : outwardEdgeNormal poly₂ ((finRotate m₂).symm j₂) = -u)
    (h2_out : outwardEdgeNormal poly₂ j₂ = u_w) :
    exteriorAngle poly₁ j₁ + exteriorAngle poly₂ j₂ = Real.pi := by
  rw [exteriorAngle_eq_angle_outwardEdgeNormal h₁ j₁,
    exteriorAngle_eq_angle_outwardEdgeNormal h₂ j₂, h1_in, h1_out, h2_in, h2_out,
    InnerProductGeometry.angle_comm (-u) u_w, InnerProductGeometry.angle_neg_right]
  ring

/-- The set of extreme points of `poly.hull ℝ` for a strictly positively convex planar $m$-gon has
exact `Set.ncard` equal to `m`. -/
theorem ncard_extremePoints_hull
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ((poly.hull ℝ).extremePoints ℝ).ncard = m := by
  rw [h.extremePoints_hull, vertexSet_def, Set.ncard_range_of_injective h.injective, Nat.card_fin]

end NormalsAndAngles

/-! ### Section 2: Containing-Polygon Area Inequality -/

section ContainingPolygonInequality

variable {m : ℕ}

private lemma finRotate_iterate_val {q : ℕ} (n : ℕ) (x : Fin (q + 3)) :
    ((finRotate (q + 3))^[n] x).val = (x.val + n) % (q + 3) := by
  have : NeZero (q + 3) := ⟨by omega⟩
  induction n with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', finRotate_apply]
    change ((finRotate (q + 3))^[n] x + 1).val = _
    rw [Fin.val_add, ih, Fin.val_one, Nat.mod_add_mod, Nat.add_assoc]

private lemma ccwAngle_gt_exteriorAngle_of_ne {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j k : Fin m}
    (hkj' : k ≠ (finRotate m).symm j) (hkj : k ≠ j) :
    exteriorAngle poly j <
      Polygon.ccwAngle (toC (outwardEdgeNormal poly ((finRotate m).symm j)))
        (toC (outwardEdgeNormal poly k)) := by
  set j' := (finRotate m).symm j
  have hrot_j' : finRotate m j' = j := Equiv.apply_symm_apply _ j
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 3 := ⟨m - 3, (Nat.sub_add_cancel h.three_le).symm⟩
  let φ : Fin (q + 3) → ℝ := fun r ↦
    Polygon.ccwAngle (toC (outwardEdgeNormal poly j'))
      (toC (outwardEdgeNormal poly ((finRotate (q + 3))^[r.val] j')))
  have hiter_inj :
      Function.Injective (fun r : Fin (q + 3) ↦ (finRotate (q + 3))^[r.val] j') := by
    intro r₁ r₂ heq
    wlog hlt : r₁.val ≤ r₂.val generalizing r₁ r₂
    · exact (this heq.symm (le_of_not_ge hlt)).symm
    by_contra hne
    have hlt' : r₁.val < r₂.val := lt_of_le_of_ne hlt (Fin.val_ne_of_ne hne)
    set d := r₂.val - r₁.val
    have h1 : (finRotate (q + 3))^[d] ((finRotate (q + 3))^[r₁.val] j') =
        (finRotate (q + 3))^[r₁.val] j' := by
      rw [← Function.iterate_add_apply, show d + r₁.val = r₂.val by omega]; exact heq.symm
    have hv := congrArg Fin.val h1; rw [finRotate_iterate_val] at hv
    set s := ((finRotate (q + 3))^[r₁.val] j').val
    have hs_lt : s < q + 3 := ((finRotate (q + 3))^[r₁.val] j').isLt
    rcases lt_or_ge (s + d) (q + 3) with hsmall | hbig
    · rw [Nat.mod_eq_of_lt hsmall] at hv; omega
    · rw [Nat.mod_eq_sub_mod hbig, Nat.mod_eq_of_lt (by omega)] at hv; omega
  obtain ⟨r, hr_eq⟩ := (Finite.injective_iff_surjective.mp hiter_inj) k
  have hr0 : r.val ≠ 0 := fun h0 ↦ hkj' (by
    dsimp only at hr_eq; rw [h0, Function.iterate_zero_apply] at hr_eq; exact hr_eq.symm)
  have hr1 : r.val ≠ 1 := fun h1 ↦ hkj (by
    dsimp only at hr_eq; rw [h1, Function.iterate_one, hrot_j'] at hr_eq; exact hr_eq.symm)
  have hstep_lt : ∀ (s : ℕ) (hs : s + 1 < q + 3), φ ⟨s, by omega⟩ < φ ⟨s + 1, hs⟩ := by
    intro s hs
    have hsucc : (finRotate (q + 3))^[s + 1] j' =
        finRotate (q + 3) ((finRotate (q + 3))^[s] j') := Function.iterate_succ_apply' _ _ _
    have hne_i0 : finRotate (q + 3) ((finRotate (q + 3))^[s] j') ≠ j' := fun heq ↦ by
      rw [← hsucc] at heq
      have hinj := hiter_inj (by simpa using heq :
        (fun r : Fin (q + 3) ↦ (finRotate (q + 3))^[r.val] j') ⟨s + 1, hs⟩ =
        (fun r : Fin (q + 3) ↦ (finRotate (q + 3))^[r.val] j') ⟨0, by omega⟩)
      simp [Fin.ext_iff] at hinj
    change Polygon.ccwAngle (toC (outwardEdgeNormal poly j'))
        (toC (outwardEdgeNormal poly ((finRotate (q + 3))^[s] j'))) <
      Polygon.ccwAngle (toC (outwardEdgeNormal poly j'))
        (toC (outwardEdgeNormal poly ((finRotate (q + 3))^[s + 1] j')))
    rw [hsucc, ccwAngle_outwardEdgeNormal_step h j' _ hne_i0]
    linarith [exteriorAngle_pos h (finRotate (q + 3) ((finRotate (q + 3))^[s] j'))]
  have hmono : ∀ (d : ℕ) (hd : 1 + d < q + 3), d ≠ 0 → φ ⟨1, by omega⟩ < φ ⟨1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _ h0; exact (h0 rfl).elim
    | succ d ih =>
      intro hd _
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa using hstep_lt 1 hd
      · exact (ih (by omega) hd0).trans (by simpa [Nat.add_assoc] using hstep_lt (1 + d) hd)
  have hφ1 : φ ⟨1, by omega⟩ = exteriorAngle poly j := by
    change Polygon.ccwAngle (toC (outwardEdgeNormal poly j'))
      (toC (outwardEdgeNormal poly ((finRotate (q + 3))^[1] j'))) = _
    rw [Function.iterate_one, hrot_j', exteriorAngle_eq_ccwAngle_outwardEdgeNormal h j]
  have hr_split : r = ⟨1 + (r.val - 1), by have := r.isLt; omega⟩ := by ext; dsimp; omega
  have hlt_φ := hmono (r.val - 1) (by have := r.isLt; omega) (by omega)
  rw [← hr_split, hφ1] at hlt_φ
  simpa [φ, hr_eq] using hlt_φ

private lemma unit_tangent_offset_right {u v : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hv : ‖v‖ = 1) (hcos : ⟪u, v⟫ = Real.cos β)
    (hsin : stdPlaneOrientation.areaForm u v = Real.sin β) (hβ0 : 0 < β) (hβpi : β < Real.pi) :
    (1 + ⟪u, v⟫)⁻¹ • (u + v) - v =
      -Real.tan (β / 2) • stdPlaneOrientation.rightAngleRotation v := by
  have hhalf : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h1cos : 1 + ⟪u, v⟫ = 2 * Real.cos (β / 2) ^ 2 := by
    rw [hcos]
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul]
    ring
  have hden : 1 + ⟪u, v⟫ ≠ 0 := by rw [h1cos]; positivity
  have htan : stdPlaneOrientation.areaForm u v / (1 + ⟪u, v⟫) = Real.tan (β / 2) := by
    rw [hsin, h1cos, Real.tan_eq_sin_div_cos]
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
    field_simp [hhalf.ne']
  have hdecomp : u - ⟪u, v⟫ • v =
      -stdPlaneOrientation.areaForm u v • stdPlaneOrientation.rightAngleRotation v := by
    have h := ortho_decomp_unit (u := v) (w := u) hv
    rw [real_inner_comm, stdPlaneOrientation.areaForm_swap v u] at h
    nth_rw 1 [h]; rw [add_sub_cancel_left, neg_smul]
  have halg : (1 + ⟪u, v⟫)⁻¹ • (u + v) - v = (1 + ⟪u, v⟫)⁻¹ • (u - ⟪u, v⟫ • v) := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hden]; ring
  rw [halg, hdecomp, neg_smul, smul_neg, smul_smul, ← div_eq_inv_mul, htan, neg_smul]

private lemma unit_tangent_offset_left {u v : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hu : ‖u‖ = 1) (hcos : ⟪u, v⟫ = Real.cos β)
    (hsin : stdPlaneOrientation.areaForm u v = Real.sin β) (hβ0 : 0 < β) (hβpi : β < Real.pi) :
    (1 + ⟪u, v⟫)⁻¹ • (u + v) - u =
      Real.tan (β / 2) • stdPlaneOrientation.rightAngleRotation u := by
  have hhalf : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h1cos : 1 + ⟪u, v⟫ = 2 * Real.cos (β / 2) ^ 2 := by
    rw [hcos]
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul]
    ring
  have hden : 1 + ⟪u, v⟫ ≠ 0 := by rw [h1cos]; positivity
  have htan : stdPlaneOrientation.areaForm u v / (1 + ⟪u, v⟫) = Real.tan (β / 2) := by
    rw [hsin, h1cos, Real.tan_eq_sin_div_cos]
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
    field_simp [hhalf.ne']
  have hdecomp : v - ⟪u, v⟫ • u =
      stdPlaneOrientation.areaForm u v • stdPlaneOrientation.rightAngleRotation u := by
    nth_rw 1 [ortho_decomp_unit (u := u) (w := v) hu]; rw [add_sub_cancel_left]
  have halg : (1 + ⟪u, v⟫)⁻¹ • (u + v) - u = (1 + ⟪u, v⟫)⁻¹ • (v - ⟪u, v⟫ • u) := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hden]; ring
  rw [halg, hdecomp, smul_smul, ← div_eq_inv_mul, htan]

/-- **Containing-polygon area inequality**: if `poly : Polygon (EuclideanSpace ℝ (Fin 2)) m` is
strictly positively convex under `stdPlaneOrientation` and `poly.hull ℝ` contains a closed disk
`Metric.closedBall z₀ r` of positive radius `0 < r`, then
`r ^ 2 * ∑ j : Fin m, Real.tan (exteriorAngle poly j / 2) ≤ volume.real (poly.hull ℝ)`. -/
theorem mul_sum_tan_half_exteriorAngle_le_volume_real_hull
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ poly.hull ℝ) :
    r ^ 2 * ∑ j : Fin m, Real.tan (exteriorAngle poly j / 2) ≤
      MeasureTheory.volume.real (poly.hull ℝ) := by
  set u := outwardEdgeNormal poly
  set β := exteriorAngle poly
  have hr_le_d : ∀ k : Fin m, r ≤ ⟪u k, poly k - z₀⟫ := fun k ↦ by
    have hmem_ball : z₀ + r • u k ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, norm_outwardEdgeNormal h k, mul_one]
    have hmem_hull := hball hmem_ball; rw [hull_eq_iInter_outwardEdgeNormal h] at hmem_hull
    have hk := mem_iInter.mp hmem_hull k
    rw [mem_ofPred_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_outwardEdgeNormal h k, one_pow, mul_one] at hk
    rw [inner_sub_right]; linarith
  let w : Polygon (EuclideanSpace ℝ (Fin 2)) m :=
    ⟨fun j ↦ z₀ + (r / (1 + ⟪u ((finRotate m).symm j), u j⟫)) •
      (u ((finRotate m).symm j) + u j)⟩
  have hw_apply : ∀ j : Fin m, w j - z₀ =
      (r / (1 + ⟪u ((finRotate m).symm j), u j⟫)) • (u ((finRotate m).symm j) + u j) :=
    fun j ↦ add_sub_cancel_left _ _
  have hcos_half_pos : ∀ j : Fin m, 0 < Real.cos (β j / 2) := fun j ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [exteriorAngle_pos h j, Real.pi_pos],
      by linarith [exteriorAngle_lt_pi h j]⟩
  have h1cos_eq : ∀ j : Fin m,
      1 + ⟪u ((finRotate m).symm j), u j⟫ = 2 * Real.cos (β j / 2) ^ 2 := fun j ↦ by
    have hcos_eq : ⟪u ((finRotate m).symm j), u j⟫ = Real.cos (β j) :=
      (cos_exteriorAngle_eq_inner_outwardEdgeNormal h j).symm
    rw [hcos_eq]
    calc 1 + Real.cos (β j) = 1 + Real.cos (2 * (β j / 2)) := by ring_nf
      _ = 2 * Real.cos (β j / 2) ^ 2 := by rw [Real.cos_two_mul]; ring
  have h1cos_ne : ∀ j : Fin m, 1 + ⟪u ((finRotate m).symm j), u j⟫ ≠ 0 := fun j ↦ by
    rw [h1cos_eq j]; have hcp := hcos_half_pos j; positivity
  have hw_inner_eq_left : ∀ j : Fin m, ⟪u ((finRotate m).symm j), w j - z₀⟫ = r := fun j ↦ by
    set j' := (finRotate m).symm j
    rw [hw_apply, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_outwardEdgeNormal h j', one_pow]
    exact div_mul_cancel₀ r (h1cos_ne j)
  have hw_inner_eq_self : ∀ j : Fin m, ⟪u j, w j - z₀⟫ = r := fun j ↦ by
    set j' := (finRotate m).symm j
    rw [hw_apply, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_outwardEdgeNormal h j, one_pow]
    have hcomm : ⟪u j, u j'⟫ + 1 = 1 + ⟪u j', u j⟫ := by rw [real_inner_comm]; ring
    change r / (1 + ⟪u j', u j⟫) * (⟪u j, u j'⟫ + 1) = r
    rw [hcomm]
    exact div_mul_cancel₀ r (h1cos_ne j)
  have hw_inner_lt : ∀ j k : Fin m, k ≠ (finRotate m).symm j → k ≠ j →
      ⟪u k, w j - z₀⟫ < r := fun j k hkj' hkj ↦ by
    set j' := (finRotate m).symm j; set φk := Polygon.ccwAngle (toC (u j')) (toC (u k))
    have hβ_lt_φ : β j < φk := ccwAngle_gt_exteriorAngle_of_ne h hkj' hkj
    have hφ_lt_two_pi : φk < 2 * Real.pi := Polygon.ccwAngle_lt_two_pi _ _
    have hhalf := hcos_half_pos j
    have hkj'_in : ⟪u k, u j'⟫ = Real.cos φk := by
      rw [real_inner_comm, inner_unit_eq_cos_ccwAngle
        (norm_outwardEdgeNormal h j') (norm_outwardEdgeNormal h k)]
    have hkj_in : ⟪u k, u j⟫ = Real.cos (φk - β j) := by
      rw [inner_unit_eq_cos_sub_ccwAngle (norm_outwardEdgeNormal h j')
        (norm_outwardEdgeNormal h k) (norm_outwardEdgeNormal h j),
        ← exteriorAngle_eq_ccwAngle_outwardEdgeNormal h j]
    have hsum_cos : Real.cos φk + Real.cos (φk - β j) =
        2 * Real.cos (φk - β j / 2) * Real.cos (β j / 2) := by
      have h1 := Real.cos_add (φk - β j / 2) (β j / 2)
      have h2 := Real.cos_sub (φk - β j / 2) (β j / 2)
      rw [show φk - β j / 2 + β j / 2 = φk by ring] at h1
      rw [show φk - β j / 2 - β j / 2 = φk - β j by ring] at h2; linarith
    have hval : ⟪u k, w j - z₀⟫ = r * (Real.cos (φk - β j / 2) / Real.cos (β j / 2)) := by
      rw [hw_apply, inner_smul_right, inner_add_right, hkj'_in, hkj_in, hsum_cos, h1cos_eq j]
      field_simp [hhalf.ne']
    have hcos_lt : Real.cos (φk - β j / 2) < Real.cos (β j / 2) :=
      cos_lt_cos_of_mem_Ioo_two_pi (by linarith [exteriorAngle_pos h j])
        (by linarith [exteriorAngle_lt_pi h j]) (by linarith) (by linarith)
    rw [hval]; nlinarith [(div_lt_one hhalf).mpr hcos_lt]
  have hw_inner_le : ∀ j k : Fin m, ⟪u k, w j - z₀⟫ ≤ r := fun j k ↦ by
    by_cases hkj' : k = (finRotate m).symm j
    · rw [hkj', hw_inner_eq_left]
    · by_cases hkj : k = j
      · rw [hkj, hw_inner_eq_self]
      · exact (hw_inner_lt j k hkj' hkj).le
  have hhull_sub : w.hull ℝ ⊆ poly.hull ℝ := by
    rw [hull_def]; refine convexHull_min ?_ (poly.convex_hull ℝ)
    rintro _ ⟨j, rfl⟩; rw [hull_eq_iInter_outwardEdgeNormal h]
    refine mem_iInter.mpr fun k ↦ mem_ofPred_eq.mpr ?_
    have h1 := hw_inner_le j k; have h2 := hr_le_d k; rw [inner_sub_right] at h1 h2; linarith
  have htan_pos : ∀ j : Fin m, 0 < Real.tan (β j / 2) := fun j ↦
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [exteriorAngle_pos h j])
      (by linarith [exteriorAngle_lt_pi h j])
  have hw_edgeVec : ∀ k : Fin m, w.edgeVec k =
      (r * (Real.tan (β k / 2) + Real.tan (β (finRotate m k) / 2))) •
        stdPlaneOrientation.rightAngleRotation (u k) := fun k ↦ by
    set k_next := finRotate m k
    have hsym_next : (finRotate m).symm k_next = k := Equiv.symm_apply_apply _ k
    have hoff_k : w k - z₀ - r • u k =
        -(r * Real.tan (β k / 2)) • stdPlaneOrientation.rightAngleRotation (u k) := by
      have h1 := congrArg (r • ·) (unit_tangent_offset_right
        (norm_outwardEdgeNormal h k) (cos_exteriorAngle_eq_inner_outwardEdgeNormal h k).symm
        (sin_exteriorAngle_eq_areaForm_outwardEdgeNormal h k).symm
        (exteriorAngle_pos h k) (exteriorAngle_lt_pi h k))
      rw [smul_sub, smul_smul, ← div_eq_mul_inv, ← hw_apply k, neg_smul, smul_neg, smul_smul]
        at h1
      simpa [neg_smul, β] using h1
    have hoff_next : w k_next - z₀ - r • u k =
        (r * Real.tan (β k_next / 2)) • stdPlaneOrientation.rightAngleRotation (u k) := by
      have hcos_n : ⟪u k, u k_next⟫ = Real.cos (β k_next) := by
        have hce := (cos_exteriorAngle_eq_inner_outwardEdgeNormal h k_next).symm
        rwa [hsym_next] at hce
      have hsin_n : stdPlaneOrientation.areaForm (u k) (u k_next) = Real.sin (β k_next) := by
        have hse := (sin_exteriorAngle_eq_areaForm_outwardEdgeNormal h k_next).symm
        rwa [hsym_next] at hse
      have h1 := congrArg (r • ·) (unit_tangent_offset_left (norm_outwardEdgeNormal h k)
        hcos_n hsin_n (exteriorAngle_pos h k_next) (exteriorAngle_lt_pi h k_next))
      rw [smul_sub, smul_smul, ← div_eq_mul_inv, smul_smul] at h1
      have hw_n : w k_next - z₀ = (r / (1 + ⟪u k, u k_next⟫)) • (u k + u k_next) := by
        have hwn := hw_apply k_next; rwa [hsym_next] at hwn
      rwa [← hw_n] at h1
    have hdiff : w.edgeVec k = (w k_next - z₀ - r • u k) - (w k - z₀ - r • u k) := by
      rw [edgeVec_def, vsub_eq_sub]; abel
    rw [hdiff, hoff_next, hoff_k, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
  have hw_strict : w.IsStrictlyPosConvex stdPlaneOrientation := by
    refine ⟨h.three_le, fun k l hlk hlr ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, hw_edgeVec k, map_smul, LinearMap.smul_apply, smul_eq_mul,
      vsub_eq_sub, areaForm_rightAngleRotation_left]
    have hLk : 0 < r * (Real.tan (β k / 2) + Real.tan (β (finRotate m k) / 2)) :=
      mul_pos hr (add_pos (htan_pos k) (htan_pos _))
    have hkl' : k ≠ (finRotate m).symm l := fun heq ↦ hlr ((finRotate m).eq_symm_apply.mp heq).symm
    have heq_in : -⟪u k, w l - w k⟫ = ⟪u k, w k - z₀⟫ - ⟪u k, w l - z₀⟫ := by
      rw [show w l - w k = (w l - z₀) - (w k - z₀) by abel, inner_sub_right]; ring
    rw [heq_in, hw_inner_eq_self k]
    exact mul_pos hLk (sub_pos.mpr (hw_inner_lt l k hkl' hlk.symm))
  have hw_area : w.signedArea stdPlaneOrientation = r ^ 2 * ∑ j : Fin m, Real.tan (β j / 2) := by
    rw [w.signedArea_eq_sum_vsub_edge stdPlaneOrientation z₀]
    have hterm : ∀ k : Fin m,
        stdPlaneOrientation.areaForm (w k -ᵥ z₀) (w (finRotate m k) -ᵥ w k) =
          r ^ 2 * (Real.tan (β k / 2) + Real.tan (β (finRotate m k) / 2)) := fun k ↦ by
      change stdPlaneOrientation.areaForm (w k - z₀) (w.edgeVec k) = _
      rw [hw_edgeVec k, map_smul, smul_eq_mul, areaForm_rightAngleRotation_right,
        real_inner_comm, hw_inner_eq_self k]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
      Equiv.sum_comp (finRotate m) (fun j ↦ Real.tan (β j / 2))]; ring
  calc r ^ 2 * ∑ j : Fin m, Real.tan (β j / 2) = w.signedArea stdPlaneOrientation := hw_area.symm
    _ = volume.real (w.hull ℝ) := hw_strict.measureReal_hull_eq_signedArea.symm
    _ ≤ volume.real (poly.hull ℝ) :=
      measureReal_mono hhull_sub poly.isCompact_hull.measure_lt_top.ne

end ContainingPolygonInequality


/-! ### Section 3: Half-Plane Intersection Polygonization -/


private lemma exists_inner_pos_of_card_le_two {N : ℕ} {S : Finset (Fin N)}
    (hm : S.card < 3) {u : Fin N → P2} (hu : ∀ t ∈ S, ‖u t‖ = 1)
    (hpos : ∀ v : P2, ‖v‖ = 1 → ∃ t ∈ S, 0 < ⟪u t, v⟫) : False := by
  interval_cases hc : S.card
  · have hS : S = ∅ := Finset.card_eq_zero.mp hc
    obtain ⟨t, ht, _⟩ := hpos !₂[1, 0] (by
      have hsq := norm_sq_p2 (!₂[1, 0] : P2)
      have h0 : (!₂[1, 0] : P2) 0 = 1 := rfl; have h1 : (!₂[1, 0] : P2) 1 = 0 := rfl
      rw [h0, h1] at hsq; nlinarith [norm_nonneg (!₂[1, 0] : P2)])
    simp [hS] at ht
  · obtain ⟨t₀, hS⟩ := Finset.card_eq_one.mp hc
    have ht₀ : t₀ ∈ S := hS ▸ Finset.mem_singleton_self t₀
    obtain ⟨t, ht, hp⟩ := hpos (-u t₀) (by rw [norm_neg, hu t₀ ht₀])
    rw [hS, Finset.mem_singleton] at ht; rw [ht] at hp
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hu t₀ ht₀] at hp; linarith
  · obtain ⟨t₀, t₁, _, hS⟩ := Finset.card_eq_two.mp hc
    have ht₀ : t₀ ∈ S := hS ▸ Finset.mem_insert_self _ _
    have ht₁ : t₁ ∈ S := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    by_cases hsum : u t₀ + u t₁ = 0
    · let v : P2 := stdPlaneOrientation.rightAngleRotation (u t₀)
      obtain ⟨t, ht, hp⟩ := hpos v (by rw [LinearIsometryEquiv.norm_map, hu t₀ ht₀])
      have ht₁_eq : u t₁ = -u t₀ := eq_neg_of_add_eq_zero_right hsum
      have h0 : ⟪u t₀, v⟫ = 0 := by
        dsimp [v]; rw [stdPlaneOrientation.inner_rightAngleRotation_right,
          stdPlaneOrientation.areaForm_apply_self, neg_zero]
      have h1 : ⟪u t₁, v⟫ = 0 := by rw [ht₁_eq, inner_neg_left, h0, neg_zero]
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht_eq | ht_eq <;> rw [ht_eq] at hp <;> linarith
    · let w := u t₀ + u t₁; have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hsum
      let v : P2 := -‖w‖⁻¹ • w
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]; rw [neg_smul, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      obtain ⟨t, ht, hp⟩ := hpos v hv_norm
      have hin_le : |⟪u t₀, u t₁⟫| ≤ 1 :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [hu t₀ ht₀, hu t₁ ht₁, mul_one])
      have h1_nn : 0 ≤ 1 + ⟪u t₀, u t₁⟫ := by linarith [(abs_le.mp hin_le).1]
      have h0 : ⟪u t₀, v⟫ ≤ 0 := by
        dsimp only [v]; rw [neg_smul, inner_neg_right, real_inner_smul_right, neg_nonpos]
        dsimp [w]; rw [inner_add_right, real_inner_self_eq_norm_sq, hu t₀ ht₀, one_pow]
        exact mul_nonneg (inv_nonneg.mpr hwn.le) h1_nn
      have h1 : ⟪u t₁, v⟫ ≤ 0 := by
        dsimp only [v]; rw [neg_smul, inner_neg_right, real_inner_smul_right, neg_nonpos]
        dsimp [w]; rw [inner_add_right, real_inner_self_eq_norm_sq, hu t₁ ht₁, one_pow]
        exact mul_nonneg (inv_nonneg.mpr hwn.le) (by linarith [real_inner_comm (u t₀) (u t₁)])
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht_eq | ht_eq <;> rw [ht_eq] at hp <;> linarith

private lemma step_min_of_strictMono_ccwAngle {m : ℕ} (hm : 3 ≤ m) {us : Fin m → P2}
    {θ : Fin m → ℝ} (hθ_strict : StrictMono θ) (hθ_nn : ∀ j, 0 ≤ θ j)
    (hθ_lt : ∀ j, θ j < 2 * Real.pi)
    (hccw_lt : ∀ j k : Fin m, j < k → Polygon.ccwAngle (toC (us j)) (toC (us k)) = θ k - θ j)
    (hccw_gt : ∀ j k : Fin m, k < j →
      Polygon.ccwAngle (toC (us j)) (toC (us k)) = 2 * Real.pi - (θ j - θ k))
    (j k : Fin m) (hkj : k ≠ j) :
    Polygon.ccwAngle (toC (us j)) (toC (us (finRotate m j))) ≤
      Polygon.ccwAngle (toC (us j)) (toC (us k)) := by
  have : NeZero m := ⟨by omega⟩
  have hj_le : j.val ≤ m - 1 := Nat.lt_succ_iff.mp (by have := j.isLt; omega)
  rcases eq_or_lt_of_le hj_le with hlast | hlt_last
  · have hrot_eq : finRotate m j = ⟨0, by omega⟩ := Fin.ext (by
      rw [Fin.coe_finRotate_eq_ite]; split_ifs with h <;> first | rfl | omega)
    have hj_pos : ⟨0, by omega⟩ < j := by rw [Fin.lt_def]; dsimp; omega
    have hkj_lt : k < j := by
      rw [Fin.lt_def]; have := k.isLt; have := Fin.val_ne_of_ne hkj; omega
    rw [hrot_eq, hccw_gt j _ hj_pos, hccw_gt j k hkj_lt]
    linarith [hθ_strict.monotone (show (⟨0, by omega⟩ : Fin m) ≤ k from Nat.zero_le _)]
  · have hrot_eq : finRotate m j = ⟨j.val + 1, by omega⟩ := Fin.ext (by
      rw [Fin.coe_finRotate_eq_ite]; split_ifs with h <;> first | omega | rfl)
    have hlt_rot : j < finRotate m j := by rw [Fin.lt_def, hrot_eq]; dsimp; omega
    rw [hrot_eq, hccw_lt j _ (by rw [← hrot_eq]; exact hlt_rot)]
    rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
    · rw [hccw_gt j k hkj_lt]
      linarith [hθ_lt ⟨j.val + 1, by omega⟩, hθ_nn k]
    · rw [hccw_lt j k hjk_lt]
      have hle_k : (⟨j.val + 1, by omega⟩ : Fin m) ≤ k := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hjk_lt; exact hjk_lt
      linarith [hθ_strict.monotone hle_k]

private lemma halfPlane_vertex_strict_other {m : ℕ} (hm : 3 ≤ m) {us : Fin m → P2}
    {ds : Fin m → ℝ} {pt : Fin m → P2} {poly : Polygon P2 m}
    (hus_norm : ∀ r, ‖us r‖ = 1) (hus_inj : Function.Injective us)
    (hstep_pos : ∀ r, 0 < Polygon.ccwAngle (toC (us r)) (toC (us (finRotate m r))))
    (hstep_lt_pi : ∀ r, Polygon.ccwAngle (toC (us r)) (toC (us (finRotate m r))) < Real.pi)
    (hstep_min : ∀ r s, s ≠ r →
      Polygon.ccwAngle (toC (us r)) (toC (us (finRotate m r))) ≤
        Polygon.ccwAngle (toC (us r)) (toC (us s)))
    (hpt_eq : ∀ r, ⟪us r, pt r⟫ = ds r)
    (hpt_lt : ∀ r s, s ≠ r → ⟪us s, pt r⟫ < ds s)
    (hpoly_left : ∀ j, ⟪us ((finRotate m).symm j), poly j⟫ = ds ((finRotate m).symm j))
    (hpoly_right : ∀ j, ⟪us j, poly j⟫ = ds j)
    {j k : Fin m} (hkj' : k ≠ (finRotate m).symm j) (hkj : k ≠ j) :
    ⟪us k, poly j⟫ < ds k := by
  set j' := (finRotate m).symm j
  have hrot : finRotate m j' = j := Equiv.apply_symm_apply _ j
  have hj_ne_j' : j' ≠ j := fun heq ↦ finRotate_ne_self_of_three_le hm j' (hrot ▸ heq.symm)
  have hus_c : ∀ r : Fin m, toC (us r) ≠ 0 := fun r ↦ toC_ne_zero_of_norm (hus_norm r)
  set δ := Polygon.ccwAngle (toC (us j')) (toC (us j))
  set φ := Polygon.ccwAngle (toC (us j')) (toC (us k))
  have hδ_pos : 0 < δ := by simpa [δ, hrot] using hstep_pos j'
  have hδ_lt_pi : δ < Real.pi := by simpa [δ, hrot] using hstep_lt_pi j'
  have hδ_le_φ : δ ≤ φ := by simpa [δ, φ, hrot] using hstep_min j' k hkj'
  have hδ_ne_φ : δ ≠ φ := fun heq ↦ hkj
    (hus_inj (eq_of_ccwAngle_eq_unit (hus_norm j') (hus_norm j) (hus_norm k) heq)).symm
  have hδ_lt_φ : δ < φ := hδ_le_φ.lt_of_ne hδ_ne_φ
  have hφ_lt_2pi : φ < 2 * Real.pi := Polygon.ccwAngle_lt_two_pi _ _
  rcases lt_or_ge φ Real.pi with hφ_lt_pi | hpi_le_φ
  · obtain ⟨α', β', hα', hβ', hcomb⟩ :=
      exists_pos_comb_of_ccwAngle_lt (hus_norm j') (hus_norm k) (hus_norm j) hφ_lt_pi hδ_pos
        hδ_lt_φ
    have h1 : ds j = α' * ⟪us j', pt j⟫ + β' * ⟪us k, pt j⟫ := by
      rw [← hpt_eq j, hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hlt1 : ⟪us j', pt j⟫ < ds j' := hpt_lt j j' hj_ne_j'
    have hlt2 : ⟪us k, pt j⟫ < ds k := hpt_lt j k hkj
    have h3 : α' * ds j' + β' * ⟪us k, poly j⟫ = ds j := by
      rw [← hpoly_right j, ← hpoly_left j, hcomb, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
    nlinarith
  · rcases le_or_gt φ (δ + Real.pi) with hle_add | hgt_add
    · have hneg_le : Polygon.ccwAngle (toC (us j')) (toC (-us k)) ≤ δ := by
        rcases eq_or_lt_of_le hpi_le_φ with hpi_eq | hpi_lt
        · have hneg_eq : toC (-us k) = toC (us j') := by
            have hexp := exp_ccwAngle_unit (hus_norm j') (hus_norm k)
            rw [show Polygon.ccwAngle (toC (us j')) (toC (us k)) = Real.pi from hpi_eq.symm,
              Complex.exp_pi_mul_I] at hexp
            have hdiv : toC (us k) = -toC (us j') := by
              rw [← div_mul_cancel₀ (toC (us k)) (hus_c j'), ← hexp]; ring
            rw [toC_neg, hdiv, neg_neg]
          rw [hneg_eq, Polygon.ccwAngle_self]; exact hδ_pos.le
        · have hneg_repr : toC (-us k) = (1 : ℝ) •
              (toC (us j') * Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I)) := by
            rw [one_smul, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
              div_neg, div_one, show φ = Polygon.ccwAngle (toC (us j')) (toC (us k)) from rfl,
              exp_ccwAngle_unit (hus_norm j') (hus_norm k), mul_neg,
              mul_div_cancel₀ _ (hus_c j'), toC_neg]
          rw [hneg_repr, Polygon.ccwAngle_smul_mul_exp (hus_c j') zero_lt_one
            (by linarith) (by linarith)]
          linarith
      obtain ⟨α', β', hα', hβ', hpos_ab, hcomb⟩ :=
        exists_nonneg_comb_of_ccwAngle_le (hus_norm j') (hus_norm j)
          (by rw [norm_neg, hus_norm]) hδ_lt_pi hneg_le
      have hlt1 : ⟪us j', pt k⟫ < ds j' := hpt_lt k j' (Ne.symm hkj')
      have hlt2 : ⟪us j, pt k⟫ < ds j := hpt_lt k j (Ne.symm hkj)
      have hsum_lt : α' * ⟪us j', pt k⟫ + β' * ⟪us j, pt k⟫ < α' * ds j' + β' * ds j := by
        rcases hpos_ab with hαp | hβp <;> nlinarith
      have h_lhs : α' * ⟪us j', pt k⟫ + β' * ⟪us j, pt k⟫ = -ds k := by
        rw [← hpt_eq k, ← inner_neg_left, ← real_inner_smul_left,
          ← real_inner_smul_left, ← inner_add_left, ← hcomb]
      have h_rhs : α' * ds j' + β' * ds j = -⟪us k, poly j⟫ := by
        rw [← hpoly_left j, ← hpoly_right j, ← real_inner_smul_left, ← real_inner_smul_left,
          ← inner_add_left, ← hcomb, inner_neg_left]
      linarith
    · have hkj'_val : Polygon.ccwAngle (toC (us k)) (toC (us j')) = 2 * Real.pi - φ := by
        linarith [Polygon.ccwAngle_add_symm (hus_c j') (hus_c k) (hδ_pos.trans hδ_lt_φ).ne']
      have hkj'_pos : 0 < Polygon.ccwAngle (toC (us k)) (toC (us j')) := by
        rw [hkj'_val]; linarith
      have hkj_val : Polygon.ccwAngle (toC (us k)) (toC (us j)) = (2 * Real.pi - φ) + δ := by
        have hmul : toC (us j) = (1 : ℝ) • (toC (us k) *
            Complex.exp ((((2 * Real.pi - φ) + δ : ℝ) : ℂ) * Complex.I)) := by
          rw [one_smul, Complex.ofReal_add, add_mul, Complex.exp_add, ← hkj'_val,
            exp_ccwAngle_unit (hus_norm k) (hus_norm j'),
            show δ = Polygon.ccwAngle (toC (us j')) (toC (us j)) from rfl,
            exp_ccwAngle_unit (hus_norm j') (hus_norm j)]
          field_simp [hus_c k, hus_c j']
        rw [hmul, Polygon.ccwAngle_smul_mul_exp (hus_c k) zero_lt_one (by linarith) (by linarith)]
      obtain ⟨α', β', hα', hβ', hcomb⟩ :=
        exists_pos_comb_of_ccwAngle_lt (hus_norm k) (hus_norm j) (hus_norm j')
          (by rw [hkj_val]; linarith) hkj'_pos (by rw [hkj'_val, hkj_val]; linarith)
      have hlt1 : ⟪us k, pt j'⟫ < ds k := hpt_lt j' k hkj'
      have hlt2 : ⟪us j, pt j'⟫ < ds j := hpt_lt j' j hj_ne_j'.symm
      have h1 : ds j' = α' * ⟪us k, pt j'⟫ + β' * ⟪us j, pt j'⟫ := by
        rw [← hpt_eq j', hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h2 : α' * ⟪us k, poly j⟫ + β' * ds j = ds j' := by
        rw [← hpoly_left j, ← hpoly_right j, hcomb, inner_add_left, real_inner_smul_left,
          real_inner_smul_left]
      nlinarith

/-- Every compact intersection `P` of `N` closed planar half-planes `{x | ⟪a t, x⟫ ≤ b t}`
with nonempty interior is the convex hull of a strictly positively convex planar `m`-gon
(`3 ≤ m ≤ N`) whose outward unit edge normals are unit normalizations of `m` distinct defining
half-plane normals and whose edges lie on the corresponding `m` bounding lines. -/
theorem exists_strictlyPosConvex_polygon_of_iInter_halfPlane
    {N : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin 2)) (b : Fin N → ℝ)
    (hcomp : IsCompact (⋂ t : Fin N, {x : EuclideanSpace ℝ (Fin 2) | ⟪a t, x⟫ ≤ b t}))
    (hint : (interior (⋂ t : Fin N, {x : EuclideanSpace ℝ (Fin 2) | ⟪a t, x⟫ ≤ b t})).Nonempty) :
    ∃ (m : ℕ) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (idx : Fin m → Fin N),
      (3 ≤ m ∧ m ≤ N) ∧
      Function.Injective idx ∧
      poly.IsStrictlyPosConvex stdPlaneOrientation ∧
      poly.hull ℝ = ⋂ t : Fin N, {x : EuclideanSpace ℝ (Fin 2) | ⟪a t, x⟫ ≤ b t} ∧
      (∀ j : Fin m, a (idx j) ≠ 0 ∧
        outwardEdgeNormal poly j = ‖a (idx j)‖⁻¹ • a (idx j) ∧
        ⟪a (idx j), poly j⟫ = b (idx j) ∧
        ⟪a (idx j), poly (finRotate m j)⟫ = b (idx j)) := by
  classical
  let P : Set P2 := ⋂ t : Fin N, {x : P2 | ⟪a t, x⟫ ≤ b t}
  obtain ⟨x₀, hx₀_int⟩ := hint
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  have hx₀_P : x₀ ∈ P := interior_subset hx₀_int
  have hx₀_le : ∀ t : Fin N, ⟪a t, x₀⟫ ≤ b t := fun t ↦ mem_ofPred_eq.mp (mem_iInter.mp hx₀_P t)
  have hx₀_lt : ∀ t : Fin N, a t ≠ 0 → ⟪a t, x₀⟫ < b t := fun t hat ↦ by
    have hna : 0 < ‖a t‖ := norm_pos_iff.mpr hat
    let y : P2 := x₀ + (δ / (2 * ‖a t‖)) • a t
    have hy_ball : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hmul : δ / (2 * ‖a t‖) * ‖a t‖ = δ / 2 := by field_simp [hna.ne']
      linarith
    have hy_P : ⟪a t, y⟫ ≤ b t := mem_ofPred_eq.mp (mem_iInter.mp (hδ_ball hy_ball) t)
    have hy_in : ⟪a t, y⟫ = ⟪a t, x₀⟫ + δ / (2 * ‖a t‖) * ‖a t‖ ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos_term : 0 < δ / (2 * ‖a t‖) * ‖a t‖ ^ 2 := by positivity
    linarith
  let T₀ : Finset (Fin N) := Finset.univ.filter (fun t : Fin N ↦ a t ≠ 0)
  have hP_T₀ : (⋂ t ∈ T₀, {x : P2 | ⟪a t, x⟫ ≤ b t}) ⊆ P := fun x hx ↦ by
    refine mem_iInter.mpr fun t ↦ mem_ofPred_eq.mpr ?_
    by_cases hat : a t = 0
    · have h0 := hx₀_le t; rw [hat, inner_zero_left] at h0 ⊢; exact h0
    · exact mem_ofPred_eq.mp (mem_iInter₂.mp hx t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hat⟩))
  let Q : ℕ → Prop := fun k ↦
    ∃ S : Finset (Fin N), S ⊆ T₀ ∧ S.card = k ∧ (⋂ t ∈ S, {x : P2 | ⟪a t, x⟫ ≤ b t}) ⊆ P
  have hQ_ex : ∃ k, Q k := ⟨T₀.card, T₀, Subset.rfl, rfl, hP_T₀⟩
  set m : ℕ := Nat.find hQ_ex
  obtain ⟨S, hST₀, hSm, hSsub⟩ := Nat.find_spec hQ_ex
  have hm_card : m = S.card := hSm.symm
  have hm_le_N : m ≤ N := by
    rw [hm_card]; exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hP_eq_S : P = ⋂ t ∈ S, {x : P2 | ⟪a t, x⟫ ≤ b t} :=
    Subset.antisymm (fun _ hx ↦ mem_iInter₂.mpr fun t _ ↦ mem_iInter.mp hx t) hSsub
  have ha_ne_S : ∀ t ∈ S, a t ≠ 0 := fun t ht ↦ (Finset.mem_filter.mp (hST₀ ht)).2
  have hx₀_lt_S : ∀ t ∈ S, ⟪a t, x₀⟫ < b t := fun t ht ↦ hx₀_lt t (ha_ne_S t ht)
  let u : Fin N → P2 := fun t ↦ ‖a t‖⁻¹ • a t
  let d : Fin N → ℝ := fun t ↦ ‖a t‖⁻¹ * b t
  have hu_norm : ∀ t ∈ S, ‖u t‖ = 1 := fun t ht ↦ by
    have hna : 0 < ‖a t‖ := norm_pos_iff.mpr (ha_ne_S t ht)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hna.le), inv_mul_cancel₀ hna.ne']
  have hu_in_lt : ∀ t ∈ S, ∀ x : P2, (⟪u t, x⟫ < d t ↔ ⟪a t, x⟫ < b t) := fun t ht x ↦ by
    rw [real_inner_smul_left]
    exact mul_lt_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr (ha_ne_S t ht)))
  have hu_in_eq : ∀ t ∈ S, ∀ x : P2, (⟪u t, x⟫ = d t ↔ ⟪a t, x⟫ = b t) := fun t ht x ↦ by
    rw [real_inner_smul_left]
    exact mul_right_inj' (inv_pos.mpr (norm_pos_iff.mpr (ha_ne_S t ht))).ne'
  have hu_in_le : ∀ t ∈ S, ∀ x : P2, (⟪u t, x⟫ ≤ d t ↔ ⟪a t, x⟫ ≤ b t) := fun t ht x ↦ by
    rw [real_inner_smul_left]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr (ha_ne_S t ht)))
  have hex_witness : ∀ t ∈ S, ∃ p : P2,
      ⟪u t, p⟫ = d t ∧ ∀ s ∈ S, s ≠ t → ⟪u s, p⟫ < d s := fun t ht ↦ by
    have hm_pos : 0 < m := by rw [hm_card]; exact Finset.card_pos.mpr ⟨t, ht⟩
    have hnotQ : ¬ Q (m - 1) := Nat.find_min hQ_ex (by omega)
    have hnot_sub : ¬ (⋂ s ∈ S.erase t, {x : P2 | ⟪a s, x⟫ ≤ b s}) ⊆ P := fun hsub ↦
      hnotQ ⟨S.erase t, (Finset.erase_subset t S).trans hST₀,
        by rw [Finset.card_erase_of_mem ht, ← hm_card], hsub⟩
    rw [Set.not_subset] at hnot_sub; obtain ⟨y, hy_erase, hy_not_P⟩ := hnot_sub
    have hy_gt : b t < ⟪a t, y⟫ := by
      by_contra hle; push Not at hle; apply hy_not_P; rw [hP_eq_S]
      refine mem_iInter₂.mpr fun s hs ↦ ?_
      by_cases hst : s = t
      · exact hst ▸ mem_ofPred_eq.mpr hle
      · exact mem_iInter₂.mp hy_erase s (Finset.mem_erase.mpr ⟨hst, hs⟩)
    have hx₀_t : ⟪a t, x₀⟫ < b t := hx₀_lt_S t ht
    let θ : ℝ := (b t - ⟪a t, x₀⟫) / (⟪a t, y⟫ - ⟪a t, x₀⟫)
    have hden_pos : 0 < ⟪a t, y⟫ - ⟪a t, x₀⟫ := by linarith
    have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
    have hθ_lt1 : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
    let p : P2 := (1 - θ) • x₀ + θ • y
    refine ⟨p, (hu_in_eq t ht p).mpr ?_, fun s hs hst ↦ (hu_in_lt s hs p).mpr ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      dsimp [θ]; field_simp [hden_pos.ne']; ring
    · have hys : ⟪a s, y⟫ ≤ b s :=
        mem_ofPred_eq.mp (mem_iInter₂.mp hy_erase s (Finset.mem_erase.mpr ⟨hst, hs⟩))
      have hx₀s : ⟪a s, x₀⟫ < b s := hx₀_lt_S s hs
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith
  choose pt hpt_eq hpt_lt using fun t : {t // t ∈ S} ↦ hex_witness t.1 t.2
  have hu_inj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, u t₁ = u t₂ → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ hueq ↦ by
    by_contra hne
    have h1 := (hpt_lt ⟨t₁, ht₁⟩) t₂ ht₂ (Ne.symm hne)
    have h2 := (hpt_lt ⟨t₂, ht₂⟩) t₁ ht₁ hne
    rw [← hueq, hpt_eq ⟨t₁, ht₁⟩] at h1; rw [hueq, hpt_eq ⟨t₂, ht₂⟩] at h2; linarith
  obtain ⟨R, hR_ball⟩ := hcomp.isBounded.subset_ball x₀
  have hR_pos : 0 < R := by
    have hx₀_ball : x₀ ∈ Metric.ball x₀ R := hR_ball hx₀_P; simpa [Metric.mem_ball] using hx₀_ball
  have hex_inner_pos : ∀ v : P2, ‖v‖ = 1 → ∃ t ∈ S, 0 < ⟪u t, v⟫ := fun v hv ↦ by
    by_contra hle; push Not at hle; let x : P2 := x₀ + R • v
    have hx_P : x ∈ P := by
      rw [hP_eq_S]; refine mem_iInter₂.mpr fun t ht ↦ mem_ofPred_eq.mpr ((hu_in_le t ht x).mp ?_)
      rw [inner_add_right, real_inner_smul_right]
      nlinarith [(hu_in_lt t ht x₀).mpr (hx₀_lt_S t ht), hle t ht]
    have hx_ball : dist x x₀ < R := hR_ball hx_P
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le, hv,
      mul_one] at hx_ball
    exact lt_irrefl R hx_ball
  have hm_three_le : 3 ≤ m := by
    by_contra hm_lt; push Not at hm_lt
    exact exists_inner_pos_of_card_le_two (hm_card ▸ hm_lt) hu_norm hex_inner_pos
  let eS : Fin m ≃ S := (S.orderIsoOfFin hSm).toEquiv
  let e₁ : P2 := !₂[1, 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq := norm_sq_p2 e₁
    have h0 : e₁ 0 = 1 := rfl; have h1 : e₁ 1 = 0 := rfl
    rw [h0, h1] at hsq; nlinarith [norm_nonneg e₁]
  have he₁_c : toC e₁ ≠ 0 := toC_ne_zero_of_norm he₁_norm
  let α : Fin m → ℝ := fun i ↦ Polygon.ccwAngle (toC e₁) (toC (u (eS i).1))
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    have hu_eq := eq_of_ccwAngle_eq_unit he₁_norm (hu_norm _ (eS i).2) (hu_norm _ (eS j).2) hij
    exact eS.injective (Subtype.ext (hu_inj _ (eS i).2 _ (eS j).2 hu_eq))
  let σ : Equiv.Perm (Fin m) := Tuple.sort α
  let idx : Fin m → Fin N := fun j ↦ (eS (σ j)).1
  have hidx_mem : ∀ j : Fin m, idx j ∈ S := fun j ↦ (eS (σ j)).2
  have hidx_inj : Function.Injective idx := fun _ _ heq ↦
    σ.injective (eS.injective (Subtype.ext heq))
  let θ : Fin m → ℝ := α ∘ σ
  have hθ_strict : StrictMono θ := (Tuple.monotone_sort α).strictMono_of_injective
    (hα_inj.comp σ.injective)
  let us : Fin m → P2 := fun j ↦ u (idx j)
  let ds : Fin m → ℝ := fun j ↦ d (idx j)
  have hus_norm : ∀ j : Fin m, ‖us j‖ = 1 := fun j ↦ hu_norm _ (hidx_mem j)
  have hus_inj : Function.Injective us := fun _ _ heq ↦
    hidx_inj (hu_inj _ (hidx_mem _) _ (hidx_mem _) heq)
  have hus_c : ∀ j : Fin m, toC (us j) ≠ 0 := fun j ↦ toC_ne_zero_of_norm (hus_norm j)
  have hccw_lt : ∀ j k : Fin m, j < k →
      Polygon.ccwAngle (toC (us j)) (toC (us k)) = θ k - θ j := fun j k hjk ↦ by
    have hadd := Polygon.ccwAngle_add_ccwAngle he₁_c (hus_c k) (hus_c j) (hθ_strict hjk).le
    change θ j + Polygon.ccwAngle (toC (us j)) (toC (us k)) = θ k at hadd; linarith
  have hccw_gt : ∀ j k : Fin m, k < j →
      Polygon.ccwAngle (toC (us j)) (toC (us k)) = 2 * Real.pi - (θ j - θ k) := fun j k hkj ↦ by
    have hne0 : Polygon.ccwAngle (toC (us k)) (toC (us j)) ≠ 0 := by
      rw [hccw_lt k j hkj]; exact sub_ne_zero.mpr (hθ_strict hkj).ne'
    linarith [hccw_lt k j hkj, Polygon.ccwAngle_add_symm (hus_c k) (hus_c j) hne0]
  have hstep_pos : ∀ j : Fin m,
      0 < Polygon.ccwAngle (toC (us j)) (toC (us (finRotate m j))) := fun j ↦
    (Polygon.ccwAngle_nonneg _ _).lt_of_ne' fun h0 ↦ finRotate_ne_self_of_three_le hm_three_le j
      (hus_inj (eq_of_ccwAngle_eq_zero_unit (hus_norm j) (hus_norm (finRotate m j)) h0))
  have hstep_min : ∀ j k : Fin m, k ≠ j →
      Polygon.ccwAngle (toC (us j)) (toC (us (finRotate m j))) ≤
        Polygon.ccwAngle (toC (us j)) (toC (us k)) :=
    step_min_of_strictMono_ccwAngle hm_three_le hθ_strict
      (fun j ↦ Polygon.ccwAngle_nonneg _ _) (fun j ↦ Polygon.ccwAngle_lt_two_pi _ _)
      hccw_lt hccw_gt
  have hidx_surj : ∀ t ∈ S, ∃ k : Fin m, idx k = t := fun t ht ↦ by
    obtain ⟨k, hk⟩ := (eS.surjective.comp σ.surjective) ⟨t, ht⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hstep_lt_pi : ∀ j : Fin m,
      Polygon.ccwAngle (toC (us j)) (toC (us (finRotate m j))) < Real.pi := fun j ↦ by
    by_contra hge; push Not at hge
    let v : P2 := stdPlaneOrientation.rightAngleRotation (us j)
    obtain ⟨t, ht, hpos⟩ := hex_inner_pos v (by rw [LinearIsometryEquiv.norm_map, hus_norm j])
    obtain ⟨k, rfl⟩ := hidx_surj t ht
    have hinner_eq : ⟪us k, v⟫ = Real.sin (Polygon.ccwAngle (toC (us j)) (toC (us k))) := by
      dsimp [v]; rw [stdPlaneOrientation.inner_rightAngleRotation_right,
        ← stdPlaneOrientation.areaForm_swap,
        areaForm_unit_eq_sin_ccwAngle (hus_norm j) (hus_norm k)]
    rw [hinner_eq] at hpos
    by_cases hkj : k = j
    · rw [hkj, Polygon.ccwAngle_self, Real.sin_zero] at hpos; exact lt_irrefl 0 hpos
    · have hle_k := hge.trans (hstep_min j k hkj)
      have hlt_2pi := Polygon.ccwAngle_lt_two_pi (toC (us j)) (toC (us k))
      have hsin_eq : Real.sin (Polygon.ccwAngle (toC (us j)) (toC (us k))) =
          Real.sin (Polygon.ccwAngle (toC (us j)) (toC (us k)) - 2 * Real.pi) := by
        rw [← Real.sin_add_two_pi (Polygon.ccwAngle (toC (us j)) (toC (us k)) - 2 * Real.pi)]
        ring_nf
      have hsin_nonpos : Real.sin (Polygon.ccwAngle (toC (us j)) (toC (us k))) ≤ 0 := by
        rw [hsin_eq]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      linarith
  have hD_pos : ∀ j : Fin m,
      0 < stdPlaneOrientation.areaForm (us ((finRotate m).symm j)) (us j) := fun j ↦ by
    set j' := (finRotate m).symm j
    have hrot : finRotate m j' = j := Equiv.apply_symm_apply _ j
    rw [areaForm_unit_eq_sin_ccwAngle (hus_norm j') (hus_norm j)]
    exact Real.sin_pos_of_pos_of_lt_pi (by simpa [hrot] using hstep_pos j')
      (by simpa [hrot] using hstep_lt_pi j')
  let poly : Polygon P2 m :=
    ⟨fun j ↦ (stdPlaneOrientation.areaForm (us ((finRotate m).symm j)) (us j))⁻¹ •
      (ds j • stdPlaneOrientation.rightAngleRotation (us ((finRotate m).symm j)) -
        ds ((finRotate m).symm j) • stdPlaneOrientation.rightAngleRotation (us j))⟩
  have hpoly_left : ∀ j : Fin m, ⟪us ((finRotate m).symm j), poly j⟫ = ds ((finRotate m).symm j) :=
    fun j ↦ by
      set j' := (finRotate m).symm j; set D := stdPlaneOrientation.areaForm (us j') (us j)
      change ⟪us j', D⁻¹ • (ds j • stdPlaneOrientation.rightAngleRotation (us j') -
        ds j' • stdPlaneOrientation.rightAngleRotation (us j))⟫ = ds j'
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        stdPlaneOrientation.inner_rightAngleRotation_right, stdPlaneOrientation.areaForm_apply_self,
        stdPlaneOrientation.inner_rightAngleRotation_right]
      simp only [neg_zero, mul_zero, zero_sub, mul_neg, neg_neg]
      rw [← mul_assoc, mul_comm D⁻¹ (ds j'), mul_assoc, inv_mul_cancel₀ (hD_pos j).ne', mul_one]
  have hpoly_right : ∀ j : Fin m, ⟪us j, poly j⟫ = ds j := fun j ↦ by
    set j' := (finRotate m).symm j; set D := stdPlaneOrientation.areaForm (us j') (us j)
    change ⟪us j, D⁻¹ • (ds j • stdPlaneOrientation.rightAngleRotation (us j') -
      ds j' • stdPlaneOrientation.rightAngleRotation (us j))⟫ = ds j
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      stdPlaneOrientation.inner_rightAngleRotation_right,
      stdPlaneOrientation.inner_rightAngleRotation_right,
      stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap (us j) (us j')]
    simp only [neg_zero, mul_zero, sub_zero, neg_neg]
    rw [← mul_assoc, mul_comm D⁻¹ (ds j), mul_assoc, inv_mul_cancel₀ (hD_pos j).ne', mul_one]
  have hpoly_strict_other : ∀ j k : Fin m, k ≠ (finRotate m).symm j → k ≠ j →
      ⟪us k, poly j⟫ < ds k := fun j k hkj' hkj ↦
    halfPlane_vertex_strict_other hm_three_le hus_norm hus_inj hstep_pos hstep_lt_pi hstep_min
      (fun r ↦ hpt_eq ⟨idx r, hidx_mem r⟩)
      (fun r s hrs ↦ hpt_lt ⟨idx r, hidx_mem r⟩ (idx s) (hidx_mem s) (hidx_inj.ne hrs))
      hpoly_left hpoly_right hkj' hkj
  have hpoly_edgeVec : ∀ j : Fin m, ∃ c : ℝ, 0 < c ∧
      poly.edgeVec j = c • stdPlaneOrientation.rightAngleRotation (us j) := fun j ↦ by
    have hin0 : ⟪us j, poly.edgeVec j⟫ = 0 := by
      rw [Polygon.edgeVec_def, vsub_eq_sub, inner_sub_right]
      have hrot_left := hpoly_left (finRotate m j); rw [Equiv.symm_apply_apply] at hrot_left
      rw [hrot_left, hpoly_right j, sub_self]
    have hdecomp : poly.edgeVec j =
        (stdPlaneOrientation.areaForm (us j) (poly.edgeVec j)) •
          stdPlaneOrientation.rightAngleRotation (us j) := by
      have ho := ortho_decomp_unit (u := us j) (w := poly.edgeVec j) (hus_norm j)
      rwa [hin0, zero_smul, zero_add] at ho
    set c := stdPlaneOrientation.areaForm (us j) (poly.edgeVec j)
    have hj'_lt : ⟪us (finRotate m j), poly j⟫ < ds (finRotate m j) :=
      hpoly_strict_other j (finRotate m j) (fun heq ↦ by
        have h1 := congrArg (finRotate m) heq; rw [Equiv.apply_symm_apply] at h1
        exact finRotate_finRotate_ne_self_of_three_le hm_three_le j h1)
        (finRotate_ne_self_of_three_le hm_three_le j)
    have hpos_in : 0 < ⟪us (finRotate m j), poly.edgeVec j⟫ := by
      rw [Polygon.edgeVec_def, vsub_eq_sub, inner_sub_right, hpoly_right (finRotate m j)]; linarith
    rw [hdecomp, real_inner_smul_right, stdPlaneOrientation.inner_rightAngleRotation_right,
      ← stdPlaneOrientation.areaForm_swap] at hpos_in
    have hsin_pos : 0 < stdPlaneOrientation.areaForm (us j) (us (finRotate m j)) := by
      rw [areaForm_unit_eq_sin_ccwAngle (hus_norm j) (hus_norm (finRotate m j))]
      exact Real.sin_pos_of_pos_of_lt_pi (hstep_pos j) (hstep_lt_pi j)
    exact ⟨c, pos_of_mul_pos_left hpos_in hsin_pos.le, hdecomp⟩
  have hpoly_strict : poly.IsStrictlyPosConvex stdPlaneOrientation := by
    refine ⟨hm_three_le, fun j k hkj hkr ↦ ?_⟩
    obtain ⟨c, hc_pos, hedge⟩ := hpoly_edgeVec j
    have hk_ne_left : j ≠ (finRotate m).symm k := fun heq ↦
      hkr ((finRotate m).eq_symm_apply.mp heq).symm
    have hlt_k : ⟪us j, poly k⟫ < ds j := hpoly_strict_other k j hk_ne_left hkj.symm
    rw [Polygon.mem_openEdgeHalfPlane_iff, hedge, map_smul, LinearMap.smul_apply, smul_eq_mul,
      vsub_eq_sub, areaForm_rightAngleRotation_left, inner_sub_right, hpoly_right j]
    nlinarith
  have hpoly_normal : ∀ j : Fin m, outwardEdgeNormal poly j = us j := fun j ↦ by
    obtain ⟨c, hc_pos, hedge⟩ := hpoly_edgeVec j
    have he_norm : ‖poly.edgeVec j‖ = c := by
      rw [hedge, norm_smul, Real.norm_of_nonneg hc_pos.le, LinearIsometryEquiv.norm_map,
        hus_norm j, mul_one]
    rw [outwardEdgeNormal_def, he_norm, hedge, map_smul,
      stdPlaneOrientation.rightAngleRotation_rightAngleRotation, smul_neg, neg_smul,
      smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hpoly_hull : poly.hull ℝ = P := by
    rw [hull_eq_iInter_outwardEdgeNormal hpoly_strict, hP_eq_S]
    refine Subset.antisymm (fun x hx ↦ mem_iInter₂.mpr fun t ht ↦ mem_ofPred_eq.mpr ?_)
      (fun x hx ↦ mem_iInter.mpr fun j ↦ mem_ofPred_eq.mpr ?_)
    · obtain ⟨j, rfl⟩ := hidx_surj t ht
      have hj := mem_ofPred_eq.mp (mem_iInter.mp hx j); rw [hpoly_normal j, hpoly_right j] at hj
      exact (hu_in_le (idx j) (hidx_mem j) x).mp hj
    · rw [hpoly_normal j, hpoly_right j]
      exact (hu_in_le (idx j) (hidx_mem j) x).mpr
        (mem_ofPred_eq.mp (mem_iInter₂.mp hx (idx j) (hidx_mem j)))
  refine ⟨m, poly, idx, ⟨hm_three_le, hm_le_N⟩, hidx_inj, hpoly_strict, hpoly_hull, fun j ↦ ?_⟩
  refine ⟨ha_ne_S (idx j) (hidx_mem j), hpoly_normal j,
    (hu_in_eq (idx j) (hidx_mem j) (poly j)).mp (hpoly_right j), ?_⟩
  have hleft := hpoly_left (finRotate m j); rw [Equiv.symm_apply_apply] at hleft
  exact (hu_in_eq (idx j) (hidx_mem j) (poly (finRotate m j))).mp hleft

end Papers.arxiv_2610_13962
