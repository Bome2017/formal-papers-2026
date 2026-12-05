module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "On the Babylonian
   Division of Trapezoids", arXiv:2608.29659 (v1), https://arxiv.org/abs/2608.29659. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Trapezoids and the Babylonian Bisection Law

Formalization of planar trapezoids, parallel transversal cuts, and the Babylonian area-bisection
law from the introduction of `trapez.tex` (`arXiv:2608.29659v1`),
proved under standard Lean axioms.

## Main declarations

- `IsTrapezoid`, `IsTrapezoid.height`, `IsTrapezoid.signedArea_eq`,
  `IsTrapezoid.measureReal_hull_eq`: canonical planar trapezoid predicate on `Polygon P 4`, strict
  positive convexity, simplicity, height, oriented signed area, and Lebesgue hull area.
- `trapezoidLowerCut`, `trapezoidUpperCut`, `trapezoidTransversalLength`,
  `hull_lowerCut_union_upperCut`, `measureReal_lowerCut_add_upperCut`: parallel transversal cuts,
  linear width interpolation, and planar hull dissection.
- `IsTrapezoid.sq_add_sq_eq_two_mul_sq_of_bisects`,
  `IsTrapezoid.bisects_iff_sq_add_sq_eq_two_mul_sq`,
  `IsTrapezoid.exists_bisecting_transversal`, `unitSquare_not_bisects_at_one_third`: unconditional
  necessity of `a ^ 2 + c ^ 2 = 2 * b ^ 2`, equivalence and unique existence when `a ≠ c`, and the
  equal-base unit-square counterexample at `t = 1 / 3`.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), lines 30-89, including the
  opening theorem and equation `\label{BabT}`.

## Formalization Notes

- Under the inclusive definition of a trapezoid allowing equal parallel sides `a = c`
  (parallelograms and rectangles), every parallel transversal has length `b = a = c` satisfying
  `a ^ 2 + c ^ 2 = 2 * b ^ 2`, whereas only `t = 1 / 2` bisects the area
  (`unitSquare_not_bisects_at_one_third`); sufficiency of `a ^ 2 + c ^ 2 = 2 * b ^ 2` holds iff
  `a ≠ c` (`IsTrapezoid.bisects_iff_sq_add_sq_eq_two_mul_sq`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_29659

open Module Set MeasureTheory Polygon EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

/-! ### Section 1: Canonical Trapezoid Predicate on `Polygon P 4` -/

section TrapezoidPredicate

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- A planar `4`-gon `poly : Polygon P 4` with vertices `(A, B, C, D)` is a **trapezoid**
relative to orientation `o` if the top directed base `C -ᵥ D` is parallel to and in the same
direction as the bottom base `B -ᵥ A`, and `D` lies strictly to the left of `A → B`. -/
def IsTrapezoid (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : Prop :=
  o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 3) = 0 ∧
    0 < ⟪poly 1 -ᵥ poly 0, poly 2 -ᵥ poly 3⟫ ∧
    0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0)
/-- Definitional unfolding of `IsTrapezoid`. -/
theorem isTrapezoid_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    IsTrapezoid o poly ↔ o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 3) = 0 ∧
      0 < ⟪poly 1 -ᵥ poly 0, poly 2 -ᵥ poly 3⟫ ∧
      0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := by rfl
/-- Characterization of `IsTrapezoid`. -/
@[simp, grind =] theorem isTrapezoid_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} :
    IsTrapezoid o poly ↔ o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 3) = 0 ∧
      0 < ⟪poly 1 -ᵥ poly 0, poly 2 -ᵥ poly 3⟫ ∧
      0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := by rfl

namespace IsTrapezoid

/-- The bottom base of a trapezoid has strictly positive length. -/
theorem base_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    0 < dist (poly 0) (poly 1) := by
  rw [dist_comm, dist_eq_norm_vsub E, norm_pos_iff]
  intro h0; have hi := h.2.1; rw [h0, inner_zero_left] at hi; exact lt_irrefl 0 hi
/-- The top base of a trapezoid has strictly positive length. -/
theorem topBase_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    0 < dist (poly 3) (poly 2) := by
  rw [dist_comm, dist_eq_norm_vsub E, norm_pos_iff]
  intro h0; have hi := h.2.1; rw [h0, inner_zero_right] at hi; exact lt_irrefl 0 hi
/-- The oriented area form `o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0)` is positive. -/
theorem areaForm_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := h.2.2
/-- The top base vector `poly 2 -ᵥ poly 3` is a positive scalar multiple of the bottom base vector
`poly 1 -ᵥ poly 0` with ratio `dist (poly 3) (poly 2) / dist (poly 0) (poly 1)`. -/
theorem topEdge_eq_smul_bottomEdge {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) :
    poly 2 -ᵥ poly 3 =
      (dist (poly 3) (poly 2) / dist (poly 0) (poly 1)) • (poly 1 -ᵥ poly 0) := by
  have hu : poly 1 -ᵥ poly 0 ≠ 0 := by
    rw [← norm_pos_iff, ← dist_eq_norm_vsub E, dist_comm]; exact h.base_pos
  have hw : poly 2 -ᵥ poly 3 ≠ 0 := by
    rw [← norm_pos_iff, ← dist_eq_norm_vsub E, dist_comm]; exact h.topBase_pos
  obtain ⟨r, hr_pos, hr⟩ :=
    ((o.nonneg_inner_and_areaForm_eq_zero_iff_sameRay _ _).mp ⟨h.2.1.le, h.1⟩).exists_pos_left
      hu hw
  have hnorm : dist (poly 3) (poly 2) = r * dist (poly 0) (poly 1) := by
    rw [dist_comm (poly 3), dist_eq_norm_vsub E, dist_comm (poly 0), dist_eq_norm_vsub E,
      ← hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
  rw [← hr, hnorm, mul_div_cancel_right₀ _ h.base_pos.ne']
/-- Every trapezoid is strictly positively convex. -/
theorem isStrictlyPosConvex {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) : poly.IsStrictlyPosConvex o := by
  set u := poly 1 -ᵥ poly 0; set d := poly 3 -ᵥ poly 0
  set r := dist (poly 3) (poly 2) / dist (poly 0) (poly 1)
  have hr_pos : 0 < r := div_pos h.topBase_pos h.base_pos
  have harea : 0 < o.areaForm u d := h.2.2
  have hv0 : poly 0 -ᵥ poly 0 = (0 : E) := vsub_self _
  have hv1 : poly 1 -ᵥ poly 0 = u := rfl
  have hv2 : poly 2 -ᵥ poly 0 = r • u + d := by
    rw [← h.topEdge_eq_smul_bottomEdge, vsub_add_vsub_cancel]
  have hv3 : poly 3 -ᵥ poly 0 = d := rfl
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def,
    ← vsub_sub_vsub_cancel_right (poly (finRotate 4 i)) (poly i) (poly 0),
    ← vsub_sub_vsub_cancel_right (poly k) (poly i) (poly 0)]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim | exact (hkr rfl).elim
    | (simp only [hv0, hv1, hv2, hv3, sub_zero, zero_sub, map_add, map_sub, map_neg, map_smul,
         LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
         o.areaForm_apply_self, o.areaForm_swap d u, smul_eq_mul];
       nlinarith [mul_pos hr_pos harea])
/-- Every trapezoid is a simple polygon over `ℝ`. -/
theorem isSimple {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    poly.IsSimple ℝ := h.isStrictlyPosConvex.isSimple
/-- The height of a trapezoid relative to its bottom base `poly 0` to `poly 1`. -/
noncomputable def height {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (_h : IsTrapezoid o poly) : ℝ :=
  o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) / dist (poly 0) (poly 1)
/-- Definitional unfolding of `IsTrapezoid.height`. -/
theorem height_def {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    h.height = o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) / dist (poly 0) (poly 1) := by rfl
/-- The height of any trapezoid is strictly positive. -/
theorem height_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    0 < h.height := div_pos h.2.2 h.base_pos
/-- Signed-area formula for a trapezoid: `2⁻¹ * (a + c) * H`. -/
theorem signedArea_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4} (h : IsTrapezoid o poly) :
    poly.signedArea o = 2⁻¹ * (dist (poly 0) (poly 1) + dist (poly 3) (poly 2)) * h.height := by
  have ha_ne : dist (poly 0) (poly 1) ≠ 0 := h.base_pos.ne'
  rw [poly.signedArea_four_eq_diag]
  have h20 : poly 2 -ᵥ poly 0 =
      (dist (poly 3) (poly 2) / dist (poly 0) (poly 1)) • (poly 1 -ᵥ poly 0) +
        (poly 3 -ᵥ poly 0) := by
    rw [← h.topEdge_eq_smul_bottomEdge, vsub_add_vsub_cancel]
  have h31 : poly 3 -ᵥ poly 1 = (poly 3 -ᵥ poly 0) - (poly 1 -ᵥ poly 0) :=
    (vsub_sub_vsub_cancel_right _ _ _).symm
  rw [h20, h31]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    o.areaForm_apply_self, o.areaForm_swap (poly 3 -ᵥ poly 0), smul_eq_mul, height_def]
  field_simp; ring

end IsTrapezoid

/-- Planar Lebesgue hull measure of a trapezoid in `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsTrapezoid.measureReal_hull_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsTrapezoid stdPlaneOrientation poly) :
    volume.real (poly.hull ℝ) =
      2⁻¹ * (dist (poly 0) (poly 1) + dist (poly 3) (poly 2)) * h.height :=
  h.isStrictlyPosConvex.measureReal_hull_eq_signedArea.trans h.signedArea_eq

end TrapezoidPredicate

/-! ### Section 2: Parallel Transversal and Partial Trapezoids -/

section Transversal

section CutDefs

variable {E P : Type*} [AddCommGroup E] [Module ℝ E] [AddTorsor E P]

/-- Lower partial `4`-gon obtained by cutting `poly : Polygon P 4` along the transversal at
parameter `t : ℝ` from `poly 0 → poly 3` to `poly 1 → poly 2`. -/
def trapezoidLowerCut (poly : Polygon P 4) (t : ℝ) : Polygon P 4 :=
  ⟨![poly 0, poly 1, AffineMap.lineMap (poly 1) (poly 2) t,
    AffineMap.lineMap (poly 0) (poly 3) t]⟩
/-- Definitional unfolding of `trapezoidLowerCut`. -/
theorem trapezoidLowerCut_def (poly : Polygon P 4) (t : ℝ) :
    trapezoidLowerCut poly t = ⟨![poly 0, poly 1, AffineMap.lineMap (poly 1) (poly 2) t,
      AffineMap.lineMap (poly 0) (poly 3) t]⟩ := by rfl
/-- Upper partial `4`-gon obtained by cutting `poly : Polygon P 4` along the transversal at
parameter `t : ℝ`. -/
def trapezoidUpperCut (poly : Polygon P 4) (t : ℝ) : Polygon P 4 :=
  ⟨![AffineMap.lineMap (poly 0) (poly 3) t, AffineMap.lineMap (poly 1) (poly 2) t,
    poly 2, poly 3]⟩
/-- Definitional unfolding of `trapezoidUpperCut`. -/
theorem trapezoidUpperCut_def (poly : Polygon P 4) (t : ℝ) :
    trapezoidUpperCut poly t = ⟨![AffineMap.lineMap (poly 0) (poly 3) t,
      AffineMap.lineMap (poly 1) (poly 2) t, poly 2, poly 3]⟩ := by rfl
section CutSimp
variable (poly : Polygon P 4) (t : ℝ)
@[simp, grind =] theorem trapezoidLowerCut_zero : trapezoidLowerCut poly t 0 = poly 0 := by rfl
@[simp, grind =] theorem trapezoidLowerCut_one : trapezoidLowerCut poly t 1 = poly 1 := by rfl
@[simp, grind =] theorem trapezoidLowerCut_two :
    trapezoidLowerCut poly t 2 = AffineMap.lineMap (poly 1) (poly 2) t := by rfl
@[simp, grind =] theorem trapezoidLowerCut_three :
    trapezoidLowerCut poly t 3 = AffineMap.lineMap (poly 0) (poly 3) t := by rfl
@[simp, grind =] theorem trapezoidUpperCut_zero :
    trapezoidUpperCut poly t 0 = AffineMap.lineMap (poly 0) (poly 3) t := by rfl
@[simp, grind =] theorem trapezoidUpperCut_one :
    trapezoidUpperCut poly t 1 = AffineMap.lineMap (poly 1) (poly 2) t := by rfl
@[simp, grind =] theorem trapezoidUpperCut_two : trapezoidUpperCut poly t 2 = poly 2 := by rfl
@[simp, grind =] theorem trapezoidUpperCut_three : trapezoidUpperCut poly t 3 = poly 3 := by rfl
end CutSimp

end CutDefs

variable {E P : Type*}

/-- Length of the parallel transversal at parameter `t : ℝ`. -/
noncomputable def trapezoidTransversalLength [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace P]
    [AddTorsor E P] (poly : Polygon P 4) (t : ℝ) : ℝ :=
  dist (AffineMap.lineMap (poly 0) (poly 3) t) (AffineMap.lineMap (poly 1) (poly 2) t)
/-- Definitional unfolding of `trapezoidTransversalLength`. -/
theorem trapezoidTransversalLength_def [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace P]
    [AddTorsor E P] (poly : Polygon P 4) (t : ℝ) :
    trapezoidTransversalLength poly t =
      dist (AffineMap.lineMap (poly 0) (poly 3) t) (AffineMap.lineMap (poly 1) (poly 2) t) := by rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Vector along the parallel transversal at parameter `t`, expressed as a scalar multiple of the
bottom base vector `poly 1 -ᵥ poly 0`. -/
theorem lineMap_transversal_vsub {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (t : ℝ) :
    AffineMap.lineMap (poly 1) (poly 2) t -ᵥ AffineMap.lineMap (poly 0) (poly 3) t =
      (((1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2)) /
        dist (poly 0) (poly 1)) • (poly 1 -ᵥ poly 0) := by
  have ha_ne := h.base_pos.ne'
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_comm, ← smul_sub,
    show (poly 2 -ᵥ poly 1) - (poly 3 -ᵥ poly 0) = (poly 2 -ᵥ poly 3) - (poly 1 -ᵥ poly 0) by
      rw [← vsub_sub_vsub_cancel_right (poly 2) (poly 1) (poly 0),
        ← vsub_add_vsub_cancel (poly 2) (poly 3) (poly 0)]; abel,
    h.topEdge_eq_smul_bottomEdge]
  calc t • ((dist (poly 3) (poly 2) / dist (poly 0) (poly 1)) • (poly 1 -ᵥ poly 0) -
          (poly 1 -ᵥ poly 0)) + (poly 1 -ᵥ poly 0)
      = (1 + t * (dist (poly 3) (poly 2) / dist (poly 0) (poly 1) - 1)) •
          (poly 1 -ᵥ poly 0) := by module
    _ = _ := by congr 1; field_simp; ring
/-- Positivity of the transversal-to-bottom-base scaling ratio for `t ∈ (0, 1)`. -/
theorem transversal_ratio_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ((1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2)) /
      dist (poly 0) (poly 1) :=
  div_pos (add_pos (mul_pos (sub_pos.mpr ht.2) h.base_pos) (mul_pos ht.1 h.topBase_pos)) h.base_pos

omit [Fact (finrank ℝ E = 2)] in
private lemma lineMap_vsub_right (p q : P) (t : ℝ) :
    q -ᵥ AffineMap.lineMap p q t = (1 - t) • (q -ᵥ p) := by
  rw [AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right q _ p, vadd_vsub, sub_smul, one_smul]
/-- The lower partial `4`-gon is a trapezoid for any `t ∈ (0, 1)`. -/
theorem isTrapezoid_lowerCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsTrapezoid o (trapezoidLowerCut poly t) := by
  have hu : poly 1 -ᵥ poly 0 ≠ 0 := by
    rw [← norm_pos_iff, ← dist_eq_norm_vsub E, dist_comm]; exact h.base_pos
  simp only [isTrapezoid_iff, trapezoidLowerCut_zero, trapezoidLowerCut_one,
    trapezoidLowerCut_two, trapezoidLowerCut_three]
  rw [lineMap_transversal_vsub h t, AffineMap.lineMap_apply, vadd_vsub]
  refine ⟨by simp [o.areaForm_apply_self], ?_, ?_⟩
  · rw [real_inner_smul_right]
    exact mul_pos (transversal_ratio_pos h ht) (real_inner_self_pos.mpr hu)
  · simp only [map_smul, smul_eq_mul]; exact mul_pos ht.1 h.2.2
/-- The upper partial `4`-gon is a trapezoid for any `t ∈ (0, 1)`. -/
theorem isTrapezoid_upperCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsTrapezoid o (trapezoidUpperCut poly t) := by
  have hα := transversal_ratio_pos h ht
  simp only [isTrapezoid_iff, trapezoidUpperCut_zero, trapezoidUpperCut_one,
    trapezoidUpperCut_two, trapezoidUpperCut_three]
  rw [lineMap_transversal_vsub h t, lineMap_vsub_right]
  refine ⟨by simp [h.1], ?_, ?_⟩
  · rw [real_inner_smul_left]; exact mul_pos hα h.2.1
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (sub_pos.mpr ht.2) (mul_pos hα h.2.2)
/-- Linear interpolation formula for the transversal length: `b = (1 - t) * a + t * c`. -/
theorem transversalLength_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    trapezoidTransversalLength poly t =
      (1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2) := by
  rw [trapezoidTransversalLength_def, dist_comm, dist_eq_norm_vsub E,
    lineMap_transversal_vsub h t, norm_smul, Real.norm_eq_abs,
    abs_of_pos (transversal_ratio_pos h ht), ← dist_eq_norm_vsub E, dist_comm (poly 1) (poly 0)]
  exact div_mul_cancel₀ _ h.base_pos.ne'
/-- Height of the lower partial trapezoid is `t * H`. -/
theorem height_lowerCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (isTrapezoid_lowerCut h ht).height = t * h.height := by
  rw [IsTrapezoid.height_def, IsTrapezoid.height_def]
  simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_three,
    AffineMap.lineMap_apply, vadd_vsub, map_smul, smul_eq_mul]; ring
/-- Height of the upper partial trapezoid is `(1 - t) * H`. -/
theorem height_upperCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (isTrapezoid_upperCut h ht).height = (1 - t) * h.height := by
  have hb_pos := (isTrapezoid_upperCut h ht).base_pos
  have hb_eq : dist (trapezoidUpperCut poly t 0) (trapezoidUpperCut poly t 1) =
      (1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2) := by
    simpa [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidTransversalLength_def] using
      transversalLength_eq h ht
  rw [IsTrapezoid.height_def, IsTrapezoid.height_def, hb_eq]
  simp only [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidUpperCut_three]
  rw [lineMap_transversal_vsub h t, lineMap_vsub_right]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have ha_ne := h.base_pos.ne'
  have hden : (1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2) ≠ 0 := by
    linarith [hb_eq ▸ hb_pos]
  field_simp
/-- Additivity of signed area across the transversal cut for arbitrary `poly : Polygon P 4` and
`t : ℝ`. -/
theorem signedArea_lowerCut_add_upperCut (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4)
    (t : ℝ) :
    (trapezoidLowerCut poly t).signedArea o + (trapezoidUpperCut poly t).signedArea o =
      poly.signedArea o := by
  set u := poly 1 -ᵥ poly 0; set v := poly 3 -ᵥ poly 0; set w := poly 2 -ᵥ poly 3
  have hcb : poly 2 -ᵥ poly 1 = w + v - u := by
    rw [← vsub_sub_vsub_cancel_right (poly 2) (poly 1) (poly 0),
      ← vsub_add_vsub_cancel (poly 2) (poly 3) (poly 0)]
  rw [signedArea_four_eq_diag, signedArea_four_eq_diag, signedArea_four_eq_diag]
  simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_two,
    trapezoidLowerCut_three, trapezoidUpperCut_zero, trapezoidUpperCut_one,
    trapezoidUpperCut_two, trapezoidUpperCut_three,
    show AffineMap.lineMap (poly 1) (poly 2) t -ᵥ poly 0 = u + t • (w + v - u) by
      rw [AffineMap.lineMap_apply, vadd_vsub_assoc, hcb, add_comm],
    show AffineMap.lineMap (poly 0) (poly 3) t -ᵥ poly 1 = t • v - u by
      rw [AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right _ (poly 1) (poly 0), vadd_vsub],
    show poly 2 -ᵥ AffineMap.lineMap (poly 0) (poly 3) t = w + (1 - t) • v by
      rw [← vsub_add_vsub_cancel (poly 2) (poly 3) (AffineMap.lineMap (poly 0) (poly 3) t),
        lineMap_vsub_right, add_comm],
    show poly 3 -ᵥ AffineMap.lineMap (poly 1) (poly 2) t = (v - u) - t • (w + v - u) by
      rw [AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right (poly 3) _ (poly 0),
        vadd_vsub_assoc, hcb]; abel,
    show poly 2 -ᵥ poly 0 = w + v from (vsub_add_vsub_cancel _ _ _).symm,
    show poly 3 -ᵥ poly 1 = v - u from (vsub_sub_vsub_cancel_right _ _ _).symm,
    map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    o.areaForm_apply_self, o.areaForm_swap v u, o.areaForm_swap v w, o.areaForm_swap w u,
    smul_eq_mul]; ring

section PlaneMeasure

private lemma areaForm_mem_line {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (harea : stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) = 0) : z ∈ line[ℝ, x, y] := by
  let B := stdPlaneOrientation.basisRightAngleRotation (y -ᵥ x) (vsub_ne_zero.mpr hxy.symm)
  have hsum := B.sum_repr (z -ᵥ x)
  rw [Fin.sum_univ_two, stdPlaneOrientation.coe_basisRightAngleRotation] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hzero : B.repr (z -ᵥ x) 1 = 0 := by
    have ha := congrArg (stdPlaneOrientation.areaForm (y -ᵥ x)) hsum
    rw [harea, map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self,
      smul_zero, zero_add, stdPlaneOrientation.areaForm_rightAngleRotation_right,
      real_inner_self_eq_norm_sq, smul_eq_mul, mul_eq_zero] at ha
    exact ha.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hxy.symm)))
  rw [hzero, zero_smul, add_zero] at hsum
  have hz : z = AffineMap.lineMap x y (B.repr (z -ᵥ x) 0) :=
    vsub_left_injective x (by dsimp only; rw [AffineMap.lineMap_apply, vadd_vsub, hsum])
  rw [hz]
  exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
private lemma volume_affineSpan_pair_eq_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    volume (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  refine Measure.addHaar_affineSubspace volume line[ℝ, x, y] fun htop ↦ ?_
  have hdir : finrank ℝ line[ℝ, x, y].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hxy : x -ᵥ y = 0
    · rw [hxy, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hxy).le
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir; omega
/-- The union of the lower and upper cut hulls in `ℝ²` equals the full trapezoid hull. -/
theorem hull_lowerCut_union_upperCut {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsTrapezoid stdPlaneOrientation poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (trapezoidLowerCut poly t).hull ℝ ∪ (trapezoidUpperCut poly t).hull ℝ = poly.hull ℝ := by
  set N := AffineMap.lineMap (poly 0) (poly 3) t; set M := AffineMap.lineMap (poly 1) (poly 2) t
  have hN : N ∈ poly.hull ℝ := (poly.convex_hull ℝ).lineMap_mem
    (poly.apply_mem_hull ℝ 0) (poly.apply_mem_hull ℝ 3) ⟨ht.1.le, ht.2.le⟩
  have hM : M ∈ poly.hull ℝ := (poly.convex_hull ℝ).lineMap_mem
    (poly.apply_mem_hull ℝ 1) (poly.apply_mem_hull ℝ 2) ⟨ht.1.le, ht.2.le⟩
  refine Subset.antisymm (union_subset
    (by rw [hull_def]; exact convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸ by
        fin_cases i <;> [exact poly.apply_mem_hull ℝ 0; exact poly.apply_mem_hull ℝ 1;
          exact hM; exact hN]) (poly.convex_hull ℝ))
    (by rw [hull_def]; exact convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸ by
        fin_cases i <;> [exact hN; exact hM; exact poly.apply_mem_hull ℝ 2;
          exact poly.apply_mem_hull ℝ 3]) (poly.convex_hull ℝ))) fun x hx ↦ ?_
  have hx_hp := mem_iInter.mp (h.isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane ▸ hx)
  set u := poly 1 -ᵥ poly 0; set d := poly 3 -ᵥ poly 0
  set α := ((1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2)) /
    dist (poly 0) (poly 1)
  have hα : 0 < α := transversal_ratio_pos h ht
  have hMN : M -ᵥ N = α • u := lineMap_transversal_vsub h t
  have hM_val : stdPlaneOrientation.areaForm u (M -ᵥ poly 0) =
      t * stdPlaneOrientation.areaForm u d := by
    have hM0 : M -ᵥ poly 0 = (M -ᵥ N) + t • d := by
      dsimp [M, N, d]; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; abel
    simp only [hM0, hMN, map_add, map_smul, stdPlaneOrientation.areaForm_apply_self, mul_zero,
      zero_add, smul_eq_mul]
  have hrev : ∀ p q y : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (q -ᵥ p) (y -ᵥ p) =
        stdPlaneOrientation.areaForm (q -ᵥ p) (y -ᵥ q) := fun p q y ↦ by
    rw [← vsub_add_vsub_cancel y q p, map_add, stdPlaneOrientation.areaForm_apply_self, add_zero]
  have hx0 := mem_closedEdgeHalfPlane_iff.mp (hx_hp 0)
  have hx1 := mem_closedEdgeHalfPlane_iff.mp (hx_hp 1)
  have hx3 := mem_closedEdgeHalfPlane_iff.mp (hx_hp 3)
  have hx3' : 0 ≤ stdPlaneOrientation.areaForm (poly 0 -ᵥ poly 3) (x -ᵥ poly 0) := by
    rw [← hrev (poly 3) (poly 0) x]; simpa [edgeVec_def] using hx3
  have hx1' : 0 ≤ stdPlaneOrientation.areaForm (poly 2 -ᵥ poly 1) (x -ᵥ poly 2) := by
    rw [← hrev (poly 1) (poly 2) x]; simpa [edgeVec_def] using hx1
  have hxN : x -ᵥ N = (x -ᵥ poly 0) - t • d := by
    dsimp [N, d]; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; abel
  by_cases hcut : stdPlaneOrientation.areaForm u (x -ᵥ poly 0) ≤
      t * stdPlaneOrientation.areaForm u d
  · left; rw [(isTrapezoid_lowerCut h ht).isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane]
    refine mem_iInter.mpr fun i ↦ mem_closedEdgeHalfPlane_iff.mpr ?_
    rw [edgeVec_def]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, finRotate_apply, Fin.reduceAdd, trapezoidLowerCut_zero, trapezoidLowerCut_one,
      trapezoidLowerCut_two, trapezoidLowerCut_three]
    · exact hx0
    · rw [show M -ᵥ poly 1 = t • (poly 2 -ᵥ poly 1) by
        dsimp [M]; simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg ht.1.le hx1
    · rw [show N -ᵥ M = (-α) • u by rw [← neg_vsub_eq_vsub_rev M N, hMN, neg_smul],
        show x -ᵥ M = (x -ᵥ poly 0) - (M -ᵥ poly 0) from (vsub_sub_vsub_cancel_right _ _ _).symm]
      simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul, hM_val]; nlinarith
    · have h03d : stdPlaneOrientation.areaForm (poly 0 -ᵥ poly 3) d = 0 := by
        rw [show d = -(poly 0 -ᵥ poly 3) from (neg_vsub_eq_vsub_rev (poly 0) (poly 3)).symm,
          map_neg, stdPlaneOrientation.areaForm_apply_self, neg_zero]
      rw [show poly 0 -ᵥ N = t • (poly 0 -ᵥ poly 3) by
        dsimp [N]; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module, hxN]
      simp only [map_smul, map_sub, LinearMap.smul_apply, h03d, mul_zero, sub_zero, smul_eq_mul]
      exact mul_nonneg ht.1.le hx3'
  · right; push Not at hcut
    rw [(isTrapezoid_upperCut h ht).isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane]
    refine mem_iInter.mpr fun i ↦ mem_closedEdgeHalfPlane_iff.mpr ?_
    rw [edgeVec_def]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, finRotate_apply, Fin.reduceAdd, trapezoidUpperCut_zero, trapezoidUpperCut_one,
      trapezoidUpperCut_two, trapezoidUpperCut_three]
    · rw [hMN, hxN]; simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul]; nlinarith
    · rw [lineMap_vsub_right, show x -ᵥ M = (x -ᵥ poly 2) + (1 - t) • (poly 2 -ᵥ poly 1) by
        rw [← lineMap_vsub_right, vsub_add_vsub_cancel]]
      simp only [map_smul, map_add, LinearMap.smul_apply, stdPlaneOrientation.areaForm_apply_self,
        mul_zero, add_zero, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr ht.2.le) hx1'
    · exact mem_closedEdgeHalfPlane_iff.mp (hx_hp 2)
    · rw [show N -ᵥ poly 3 = (1 - t) • (poly 0 -ᵥ poly 3) by
        dsimp [N]; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; module]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr ht.2.le) hx3
/-- The intersection of the lower and upper cut hulls in `ℝ²` lies on the transversal line. -/
theorem hull_lowerCut_inter_upperCut_subset {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsTrapezoid stdPlaneOrientation poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (trapezoidLowerCut poly t).hull ℝ ∩ (trapezoidUpperCut poly t).hull ℝ ⊆
      (line[ℝ, AffineMap.lineMap (poly 0) (poly 3) t,
        AffineMap.lineMap (poly 1) (poly 2) t] : Set (EuclideanSpace ℝ (Fin 2))) := by
  set N := AffineMap.lineMap (poly 0) (poly 3) t; set M := AffineMap.lineMap (poly 1) (poly 2) t
  have hne : N ≠ M := dist_pos.mp (by
    simpa [trapezoidUpperCut_zero, trapezoidUpperCut_one] using
      (isTrapezoid_upperCut h ht).base_pos)
  intro x ⟨hxl, hxu⟩
  have hx_l := mem_iInter.mp
    ((isTrapezoid_lowerCut h ht).isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane ▸ hxl) 2
  have hx_u := mem_iInter.mp
    ((isTrapezoid_upperCut h ht).isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane ▸ hxu) 0
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    trapezoidLowerCut_two, trapezoidLowerCut_three, trapezoidUpperCut_zero,
    trapezoidUpperCut_one] at hx_l hx_u
  have h1 : stdPlaneOrientation.areaForm (M -ᵥ N) (x -ᵥ N) ≤ 0 := by
    rw [← neg_vsub_eq_vsub_rev M N, show x -ᵥ M = (x -ᵥ N) - (M -ᵥ N) from
      (vsub_sub_vsub_cancel_right _ _ _).symm, map_neg, LinearMap.neg_apply, map_sub,
      stdPlaneOrientation.areaForm_apply_self, sub_zero] at hx_l; linarith
  exact areaForm_mem_line hne (le_antisymm h1 hx_u)
/-- The intersection of the lower and upper cut hulls in `ℝ²` has Lebesgue measure `0`. -/
theorem volume_hull_lowerCut_inter_upperCut {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsTrapezoid stdPlaneOrientation poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume ((trapezoidLowerCut poly t).hull ℝ ∩ (trapezoidUpperCut poly t).hull ℝ) = 0 :=
  measure_mono_null (hull_lowerCut_inter_upperCut_subset h ht)
    (volume_affineSpan_pair_eq_zero _ _)
/-- Planar Lebesgue measure additivity across the transversal cut. -/
theorem measureReal_lowerCut_add_upperCut {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsTrapezoid stdPlaneOrientation poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume.real ((trapezoidLowerCut poly t).hull ℝ) +
        volume.real ((trapezoidUpperCut poly t).hull ℝ) =
      volume.real (poly.hull ℝ) := by
  rw [← hull_lowerCut_union_upperCut h ht]
  exact (measureReal_union₀ (trapezoidUpperCut poly t).isCompact_hull.nullMeasurableSet
    (volume_hull_lowerCut_inter_upperCut h ht)
    (trapezoidLowerCut poly t).isCompact_hull.measure_lt_top.ne
    (trapezoidUpperCut poly t).isCompact_hull.measure_lt_top.ne).symm

end PlaneMeasure

end Transversal

/-! ### Section 3: Main Theorem (`BabT`) and Unit Square Counterexample -/

section MainTheorem

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

private lemma cut_signedArea_sub {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (trapezoidLowerCut poly t).signedArea o - (trapezoidUpperCut poly t).signedArea o =
      2⁻¹ * h.height * ((dist (poly 0) (poly 1) + trapezoidTransversalLength poly t) * t -
        (trapezoidTransversalLength poly t + dist (poly 3) (poly 2)) * (1 - t)) := by
  rw [(isTrapezoid_lowerCut h ht).signedArea_eq, (isTrapezoid_upperCut h ht).signedArea_eq,
    height_lowerCut h ht, height_upperCut h ht]
  simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_three,
    trapezoidLowerCut_two, trapezoidUpperCut_zero, trapezoidUpperCut_one,
    trapezoidUpperCut_three, trapezoidUpperCut_two]
  change 2⁻¹ * (dist (poly 0) (poly 1) + trapezoidTransversalLength poly t) * (t * h.height) -
    2⁻¹ * (trapezoidTransversalLength poly t + dist (poly 3) (poly 2)) * ((1 - t) * h.height) = _
  ring
/-- Unconditional necessity for signed area: if the transversal at `t ∈ (0, 1)` bisects the
signed area of a trapezoid, then `a ^ 2 + c ^ 2 = 2 * b ^ 2` (even when `a = c`). -/
theorem IsTrapezoid.sq_add_sq_eq_two_mul_sq_of_bisects {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 4} (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hbis : (trapezoidLowerCut poly t).signedArea o = (trapezoidUpperCut poly t).signedArea o) :
    dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2 =
      2 * trapezoidTransversalLength poly t ^ 2 := by
  have hdiff := cut_signedArea_sub h ht; have hb := transversalLength_eq h ht
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  set b := trapezoidTransversalLength poly t
  have h0 : 2⁻¹ * h.height * ((a + b) * t - (b + c) * (1 - t)) = 0 := by linarith
  have heq : (a + b) * t = (b + c) * (1 - t) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) h.height_pos.ne'))
  linear_combination (a - c) * heq - (a + 2 * b + c) * hb
/-- Unconditional necessity for planar Lebesgue hull measure in `ℝ²`. -/
theorem IsTrapezoid.sq_add_sq_eq_two_mul_sq_of_bisects_hull
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsTrapezoid stdPlaneOrientation poly)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hbis : volume.real ((trapezoidLowerCut poly t).hull ℝ) =
      volume.real ((trapezoidUpperCut poly t).hull ℝ)) :
    dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2 =
      2 * trapezoidTransversalLength poly t ^ 2 := by
  rw [(isTrapezoid_lowerCut h ht).isStrictlyPosConvex.measureReal_hull_eq_signedArea,
    (isTrapezoid_upperCut h ht).isStrictlyPosConvex.measureReal_hull_eq_signedArea] at hbis
  exact h.sq_add_sq_eq_two_mul_sq_of_bisects ht hbis
/-- Babylonian Bisection Characterization (`BabT`) for signed area when `a ≠ c`. -/
theorem IsTrapezoid.bisects_iff_sq_add_sq_eq_two_mul_sq {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 4} (h : IsTrapezoid o poly)
    (hac : dist (poly 0) (poly 1) ≠ dist (poly 3) (poly 2)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (trapezoidLowerCut poly t).signedArea o = (trapezoidUpperCut poly t).signedArea o ↔
      dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2 =
        2 * trapezoidTransversalLength poly t ^ 2 := by
  refine ⟨h.sq_add_sq_eq_two_mul_sq_of_bisects ht, fun hsq ↦ ?_⟩
  have hdiff := cut_signedArea_sub h ht; have hb := transversalLength_eq h ht
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  set b := trapezoidTransversalLength poly t
  have hmul : (a - c) * ((a + b) * t - (b + c) * (1 - t)) = 0 := by
    linear_combination hsq + (a + 2 * b + c) * hb
  have heq : (a + b) * t - (b + c) * (1 - t) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hac)
  rw [heq, mul_zero] at hdiff; exact sub_eq_zero.mp hdiff
/-- Babylonian Bisection Characterization (`BabT`) for planar Lebesgue hull measure in `ℝ²` when
`a ≠ c`. -/
theorem IsTrapezoid.bisects_hull_iff_sq_add_sq_eq_two_mul_sq
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsTrapezoid stdPlaneOrientation poly)
    (hac : dist (poly 0) (poly 1) ≠ dist (poly 3) (poly 2)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume.real ((trapezoidLowerCut poly t).hull ℝ) =
        volume.real ((trapezoidUpperCut poly t).hull ℝ) ↔
      dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2 =
        2 * trapezoidTransversalLength poly t ^ 2 := by
  rw [(isTrapezoid_lowerCut h ht).isStrictlyPosConvex.measureReal_hull_eq_signedArea,
    (isTrapezoid_upperCut h ht).isStrictlyPosConvex.measureReal_hull_eq_signedArea]
  exact h.bisects_iff_sq_add_sq_eq_two_mul_sq hac ht
/-- Unique existence of the bisecting parallel transversal when `a ≠ c`. -/
theorem IsTrapezoid.exists_bisecting_transversal {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P 4} (h : IsTrapezoid o poly)
    (hac : dist (poly 0) (poly 1) ≠ dist (poly 3) (poly 2)) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      (trapezoidLowerCut poly t).signedArea o = (trapezoidUpperCut poly t).signedArea o ∧
      trapezoidTransversalLength poly t ^ 2 =
        (dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2) / 2 := by
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  have ha : 0 < a := h.base_pos; have hc : 0 < c := h.topBase_pos
  set b0 := Real.sqrt ((a ^ 2 + c ^ 2) / 2)
  have hb0_sq : b0 ^ 2 = (a ^ 2 + c ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hb0_pos : 0 < b0 := Real.sqrt_pos.mpr (by positivity)
  set t0 := (a - b0) / (a - c)
  have ht0_mem : t0 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlt1 : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 < (a ^ 2 + c ^ 2) / 2 → x < b0 :=
      fun hx hxy ↦ (Real.sqrt_sq hx).symm ▸ Real.sqrt_lt_sqrt (by positivity) hxy
    have hlt2 : ∀ {x : ℝ}, 0 ≤ x → (a ^ 2 + c ^ 2) / 2 < x ^ 2 → b0 < x :=
      fun hx hxy ↦ (Real.sqrt_sq hx).symm ▸ Real.sqrt_lt_sqrt (by positivity) hxy
    rcases lt_or_gt_of_ne hac with hlt | hgt
    · exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr (hlt1 ha.le (by nlinarith))) (sub_neg.mpr hlt),
        (div_lt_one_of_neg (sub_neg.mpr hlt)).mpr (by linarith [hlt2 hc.le (by nlinarith)])⟩
    · exact ⟨div_pos (sub_pos.mpr (hlt2 ha.le (by nlinarith))) (sub_pos.mpr hgt),
        (div_lt_one (sub_pos.mpr hgt)).mpr (by linarith [hlt1 hc.le (by nlinarith)])⟩
  have hb_at_t0 : trapezoidTransversalLength poly t0 = b0 := by
    rw [transversalLength_eq h ht0_mem]; change (1 - t0) * a + t0 * c = b0
    dsimp [t0]; have hne := sub_ne_zero.mpr hac; field_simp; ring
  refine ⟨t0, ⟨ht0_mem, (h.bisects_iff_sq_add_sq_eq_two_mul_sq hac ht0_mem).mpr
    (by rw [hb_at_t0, hb0_sq]; ring), by rw [hb_at_t0, hb0_sq]⟩, fun t ⟨ht_mem, _, hsq_t⟩ ↦ ?_⟩
  have hb_pos : 0 < trapezoidTransversalLength poly t := by
    rw [transversalLength_eq h ht_mem]
    exact add_pos (mul_pos (sub_pos.mpr ht_mem.2) ha) (mul_pos ht_mem.1 hc)
  have hb_eq : (1 - t) * a + t * c = b0 := by
    rw [← transversalLength_eq h ht_mem]
    exact (sq_eq_sq₀ hb_pos.le hb0_pos.le).mp (hsq_t.trans hb0_sq.symm)
  have hb0_eq : (1 - t0) * a + t0 * c = b0 := by rw [← hb_at_t0, transversalLength_eq h ht0_mem]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (t - t0) * (c - a) = 0)).resolve_right
    (sub_ne_zero.mpr hac.symm))
/-- Unique existence of the bisecting transversal for planar Lebesgue hull measure in `ℝ²`. -/
theorem IsTrapezoid.exists_bisecting_transversal_hull
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsTrapezoid stdPlaneOrientation poly)
    (hac : dist (poly 0) (poly 1) ≠ dist (poly 3) (poly 2)) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      volume.real ((trapezoidLowerCut poly t).hull ℝ) =
        volume.real ((trapezoidUpperCut poly t).hull ℝ) ∧
      trapezoidTransversalLength poly t ^ 2 =
        (dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2) / 2 := by
  obtain ⟨t, ⟨ht, hbis, hsq⟩, huniq⟩ := h.exists_bisecting_transversal hac
  have hiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, volume.real ((trapezoidLowerCut poly s).hull ℝ) =
      volume.real ((trapezoidUpperCut poly s).hull ℝ) ↔
      (trapezoidLowerCut poly s).signedArea stdPlaneOrientation =
        (trapezoidUpperCut poly s).signedArea stdPlaneOrientation := fun s hs ↦ by
    rw [(isTrapezoid_lowerCut h hs).isStrictlyPosConvex.measureReal_hull_eq_signedArea,
      (isTrapezoid_upperCut h hs).isStrictlyPosConvex.measureReal_hull_eq_signedArea]
  exact ⟨t, ⟨ht, (hiff t ht).mpr hbis, hsq⟩,
    fun s ⟨hs, hs_bis, hs_sq⟩ ↦ huniq s ⟨hs, (hiff s hs).mp hs_bis, hs_sq⟩⟩
private lemma dist_r2_vec (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma dist_r2_horiz (x₁ x₂ y : ℝ) :
    dist (!₂[x₁, y] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y] = |x₁ - x₂| := by
  simp [dist_r2_vec, Real.sqrt_sq_eq_abs]
/-- `unitSquarePolygon` satisfies `IsTrapezoid stdPlaneOrientation`. -/
theorem unitSquare_isTrapezoid : IsTrapezoid stdPlaneOrientation unitSquarePolygon := by
  rw [isTrapezoid_iff]; simp only [unitSquarePolygon_zero, unitSquarePolygon_one,
    unitSquarePolygon_two, unitSquarePolygon_three, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, ?_, by norm_num⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct]
/-- Equal-base counterexample: on the unit square (`a = c = 1`), the cut at `t = 1 / 3` satisfies
`a ^ 2 + c ^ 2 = 2 * b ^ 2`, yet the lower hull has area `1 / 3` and the upper hull has area
`2 / 3`. -/
theorem unitSquare_not_bisects_at_one_third :
    (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      dist (unitSquarePolygon 0) (unitSquarePolygon 1) ^ 2 +
          dist (unitSquarePolygon 3) (unitSquarePolygon 2) ^ 2 =
        2 * trapezoidTransversalLength unitSquarePolygon (1 / 3) ^ 2 ∧
      volume.real ((trapezoidLowerCut unitSquarePolygon (1 / 3)).hull ℝ) = 1 / 3 ∧
      volume.real ((trapezoidUpperCut unitSquarePolygon (1 / 3)).hull ℝ) = 2 / 3 ∧
      volume.real ((trapezoidLowerCut unitSquarePolygon (1 / 3)).hull ℝ) ≠
        volume.real ((trapezoidUpperCut unitSquarePolygon (1 / 3)).hull ℝ) := by
  have ht : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ha : dist (unitSquarePolygon 0) (unitSquarePolygon 1) = 1 := by
    rw [unitSquarePolygon_zero, unitSquarePolygon_one, dist_r2_horiz]; norm_num
  have hc : dist (unitSquarePolygon 3) (unitSquarePolygon 2) = 1 := by
    rw [unitSquarePolygon_three, unitSquarePolygon_two, dist_r2_horiz]; norm_num
  have hb : trapezoidTransversalLength unitSquarePolygon (1 / 3) = 1 := by
    rw [transversalLength_eq unitSquare_isTrapezoid ht, ha, hc]; norm_num
  have hH : unitSquare_isTrapezoid.height = 1 := by
    rw [IsTrapezoid.height_def, ha]; simp [vsub_eq_sub]
  have hl : volume.real ((trapezoidLowerCut unitSquarePolygon (1 / 3)).hull ℝ) = 1 / 3 := by
    rw [(isTrapezoid_lowerCut unitSquare_isTrapezoid ht).measureReal_hull_eq,
      height_lowerCut unitSquare_isTrapezoid ht, hH]
    simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_three,
      trapezoidLowerCut_two, ← trapezoidTransversalLength_def]; rw [ha, hb]; norm_num
  have hu : volume.real ((trapezoidUpperCut unitSquarePolygon (1 / 3)).hull ℝ) = 2 / 3 := by
    rw [(isTrapezoid_upperCut unitSquare_isTrapezoid ht).measureReal_hull_eq,
      height_upperCut unitSquare_isTrapezoid ht, hH]
    simp only [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidUpperCut_three,
      trapezoidUpperCut_two, ← trapezoidTransversalLength_def]; rw [hc, hb]; norm_num
  exact ⟨ht, by rw [ha, hc, hb]; norm_num, hl, hu, by rw [hl, hu]; norm_num⟩

end MainTheorem

end Papers.arxiv_2608_29659
