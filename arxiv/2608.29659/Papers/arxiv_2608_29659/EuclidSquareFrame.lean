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

public import Papers.arxiv_2608_29659.Trapezoid
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Similarity
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Euclid's Triangle-Completion Proof, Square-Frame Proof, and IM 58045 Examples

Formalization of Euclid's *Division of Figures* derivation, the forty-five-degree concentric
square-frame proof with general affine reduction, and the concrete tablet IM 58045 examples from
`trapez.tex` (`arXiv:2608.29659v1`), proved under standard Lean
axioms.

## Main declarations

- `apexOfTopLt`, `IsTrapezoid.triBot`, `IsTrapezoid.triMid`, `IsTrapezoid.triTop`,
  `similar_triangle_volume_div_base_sq`, `euclid_bisection_sq_add_sq_eq`: completion of a trapezoid
  with `c < a` to apex `S`, similarity of partial triangles, squared-base area proportionality, and
  deduction of `a ^ 2 + c ^ 2 = 2 * b ^ 2`.
- `symmetric45Trapezoid`, `symmetric45Trapezoid_base_angles`, `rot90`,
  `symmetric45Trapezoid_four_copies_cover`, `four_mul_measureReal_symmetric45Trapezoid`,
  `IsTrapezoid.affineEquivToSymmetric45`, `IsTrapezoid.affineReduction_bisects_iff`: concentric
  square-frame area identity `4 * area = a ^ 2 - b ^ 2`, genuine `π / 4` base angles, and affine
  reduction of an arbitrary trapezoid with `c < a`.
- `im58045Trapezoid45`, `im58045Trapezoid45_bisection`, `im58045Trapezoid45_cuts_and_angles`,
  `im58045Trapezoid12`, `im58045Trapezoid12_bisection`: concrete verification of the `(17, 13, 7)`
  trapezoids of heights `5` (partial heights `2` and `3`, base angles `π / 4`) and `12`.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), lines 37-43, 66-88, and
  section `\label{S1}` ("Euclid", lines 90-200, including `\label{AbbTTE}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29659

open Module Set MeasureTheory Polygon EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry Similar

private lemma volume_affineSpan_pair_eq_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    volume (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  refine Measure.addHaar_affineSubspace volume line[ℝ, x, y] fun htop ↦ ?_
  have hdir : finrank ℝ line[ℝ, x, y].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hxy : x -ᵥ y = 0
    · rw [hxy, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hxy).le
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir; omega

private lemma dist_r2_vec (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_r2_horiz (x₁ x₂ y : ℝ) :
    dist (!₂[x₁, y] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y] = |x₁ - x₂| := by
  simp [dist_r2_vec, Real.sqrt_sq_eq_abs]

/-! ### Section 4: Euclid's Completion to Triangle `ABS` -/

section EuclidProof

section ApexBase

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Apex `S` obtained by extending the non-parallel legs `A → D` and `B → C` of a trapezoid
with `dist (poly 3) (poly 2) < dist (poly 0) (poly 1)`. -/
noncomputable def apexOfTopLt (poly : Polygon P 4) : P :=
  (dist (poly 0) (poly 1) / (dist (poly 0) (poly 1) - dist (poly 3) (poly 2))) •
    (poly 3 -ᵥ poly 0) +ᵥ poly 0
/-- Definitional unfolding of `apexOfTopLt`. -/
theorem apexOfTopLt_def (poly : Polygon P 4) :
    apexOfTopLt poly = (dist (poly 0) (poly 1) /
      (dist (poly 0) (poly 1) - dist (poly 3) (poly 2))) • (poly 3 -ᵥ poly 0) +ᵥ poly 0 := by rfl
/-- `apexOfTopLt poly` lies on the left lateral line `line[ℝ, poly 0, poly 3]`. -/
theorem apexOfTopLt_mem_leftLine (poly : Polygon P 4) :
    apexOfTopLt poly ∈ (line[ℝ, poly 0, poly 3] : Set P) := by
  rw [apexOfTopLt_def, ← AffineMap.lineMap_apply]
  exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
private lemma similar_of_vsub_smul {S p₁ p₂ q₁ q₂ : P} {r : ℝ} (hr : 0 < r)
    (h1 : p₁ -ᵥ S = r • (q₁ -ᵥ S)) (h2 : p₂ -ᵥ S = r • (q₂ -ᵥ S)) :
    ![S, p₁, p₂] ∼ ![S, q₁, q₂] := by
  refine Similar.of_exists_pos_dist_eq ⟨r, hr, fun i j ↦ ?_⟩
  have hpt : ∀ k : Fin 3, ![S, p₁, p₂] k -ᵥ S = r • (![S, q₁, q₂] k -ᵥ S) := fun k ↦ by
    fin_cases k <;> [simp; exact h1; exact h2]
  rw [dist_eq_norm_vsub E, dist_eq_norm_vsub E,
    ← vsub_sub_vsub_cancel_right (![S, p₁, p₂] i) _ S, hpt i, hpt j, ← smul_sub,
    vsub_sub_vsub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

end ApexBase

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- `apexOfTopLt poly` lies on the right lateral line `line[ℝ, poly 1, poly 2]`. -/
theorem apexOfTopLt_mem_rightLine {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    apexOfTopLt poly ∈ (line[ℝ, poly 1, poly 2] : Set P) := by
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  have ha_ne : a ≠ 0 := h.base_pos.ne'; have hsub_ne : a - c ≠ 0 := (sub_pos.mpr hca).ne'
  have heq : apexOfTopLt poly = AffineMap.lineMap (poly 1) (poly 2) (a / (a - c)) := by
    apply vsub_left_injective (p := poly 0); dsimp only
    rw [apexOfTopLt_def, vadd_vsub, AffineMap.lineMap_apply, vadd_vsub_assoc,
      show poly 2 -ᵥ poly 1 = (c / a - 1) • (poly 1 -ᵥ poly 0) + (poly 3 -ᵥ poly 0) by
        rw [← vsub_sub_vsub_cancel_right (poly 2) (poly 1) (poly 0),
          ← vsub_add_vsub_cancel (poly 2) (poly 3) (poly 0), h.topEdge_eq_smul_bottomEdge,
          sub_smul, one_smul]; abel,
      smul_add, smul_smul, show a / (a - c) * (c / a - 1) = -1 by field_simp; ring,
      neg_one_smul]; abel
  rw [heq]
  exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)

namespace IsTrapezoid

private lemma apex_vsub_laws {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) (t : ℝ) :
    (poly 3 -ᵥ apexOfTopLt poly =
        (dist (poly 3) (poly 2) / dist (poly 0) (poly 1)) • (poly 0 -ᵥ apexOfTopLt poly) ∧
      poly 2 -ᵥ apexOfTopLt poly =
        (dist (poly 3) (poly 2) / dist (poly 0) (poly 1)) • (poly 1 -ᵥ apexOfTopLt poly)) ∧
    (AffineMap.lineMap (poly 0) (poly 3) t -ᵥ apexOfTopLt poly =
        (((1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2)) /
          dist (poly 0) (poly 1)) • (poly 0 -ᵥ apexOfTopLt poly) ∧
      AffineMap.lineMap (poly 1) (poly 2) t -ᵥ apexOfTopLt poly =
        (((1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2)) /
          dist (poly 0) (poly 1)) • (poly 1 -ᵥ apexOfTopLt poly)) := by
  set S := apexOfTopLt poly; set a := dist (poly 0) (poly 1)
  set c := dist (poly 3) (poly 2); set b := (1 - t) * a + t * c
  have ha_ne : a ≠ 0 := h.base_pos.ne'; have hsub_ne : a - c ≠ 0 := (sub_pos.mpr hca).ne'
  have hAS : poly 0 -ᵥ S = (-(a / (a - c))) • (poly 3 -ᵥ poly 0) := by
    dsimp [S]; rw [apexOfTopLt_def, ← neg_vsub_eq_vsub_rev, vadd_vsub, ← neg_smul]
  have hBS : poly 1 -ᵥ S = (poly 1 -ᵥ poly 0) - (a / (a - c)) • (poly 3 -ᵥ poly 0) := by
    rw [← vsub_add_vsub_cancel (poly 1) (poly 0) S, hAS, neg_smul]; abel
  have hDS : poly 3 -ᵥ S = (-(c / (a - c))) • (poly 3 -ᵥ poly 0) := by
    rw [← vsub_add_vsub_cancel (poly 3) (poly 0) S, hAS,
      show (poly 3 -ᵥ poly 0) + (-(a / (a - c))) • (poly 3 -ᵥ poly 0) =
        (1 + -(a / (a - c))) • (poly 3 -ᵥ poly 0) by module]
    congr 1; field_simp; ring
  have hNS : AffineMap.lineMap (poly 0) (poly 3) t -ᵥ S =
      (-(b / (a - c))) • (poly 3 -ᵥ poly 0) := by
    rw [AffineMap.lineMap_apply, ← vsub_add_vsub_cancel _ (poly 0) S, vadd_vsub, hAS, ← add_smul]
    congr 1; dsimp [b]; field_simp; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hDS, hAS, smul_smul]; congr 1; field_simp
  · rw [← vsub_add_vsub_cancel (poly 2) (poly 3) S, h.topEdge_eq_smul_bottomEdge, hDS, neg_smul,
      hBS, smul_sub, smul_smul, show c / a * (a / (a - c)) = c / (a - c) by field_simp]; abel
  · rw [hNS, hAS, smul_smul]; congr 1; field_simp
  · rw [← vsub_add_vsub_cancel (AffineMap.lineMap (poly 1) (poly 2) t)
      (AffineMap.lineMap (poly 0) (poly 3) t) S, lineMap_transversal_vsub h t, hNS, neg_smul,
      hBS, smul_sub, smul_smul, show b / a * (a / (a - c)) = b / (a - c) by field_simp]; abel
/-- The full completed triangle `ABS = (S, A, B)` when `c < a`. -/
noncomputable def triBot {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    Affine.Triangle ℝ P :=
  ⟨![apexOfTopLt poly, poly 0, poly 1], by
    refine (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp ?_
    have hAS : poly 0 -ᵥ apexOfTopLt poly = (-(dist (poly 0) (poly 1) /
        (dist (poly 0) (poly 1) - dist (poly 3) (poly 2)))) • (poly 3 -ᵥ poly 0) := by
      rw [apexOfTopLt_def, ← neg_vsub_eq_vsub_rev, vadd_vsub, ← neg_smul]
    rw [← vsub_add_vsub_cancel (poly 1) (poly 0) (apexOfTopLt poly), hAS]
    simp only [map_add, map_smul, LinearMap.smul_apply, o.areaForm_apply_self, mul_zero,
      add_zero, o.areaForm_swap (poly 3 -ᵥ poly 0) (poly 1 -ᵥ poly 0), smul_eq_mul, neg_mul_neg]
    exact (mul_pos (div_pos h.base_pos (sub_pos.mpr hca)) h.areaForm_pos).ne'⟩
private lemma apex_tri_indep {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {q₁ q₂ : P} {r : ℝ} (hr : 0 < r)
    (h1 : q₁ -ᵥ apexOfTopLt poly = r • (poly 0 -ᵥ apexOfTopLt poly))
    (h2 : q₂ -ᵥ apexOfTopLt poly = r • (poly 1 -ᵥ apexOfTopLt poly)) :
    AffineIndependent ℝ ![apexOfTopLt poly, q₁, q₂] := by
  refine (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp ?_
  rw [h1, h2]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero hr.ne' (mul_ne_zero hr.ne'
    ((o.areaForm_ne_zero_iff_affineIndependent _ _ _).mpr (h.triBot hca).independent))
/-- The upper apex triangle `SDC = (S, D, C)` when `c < a`. -/
noncomputable def triTop {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    Affine.Triangle ℝ P :=
  ⟨![apexOfTopLt poly, poly 3, poly 2],
    let ⟨⟨hDS, hCS⟩, _⟩ := h.apex_vsub_laws hca 0
    h.apex_tri_indep hca (div_pos h.topBase_pos h.base_pos) hDS hCS⟩
/-- The middle apex triangle `SNM = (S, N, M)` at transversal parameter `t ∈ (0, 1)` when
`c < a`. -/
noncomputable def triMid {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Affine.Triangle ℝ P :=
  ⟨![apexOfTopLt poly, AffineMap.lineMap (poly 0) (poly 3) t,
    AffineMap.lineMap (poly 1) (poly 2) t],
    let ⟨_, ⟨hNS, hMS⟩⟩ := h.apex_vsub_laws hca t
    h.apex_tri_indep hca (transversal_ratio_pos h ht) hNS hMS⟩
section PointsSimp
variable {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
variable (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
@[simp, grind =] theorem triBot_points_zero : (h.triBot hca).points 0 = apexOfTopLt poly := by rfl
@[simp, grind =] theorem triBot_points_one : (h.triBot hca).points 1 = poly 0 := by rfl
@[simp, grind =] theorem triBot_points_two : (h.triBot hca).points 2 = poly 1 := by rfl
@[simp, grind =] theorem triTop_points_zero : (h.triTop hca).points 0 = apexOfTopLt poly := by rfl
@[simp, grind =] theorem triTop_points_one : (h.triTop hca).points 1 = poly 3 := by rfl
@[simp, grind =] theorem triTop_points_two : (h.triTop hca).points 2 = poly 2 := by rfl
@[simp, grind =] theorem triMid_points_zero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (h.triMid hca ht).points 0 = apexOfTopLt poly := by rfl
@[simp, grind =] theorem triMid_points_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (h.triMid hca ht).points 1 = AffineMap.lineMap (poly 0) (poly 3) t := by rfl
@[simp, grind =] theorem triMid_points_two {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (h.triMid hca ht).points 2 = AffineMap.lineMap (poly 1) (poly 2) t := by rfl
end PointsSimp
/-- Similarity of triangles `S D C` and `S A B`. -/
theorem triTop_similar_triBot {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    ![apexOfTopLt poly, poly 3, poly 2] ∼ ![apexOfTopLt poly, poly 0, poly 1] :=
  let ⟨⟨hDS, hCS⟩, _⟩ := h.apex_vsub_laws hca 0
  similar_of_vsub_smul (div_pos h.topBase_pos h.base_pos) hDS hCS
/-- Similarity of triangles `S N M` and `S A B`. -/
theorem triMid_similar_triBot {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ![apexOfTopLt poly, AffineMap.lineMap (poly 0) (poly 3) t,
      AffineMap.lineMap (poly 1) (poly 2) t] ∼ ![apexOfTopLt poly, poly 0, poly 1] :=
  let ⟨_, ⟨hNS, hMS⟩⟩ := h.apex_vsub_laws hca t
  similar_of_vsub_smul (transversal_ratio_pos h ht) hNS hMS

end IsTrapezoid

omit [Fact (finrank ℝ E = 2)] in
/-- Squared-base proportionality of areas for similar triangles:
`T₁.volume / dist (T₁ 1) (T₁ 2) ^ 2 = T₂.volume / dist (T₂ 1) (T₂ 2) ^ 2`. -/
theorem similar_triangle_volume_div_base_sq (t₁ t₂ : Affine.Triangle ℝ P)
    (hsim : ![t₁.points 0, t₁.points 1, t₁.points 2] ∼
      ![t₂.points 0, t₂.points 1, t₂.points 2]) :
    t₁.volume / dist (t₁.points 1) (t₁.points 2) ^ 2 =
      t₂.volume / dist (t₂.points 1) (t₂.points 2) ^ 2 := by
  obtain ⟨r, hr, hdist⟩ := hsim.exists_pos_dist_eq
  have hd01 : dist (t₁.points 0) (t₁.points 1) = r * dist (t₂.points 0) (t₂.points 1) :=
    hdist 0 1
  have hd12 : dist (t₁.points 1) (t₁.points 2) = r * dist (t₂.points 1) (t₂.points 2) :=
    hdist 1 2
  have hne : dist (t₂.points 1) (t₂.points 2) ≠ 0 :=
    dist_ne_zero.mpr (t₂.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  rw [t₁.volume_eq_mul_sin (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2),
    t₂.volume_eq_mul_sin (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2), hd01, hd12, hsim.angle_eq]
  have hr_ne := hr.ne'; field_simp

namespace IsTrapezoid

/-- Area-to-squared-base equality across `triTop`, `triMid`, and `triBot`. -/
theorem tri_volume_ratio {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (h.triTop hca).volume / dist (poly 3) (poly 2) ^ 2 =
        (h.triMid hca ht).volume / trapezoidTransversalLength poly t ^ 2 ∧
      (h.triMid hca ht).volume / trapezoidTransversalLength poly t ^ 2 =
        (h.triBot hca).volume / dist (poly 0) (poly 1) ^ 2 := by
  have h1 := similar_triangle_volume_div_base_sq (h.triTop hca) (h.triBot hca)
    (h.triTop_similar_triBot hca)
  have h2 := similar_triangle_volume_div_base_sq (h.triMid hca ht) (h.triBot hca)
    (h.triMid_similar_triBot hca ht)
  simp only [triTop_points_one, triTop_points_two, triBot_points_one, triBot_points_two,
    triMid_points_one, triMid_points_two, ← trapezoidTransversalLength_def] at h1 h2
  exact ⟨h1.trans h2.symm, h2⟩
private lemma triBot_volume_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    (h.triBot hca).volume = 2⁻¹ * dist (poly 0) (poly 1) ^ 2 /
      (dist (poly 0) (poly 1) - dist (poly 3) (poly 2)) * h.height := by
  have hs : (h.triBot hca).toPolygon.signedArea o = 2⁻¹ * dist (poly 0) (poly 1) ^ 2 /
      (dist (poly 0) (poly 1) - dist (poly 3) (poly 2)) * h.height := by
    rw [Polygon.signedArea_three]
    change 2⁻¹ * o.areaForm (poly 0 -ᵥ apexOfTopLt poly) (poly 1 -ᵥ apexOfTopLt poly) = _
    rw [← vsub_add_vsub_cancel (poly 1) (poly 0) (apexOfTopLt poly), map_add,
      o.areaForm_apply_self, add_zero, apexOfTopLt_def, ← neg_vsub_eq_vsub_rev, vadd_vsub,
      ← neg_smul]
    simp only [map_smul, LinearMap.smul_apply,
      o.areaForm_swap (poly 3 -ᵥ poly 0) (poly 1 -ᵥ poly 0), smul_eq_mul, neg_mul_neg, height_def]
    have ha_ne := h.base_pos.ne'; have hsub_ne := (sub_pos.mpr hca).ne'; field_simp
  rw [← (h.triBot hca).abs_signedArea_toPolygon_eq_volume o, hs, abs_of_pos]
  exact mul_pos (div_pos (mul_pos (by positivity) (sq_pos_of_pos h.base_pos))
    (sub_pos.mpr hca)) h.height_pos
private lemma tri_volume_of_ratio {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {v x : ℝ} (hx : 0 < x)
    (hr : v / x ^ 2 = (h.triBot hca).volume / dist (poly 0) (poly 1) ^ 2) :
    v = 2⁻¹ * x ^ 2 / (dist (poly 0) (poly 1) - dist (poly 3) (poly 2)) * h.height := by
  have ha_ne := h.base_pos.ne'; have hsub_ne := (sub_pos.mpr hca).ne'
  have heq := congrArg (· * x ^ 2) hr
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hx).ne', h.triBot_volume_eq hca] at heq; rw [heq]; field_simp
/-- Euclid's top addition identity: `T_top + T_upper = T_mid`. -/
theorem triTop_add_upperCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (h.triTop hca).volume + (trapezoidUpperCut poly t).signedArea o =
      (h.triMid hca ht).volume := by
  have hb_eq := transversalLength_eq h ht; obtain ⟨hr1, hr2⟩ := h.tri_volume_ratio hca ht
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  set b := trapezoidTransversalLength poly t; have hsub_ne := (sub_pos.mpr hca).ne'
  have hb_pos : 0 < b := by
    simpa [b, trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidTransversalLength_def] using
      (isTrapezoid_upperCut h ht).base_pos
  rw [h.tri_volume_of_ratio hca h.topBase_pos (hr1.trans hr2),
    h.tri_volume_of_ratio hca hb_pos hr2,
    (isTrapezoid_upperCut h ht).signedArea_eq, height_upperCut h ht]
  simp only [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidUpperCut_three,
    trapezoidUpperCut_two, ← trapezoidTransversalLength_def]
  have h1t : (1 - t) * (a - c) = b - c := by linear_combination -hb_eq
  calc 2⁻¹ * c ^ 2 / (a - c) * h.height + 2⁻¹ * (b + c) * ((1 - t) * h.height)
      = 2⁻¹ * h.height * (c ^ 2 + (b + c) * ((1 - t) * (a - c))) / (a - c) := by field_simp
    _ = 2⁻¹ * b ^ 2 / (a - c) * h.height := by rw [h1t]; field_simp; ring
/-- Euclid's bottom subtraction identity: `T_bot - T_lower = T_mid`. -/
theorem triBot_sub_lowerCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (h.triBot hca).volume - (trapezoidLowerCut poly t).signedArea o =
      (h.triMid hca ht).volume := by
  have hb_eq := transversalLength_eq h ht; obtain ⟨_, hr2⟩ := h.tri_volume_ratio hca ht
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  set b := trapezoidTransversalLength poly t; have hsub_ne := (sub_pos.mpr hca).ne'
  have hb_pos : 0 < b := by
    simpa [b, trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidTransversalLength_def] using
      (isTrapezoid_upperCut h ht).base_pos
  rw [h.triBot_volume_eq hca, h.tri_volume_of_ratio hca hb_pos hr2,
    (isTrapezoid_lowerCut h ht).signedArea_eq, height_lowerCut h ht]
  simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_three,
    trapezoidLowerCut_two, ← trapezoidTransversalLength_def]
  have ht_id : t * (a - c) = a - b := by linear_combination hb_eq
  calc 2⁻¹ * a ^ 2 / (a - c) * h.height - 2⁻¹ * (a + b) * (t * h.height)
      = 2⁻¹ * h.height * (a ^ 2 - (a + b) * (t * (a - c))) / (a - c) := by field_simp
    _ = 2⁻¹ * b ^ 2 / (a - c) * h.height := by rw [ht_id]; field_simp; ring

end IsTrapezoid

/-- Euclid's bisection deduction: combining `T_top + T_upper = T_mid`, `T_bot - T_lower = T_mid`,
and `T_top / c^2 = T_mid / b^2 = T_bot / a^2` yields `a ^ 2 + c ^ 2 = 2 * b ^ 2`. -/
theorem euclid_bisection_sq_add_sq_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hbis : (trapezoidLowerCut poly t).signedArea o = (trapezoidUpperCut poly t).signedArea o) :
    dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2 =
      2 * trapezoidTransversalLength poly t ^ 2 := by
  have htop_add := h.triTop_add_upperCut hca ht; have hbot_sub := h.triBot_sub_lowerCut hca ht
  have htri_sum : (h.triTop hca).volume + (h.triBot hca).volume = 2 * (h.triMid hca ht).volume := by
    linarith
  obtain ⟨hr1, hr2⟩ := h.tri_volume_ratio hca ht
  set k := (h.triBot hca).volume / dist (poly 0) (poly 1) ^ 2
  have hk_pos : 0 < k := div_pos (h.triBot_volume_eq hca ▸ mul_pos (div_pos
    (mul_pos (by positivity) (sq_pos_of_pos h.base_pos)) (sub_pos.mpr hca)) h.height_pos)
    (sq_pos_of_pos h.base_pos)
  have hk_bot : (h.triBot hca).volume = k * dist (poly 0) (poly 1) ^ 2 :=
    (div_eq_iff (sq_pos_of_pos h.base_pos).ne').mp rfl
  have hb_pos : 0 < trapezoidTransversalLength poly t := by
    simpa [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidTransversalLength_def] using
      (isTrapezoid_upperCut h ht).base_pos
  rw [(div_eq_iff (sq_pos_of_pos h.topBase_pos).ne').mp (hr1.trans hr2),
    (div_eq_iff (sq_pos_of_pos hb_pos).ne').mp hr2, hk_bot] at htri_sum
  exact mul_left_cancel₀ hk_pos.ne' (by linarith)

end EuclidProof

/-! ### Section 5: Forty-Five-Degree Square-Frame Proof and Affine Reduction -/

section SquareFrameProof

/-- Symmetric `45°`-sloped trapezoid with horizontal bottom base `a` and top base `c`, centered
at the `y`-axis with `45°` lateral edges meeting at the origin. -/
noncomputable def symmetric45Trapezoid (a c : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[-a / 2, -a / 2], !₂[a / 2, -a / 2], !₂[c / 2, -c / 2], !₂[-c / 2, -c / 2]]⟩
/-- Definitional unfolding of `symmetric45Trapezoid`. -/
theorem symmetric45Trapezoid_def (a c : ℝ) :
    symmetric45Trapezoid a c = ⟨![!₂[-a / 2, -a / 2], !₂[a / 2, -a / 2],
      !₂[c / 2, -c / 2], !₂[-c / 2, -c / 2]]⟩ := by rfl
@[simp, grind =] theorem symmetric45Trapezoid_zero (a c : ℝ) :
    symmetric45Trapezoid a c 0 = !₂[-a / 2, -a / 2] := by rfl
@[simp, grind =] theorem symmetric45Trapezoid_one (a c : ℝ) :
    symmetric45Trapezoid a c 1 = !₂[a / 2, -a / 2] := by rfl
@[simp, grind =] theorem symmetric45Trapezoid_two (a c : ℝ) :
    symmetric45Trapezoid a c 2 = !₂[c / 2, -c / 2] := by rfl
@[simp, grind =] theorem symmetric45Trapezoid_three (a c : ℝ) :
    symmetric45Trapezoid a c 3 = !₂[-c / 2, -c / 2] := by rfl
/-- For `0 < c < a`, `symmetric45Trapezoid a c` is a trapezoid relative to
`stdPlaneOrientation`. -/
theorem isTrapezoid_symmetric45Trapezoid {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    IsTrapezoid stdPlaneOrientation (symmetric45Trapezoid a c) := by
  have ha : 0 < a := hc.trans hca; rw [isTrapezoid_iff]
  simp only [symmetric45Trapezoid_zero, symmetric45Trapezoid_one, symmetric45Trapezoid_two,
    symmetric45Trapezoid_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, ?_, by nlinarith⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; nlinarith
/-- The lower cut of `symmetric45Trapezoid a c` at parameter `t` is
`symmetric45Trapezoid a ((1 - t) * a + t * c)`. -/
theorem symmetric45Trapezoid_lowerCut (a c t : ℝ) :
    trapezoidLowerCut (symmetric45Trapezoid a c) t =
      symmetric45Trapezoid a ((1 - t) * a + t * c) := by
  ext i c_idx; fin_cases i <;> fin_cases c_idx <;> simp [AffineMap.lineMap_apply_module] <;> ring
/-- The upper cut of `symmetric45Trapezoid a c` at parameter `t` is
`symmetric45Trapezoid ((1 - t) * a + t * c) c`. -/
theorem symmetric45Trapezoid_upperCut (a c t : ℝ) :
    trapezoidUpperCut (symmetric45Trapezoid a c) t =
      symmetric45Trapezoid ((1 - t) * a + t * c) c := by
  ext i c_idx; fin_cases i <;> fin_cases c_idx <;> simp [AffineMap.lineMap_apply_module] <;> ring
/-- Counterclockwise `90°` rotation on `EuclideanSpace ℝ (Fin 2)` sending `(x, y) ↦ (-y, x)`. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  stdPlaneOrientation.rightAngleRotation
/-- Definitional unfolding of `rot90`. -/
theorem rot90_def : rot90 = stdPlaneOrientation.rightAngleRotation := by rfl
/-- Coordinate action of `rot90`: `rot90 !₂[x, y] = !₂[-y, x]`. -/
@[simp, grind =] theorem rot90_apply_vec (x y : ℝ) : rot90 !₂[x, y] = !₂[-y, x] := by
  apply ext_inner_right ℝ; intro v
  rw [rot90_def, stdPlaneOrientation.inner_rightAngleRotation_left,
    stdPlaneOrientation_areaForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring
private lemma rot90_coords (p : EuclideanSpace ℝ (Fin 2)) :
    rot90 p 0 = -p 1 ∧ rot90 p 1 = p 0 := by
  have hp : p = !₂[p 0, p 1] := by ext i; fin_cases i <;> rfl
  rw [hp, rot90_apply_vec]; simp
private lemma rot90_symm_coords (p : EuclideanSpace ℝ (Fin 2)) :
    rot90.symm p 0 = p 1 ∧ rot90.symm p 1 = -p 0 := by
  have h := rot90_coords (rot90.symm p)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h; exact ⟨h.2.symm, by linarith [h.1]⟩
private lemma rot90_pow_two (q : EuclideanSpace ℝ (Fin 2)) : rot90^[2] q = -q :=
  stdPlaneOrientation.rightAngleRotation_rightAngleRotation q
private lemma rot90_pow_three (q : EuclideanSpace ℝ (Fin 2)) : rot90^[3] q = rot90.symm q := by
  rw [Function.iterate_succ_apply', rot90_pow_two]; apply rot90.injective; simp [rot90_def]
private lemma isometry_rot90_iter : ∀ n : ℕ, Isometry (rot90^[n])
  | 0 => isometry_id
  | n + 1 => by rw [Function.iterate_succ]; exact (isometry_rot90_iter n).comp rot90.isometry
private lemma mem_hull_symmetric45_iff {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (symmetric45Trapezoid a b).hull ℝ ↔ -a / 2 ≤ p 1 ∧ p 1 ≤ -b / 2 ∧ |p 0| ≤ -p 1 := by
  rw [(isTrapezoid_symmetric45Trapezoid hb hba).isStrictlyPosConvex
    |>.hull_eq_iInter_closedEdgeHalfPlane]
  simp only [mem_iInter, mem_closedEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  refine ⟨fun hi ↦ ?_, fun ⟨hy0, hy2, habs⟩ i ↦ ?_⟩
  · have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
    simp only [finRotate_apply, Fin.reduceAdd, symmetric45Trapezoid_zero, symmetric45Trapezoid_one,
      symmetric45Trapezoid_two, symmetric45Trapezoid_three, Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · obtain ⟨_, _⟩ := abs_le.mp habs; fin_cases i <;> simp <;> nlinarith
private noncomputable def rot90Equiv :
    Fin 4 → EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2)
  | 0 => Equiv.refl _ | 1 => rot90.toEquiv | 2 => Equiv.neg _ | 3 => rot90.symm.toEquiv
private lemma rot90_iter_eq_equiv (k : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    rot90^[k.val] p = rot90Equiv k p := by
  fin_cases k <;> simp [rot90Equiv, rot90_pow_two, rot90_pow_three]
private lemma mem_rot90_pow_hull_iff {a b : ℝ} (hb : 0 < b) (hba : b < a) (k : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ ↔
      match k with
      | 0 => -a / 2 ≤ p 1 ∧ p 1 ≤ -b / 2 ∧ |p 0| ≤ -p 1
      | 1 => b / 2 ≤ p 0 ∧ p 0 ≤ a / 2 ∧ |p 1| ≤ p 0
      | 2 => b / 2 ≤ p 1 ∧ p 1 ≤ a / 2 ∧ |p 0| ≤ p 1
      | 3 => -a / 2 ≤ p 0 ∧ p 0 ≤ -b / 2 ∧ |p 1| ≤ -p 0 := by
  have himg : rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ =
      (rot90Equiv k).symm ⁻¹' (symmetric45Trapezoid a b).hull ℝ :=
    (Set.image_congr fun q _ ↦ rot90_iter_eq_equiv k q).trans
      ((rot90Equiv k).image_eq_preimage_symm _)
  rw [himg, mem_preimage, mem_hull_symmetric45_iff hb hba]; fin_cases k
  · rfl
  · dsimp [rot90Equiv]; rw [(rot90_symm_coords p).1, (rot90_symm_coords p).2]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · dsimp [rot90Equiv, Equiv.neg]; rw [abs_neg]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · dsimp [rot90Equiv]; rw [(rot90_coords p).1, (rot90_coords p).2, abs_neg]
/-- Four rotated copies of `symmetric45Trapezoid a b` cover `[-a/2, a/2]^2 \ (-b/2, b/2)^2`. -/
theorem symmetric45Trapezoid_four_copies_cover {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (⋃ k : Fin 4, (rot90^[k.val]) '' (symmetric45Trapezoid a b).hull ℝ) =
      {p : EuclideanSpace ℝ (Fin 2) | max |p 0| |p 1| ≤ a / 2} \
        {p : EuclideanSpace ℝ (Fin 2) | max |p 0| |p 1| < b / 2} := by
  ext p; simp only [mem_iUnion, mem_sdiff, mem_ofPred_eq, not_lt]; constructor
  · rintro ⟨k, hk⟩; rw [mem_rot90_pow_hull_iff hb hba] at hk
    fin_cases k <;> obtain ⟨h1, h2, h3⟩ := hk
    · exact ⟨max_le (h3.trans (by linarith)) (abs_le.mpr ⟨by linarith, by linarith⟩),
        le_max_of_le_right (le_trans (by linarith) (neg_le_abs _))⟩
    · exact ⟨max_le (abs_le.mpr ⟨by linarith, h2⟩) (h3.trans h2),
        le_max_of_le_left (le_trans (by linarith) (le_abs_self _))⟩
    · exact ⟨max_le (h3.trans h2) (abs_le.mpr ⟨by linarith, h2⟩),
        le_max_of_le_right (le_trans (by linarith) (le_abs_self _))⟩
    · exact ⟨max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (h3.trans (by linarith)),
        le_max_of_le_left (le_trans (by linarith) (neg_le_abs _))⟩
  · rintro ⟨hmax_hi, hmax_lo⟩
    have hp0 : |p 0| ≤ a / 2 := (le_max_left _ _).trans hmax_hi
    have hp1 : |p 1| ≤ a / 2 := (le_max_right _ _).trans hmax_hi
    rcases le_total |p 0| |p 1| with hle | hge
    · have hb1 : b / 2 ≤ |p 1| := by simpa [max_eq_right hle] using hmax_lo
      rcases le_total (p 1) 0 with hy0 | hy0
      · exact ⟨0, (mem_rot90_pow_hull_iff hb hba 0 p).mpr ⟨by linarith [abs_le.mp hp1],
          by rw [abs_of_nonpos hy0] at hb1; linarith, by rwa [← abs_of_nonpos hy0]⟩⟩
      · exact ⟨2, (mem_rot90_pow_hull_iff hb hba 2 p).mpr ⟨by rwa [← abs_of_nonneg hy0],
          (le_abs_self (p 1)).trans hp1, by rwa [← abs_of_nonneg hy0]⟩⟩
    · have hb0 : b / 2 ≤ |p 0| := by simpa [max_eq_left hge] using hmax_lo
      rcases le_total (p 0) 0 with hx0 | hx0
      · exact ⟨3, (mem_rot90_pow_hull_iff hb hba 3 p).mpr ⟨by linarith [abs_le.mp hp0],
          by rw [abs_of_nonpos hx0] at hb0; linarith, by rwa [← abs_of_nonpos hx0]⟩⟩
      · exact ⟨1, (mem_rot90_pow_hull_iff hb hba 1 p).mpr ⟨by rwa [← abs_of_nonneg hx0],
          (le_abs_self (p 0)).trans hp0, by rwa [← abs_of_nonneg hx0]⟩⟩
private noncomputable def centeredSquarePoly (r : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[-r / 2, -r / 2], !₂[r / 2, -r / 2], !₂[r / 2, r / 2], !₂[-r / 2, r / 2]]⟩
private lemma isTrapezoid_centeredSquarePoly {r : ℝ} (hr : 0 < r) :
    IsTrapezoid stdPlaneOrientation (centeredSquarePoly r) := by
  rw [isTrapezoid_iff]; simp only [centeredSquarePoly, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val]
  refine ⟨by ring, ?_, by nlinarith⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; nlinarith
private lemma mem_hull_centeredSquarePoly_iff {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (centeredSquarePoly r).hull ℝ ↔ max |p 0| |p 1| ≤ r / 2 := by
  rw [(isTrapezoid_centeredSquarePoly hr).isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane]
  simp only [mem_iInter, mem_closedEdgeHalfPlane_iff, edgeVec_def, centeredSquarePoly, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  refine ⟨fun hi ↦ ?_, fun hmax i ↦ ?_⟩
  · have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
    simp only [finRotate_apply, Fin.reduceAdd, Matrix.cons_val] at h0 h1 h2 h3
    exact max_le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  · obtain ⟨_, _⟩ := abs_le.mp ((le_max_left _ _).trans hmax)
    obtain ⟨_, _⟩ := abs_le.mp ((le_max_right _ _).trans hmax)
    fin_cases i <;> simp <;> nlinarith
private lemma measureReal_hull_centeredSquarePoly {r : ℝ} (hr : 0 < r) :
    volume.real ((centeredSquarePoly r).hull ℝ) = r ^ 2 := by
  rw [(isTrapezoid_centeredSquarePoly hr).measureReal_hull_eq, IsTrapezoid.height_def]
  have hd : ∀ y : ℝ, dist (!₂[-r / 2, y] : EuclideanSpace ℝ (Fin 2)) !₂[r / 2, y] = r := fun y ↦ by
    rw [dist_r2_horiz, show -r / 2 - r / 2 = -r by ring, abs_neg, abs_of_pos hr]
  rw [show dist (centeredSquarePoly r 0) (centeredSquarePoly r 1) = r from hd (-r / 2),
    show dist (centeredSquarePoly r 3) (centeredSquarePoly r 2) = r from hd (r / 2)]
  simp only [centeredSquarePoly, vsub_eq_sub, stdPlaneOrientation_areaForm_apply,
    PiLp.sub_apply, Matrix.cons_val]; have hr_ne := hr.ne'; field_simp; ring
private lemma mem_lineMap_r2_of {p x y : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h0 : p 0 = (AffineMap.lineMap x y t) 0) (h1 : p 1 = (AffineMap.lineMap x y t) 1) :
    p ∈ (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin 2))) :=
  (by ext k; fin_cases k <;> assumption : p = AffineMap.lineMap x y t) ▸
    AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
private lemma volume_setOf_coord_eq_zero (i : Fin 2) (c : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p i = c} = 0 := by
  fin_cases i
  · exact measure_mono_null (fun p (hp : p 0 = c) ↦ mem_lineMap_r2_of (x := !₂[c, 0])
      (y := !₂[c, 1]) (t := p 1) (by simp [AffineMap.lineMap_apply_module, hp]; ring)
      (by simp [AffineMap.lineMap_apply_module])) (volume_affineSpan_pair_eq_zero _ _)
  · exact measure_mono_null (fun p (hp : p 1 = c) ↦ mem_lineMap_r2_of (x := !₂[0, c])
      (y := !₂[1, c]) (t := p 0) (by simp [AffineMap.lineMap_apply_module])
      (by simp [AffineMap.lineMap_apply_module, hp]; ring)) (volume_affineSpan_pair_eq_zero _ _)
private lemma volume_rot90_iterate_inter_eq_zero {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {j k : Fin 4} (hjk : j ≠ k) :
    volume ((rot90^[j.val] '' (symmetric45Trapezoid a b).hull ℝ) ∩
      (rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ)) = 0 := by
  refine measure_mono_null
    (t := (line[ℝ, (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 1]] : Set _) ∪
      (line[ℝ, (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, -1]] : Set _)) (fun p ⟨hpj, hpk⟩ ↦ ?_)
    (measure_union_null (volume_affineSpan_pair_eq_zero _ _) (volume_affineSpan_pair_eq_zero _ _))
  rw [mem_rot90_pow_hull_iff hb hba] at hpj hpk
  have hdiag : p 0 = p 1 ∨ p 0 = -p 1 := by
    fin_cases j <;> fin_cases k <;> dsimp only at hpj hpk
    all_goals (try exact (hjk rfl).elim)
    all_goals (
      obtain ⟨hj1, hj2, hj3⟩ := hpj
      obtain ⟨hk1, hk2, hk3⟩ := hpk
      obtain ⟨hj3a, hj3b⟩ := abs_le.mp hj3
      obtain ⟨hk3a, hk3b⟩ := abs_le.mp hk3
      first | linarith | exact Or.inl (by linarith) | exact Or.inr (by linarith))
  rcases hdiag with h1 | h1
  · exact Or.inl (mem_lineMap_r2_of (t := p 0) (by simp [AffineMap.lineMap_apply_module])
      (by simp [AffineMap.lineMap_apply_module, h1]))
  · exact Or.inr (mem_lineMap_r2_of (t := p 0) (by simp [AffineMap.lineMap_apply_module])
      (by simp [AffineMap.lineMap_apply_module, h1]))
/-- Four-copy square-frame area identity:
`4 * volume.real ((symmetric45Trapezoid a b).hull ℝ) = a ^ 2 - b ^ 2`. -/
theorem four_mul_measureReal_symmetric45Trapezoid {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    4 * volume.real ((symmetric45Trapezoid a b).hull ℝ) = a ^ 2 - b ^ 2 := by
  have ha : 0 < a := hb.trans hba
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ k ∈ (Finset.univ : Finset (Fin 4)), rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ
  have hU_eq : U = {p | max |p 0| |p 1| ≤ a / 2} \ {p | max |p 0| |p 1| < b / 2} := by
    simpa [U] using symmetric45Trapezoid_four_copies_cover hb hba
  have hsq_union : (centeredSquarePoly a).hull ℝ = (centeredSquarePoly b).hull ℝ ∪ U := by
    ext p; rw [mem_union, mem_hull_centeredSquarePoly_iff ha, mem_hull_centeredSquarePoly_iff hb,
      hU_eq, mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, not_lt]
    exact ⟨fun hle ↦ (le_or_gt (max |p 0| |p 1|) (b / 2)).imp_right fun hgt ↦ ⟨hle, hgt.le⟩,
      fun h ↦ h.elim (fun hle ↦ hle.trans (by linarith)) And.left⟩
  have hsq_inter : volume ((centeredSquarePoly b).hull ℝ ∩ U) = 0 := by
    refine measure_mono_null (t := {p : EuclideanSpace ℝ (Fin 2) | p 0 = b / 2} ∪
        {p | p 0 = -(b / 2)} ∪ ({p | p 1 = b / 2} ∪ {p | p 1 = -(b / 2)})) (fun p ⟨hpb, hpU⟩ ↦ ?_)
      (measure_union_null (measure_union_null (volume_setOf_coord_eq_zero 0 _)
        (volume_setOf_coord_eq_zero 0 _)) (measure_union_null (volume_setOf_coord_eq_zero 1 _)
          (volume_setOf_coord_eq_zero 1 _)))
    rw [mem_hull_centeredSquarePoly_iff hb] at hpb
    rw [hU_eq, mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, not_lt] at hpU
    have hm : max |p 0| |p 1| = b / 2 := le_antisymm hpb hpU.2
    rcases max_cases |p 0| |p 1| with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact (abs_eq (by linarith : 0 ≤ b / 2) |>.mp (h0 ▸ hm)).elim
        (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr)
    · exact (abs_eq (by linarith : 0 ≤ b / 2) |>.mp (h1 ▸ hm)).elim
        (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  have hcopy : ∀ k : Fin 4,
      NullMeasurableSet (rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ) volume ∧
      volume (rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ) < ⊤ ∧
      volume.real (rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ) =
        volume.real ((symmetric45Trapezoid a b).hull ℝ) := fun k ↦ by
    have hcomp :=
      (symmetric45Trapezoid a b).isCompact_hull.image (isometry_rot90_iter k.val).continuous
    have hvol : volume (rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ) =
        volume ((symmetric45Trapezoid a b).hull ℝ) := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
        (isometry_rot90_iter k.val).euclideanHausdorffMeasure_image]
    exact ⟨hcomp.nullMeasurableSet, hcomp.measure_lt_top, by simp only [measureReal_def, hvol]⟩
  have hbi := measureReal_biUnion_finset₀ (μ := volume) (s := (Finset.univ : Finset (Fin 4)))
    (f := fun k ↦ rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ)
    (fun j _ k _ hjk ↦ volume_rot90_iterate_inter_eq_zero hb hba hjk)
    (fun k _ ↦ (hcopy k).1) (fun k _ ↦ (hcopy k).2.1.ne)
  change volume.real U = _ at hbi
  rw [Finset.sum_congr rfl fun k _ ↦ (hcopy k).2.2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hbi
  have hadd := measureReal_union₀ (NullMeasurableSet.biUnion
      (Finset.univ : Finset (Fin 4)).countable_toSet fun k _ ↦ (hcopy k).1) hsq_inter
    (centeredSquarePoly b).isCompact_hull.measure_lt_top.ne
    (measure_biUnion_lt_top (Finset.univ : Finset (Fin 4)).finite_toSet
      fun k _ ↦ (hcopy k).2.1).ne
  rw [show (⋃ k ∈ (Finset.univ : Finset (Fin 4)).val,
      rot90^[k.val] '' (symmetric45Trapezoid a b).hull ℝ) = U from rfl, ← hsq_union,
    measureReal_hull_centeredSquarePoly ha, measureReal_hull_centeredSquarePoly hb,
    hbi] at hadd; linarith
/-- Square-frame bisection characterization for `symmetric45Trapezoid a c` when `0 < c < a`. -/
theorem symmetric45Trapezoid_bisects_iff {a c t : ℝ} (hc : 0 < c) (hca : c < a)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume.real ((trapezoidLowerCut (symmetric45Trapezoid a c) t).hull ℝ) =
        volume.real ((trapezoidUpperCut (symmetric45Trapezoid a c) t).hull ℝ) ↔
      a ^ 2 + c ^ 2 = 2 * ((1 - t) * a + t * c) ^ 2 := by
  set b := (1 - t) * a + t * c
  have hcb : c < b := by nlinarith [ht.1, sub_pos.mpr ht.2]
  have hba : b < a := by nlinarith [ht.1, sub_pos.mpr ht.2]
  rw [symmetric45Trapezoid_lowerCut, symmetric45Trapezoid_upperCut]
  have hl := four_mul_measureReal_symmetric45Trapezoid (hc.trans hcb) hba
  have hu := four_mul_measureReal_symmetric45Trapezoid hc hcb
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

namespace IsTrapezoid

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

private noncomputable def twoVecBasis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) {e₀ e₁ : V}
    (h : 0 < o.areaForm e₀ e₁) : Module.Basis (Fin 2) ℝ V :=
  let hlin := o.areaForm_ne_zero_iff_linearIndependent.mp h.ne'
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  Module.Basis.mk hlin (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, (Fact.out : finrank ℝ V = 2)]))).ge
private lemma twoVecBasis_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) {e₀ e₁ : V}
    (h : 0 < o.areaForm e₀ e₁) (i : Fin 2) : twoVecBasis o h i = ![e₀, e₁] i := by
  simp only [twoVecBasis, Module.Basis.coe_mk]
private lemma sym45_area_pos {a c : ℝ} (ha : 0 < a) (hca : c < a) :
    0 < stdPlaneOrientation.areaForm !₂[a, 0] !₂[(a - c) / 2, (a - c) / 2] := by
  simp only [stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, sub_zero]; exact mul_pos ha (div_pos (sub_pos.mpr hca) zero_lt_two)
/-- Explicit affine equivalence mapping a trapezoid `poly` with `c < a` to
`symmetric45Trapezoid (dist (poly 0) (poly 1)) (dist (poly 3) (poly 2))`. -/
noncomputable def affineEquivToSymmetric45 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    P ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a := dist (poly 0) (poly 1)
  let L := (twoVecBasis o h.areaForm_pos).equiv
    (twoVecBasis stdPlaneOrientation (sym45_area_pos h.base_pos hca)) (Equiv.refl (Fin 2))
  (AffineEquiv.vaddConst ℝ (poly 0)).symm.trans
    (L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ !₂[-a / 2, -a / 2]))
/-- `affineEquivToSymmetric45` maps `poly` to `symmetric45Trapezoid a c`. -/
theorem affineEquivToSymmetric45_map {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) :
    poly.map (h.affineEquivToSymmetric45 hca) =
      symmetric45Trapezoid (dist (poly 0) (poly 1)) (dist (poly 3) (poly 2)) := by
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  set e₀ := poly 1 -ᵥ poly 0; set e₁ := poly 3 -ᵥ poly 0; set bE := twoVecBasis o h.areaForm_pos
  set bR2 := twoVecBasis stdPlaneOrientation (sym45_area_pos h.base_pos hca)
  set L := bE.equiv bR2 (Equiv.refl (Fin 2))
  have hL0 : L e₀ = !₂[a, 0] := by
    simpa [L, bE, bR2, twoVecBasis_apply] using bE.equiv_apply (b' := bR2) (e := Equiv.refl _) 0
  have hL1 : L e₁ = !₂[(a - c) / 2, (a - c) / 2] := by
    simpa [L, bE, bR2, twoVecBasis_apply] using bE.equiv_apply (b' := bR2) (e := Equiv.refl _) 1
  apply Polygon.ext; intro i
  simp only [Polygon.map_apply, affineEquivToSymmetric45, AffineEquiv.trans_apply,
    AffineEquiv.vaddConst_symm_apply, LinearEquiv.coe_toAffineEquiv, AffineEquiv.vaddConst_apply,
    vadd_eq_add]
  change L (poly i -ᵥ poly 0) + !₂[-a / 2, -a / 2] = symmetric45Trapezoid a c i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · simp [symmetric45Trapezoid_zero]
  · rw [show poly 1 -ᵥ poly 0 = e₀ from rfl, hL0, symmetric45Trapezoid_one]
    ext k; fin_cases k <;> simp; ring
  · rw [show poly 2 -ᵥ poly 0 = (c / a) • e₀ + e₁ from by
        dsimp [e₀, e₁, a]; rw [← h.topEdge_eq_smul_bottomEdge, vsub_add_vsub_cancel],
      map_add, map_smul, hL0, hL1, symmetric45Trapezoid_two]
    have ha_ne : a ≠ 0 := h.base_pos.ne'; ext k; fin_cases k <;> simp <;> field_simp <;> ring
  · rw [show poly 3 -ᵥ poly 0 = e₁ from rfl, hL1, symmetric45Trapezoid_three]
    ext k; fin_cases k <;> simp <;> ring
private lemma affineEquivToSymmetric45_vertex {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) (i : Fin 4) :
    h.affineEquivToSymmetric45 hca (poly i) =
      symmetric45Trapezoid (dist (poly 0) (poly 1)) (dist (poly 3) (poly 2)) i := by
  simpa only [Polygon.map_apply] using congrArg (· i) (h.affineEquivToSymmetric45_map hca)
/-- `affineEquivToSymmetric45` maps `trapezoidLowerCut poly t` to
`trapezoidLowerCut (symmetric45Trapezoid a c) t`. -/
theorem affineEquivToSymmetric45_map_lowerCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) (t : ℝ) :
    (trapezoidLowerCut poly t).map (h.affineEquivToSymmetric45 hca) =
      trapezoidLowerCut (symmetric45Trapezoid (dist (poly 0) (poly 1))
        (dist (poly 3) (poly 2))) t := by
  apply Polygon.ext; intro i; fin_cases i <;>
    simp [Polygon.map_apply, AffineEquiv.apply_lineMap, h.affineEquivToSymmetric45_vertex hca]
/-- `affineEquivToSymmetric45` maps `trapezoidUpperCut poly t` to
`trapezoidUpperCut (symmetric45Trapezoid a c) t`. -/
theorem affineEquivToSymmetric45_map_upperCut {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1)) (t : ℝ) :
    (trapezoidUpperCut poly t).map (h.affineEquivToSymmetric45 hca) =
      trapezoidUpperCut (symmetric45Trapezoid (dist (poly 0) (poly 1))
        (dist (poly 3) (poly 2))) t := by
  apply Polygon.ext; intro i; fin_cases i <;>
    simp [Polygon.map_apply, AffineEquiv.apply_lineMap, h.affineEquivToSymmetric45_vertex hca]
private lemma sym45_base_dist {r : ℝ} (hr : 0 ≤ r) :
    dist (!₂[-r / 2, -r / 2] : EuclideanSpace ℝ (Fin 2)) !₂[r / 2, -r / 2] = r := by
  rw [dist_r2_horiz, show -r / 2 - r / 2 = -r by ring, abs_neg, abs_of_nonneg hr]
/-- `affineEquivToSymmetric45` preserves the bottom base, top base, and transversal length. -/
theorem affineEquivToSymmetric45_bases_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    dist ((poly.map (h.affineEquivToSymmetric45 hca)) 0)
        ((poly.map (h.affineEquivToSymmetric45 hca)) 1) = dist (poly 0) (poly 1) ∧
      dist ((poly.map (h.affineEquivToSymmetric45 hca)) 3)
        ((poly.map (h.affineEquivToSymmetric45 hca)) 2) = dist (poly 3) (poly 2) ∧
      trapezoidTransversalLength (poly.map (h.affineEquivToSymmetric45 hca)) t =
        trapezoidTransversalLength poly t := by
  rw [h.affineEquivToSymmetric45_map hca,
    transversalLength_eq (isTrapezoid_symmetric45Trapezoid h.topBase_pos hca) ht,
    transversalLength_eq h ht]
  simp [sym45_base_dist h.base_pos.le, sym45_base_dist h.topBase_pos.le]
/-- `affineEquivToSymmetric45` scales oriented signed areas of all polygons in `P` by the constant
factor `(a - c) / (2 * h.height)`. -/
theorem affineEquivToSymmetric45_signedArea_map {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {n : ℕ} (q : Polygon P n) :
    (q.map (h.affineEquivToSymmetric45 hca)).signedArea stdPlaneOrientation =
      ((dist (poly 0) (poly 1) - dist (poly 3) (poly 2)) / (2 * h.height)) * q.signedArea o := by
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  set e₀ := poly 1 -ᵥ poly 0; set e₁ := poly 3 -ᵥ poly 0; set bE := twoVecBasis o h.areaForm_pos
  let Φ : P →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := h.affineEquivToSymmetric45 hca
  have hΦ_e0 : Φ.linear e₀ = !₂[a, 0] := by
    rw [show e₀ = poly 1 -ᵥ poly 0 from rfl, Φ.linear_apply_vsub]
    change h.affineEquivToSymmetric45 hca (poly 1) -ᵥ h.affineEquivToSymmetric45 hca (poly 0) = _
    rw [h.affineEquivToSymmetric45_vertex hca 1, h.affineEquivToSymmetric45_vertex hca 0]
    ext k; fin_cases k <;> [(simp [vsub_eq_sub, a]; ring); simp [vsub_eq_sub, a]]
  have hΦ_e1 : Φ.linear e₁ = !₂[(a - c) / 2, (a - c) / 2] := by
    rw [show e₁ = poly 3 -ᵥ poly 0 from rfl, Φ.linear_apply_vsub]
    change h.affineEquivToSymmetric45 hca (poly 3) -ᵥ h.affineEquivToSymmetric45 hca (poly 0) = _
    rw [h.affineEquivToSymmetric45_vertex hca 3, h.affineEquivToSymmetric45_vertex hca 0]
    ext k; fin_cases k <;> (simp [vsub_eq_sub, a, c]; ring)
  set k := (a - c) / (2 * h.height)
  have he01 : stdPlaneOrientation.areaForm (Φ.linear e₀) (Φ.linear e₁) = k * o.areaForm e₀ e₁ := by
    have ha_ne := h.base_pos.ne'; have harea_ne := h.areaForm_pos.ne'
    rw [hΦ_e0, hΦ_e1, stdPlaneOrientation_areaForm_apply]
    simp only [k, a, e₀, e₁, height_def, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      sub_zero]; field_simp
  have hbE0 : bE 0 = e₀ := twoVecBasis_apply o h.areaForm_pos 0
  have hbE1 : bE 1 = e₁ := twoVecBasis_apply o h.areaForm_pos 1
  have hinter : ∀ u v : E,
      stdPlaneOrientation.areaForm (Φ.linear u) (Φ.linear v) = k * o.areaForm u v := fun u v ↦ by
    rw [← bE.sum_repr u, ← bE.sum_repr v]
    simp only [Fin.sum_univ_two, hbE0, hbE1, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, o.areaForm_apply_self, stdPlaneOrientation.areaForm_apply_self,
      stdPlaneOrientation.areaForm_swap (Φ.linear e₁) (Φ.linear e₀),
      o.areaForm_swap e₁ e₀, he01, smul_eq_mul]; ring
  rw [signedArea_def, signedArea_def]; change 2⁻¹ * (q.map Φ).shoelace _ = _
  rw [shoelace_map_affineMap Φ stdPlaneOrientation.areaForm_apply_self
    (LinearMap.lsmul ℝ ℝ k) hinter q]; simp only [LinearMap.lsmul_apply, smul_eq_mul]; ring
/-- Affine-reduction proof of `BabT` when `c < a`, reducing via `affineEquivToSymmetric45` to
the `45°` square-frame theorem `symmetric45Trapezoid_bisects_iff`. -/
theorem affineReduction_bisects_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) (hca : dist (poly 3) (poly 2) < dist (poly 0) (poly 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (trapezoidLowerCut poly t).signedArea o = (trapezoidUpperCut poly t).signedArea o ↔
      dist (poly 0) (poly 1) ^ 2 + dist (poly 3) (poly 2) ^ 2 =
        2 * trapezoidTransversalLength poly t ^ 2 := by
  set a := dist (poly 0) (poly 1); set c := dist (poly 3) (poly 2)
  have hk_pos : 0 < (a - c) / (2 * h.height) :=
    div_pos (sub_pos.mpr hca) (mul_pos two_pos h.height_pos)
  have hsym := isTrapezoid_symmetric45Trapezoid h.topBase_pos hca
  rw [transversalLength_eq h ht, ← symmetric45Trapezoid_bisects_iff h.topBase_pos hca ht,
    (isTrapezoid_lowerCut hsym ht).isStrictlyPosConvex.measureReal_hull_eq_signedArea,
    (isTrapezoid_upperCut hsym ht).isStrictlyPosConvex.measureReal_hull_eq_signedArea,
    ← h.affineEquivToSymmetric45_map_lowerCut hca t,
    ← h.affineEquivToSymmetric45_map_upperCut hca t,
    h.affineEquivToSymmetric45_signedArea_map hca,
    h.affineEquivToSymmetric45_signedArea_map hca, mul_right_inj' hk_pos.ne']
end IsTrapezoid
end SquareFrameProof

/-! ### Section 6: Concrete IM 58045 Examples -/
section Examples
private noncomputable def im58045Trap (k : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[17, 0], !₂[12, k], !₂[5, k]]⟩
private lemma isTrapezoid_im58045_aux {k : ℝ} (hk : 0 < k) :
    IsTrapezoid stdPlaneOrientation (im58045Trap k) := by
  rw [isTrapezoid_iff]; simp only [im58045Trap, vsub_eq_sub, stdPlaneOrientation_areaForm_apply,
    PiLp.sub_apply, Matrix.cons_val]; refine ⟨by ring, ?_, by linarith⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val]; norm_num
private lemma im58045_bisection_aux {k : ℝ} (hk : 0 < k) (h := isTrapezoid_im58045_aux hk) :
    h.height = k ∧ trapezoidTransversalLength (im58045Trap k) (2 / 5) = 13 ∧
      volume.real ((trapezoidLowerCut (im58045Trap k) (2 / 5)).hull ℝ) = 6 * k ∧
      volume.real ((trapezoidUpperCut (im58045Trap k) (2 / 5)).hull ℝ) = 6 * k ∧
      volume.real ((im58045Trap k).hull ℝ) = 12 * k := by
  have ht : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ha : dist (im58045Trap k 0) (im58045Trap k 1) = 17 := by
    change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[17, 0] = 17; rw [dist_r2_horiz]; norm_num
  have hc : dist (im58045Trap k 3) (im58045Trap k 2) = 7 := by
    change dist (!₂[5, k] : EuclideanSpace ℝ (Fin 2)) !₂[12, k] = 7; rw [dist_r2_horiz]; norm_num
  have hH : h.height = k := by
    rw [IsTrapezoid.height_def, ha]; simp only [im58045Trap, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val]; ring
  have hb : trapezoidTransversalLength (im58045Trap k) (2 / 5) = 13 := by
    rw [transversalLength_eq h ht, ha, hc]; norm_num
  refine ⟨hH, hb, ?_, ?_, by rw [h.measureReal_hull_eq, ha, hc, hH]; ring⟩
  · rw [(isTrapezoid_lowerCut h ht).measureReal_hull_eq, height_lowerCut h ht, hH]
    simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, trapezoidLowerCut_three,
      trapezoidLowerCut_two, ← trapezoidTransversalLength_def]; rw [ha, hb]; ring
  · rw [(isTrapezoid_upperCut h ht).measureReal_hull_eq, height_upperCut h ht, hH]
    simp only [trapezoidUpperCut_zero, trapezoidUpperCut_one, trapezoidUpperCut_three,
      trapezoidUpperCut_two, ← trapezoidTransversalLength_def]; rw [hc, hb]; ring
/-- The `45°`-sloped `IM 58045` trapezoid with bases `a = 17`, `c = 7`, and height `5`. -/
noncomputable def im58045Trapezoid45 : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := im58045Trap 5
/-- Definitional unfolding of `im58045Trapezoid45`. -/
theorem im58045Trapezoid45_def :
    im58045Trapezoid45 = ⟨![!₂[0, 0], !₂[17, 0], !₂[12, 5], !₂[5, 5]]⟩ := by rfl
@[simp, grind =] theorem im58045Trapezoid45_zero : im58045Trapezoid45 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem im58045Trapezoid45_one : im58045Trapezoid45 1 = !₂[17, 0] := by rfl
@[simp, grind =] theorem im58045Trapezoid45_two : im58045Trapezoid45 2 = !₂[12, 5] := by rfl
@[simp, grind =] theorem im58045Trapezoid45_three : im58045Trapezoid45 3 = !₂[5, 5] := by rfl
/-- `im58045Trapezoid45` satisfies `IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_im58045Trapezoid45 : IsTrapezoid stdPlaneOrientation im58045Trapezoid45 :=
  isTrapezoid_im58045_aux (by norm_num : (0 : ℝ) < 5)
/-- Bisection check for `im58045Trapezoid45` at `t = 2 / 5`: height `5`, transversal `b = 13`,
lower area `30`, upper area `30`, total area `60`, and `17 ^ 2 + 7 ^ 2 = 2 * 13 ^ 2`. -/
theorem im58045Trapezoid45_bisection :
    isTrapezoid_im58045Trapezoid45.height = 5 ∧
      trapezoidTransversalLength im58045Trapezoid45 (2 / 5) = 13 ∧
      volume.real ((trapezoidLowerCut im58045Trapezoid45 (2 / 5)).hull ℝ) = 30 ∧
      volume.real ((trapezoidUpperCut im58045Trapezoid45 (2 / 5)).hull ℝ) = 30 ∧
      volume.real (im58045Trapezoid45.hull ℝ) = 60 ∧ (17 : ℝ) ^ 2 + 7 ^ 2 = 2 * 13 ^ 2 := by
  obtain ⟨hH, hb, hl, hu, htot⟩ := im58045_bisection_aux (by norm_num : (0 : ℝ) < 5)
  norm_num at hl hu htot; exact ⟨hH, hb, hl, hu, htot, by norm_num⟩

private lemma angle_vec_pos45 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    InnerProductGeometry.angle (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) !₂[v, v] = Real.pi / 4 := by
  have hu_smul : (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) = u • !₂[1, 0] := by
    ext i; fin_cases i <;> simp
  have hv_smul : (!₂[v, v] : EuclideanSpace ℝ (Fin 2)) = v • !₂[1, 1] := by
    ext i; fin_cases i <;> simp
  rw [hu_smul, hv_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ hu,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hv, InnerProductGeometry.angle]
  have hnorm1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hnorm2 : ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hinner : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 1]⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct]
  have hcos : (1 : ℝ) / (1 * Real.sqrt 2) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, one_mul]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  rw [hinner, hnorm1, hnorm2, hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma angle_vec_neg45 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    InnerProductGeometry.angle (!₂[-u, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-v, v] = Real.pi / 4 := by
  have hu_smul : (!₂[-u, 0] : EuclideanSpace ℝ (Fin 2)) = u • !₂[-1, 0] := by
    ext i; fin_cases i <;> simp
  have hv_smul : (!₂[-v, v] : EuclideanSpace ℝ (Fin 2)) = v • !₂[-1, 1] := by
    ext i; fin_cases i <;> simp
  rw [hu_smul, hv_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ hu,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hv, InnerProductGeometry.angle]
  have hnorm1 : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hnorm2 : ‖(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hinner : ⟪(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[-1, 1]⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct]
  have hcos : (1 : ℝ) / (1 * Real.sqrt 2) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, one_mul]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  rw [hinner, hnorm1, hnorm2, hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Both interior base angles of `symmetric45Trapezoid a c` (`0 < c < a`) equal `π / 4` (`45°`). -/
theorem symmetric45Trapezoid_base_angles {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    ∠ (symmetric45Trapezoid a c 1) (symmetric45Trapezoid a c 0)
        (symmetric45Trapezoid a c 3) = Real.pi / 4 ∧
      ∠ (symmetric45Trapezoid a c 0) (symmetric45Trapezoid a c 1)
        (symmetric45Trapezoid a c 2) = Real.pi / 4 := by
  have ha : 0 < a := hc.trans hca
  have hd : 0 < (a - c) / 2 := div_pos (sub_pos.mpr hca) zero_lt_two
  simp only [EuclideanGeometry.angle, symmetric45Trapezoid_zero, symmetric45Trapezoid_one,
    symmetric45Trapezoid_two, symmetric45Trapezoid_three, vsub_eq_sub]
  refine ⟨?_, ?_⟩
  · rw [show (!₂[a / 2, -a / 2] - !₂[-a / 2, -a / 2] : EuclideanSpace ℝ (Fin 2)) = !₂[a, 0] by
        ext i; fin_cases i <;> simp; ring,
      show (!₂[-c / 2, -c / 2] - !₂[-a / 2, -a / 2] : EuclideanSpace ℝ (Fin 2)) =
        !₂[(a - c) / 2, (a - c) / 2] by ext i; fin_cases i <;> (simp; ring)]
    exact angle_vec_pos45 ha hd
  · rw [show (!₂[-a / 2, -a / 2] - !₂[a / 2, -a / 2] : EuclideanSpace ℝ (Fin 2)) = !₂[-a, 0] by
        ext i; fin_cases i <;> simp; ring,
      show (!₂[c / 2, -c / 2] - !₂[a / 2, -a / 2] : EuclideanSpace ℝ (Fin 2)) =
        !₂[-((a - c) / 2), (a - c) / 2] by ext i; fin_cases i <;> (simp; ring)]
    exact angle_vec_neg45 ha hd

/-- Partial heights (`2` and `3`) and `π / 4` (`45°`) interior base angles for the lower and upper
partial trapezoids of `im58045Trapezoid45` at `t = 2 / 5`. -/
theorem im58045Trapezoid45_cuts_and_angles :
    let ht : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    (isTrapezoid_lowerCut isTrapezoid_im58045Trapezoid45 ht).height = 2 ∧
      (isTrapezoid_upperCut isTrapezoid_im58045Trapezoid45 ht).height = 3 ∧
      ∠ (trapezoidLowerCut im58045Trapezoid45 (2 / 5) 1)
        (trapezoidLowerCut im58045Trapezoid45 (2 / 5) 0)
        (trapezoidLowerCut im58045Trapezoid45 (2 / 5) 3) = Real.pi / 4 ∧
      ∠ (trapezoidUpperCut im58045Trapezoid45 (2 / 5) 1)
        (trapezoidUpperCut im58045Trapezoid45 (2 / 5) 0)
        (trapezoidUpperCut im58045Trapezoid45 (2 / 5) 3) = Real.pi / 4 := by
  intro ht
  have hH := im58045Trapezoid45_bisection.1
  refine ⟨by rw [height_lowerCut isTrapezoid_im58045Trapezoid45 ht, hH]; norm_num,
    by rw [height_upperCut isTrapezoid_im58045Trapezoid45 ht, hH]; norm_num, ?_, ?_⟩
  · simp only [EuclideanGeometry.angle, trapezoidLowerCut_zero, trapezoidLowerCut_one,
      trapezoidLowerCut_three, im58045Trapezoid45_zero, im58045Trapezoid45_one,
      im58045Trapezoid45_three, AffineMap.lineMap_apply_module, vsub_eq_sub]
    rw [show (!₂[17, 0] - !₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[17, 0] by
        ext i; fin_cases i <;> norm_num,
      show ((1 - (2 / 5 : ℝ)) • !₂[0, 0] + (2 / 5 : ℝ) • !₂[5, 5] - !₂[0, 0] :
        EuclideanSpace ℝ (Fin 2)) = !₂[2, 2] by ext i; fin_cases i <;> simp]
    exact angle_vec_pos45 (by norm_num) (by norm_num)
  · simp only [EuclideanGeometry.angle, trapezoidUpperCut_zero, trapezoidUpperCut_one,
      trapezoidUpperCut_three, im58045Trapezoid45_zero, im58045Trapezoid45_one,
      im58045Trapezoid45_two, im58045Trapezoid45_three, AffineMap.lineMap_apply_module,
      vsub_eq_sub]
    rw [show ((1 - (2 / 5 : ℝ)) • !₂[17, 0] + (2 / 5 : ℝ) • !₂[12, 5] -
          ((1 - (2 / 5 : ℝ)) • !₂[0, 0] + (2 / 5 : ℝ) • !₂[5, 5]) :
          EuclideanSpace ℝ (Fin 2)) = !₂[13, 0] by ext i; fin_cases i <;> [(simp; norm_num); simp],
      show (!₂[5, 5] - ((1 - (2 / 5 : ℝ)) • !₂[0, 0] + (2 / 5 : ℝ) • !₂[5, 5]) :
          EuclideanSpace ℝ (Fin 2)) = !₂[3, 3] by ext i; fin_cases i <;> (simp; norm_num)]
    exact angle_vec_pos45 (by norm_num) (by norm_num)
/-- The `IM 58045` trapezoid with bases `a = 17`, `c = 7`, and height `12`. -/
noncomputable def im58045Trapezoid12 : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := im58045Trap 12
/-- Definitional unfolding of `im58045Trapezoid12`. -/
theorem im58045Trapezoid12_def :
    im58045Trapezoid12 = ⟨![!₂[0, 0], !₂[17, 0], !₂[12, 12], !₂[5, 12]]⟩ := by rfl
@[simp, grind =] theorem im58045Trapezoid12_zero : im58045Trapezoid12 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem im58045Trapezoid12_one : im58045Trapezoid12 1 = !₂[17, 0] := by rfl
@[simp, grind =] theorem im58045Trapezoid12_two : im58045Trapezoid12 2 = !₂[12, 12] := by rfl
@[simp, grind =] theorem im58045Trapezoid12_three : im58045Trapezoid12 3 = !₂[5, 12] := by rfl
/-- `im58045Trapezoid12` satisfies `IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_im58045Trapezoid12 : IsTrapezoid stdPlaneOrientation im58045Trapezoid12 :=
  isTrapezoid_im58045_aux (by norm_num : (0 : ℝ) < 12)
/-- Bisection check for `im58045Trapezoid12` at `t = 2 / 5`: height `12`, transversal `b = 13`,
lower area `72`, upper area `72`, and total area `144`. -/
theorem im58045Trapezoid12_bisection :
    isTrapezoid_im58045Trapezoid12.height = 12 ∧
      trapezoidTransversalLength im58045Trapezoid12 (2 / 5) = 13 ∧
      volume.real ((trapezoidLowerCut im58045Trapezoid12 (2 / 5)).hull ℝ) = 72 ∧
      volume.real ((trapezoidUpperCut im58045Trapezoid12 (2 / 5)).hull ℝ) = 72 ∧
      volume.real (im58045Trapezoid12.hull ℝ) = 144 := by
  obtain ⟨hH, hb, hl, hu, htot⟩ := im58045_bisection_aux (by norm_num : (0 : ℝ) < 12)
  norm_num at hl hu htot; exact ⟨hH, hb, hl, hu, htot⟩
end Examples
end Papers.arxiv_2608_29659
