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
public import Papers.arxiv_2608_29659.Triples
public import Papers.arxiv_2608_29659.FourBricks
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Counting Bricks and the Six-Brothers Trapezoid Division

Formalization of the "Counting Bricks" derivation of the `(1, 5, 7)` Babylonian trapezoid, the
*Fliegende Blätter* (1868) right-isosceles tile proof of the Pythagorean theorem, and the six-strip
parallel division of the trapezoidal field on Babylonian tablet AO 17264 from
`trapez.tex` (`arXiv:2608.29659v1`), proved under standard Lean
axioms.

## Main declarations

- `figBTTrapezoid`, `isTrapezoid_figBTTrapezoid`, `figBTTrapezoid_dimensions`: the `(1, 5, 7)`
  Babylonian trapezoid generated from `(3, 4, 5)` with bases `7` and `1`, legs `5`, height `4`, and
  Lebesgue hull area `16`.
- `figBTLeftTriangle`, `figBTRightTriangle`, `figBTUpperLeftTriangle`, `figBTRearrangeIso`,
  `figBTGreenTriangles_properties`, `figBTTrapezoid_hull_decomp`, `figBTTrapezoid_rearrangement`:
  decomposition into two `(3, 4, 5)` right triangles plus a `1 × 4` central stripe and rigid
  isometric rearrangement into the `4 × 4` square `(axisRect 0 4 0 4).hull ℝ`.
- `figBTLeftRedSquare`, `figBTRightRedSquare`, `figBTTopYellowSquare`, `figBTBottomYellowSquare`,
  `figBT_red_squares_properties`, `figBT_red_eq_yellow_area`: exterior `5 × 5` red squares on the
  slanted legs and `1 × 1` / `7 × 7` yellow squares on the bases, satisfying `25 + 25 = 1 + 49`.
- `figBTBrick`, `figBTLowerLeftCorner`, `figBTLowerRightCorner`, `figBT_lowerCut_brick_decomp`,
  `figBT_brick_tiling_bisection`: 12-brick grid of `1 × (4 / 3)` bricks and area bisection at
  `t = 1 / 3` (`b = 1 + (2 / 3) * (7 - 1) = 5`, `6` bricks `= 8` on each side).
- `fliegendeTriangle`, `fliegendeBottomLegSquare`, `fliegendeLeftLegSquare`, `fliegendeHypSquare`,
  `fliegendeHypTile`, `fliegende_pythagorean_tile_proof`: the *Fliegende Blätter* right-isosceles
  triangle tile dissection (`2 + 2 = 4` congruent-area tiles of area `a ^ 2 / 2`).
- `trapezoidStrip`, `isTrapezoid_trapezoidStrip`, `trapezoidStrip_measureReal_hull_eq`,
  `ao17264Trapezoid`, `ao17264CutParam`, `ao17264Share`, `ao17264_six_brothers_division`: general
  parallel trapezoid strips and the six-brothers division on tablet AO 17264 via the chained
  Babylonian triples `(213, 183, 147)`, `(147, 123, 93)`, and `(93, 75, 51)`.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), lines 247-257 (tablet
  AO 17264) and Section 4 "Counting Bricks", lines 516-572 (`\label{FigBT}`, `03-04.jpg`, and
  `\label{E4B4}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29659

open Module Set MeasureTheory Polygon EuclideanGeometry
open scoped Real RealInnerProductSpace EuclideanGeometry

/-! ### Internal Planar Coordinate and Hull Dissection Helpers -/

private lemma pos_of_eq_sq {a d : ℝ} (ha : 0 < a) (hd : d = a ^ 2) : 0 < d :=
  hd ▸ sq_pos_of_pos ha

private lemma pos_of_eq_two_sq {a d : ℝ} (ha : 0 < a) (hd : d = 2 * a ^ 2) : 0 < d := by
  rw [hd]; positivity

private lemma dist_r2_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_r2_eq_of_sq {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = d ^ 2) : dist p q = d :=
  (sq_eq_sq₀ dist_nonneg hd).mp ((dist_r2_sq p q).trans h)

private lemma angle_r2_eq_pi_div_two {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (h : (p₁ 0 - p₂ 0) * (p₃ 0 - p₂ 0) + (p₁ 1 - p₂ 1) * (p₃ 1 - p₂ 1) = 0) :
    ∠ p₁ p₂ p₃ = π / 2 := by
  rw [← dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two]
  have h13 := dist_r2_sq p₁ p₃; have h12 := dist_r2_sq p₁ p₂; have h32 := dist_r2_sq p₃ p₂
  linear_combination h13 - h12 - h32 - 2 * h

private lemma affineIndependent_of_det_pos {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  refine (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p₀ p₁ p₂).mp ?_
  rw [vsub_eq_sub, vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply]; exact h.ne'

private lemma posTriangle_isStrictlyPosConvex {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : 0 < (t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
      (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0)) :
    t.toPolygon.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation, Polygon.signedArea_three]
  change 0 < 2⁻¹ * stdPlaneOrientation.areaForm (t.points 1 -ᵥ t.points 0)
    (t.points 2 -ᵥ t.points 0)
  rw [vsub_eq_sub, vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply]; linarith

private lemma posTriangle_volume {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : 0 < (t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
      (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0)) :
    t.volume = 2⁻¹ * ((t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
      (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0)) := by
  rw [← t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation, Polygon.signedArea_three]
  change |2⁻¹ * stdPlaneOrientation.areaForm (t.points 1 -ᵥ t.points 0)
    (t.points 2 -ᵥ t.points 0)| = _
  rw [vsub_eq_sub, vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply]; exact abs_of_pos (by linarith)

private lemma triangle_measureReal_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real t.closedInterior = t.volume :=
  (t.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin).symm

private lemma triangle_isCompact_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsCompact t.closedInterior := by
  rw [← t.toPolygon_hull_eq_closedInterior]; exact t.toPolygon.isCompact_hull

private lemma mem_posTriangle_closedInterior_iff {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : 0 < (t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
      (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0))
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ t.closedInterior ↔
      0 ≤ (t.points 1 0 - t.points 0 0) * (x 1 - t.points 0 1) -
            (t.points 1 1 - t.points 0 1) * (x 0 - t.points 0 0) ∧
      0 ≤ (t.points 2 0 - t.points 1 0) * (x 1 - t.points 1 1) -
            (t.points 2 1 - t.points 1 1) * (x 0 - t.points 1 0) ∧
      0 ≤ (t.points 0 0 - t.points 2 0) * (x 1 - t.points 2 1) -
            (t.points 0 1 - t.points 2 1) * (x 0 - t.points 2 0) := by
  rw [← t.toPolygon_hull_eq_closedInterior,
    (posTriangle_isStrictlyPosConvex h).hull_eq_iInter_closedEdgeHalfPlane, mem_iInter]
  have hp : t.toPolygon 0 = t.points 0 ∧ t.toPolygon 1 = t.points 1 ∧
      t.toPolygon 2 = t.points 2 := ⟨rfl, rfl, rfl⟩
  constructor
  · intro hx
    have h0 := mem_closedEdgeHalfPlane_iff.mp (hx 0)
    have h1 := mem_closedEdgeHalfPlane_iff.mp (hx 1)
    have h2 := mem_closedEdgeHalfPlane_iff.mp (hx 2)
    simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, Fin.isValue, hp.1, hp.2.1, hp.2.2,
      vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ i
    rw [mem_closedEdgeHalfPlane_iff, edgeVec_def]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd, hp.1, hp.2.1, hp.2.2, vsub_eq_sub, stdPlaneOrientation_areaForm_apply,
        PiLp.sub_apply] <;> assumption

private lemma isStrictlyPosConvex_four {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hki hkr ⊢
  all_goals first | exact (hki rfl).elim | exact (hkr (by decide)).elim | assumption

private lemma mem_hull_four_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ poly.hull ℝ ↔
      0 ≤ (poly 1 0 - poly 0 0) * (x 1 - poly 0 1) -
            (poly 1 1 - poly 0 1) * (x 0 - poly 0 0) ∧
      0 ≤ (poly 2 0 - poly 1 0) * (x 1 - poly 1 1) -
            (poly 2 1 - poly 1 1) * (x 0 - poly 1 0) ∧
      0 ≤ (poly 3 0 - poly 2 0) * (x 1 - poly 2 1) -
            (poly 3 1 - poly 2 1) * (x 0 - poly 2 0) ∧
      0 ≤ (poly 0 0 - poly 3 0) * (x 1 - poly 3 1) -
            (poly 0 1 - poly 3 1) * (x 0 - poly 3 0) := by
  rw [h.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter]
  constructor
  · intro hx
    have h0 := mem_closedEdgeHalfPlane_iff.mp (hx 0)
    have h1 := mem_closedEdgeHalfPlane_iff.mp (hx 1)
    have h2 := mem_closedEdgeHalfPlane_iff.mp (hx 2)
    have h3 := mem_closedEdgeHalfPlane_iff.mp (hx 3)
    simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, Fin.isValue, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    rw [mem_closedEdgeHalfPlane_iff, edgeVec_def]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] <;>
      assumption

private lemma mem_posTriangle_iff_of_mul_pos {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {a u₁ u₂ u₃ : ℝ} {P : Prop} (ha : 0 < a)
    (hdet : (t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
      (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0) = a ^ 2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : (t.points 1 0 - t.points 0 0) * (x 1 - t.points 0 1) -
      (t.points 1 1 - t.points 0 1) * (x 0 - t.points 0 0) = a * u₁)
    (h₂ : (t.points 2 0 - t.points 1 0) * (x 1 - t.points 1 1) -
      (t.points 2 1 - t.points 1 1) * (x 0 - t.points 1 0) = a * u₂)
    (h₃ : (t.points 0 0 - t.points 2 0) * (x 1 - t.points 2 1) -
      (t.points 0 1 - t.points 2 1) * (x 0 - t.points 2 0) = a * u₃)
    (hP : (0 ≤ u₁ ∧ 0 ≤ u₂ ∧ 0 ≤ u₃) ↔ P) :
    x ∈ t.closedInterior ↔ P := by
  rw [mem_posTriangle_closedInterior_iff (pos_of_eq_sq ha hdet), h₁, h₂, h₃,
    mul_nonneg_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha]
  exact hP

private lemma mem_hull_four_iff_of_mul_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a u₁ u₂ u₃ u₄ : ℝ} (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : (poly 1 0 - poly 0 0) * (x 1 - poly 0 1) -
      (poly 1 1 - poly 0 1) * (x 0 - poly 0 0) = a * u₁)
    (h₂ : (poly 2 0 - poly 1 0) * (x 1 - poly 1 1) -
      (poly 2 1 - poly 1 1) * (x 0 - poly 1 0) = a * u₂)
    (h₃ : (poly 3 0 - poly 2 0) * (x 1 - poly 2 1) -
      (poly 3 1 - poly 2 1) * (x 0 - poly 2 0) = a * u₃)
    (h₄ : (poly 0 0 - poly 3 0) * (x 1 - poly 3 1) -
      (poly 0 1 - poly 3 1) * (x 0 - poly 3 0) = a * u₄) :
    x ∈ poly.hull ℝ ↔ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ 0 ≤ u₃ ∧ 0 ≤ u₄ := by
  rw [mem_hull_four_iff h, h₁, h₂, h₃, h₄, mul_nonneg_iff_of_pos_left ha,
    mul_nonneg_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha]

private lemma volume_linear_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := by rcases hab with ha | hb <;> positivity
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ a * p 0 + b * p 1
      map_add' := fun p q ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r p ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let p₀ : EuclideanSpace ℝ (Fin 2) := (c / (a ^ 2 + b ^ 2)) • !₂[a, b]
  have hp₀ : f p₀ = c := by
    change a * ((c / (a ^ 2 + b ^ 2)) * a) + b * ((c / (a ^ 2 + b ^ 2)) * b) = c
    field_simp [hsq]
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' p₀ (LinearMap.ker f)
  have hS_set : (S : Set (EuclideanSpace ℝ (Fin 2))) = {p | a * p 0 + b * p 1 = c} := by
    ext p; change p -ᵥ p₀ ∈ LinearMap.ker f ↔ a * p 0 + b * p 1 = c
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, hp₀, sub_eq_zero]; rfl
  have hne : S ≠ ⊤ := fun htop ↦ hsq (by
    have hker : p₀ + !₂[a, b] -ᵥ p₀ ∈ LinearMap.ker f :=
      show p₀ + !₂[a, b] ∈ (S : Set _) by rw [htop]; trivial
    rw [vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hker
    have hfa : f !₂[a, b] = a ^ 2 + b ^ 2 := by change a * a + b * b = a ^ 2 + b ^ 2; ring
    exact hfa ▸ hker)
  rw [← hS_set]; exact Measure.addHaar_affineSubspace volume S hne

private lemma measureReal_union_null_inter {s t : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsCompact s) (ht : IsCompact t) (hint : volume (s ∩ t) = 0) :
    volume.real (s ∪ t) = volume.real s + volume.real t :=
  measureReal_union₀ ht.isClosed.measurableSet.nullMeasurableSet hint
    hs.measure_lt_top.ne ht.measure_lt_top.ne

private lemma axisRect_horiz_union {x₀ x₁ x₂ y₀ y₁ : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂)
    (hy : y₀ ≤ y₁) :
    (axisRect x₀ x₁ y₀ y₁).hull ℝ ∪ (axisRect x₁ x₂ y₀ y₁).hull ℝ =
        (axisRect x₀ x₂ y₀ y₁).hull ℝ ∧
      volume ((axisRect x₀ x₁ y₀ y₁).hull ℝ ∩ (axisRect x₁ x₂ y₀ y₁).hull ℝ) = 0 ∧
      volume.real ((axisRect x₀ x₂ y₀ y₁).hull ℝ) =
        volume.real ((axisRect x₀ x₁ y₀ y₁).hull ℝ) +
          volume.real ((axisRect x₁ x₂ y₀ y₁).hull ℝ) := by
  have hu : (axisRect x₀ x₁ y₀ y₁).hull ℝ ∪ (axisRect x₁ x₂ y₀ y₁).hull ℝ =
      (axisRect x₀ x₂ y₀ y₁).hull ℝ := by
    rw [axisRect_hull_eq h01 hy, axisRect_hull_eq h12 hy, axisRect_hull_eq (h01.trans h12) hy]
    ext p; simp only [mem_union, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc, hd⟩ ↦ ?_⟩
    · rcases h with h | h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hx : p 0 ≤ x₁
      · exact Or.inl ⟨ha, hx, hc, hd⟩
      · exact Or.inr ⟨by linarith, hb, hc, hd⟩
  have hn : volume ((axisRect x₀ x₁ y₀ y₁).hull ℝ ∩ (axisRect x₁ x₂ y₀ y₁).hull ℝ) = 0 :=
    measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ by
      rw [axisRect_hull_eq h01 hy, mem_ofPred_eq] at hp1
      rw [axisRect_hull_eq h12 hy, mem_ofPred_eq] at hp2
      change 1 * p 0 + 0 * p 1 = x₁; linarith) (volume_linear_eq_zero 1 0 x₁ (Or.inl one_ne_zero))
  exact ⟨hu, hn, by
    rw [← hu, measureReal_union_null_inter (axisRect x₀ x₁ y₀ y₁).isCompact_hull
      (axisRect x₁ x₂ y₀ y₁).isCompact_hull hn]⟩

/-! ### Section 1: The `(1, 5, 7)` Babylonian Trapezoid and Square Rearrangement -/

/-- The `(1, 5, 7)` Babylonian trapezoid `(0, 0), (7, 0), (4, 4), (3, 4)` generated from two
`(3, 4, 5)` Pythagorean right triangles and a `1 × 4` central stripe. -/
noncomputable def figBTTrapezoid : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[7, 0], !₂[4, 4], !₂[3, 4]]⟩

theorem figBTTrapezoid_def :
    figBTTrapezoid = ⟨![!₂[0, 0], !₂[7, 0], !₂[4, 4], !₂[3, 4]]⟩ := by rfl

@[simp, grind =] theorem figBTTrapezoid_zero : figBTTrapezoid 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem figBTTrapezoid_one : figBTTrapezoid 1 = !₂[7, 0] := by rfl
@[simp, grind =] theorem figBTTrapezoid_two : figBTTrapezoid 2 = !₂[4, 4] := by rfl
@[simp, grind =] theorem figBTTrapezoid_three : figBTTrapezoid 3 = !₂[3, 4] := by rfl

/-- `figBTTrapezoid` satisfies `IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_figBTTrapezoid : IsTrapezoid stdPlaneOrientation figBTTrapezoid := by
  rw [isTrapezoid_iff]
  simp only [figBTTrapezoid_zero, figBTTrapezoid_one, figBTTrapezoid_two, figBTTrapezoid_three,
    vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct]

/-- Side lengths, height, area, and Babylonian triple `(1, 5, 7)` of `figBTTrapezoid`. -/
theorem figBTTrapezoid_dimensions :
    dist (figBTTrapezoid 0) (figBTTrapezoid 1) = 7 ∧
      dist (figBTTrapezoid 3) (figBTTrapezoid 2) = 1 ∧
      isTrapezoid_figBTTrapezoid.height = 4 ∧
      dist (figBTTrapezoid 0) (figBTTrapezoid 3) = 5 ∧
      dist (figBTTrapezoid 1) (figBTTrapezoid 2) = 5 ∧
      volume.real (figBTTrapezoid.hull ℝ) = 16 ∧
      IsBabylonianTriple 1 5 7 := by
  have hb : dist (figBTTrapezoid 0) (figBTTrapezoid 1) = 7 :=
    dist_r2_eq_of_sq (by norm_num) (by norm_num)
  have ht : dist (figBTTrapezoid 3) (figBTTrapezoid 2) = 1 :=
    dist_r2_eq_of_sq (by norm_num) (by norm_num)
  have hH : isTrapezoid_figBTTrapezoid.height = 4 := by
    rw [IsTrapezoid.height_def, hb]; simp [vsub_eq_sub]
  refine ⟨hb, ht, hH, dist_r2_eq_of_sq (by norm_num) (by norm_num),
    dist_r2_eq_of_sq (by norm_num) (by norm_num), ?_, by rw [isBabylonianTriple_iff]; decide⟩
  rw [isTrapezoid_figBTTrapezoid.measureReal_hull_eq, hb, ht, hH]; norm_num

/-- Left green `(3, 4, 5)` right triangle `(0, 0), (3, 0), (3, 4)` inside `figBTTrapezoid`. -/
noncomputable def figBTLeftTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[3, 0], !₂[3, 4]], affineIndependent_of_det_pos (by norm_num)⟩

/-- Right green `(3, 4, 5)` right triangle `(4, 0), (7, 0), (4, 4)` inside `figBTTrapezoid`. -/
noncomputable def figBTRightTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[4, 0], !₂[7, 0], !₂[4, 4]], affineIndependent_of_det_pos (by norm_num)⟩

/-- Upper-left `(3, 4, 5)` right triangle `(0, 0), (3, 4), (0, 4)` completing `[0, 3] × [0, 4]`
with `figBTLeftTriangle`. -/
noncomputable def figBTUpperLeftTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[3, 4], !₂[0, 4]], affineIndependent_of_det_pos (by norm_num)⟩

@[simp, grind =] theorem figBTLeftTriangle_zero : figBTLeftTriangle.points 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem figBTLeftTriangle_one : figBTLeftTriangle.points 1 = !₂[3, 0] := by rfl
@[simp, grind =] theorem figBTLeftTriangle_two : figBTLeftTriangle.points 2 = !₂[3, 4] := by rfl
@[simp, grind =] theorem figBTRightTriangle_zero : figBTRightTriangle.points 0 = !₂[4, 0] := by rfl
@[simp, grind =] theorem figBTRightTriangle_one : figBTRightTriangle.points 1 = !₂[7, 0] := by rfl
@[simp, grind =] theorem figBTRightTriangle_two : figBTRightTriangle.points 2 = !₂[4, 4] := by rfl
@[simp, grind =] theorem figBTUpperLeftTriangle_zero :
    figBTUpperLeftTriangle.points 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem figBTUpperLeftTriangle_one :
    figBTUpperLeftTriangle.points 1 = !₂[3, 4] := by rfl
@[simp, grind =] theorem figBTUpperLeftTriangle_two :
    figBTUpperLeftTriangle.points 2 = !₂[0, 4] := by rfl

/-- Both green triangles in `figBTTrapezoid` are right-angled with side lengths `(3, 4, 5)` and
area `6`, witnessing `IsNatPythagoreanTriple 3 4 5`. -/
theorem figBTGreenTriangles_properties :
    ∠ (figBTLeftTriangle.points 0) (figBTLeftTriangle.points 1)
        (figBTLeftTriangle.points 2) = π / 2 ∧
      dist (figBTLeftTriangle.points 0) (figBTLeftTriangle.points 1) = 3 ∧
      dist (figBTLeftTriangle.points 1) (figBTLeftTriangle.points 2) = 4 ∧
      dist (figBTLeftTriangle.points 0) (figBTLeftTriangle.points 2) = 5 ∧
      figBTLeftTriangle.volume = 6 ∧
      ∠ (figBTRightTriangle.points 1) (figBTRightTriangle.points 0)
        (figBTRightTriangle.points 2) = π / 2 ∧
      dist (figBTRightTriangle.points 0) (figBTRightTriangle.points 1) = 3 ∧
      dist (figBTRightTriangle.points 0) (figBTRightTriangle.points 2) = 4 ∧
      dist (figBTRightTriangle.points 1) (figBTRightTriangle.points 2) = 5 ∧
      figBTRightTriangle.volume = 6 ∧
      IsNatPythagoreanTriple 3 4 5 := by
  refine ⟨angle_r2_eq_pi_div_two (by norm_num), dist_r2_eq_of_sq (by norm_num) (by norm_num),
    dist_r2_eq_of_sq (by norm_num) (by norm_num), dist_r2_eq_of_sq (by norm_num) (by norm_num),
    (posTriangle_volume (by norm_num)).trans (by norm_num),
    angle_r2_eq_pi_div_two (by norm_num), dist_r2_eq_of_sq (by norm_num) (by norm_num),
    dist_r2_eq_of_sq (by norm_num) (by norm_num), dist_r2_eq_of_sq (by norm_num) (by norm_num),
    (posTriangle_volume (by norm_num)).trans (by norm_num),
    by rw [isNatPythagoreanTriple_iff]; decide⟩

/-- Planar hull decomposition of `figBTTrapezoid` into `figBTLeftTriangle`, `axisRect 3 4 0 4`, and
`figBTRightTriangle` with pairwise Lebesgue-null overlaps and area sum `6 + 4 + 6 = 16`. -/
theorem figBTTrapezoid_hull_decomp :
    let L := figBTLeftTriangle.closedInterior
    let S := (axisRect 3 4 0 4).hull ℝ
    let R := figBTRightTriangle.closedInterior
    figBTTrapezoid.hull ℝ = L ∪ S ∪ R ∧
      (volume (L ∩ S) = 0 ∧ volume (L ∩ R) = 0 ∧ volume (S ∩ R) = 0) ∧
      volume.real (figBTTrapezoid.hull ℝ) =
        volume.real L + volume.real S + volume.real R := by
  intro L S R
  have hL : ∀ x, x ∈ L ↔ 0 ≤ x 1 ∧ x 0 ≤ 3 ∧ 3 * x 1 ≤ 4 * x 0 := fun x ↦ by
    rw [mem_posTriangle_closedInterior_iff (by norm_num)]
    simp only [figBTLeftTriangle_zero, figBTLeftTriangle_one, figBTLeftTriangle_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hS : S = {x | 3 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4} :=
    axisRect_hull_eq (by norm_num) (by norm_num)
  have hR : ∀ x, x ∈ R ↔ 0 ≤ x 1 ∧ 4 * x 0 + 3 * x 1 ≤ 28 ∧ 4 ≤ x 0 := fun x ↦ by
    rw [mem_posTriangle_closedInterior_iff (by norm_num)]
    simp only [figBTRightTriangle_zero, figBTRightTriangle_one, figBTRightTriangle_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hhull : figBTTrapezoid.hull ℝ = L ∪ S ∪ R := by
    ext x
    rw [mem_hull_four_iff isTrapezoid_figBTTrapezoid.isStrictlyPosConvex, mem_union, mem_union,
      hL, hR, hS, mem_ofPred_eq]
    simp only [figBTTrapezoid_zero, figBTTrapezoid_one, figBTTrapezoid_two, figBTTrapezoid_three,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hx3 : x 0 ≤ 3
      · exact Or.inl (Or.inl ⟨by linarith, hx3, by linarith⟩)
      · by_cases hx4 : x 0 ≤ 4
        · exact Or.inl (Or.inr ⟨by linarith, hx4, by linarith, by linarith⟩)
        · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · rcases h with ((h | h) | h) <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hnLS : volume (L ∩ S) = 0 := measure_mono_null (fun x ⟨hxL, hxS⟩ ↦ by
    rw [hL] at hxL; rw [hS, mem_ofPred_eq] at hxS
    change 1 * x 0 + 0 * x 1 = 3; linarith) (volume_linear_eq_zero 1 0 3 (Or.inl one_ne_zero))
  have hnLR : volume (L ∩ R) = 0 := measure_mono_null (fun x ⟨hxL, hxR⟩ ↦ by
    rw [hL] at hxL; rw [hR] at hxR; exact False.elim (by linarith)) measure_empty
  have hnSR : volume (S ∩ R) = 0 := measure_mono_null (fun x ⟨hxS, hxR⟩ ↦ by
    rw [hS, mem_ofPred_eq] at hxS; rw [hR] at hxR
    change 1 * x 0 + 0 * x 1 = 4; linarith) (volume_linear_eq_zero 1 0 4 (Or.inl one_ne_zero))
  have hcL := triangle_isCompact_closedInterior figBTLeftTriangle
  have hcS := (axisRect 3 4 0 4).isCompact_hull
  have hcR := triangle_isCompact_closedInterior figBTRightTriangle
  refine ⟨hhull, ⟨hnLS, hnLR, hnSR⟩, ?_⟩
  rw [hhull, measureReal_union_null_inter (hcL.union hcS) hcR (by
      simp only [union_inter_distrib_right, measure_union_null_iff]; exact ⟨hnLR, hnSR⟩),
    measureReal_union_null_inter hcL hcS hnLS]

/-- Rigid planar affine isometry `p ↦ (p 0 - 4, 4 - p 1)` mapping `figBTRightTriangle` onto
`figBTUpperLeftTriangle`. -/
noncomputable def figBTRearrangeIso :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun v ↦ !₂[v 0, -v 1]
     map_add' := fun u v ↦ by
       ext i; fin_cases i
       · simp only [PiLp.add_apply]; rfl
       · simp only [PiLp.add_apply]; dsimp; ring
     map_smul' := fun c v ↦ by
       ext i; fin_cases i
       · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; rfl
       · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; dsimp; ring
     invFun := fun v ↦ !₂[v 0, -v 1]
     left_inv := fun v ↦ by ext i; fin_cases i <;> simp
     right_inv := fun v ↦ by ext i; fin_cases i <;> simp
     norm_map' := fun v ↦ by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two] } :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ !₂[-4, 4])

@[simp, grind =] theorem figBTRearrangeIso_apply (p : EuclideanSpace ℝ (Fin 2)) :
    figBTRearrangeIso p = !₂[p 0 - 4, 4 - p 1] := by
  ext i; fin_cases i <;>
    simp only [figBTRearrangeIso, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_vaddConst,
      vadd_eq_add, PiLp.add_apply] <;>
    dsimp <;> ring

/-- Explicit geometric rearrangement of `figBTTrapezoid` into the `4 × 4` square `[0, 4]^2` via
`figBTRearrangeIso`, forming the `3 × 4` green rectangle `[0, 3] × [0, 4]` plus the `1 × 4` stripe
`[3, 4] × [0, 4]` of total area `4 ^ 2 = 16`. -/
theorem figBTTrapezoid_rearrangement :
    figBTRearrangeIso '' figBTRightTriangle.closedInterior =
        figBTUpperLeftTriangle.closedInterior ∧
      figBTLeftTriangle.closedInterior ∪ figBTUpperLeftTriangle.closedInterior =
        (axisRect 0 3 0 4).hull ℝ ∧
      volume (figBTLeftTriangle.closedInterior ∩ figBTUpperLeftTriangle.closedInterior) = 0 ∧
      (axisRect 0 3 0 4).hull ℝ ∪ (axisRect 3 4 0 4).hull ℝ = (axisRect 0 4 0 4).hull ℝ ∧
      volume ((axisRect 0 3 0 4).hull ℝ ∩ (axisRect 3 4 0 4).hull ℝ) = 0 ∧
      volume.real (figBTTrapezoid.hull ℝ) = volume.real ((axisRect 0 4 0 4).hull ℝ) ∧
      volume.real ((axisRect 0 4 0 4).hull ℝ) = 4 ^ 2 := by
  have himg : figBTRearrangeIso '' figBTRightTriangle.closedInterior =
      figBTUpperLeftTriangle.closedInterior := by
    rw [← figBTRightTriangle.convexHull_eq_closedInterior,
      ← figBTUpperLeftTriangle.convexHull_eq_closedInterior]
    change (figBTRearrangeIso.toAffineIsometry.toAffineMap : _ → _) ''
      convexHull ℝ (Set.range figBTRightTriangle.points) = _
    rw [AffineMap.image_convexHull, ← Set.range_comp]
    congr 1; ext p; simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨2, by ext j; fin_cases j <;> simp⟩
      · exact ⟨1, by ext j; fin_cases j <;> norm_num [figBTRearrangeIso_apply]⟩
      · exact ⟨0, by ext j; fin_cases j <;> simp⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨2, by ext j; fin_cases j <;> simp⟩
      · exact ⟨1, by ext j; fin_cases j <;> norm_num [figBTRearrangeIso_apply]⟩
      · exact ⟨0, by ext j; fin_cases j <;> simp⟩
  have hL : ∀ x, x ∈ figBTLeftTriangle.closedInterior ↔
      0 ≤ x 1 ∧ x 0 ≤ 3 ∧ 3 * x 1 ≤ 4 * x 0 := fun x ↦ by
    rw [mem_posTriangle_closedInterior_iff (by norm_num)]
    simp only [figBTLeftTriangle_zero, figBTLeftTriangle_one, figBTLeftTriangle_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hU : ∀ x, x ∈ figBTUpperLeftTriangle.closedInterior ↔
      4 * x 0 ≤ 3 * x 1 ∧ x 1 ≤ 4 ∧ 0 ≤ x 0 := fun x ↦ by
    rw [mem_posTriangle_closedInterior_iff (by norm_num)]
    simp only [figBTUpperLeftTriangle_zero, figBTUpperLeftTriangle_one,
      figBTUpperLeftTriangle_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hrect34 : figBTLeftTriangle.closedInterior ∪ figBTUpperLeftTriangle.closedInterior =
      (axisRect 0 3 0 4).hull ℝ := by
    rw [axisRect_hull_eq (by norm_num) (by norm_num)]
    ext x; rw [mem_union, hL, hU, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx3, hy0, hy4⟩ ↦ ?_⟩
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hd : 3 * x 1 ≤ 4 * x 0
      · exact Or.inl ⟨hy0, hx3, hd⟩
      · exact Or.inr ⟨by linarith, hy4, hx0⟩
  have hnLU : volume (figBTLeftTriangle.closedInterior ∩
      figBTUpperLeftTriangle.closedInterior) = 0 :=
    measure_mono_null (fun x ⟨hxL, hxU⟩ ↦ by
      rw [hL] at hxL; rw [hU] at hxU
      change 4 * x 0 + (-3) * x 1 = 0; linarith)
      (volume_linear_eq_zero 4 (-3) 0 (Or.inl (by norm_num)))
  have hsplit := axisRect_horiz_union (x₀ := 0) (x₁ := 3) (x₂ := 4) (y₀ := 0) (y₁ := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq_area : volume.real ((axisRect 0 4 0 4).hull ℝ) = 4 ^ 2 := by
    rw [axisRect_measureReal_hull (by norm_num) (by norm_num)]; norm_num
  exact ⟨himg, hrect34, hnLU, hsplit.1, hsplit.2.1,
    by rw [figBTTrapezoid_dimensions.2.2.2.2.2.1, hsq_area]; norm_num, hsq_area⟩

/-! ### Section 2: Exterior Red and Yellow Squares -/

/-- Exterior red `5 × 5` square erected on the left slanted leg of `figBTTrapezoid`. -/
noncomputable def figBTLeftRedSquare : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[-4, 3], !₂[0, 0], !₂[3, 4], !₂[-1, 7]]⟩

theorem figBTLeftRedSquare_def :
    figBTLeftRedSquare = ⟨![!₂[-4, 3], !₂[0, 0], !₂[3, 4], !₂[-1, 7]]⟩ := by rfl

/-- Exterior red `5 × 5` square erected on the right slanted leg of `figBTTrapezoid`. -/
noncomputable def figBTRightRedSquare : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[7, 0], !₂[11, 3], !₂[8, 7], !₂[4, 4]]⟩

theorem figBTRightRedSquare_def :
    figBTRightRedSquare = ⟨![!₂[7, 0], !₂[11, 3], !₂[8, 7], !₂[4, 4]]⟩ := by rfl

/-- Top yellow `1 × 1` square erected on the top base of `figBTTrapezoid`. -/
noncomputable def figBTTopYellowSquare : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisRect 3 4 4 5

theorem figBTTopYellowSquare_def : figBTTopYellowSquare = axisRect 3 4 4 5 := by rfl

/-- Bottom yellow `7 × 7` square erected below the bottom base of `figBTTrapezoid`. -/
noncomputable def figBTBottomYellowSquare : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisRect 0 7 (-7) 0

theorem figBTBottomYellowSquare_def : figBTBottomYellowSquare = axisRect 0 7 (-7) 0 := by rfl

@[simp, grind =] theorem figBTLeftRedSquare_zero : figBTLeftRedSquare 0 = !₂[-4, 3] := by rfl
@[simp, grind =] theorem figBTLeftRedSquare_one : figBTLeftRedSquare 1 = !₂[0, 0] := by rfl
@[simp, grind =] theorem figBTLeftRedSquare_two : figBTLeftRedSquare 2 = !₂[3, 4] := by rfl
@[simp, grind =] theorem figBTLeftRedSquare_three : figBTLeftRedSquare 3 = !₂[-1, 7] := by rfl
@[simp, grind =] theorem figBTRightRedSquare_zero : figBTRightRedSquare 0 = !₂[7, 0] := by rfl
@[simp, grind =] theorem figBTRightRedSquare_one : figBTRightRedSquare 1 = !₂[11, 3] := by rfl
@[simp, grind =] theorem figBTRightRedSquare_two : figBTRightRedSquare 2 = !₂[8, 7] := by rfl
@[simp, grind =] theorem figBTRightRedSquare_three : figBTRightRedSquare 3 = !₂[4, 4] := by rfl

/-- Both exterior red polygons are strictly positively convex squares of side length `5`, right
interior angles `π / 2`, and Lebesgue hull area `25`. -/
theorem figBT_red_squares_properties :
    figBTLeftRedSquare.IsStrictlyPosConvex stdPlaneOrientation ∧
      (∀ i : Fin 4, dist (figBTLeftRedSquare i) (figBTLeftRedSquare (finRotate 4 i)) = 5) ∧
      (∀ i : Fin 4, ∠ (figBTLeftRedSquare i) (figBTLeftRedSquare (finRotate 4 i))
        (figBTLeftRedSquare (finRotate 4 (finRotate 4 i))) = π / 2) ∧
      volume.real (figBTLeftRedSquare.hull ℝ) = 25 ∧
      figBTRightRedSquare.IsStrictlyPosConvex stdPlaneOrientation ∧
      (∀ i : Fin 4, dist (figBTRightRedSquare i) (figBTRightRedSquare (finRotate 4 i)) = 5) ∧
      (∀ i : Fin 4, ∠ (figBTRightRedSquare i) (figBTRightRedSquare (finRotate 4 i))
        (figBTRightRedSquare (finRotate 4 (finRotate 4 i))) = π / 2) ∧
      volume.real (figBTRightRedSquare.hull ℝ) = 25 := by
  have hconvL : figBTLeftRedSquare.IsStrictlyPosConvex stdPlaneOrientation := by
    refine isStrictlyPosConvex_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [figBTLeftRedSquare_zero, figBTLeftRedSquare_one, figBTLeftRedSquare_two,
          figBTLeftRedSquare_three, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
        norm_num
  have hconvR : figBTRightRedSquare.IsStrictlyPosConvex stdPlaneOrientation := by
    refine isStrictlyPosConvex_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [figBTRightRedSquare_zero, figBTRightRedSquare_one, figBTRightRedSquare_two,
          figBTRightRedSquare_three, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
        norm_num
  have hareaL : volume.real (figBTLeftRedSquare.hull ℝ) = 25 := by
    rw [hconvL.measureReal_hull_eq_signedArea, Polygon.signedArea_four_eq_diag]
    simp only [figBTLeftRedSquare_zero, figBTLeftRedSquare_one, figBTLeftRedSquare_two,
      figBTLeftRedSquare_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
    dsimp; norm_num
  have hareaR : volume.real (figBTRightRedSquare.hull ℝ) = 25 := by
    rw [hconvR.measureReal_hull_eq_signedArea, Polygon.signedArea_four_eq_diag]
    simp only [figBTRightRedSquare_zero, figBTRightRedSquare_one, figBTRightRedSquare_two,
      figBTRightRedSquare_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
    dsimp; norm_num
  refine ⟨hconvL, fun i ↦ ?_, fun i ↦ ?_, hareaL, hconvR, fun i ↦ ?_, fun i ↦ ?_, hareaR⟩
  · fin_cases i <;> exact dist_r2_eq_of_sq (by norm_num) (by norm_num)
  · fin_cases i <;> exact angle_r2_eq_pi_div_two (by norm_num)
  · fin_cases i <;> exact dist_r2_eq_of_sq (by norm_num) (by norm_num)
  · fin_cases i <;> exact angle_r2_eq_pi_div_two (by norm_num)

/-- Equality of total red-square area and total yellow-square area (`25 + 25 = 1 + 49 = 50`),
linked to `add_sq_add_sub_sq_eq 4 3`. -/
theorem figBT_red_eq_yellow_area :
    figBTTopYellowSquare.IsStrictlyPosConvex stdPlaneOrientation ∧
      figBTBottomYellowSquare.IsStrictlyPosConvex stdPlaneOrientation ∧
      volume.real (figBTTopYellowSquare.hull ℝ) = 1 ∧
      volume.real (figBTBottomYellowSquare.hull ℝ) = 49 ∧
      volume.real (figBTLeftRedSquare.hull ℝ) + volume.real (figBTRightRedSquare.hull ℝ) =
        volume.real (figBTTopYellowSquare.hull ℝ) +
          volume.real (figBTBottomYellowSquare.hull ℝ) ∧
      (5 : ℝ) ^ 2 + 5 ^ 2 = (4 - 3) ^ 2 + (4 + 3) ^ 2 := by
  have htop_conv : figBTTopYellowSquare.IsStrictlyPosConvex stdPlaneOrientation := by
    rw [figBTTopYellowSquare_def]; exact isStrictlyPosConvex_axisRect (by norm_num) (by norm_num)
  have hbot_conv : figBTBottomYellowSquare.IsStrictlyPosConvex stdPlaneOrientation := by
    rw [figBTBottomYellowSquare_def]
    exact isStrictlyPosConvex_axisRect (by norm_num) (by norm_num)
  have htop_area : volume.real (figBTTopYellowSquare.hull ℝ) = 1 := by
    rw [figBTTopYellowSquare_def, axisRect_measureReal_hull (by norm_num) (by norm_num)]; norm_num
  have hbot_area : volume.real (figBTBottomYellowSquare.hull ℝ) = 49 := by
    rw [figBTBottomYellowSquare_def, axisRect_measureReal_hull (by norm_num) (by norm_num)]
    norm_num
  have hid := add_sq_add_sub_sq_eq (4 : ℝ) 3
  have hred := figBT_red_squares_properties
  refine ⟨htop_conv, hbot_conv, htop_area, hbot_area, ?_, by linarith⟩
  rw [hred.2.2.2.1, hred.2.2.2.2.2.2.2, htop_area, hbot_area]; norm_num

/-! ### Section 3: 12-Brick Grid and Transversal Area Bisection -/

/-- Axis-aligned `1 × (4 / 3)` grid brick `[i, i + 1] × [4 * j / 3, 4 * (j + 1) / 3]`. -/
noncomputable def figBTBrick (i : Fin 7) (j : Fin 3) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisRect (i : ℝ) ((i : ℝ) + 1) (4 * (j : ℝ) / 3) (4 * ((j : ℝ) + 1) / 3)

theorem figBTBrick_def (i : Fin 7) (j : Fin 3) :
    figBTBrick i j =
      axisRect (i : ℝ) ((i : ℝ) + 1) (4 * (j : ℝ) / 3) (4 * ((j : ℝ) + 1) / 3) := by rfl

/-- Each brick `figBTBrick i j` has Lebesgue hull area `4 / 3`. -/
@[simp] theorem figBTBrick_measureReal_hull (i : Fin 7) (j : Fin 3) :
    volume.real ((figBTBrick i j).hull ℝ) = 4 / 3 := by
  rw [figBTBrick_def, axisRect_measureReal_hull (by linarith) (by linarith)]; ring

/-- Left half-brick corner right triangle `(0, 0), (1, 0), (1, 4 / 3)` in column `i = 0`. -/
noncomputable def figBTLowerLeftCorner : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1, 4 / 3]], affineIndependent_of_det_pos (by norm_num)⟩

/-- Right half-brick corner right triangle `(6, 0), (7, 0), (6, 4 / 3)` in column `i = 6`. -/
noncomputable def figBTLowerRightCorner : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[6, 0], !₂[7, 0], !₂[6, 4 / 3]], affineIndependent_of_det_pos (by norm_num)⟩

@[simp, grind =] theorem figBTLowerLeftCorner_zero :
    figBTLowerLeftCorner.points 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem figBTLowerLeftCorner_one :
    figBTLowerLeftCorner.points 1 = !₂[1, 0] := by rfl
@[simp, grind =] theorem figBTLowerLeftCorner_two :
    figBTLowerLeftCorner.points 2 = !₂[1, 4 / 3] := by rfl
@[simp, grind =] theorem figBTLowerRightCorner_zero :
    figBTLowerRightCorner.points 0 = !₂[6, 0] := by rfl
@[simp, grind =] theorem figBTLowerRightCorner_one :
    figBTLowerRightCorner.points 1 = !₂[7, 0] := by rfl
@[simp, grind =] theorem figBTLowerRightCorner_two :
    figBTLowerRightCorner.points 2 = !₂[6, 4 / 3] := by rfl

/-- Hull decomposition of `(trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ` into the five whole
bricks `figBTBrick 1 0 .. figBTBrick 5 0` plus the two half-brick corner right triangles
`figBTLowerLeftCorner` and `figBTLowerRightCorner` (each of area `2 / 3`), totaling area `8`. -/
theorem figBT_lowerCut_brick_decomp :
    ∠ (figBTLowerLeftCorner.points 0) (figBTLowerLeftCorner.points 1)
        (figBTLowerLeftCorner.points 2) = π / 2 ∧
      ∠ (figBTLowerRightCorner.points 1) (figBTLowerRightCorner.points 0)
        (figBTLowerRightCorner.points 2) = π / 2 ∧
      figBTLowerLeftCorner.volume = 2 / 3 ∧
      figBTLowerRightCorner.volume = 2 / 3 ∧
      (trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ =
        figBTLowerLeftCorner.closedInterior ∪
          (figBTBrick 1 0).hull ℝ ∪ (figBTBrick 2 0).hull ℝ ∪ (figBTBrick 3 0).hull ℝ ∪
          (figBTBrick 4 0).hull ℝ ∪ (figBTBrick 5 0).hull ℝ ∪
          figBTLowerRightCorner.closedInterior ∧
      volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) =
        figBTLowerLeftCorner.volume +
          (volume.real ((figBTBrick 1 0).hull ℝ) + volume.real ((figBTBrick 2 0).hull ℝ) +
            volume.real ((figBTBrick 3 0).hull ℝ) + volume.real ((figBTBrick 4 0).hull ℝ) +
            volume.real ((figBTBrick 5 0).hull ℝ)) +
          figBTLowerRightCorner.volume ∧
      volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) = 8 := by
  have ht : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hb_eq : ∀ (k : Fin 7) (c c1 : ℝ), (k : ℝ) = c → c + 1 = c1 →
      (figBTBrick k 0).hull ℝ = (axisRect c c1 0 (4 / 3)).hull ℝ := by
    intro k c c1 hc hc1; rw [figBTBrick_def, hc, hc1]; norm_num
  have hb1 := hb_eq 1 1 2 (by norm_num) (by norm_num)
  have hb2 := hb_eq 2 2 3 (by norm_num) (by norm_num)
  have hb3 := hb_eq 3 3 4 (by norm_num) (by norm_num)
  have hb4 := hb_eq 4 4 5 (by norm_num) (by norm_num)
  have hb5 := hb_eq 5 5 6 (by norm_num) (by norm_num)
  have u12 := axisRect_horiz_union (x₀ := 1) (x₁ := 2) (x₂ := 3) (y₀ := 0) (y₁ := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have u13 := axisRect_horiz_union (x₀ := 1) (x₁ := 3) (x₂ := 4) (y₀ := 0) (y₁ := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have u14 := axisRect_horiz_union (x₀ := 1) (x₁ := 4) (x₂ := 5) (y₀ := 0) (y₁ := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have u15 := axisRect_horiz_union (x₀ := 1) (x₁ := 5) (x₂ := 6) (y₀ := 0) (y₁ := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hCL : ∀ x, x ∈ figBTLowerLeftCorner.closedInterior ↔
      0 ≤ x 1 ∧ x 0 ≤ 1 ∧ 3 * x 1 ≤ 4 * x 0 := fun x ↦ by
    rw [mem_posTriangle_closedInterior_iff (by norm_num)]
    simp only [figBTLowerLeftCorner_zero, figBTLowerLeftCorner_one, figBTLowerLeftCorner_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hCR : ∀ x, x ∈ figBTLowerRightCorner.closedInterior ↔
      0 ≤ x 1 ∧ 4 * x 0 + 3 * x 1 ≤ 28 ∧ 6 ≤ x 0 := fun x ↦ by
    rw [mem_posTriangle_closedInterior_iff (by norm_num)]
    simp only [figBTLowerRightCorner_zero, figBTLowerRightCorner_one, figBTLowerRightCorner_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hv2 : trapezoidLowerCut figBTTrapezoid (1 / 3) 2 = !₂[6, 4 / 3] := by
    rw [trapezoidLowerCut_two, figBTTrapezoid_one, figBTTrapezoid_two]
    ext j; fin_cases j <;> norm_num [AffineMap.lineMap_apply]
  have hv3 : trapezoidLowerCut figBTTrapezoid (1 / 3) 3 = !₂[1, 4 / 3] := by
    rw [trapezoidLowerCut_three, figBTTrapezoid_zero, figBTTrapezoid_three]
    ext j; fin_cases j <;> norm_num [AffineMap.lineMap_apply]
  have hhull3 : (trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ =
      figBTLowerLeftCorner.closedInterior ∪ (axisRect 1 6 0 (4 / 3)).hull ℝ ∪
        figBTLowerRightCorner.closedInterior := by
    ext x
    rw [mem_hull_four_iff (isTrapezoid_lowerCut isTrapezoid_figBTTrapezoid ht).isStrictlyPosConvex,
      mem_union, mem_union, hCL, hCR, axisRect_hull_eq (by norm_num) (by norm_num), mem_ofPred_eq]
    simp only [trapezoidLowerCut_zero, trapezoidLowerCut_one, hv2, hv3, figBTTrapezoid_zero,
      figBTTrapezoid_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hx1 : x 0 ≤ 1
      · exact Or.inl (Or.inl ⟨by linarith, hx1, by linarith⟩)
      · by_cases hx6 : x 0 ≤ 6
        · exact Or.inl (Or.inr ⟨by linarith, hx6, by linarith, by linarith⟩)
        · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · rcases h with ((h | h) | h) <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hhull : (trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ =
      figBTLowerLeftCorner.closedInterior ∪
        (figBTBrick 1 0).hull ℝ ∪ (figBTBrick 2 0).hull ℝ ∪ (figBTBrick 3 0).hull ℝ ∪
        (figBTBrick 4 0).hull ℝ ∪ (figBTBrick 5 0).hull ℝ ∪
        figBTLowerRightCorner.closedInterior := by
    rw [hhull3, hb1, hb2, hb3, hb4, hb5, ← u15.1, ← u14.1, ← u13.1, ← u12.1]
    simp only [union_assoc]
  have hnLM : volume (figBTLowerLeftCorner.closedInterior ∩
      (axisRect 1 6 0 (4 / 3)).hull ℝ) = 0 :=
    measure_mono_null (fun x ⟨hxL, hxM⟩ ↦ by
      rw [hCL] at hxL; rw [axisRect_hull_eq (by norm_num) (by norm_num), mem_ofPred_eq] at hxM
      change 1 * x 0 + 0 * x 1 = 1; linarith) (volume_linear_eq_zero 1 0 1 (Or.inl one_ne_zero))
  have hnLR : volume (figBTLowerLeftCorner.closedInterior ∩
      figBTLowerRightCorner.closedInterior) = 0 :=
    measure_mono_null (fun x ⟨hxL, hxR⟩ ↦ by
      rw [hCL] at hxL; rw [hCR] at hxR; exact False.elim (by linarith)) measure_empty
  have hnMR : volume ((axisRect 1 6 0 (4 / 3)).hull ℝ ∩
      figBTLowerRightCorner.closedInterior) = 0 :=
    measure_mono_null (fun x ⟨hxM, hxR⟩ ↦ by
      rw [axisRect_hull_eq (by norm_num) (by norm_num), mem_ofPred_eq] at hxM; rw [hCR] at hxR
      change 1 * x 0 + 0 * x 1 = 6; linarith) (volume_linear_eq_zero 1 0 6 (Or.inl one_ne_zero))
  have hcL := triangle_isCompact_closedInterior figBTLowerLeftCorner
  have hcM := (axisRect 1 6 0 (4 / 3)).isCompact_hull
  have hcR := triangle_isCompact_closedInterior figBTLowerRightCorner
  have hvolL : figBTLowerLeftCorner.volume = 2 / 3 :=
    (posTriangle_volume (by norm_num)).trans (by norm_num)
  have hvolR : figBTLowerRightCorner.volume = 2 / 3 :=
    (posTriangle_volume (by norm_num)).trans (by norm_num)
  have hsum : volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) =
      figBTLowerLeftCorner.volume +
        (volume.real ((figBTBrick 1 0).hull ℝ) + volume.real ((figBTBrick 2 0).hull ℝ) +
          volume.real ((figBTBrick 3 0).hull ℝ) + volume.real ((figBTBrick 4 0).hull ℝ) +
          volume.real ((figBTBrick 5 0).hull ℝ)) +
        figBTLowerRightCorner.volume := by
    rw [hhull3, measureReal_union_null_inter (hcL.union hcM) hcR (by
        simp only [union_inter_distrib_right, measure_union_null_iff]; exact ⟨hnLR, hnMR⟩),
      measureReal_union_null_inter hcL hcM hnLM,
      triangle_measureReal_closedInterior, triangle_measureReal_closedInterior,
      hb1, hb2, hb3, hb4, hb5, u15.2.2, u14.2.2, u13.2.2, u12.2.2]
  refine ⟨angle_r2_eq_pi_div_two (by norm_num), angle_r2_eq_pi_div_two (by norm_num),
    hvolL, hvolR, hhull, hsum, ?_⟩
  rw [hsum, hvolL, hvolR, figBTBrick_measureReal_hull, figBTBrick_measureReal_hull,
    figBTBrick_measureReal_hull, figBTBrick_measureReal_hull, figBTBrick_measureReal_hull]
  norm_num

/-- At `t = 1 / 3` (`y = 4 / 3`), the parallel transversal has length
`1 + (2 / 3) * (7 - 1) = 5` and halves the Lebesgue area of `figBTTrapezoid` (`8 = 8`, i.e., `6`
bricks in row `0` and `4 + 2 = 6` bricks in rows `1` and `2`). -/
theorem figBT_brick_tiling_bisection :
    trapezoidTransversalLength figBTTrapezoid (1 / 3) = 1 + (2 / 3) * (7 - 1) ∧
      trapezoidTransversalLength figBTTrapezoid (1 / 3) = 5 ∧
      volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) = 6 * (4 / 3) ∧
      volume.real ((trapezoidUpperCut figBTTrapezoid (1 / 3)).hull ℝ) =
        4 * (4 / 3) + 2 * (4 / 3) ∧
      volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) = 8 ∧
      volume.real ((trapezoidUpperCut figBTTrapezoid (1 / 3)).hull ℝ) = 8 ∧
      volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) =
        volume.real ((trapezoidUpperCut figBTTrapezoid (1 / 3)).hull ℝ) := by
  have ht : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hdim := figBTTrapezoid_dimensions
  have hlen : trapezoidTransversalLength figBTTrapezoid (1 / 3) = 5 := by
    rw [transversalLength_eq isTrapezoid_figBTTrapezoid ht, hdim.1, hdim.2.1]; norm_num
  have hlow : volume.real ((trapezoidLowerCut figBTTrapezoid (1 / 3)).hull ℝ) = 8 :=
    figBT_lowerCut_brick_decomp.2.2.2.2.2.2
  have hadd := measureReal_lowerCut_add_upperCut isTrapezoid_figBTTrapezoid ht
  have hupp : volume.real ((trapezoidUpperCut figBTTrapezoid (1 / 3)).hull ℝ) = 8 := by
    linarith [hdim.2.2.2.2.2.1]
  exact ⟨by rw [hlen]; norm_num, hlen, by rw [hlow]; norm_num, by rw [hupp]; norm_num,
    hlow, hupp, hlow.trans hupp.symm⟩

/-! ### Section 4: *Fliegende Blätter* (1868) Right-Isosceles Triangle Tile Proof -/

/-- Right-isosceles triangle `(0, 0), (a, 0), (0, a)` of leg length `a > 0`. -/
noncomputable def fliegendeTriangle {a : ℝ} (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[a, 0], !₂[0, a]],
    affineIndependent_of_det_pos (pos_of_eq_sq ha (by dsimp; ring))⟩

/-- Bottom leg square `[0, a] × [-a, 0]` on the horizontal leg `(0, 0) -- (a, 0)`. -/
noncomputable def fliegendeBottomLegSquare (a : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisRect 0 a (-a) 0

theorem fliegendeBottomLegSquare_def (a : ℝ) :
    fliegendeBottomLegSquare a = axisRect 0 a (-a) 0 := by rfl

/-- Left leg square `[-a, 0] × [0, a]` on the vertical leg `(0, 0) -- (0, a)`. -/
noncomputable def fliegendeLeftLegSquare (a : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisRect (-a) 0 0 a

theorem fliegendeLeftLegSquare_def (a : ℝ) :
    fliegendeLeftLegSquare a = axisRect (-a) 0 0 a := by rfl

/-- Tilted hypotenuse square `(a, 0), (2a, a), (a, 2a), (0, a)` of side `a * √2`. -/
noncomputable def fliegendeHypSquare (a : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[a, 0], !₂[2 * a, a], !₂[a, 2 * a], !₂[0, a]]⟩

theorem fliegendeHypSquare_def (a : ℝ) :
    fliegendeHypSquare a = ⟨![!₂[a, 0], !₂[2 * a, a], !₂[a, 2 * a], !₂[0, a]]⟩ := by rfl

@[simp, grind =] theorem fliegendeHypSquare_zero (a : ℝ) :
    fliegendeHypSquare a 0 = !₂[a, 0] := by rfl
@[simp, grind =] theorem fliegendeHypSquare_one (a : ℝ) :
    fliegendeHypSquare a 1 = !₂[2 * a, a] := by rfl
@[simp, grind =] theorem fliegendeHypSquare_two (a : ℝ) :
    fliegendeHypSquare a 2 = !₂[a, 2 * a] := by rfl
@[simp, grind =] theorem fliegendeHypSquare_three (a : ℝ) :
    fliegendeHypSquare a 3 = !₂[0, a] := by rfl

/-- First right-isosceles triangle tile `(0, 0), (0, -a), (a, -a)` of `fliegendeBottomLegSquare`. -/
noncomputable def fliegendeBottomTile₁ {a : ℝ} (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[0, -a], !₂[a, -a]],
    affineIndependent_of_det_pos (pos_of_eq_sq ha (by dsimp; ring))⟩

/-- Second right-isosceles triangle tile `(0, 0), (a, -a), (a, 0)` of `fliegendeBottomLegSquare`. -/
noncomputable def fliegendeBottomTile₂ {a : ℝ} (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[a, -a], !₂[a, 0]],
    affineIndependent_of_det_pos (pos_of_eq_sq ha (by dsimp; ring))⟩

/-- First right-isosceles triangle tile `(0, 0), (0, a), (-a, a)` of `fliegendeLeftLegSquare`. -/
noncomputable def fliegendeLeftTile₁ {a : ℝ} (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[0, a], !₂[-a, a]],
    affineIndependent_of_det_pos (pos_of_eq_sq ha (by dsimp; ring))⟩

/-- Second right-isosceles triangle tile `(0, 0), (-a, a), (-a, 0)` of `fliegendeLeftLegSquare`. -/
noncomputable def fliegendeLeftTile₂ {a : ℝ} (ha : 0 < a) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[-a, a], !₂[-a, 0]],
    affineIndependent_of_det_pos (pos_of_eq_sq ha (by dsimp; ring))⟩

/-- The `k`-th right-isosceles triangle tile cut by the two diagonals of `fliegendeHypSquare a`
meeting at its center `(a, a)`. -/
noncomputable def fliegendeHypTile {a : ℝ} (ha : 0 < a) (k : Fin 4) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[a, a], fliegendeHypSquare a k, fliegendeHypSquare a (finRotate 4 k)],
    affineIndependent_of_det_pos (pos_of_eq_sq ha (by
      rcases k with ⟨_ | _ | _ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, show finRotate 4 (0 : Fin 4) = 1 by decide]
        dsimp [fliegendeHypSquare]; ring
      · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, show finRotate 4 (1 : Fin 4) = 2 by decide]
        dsimp [fliegendeHypSquare]; ring
      · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, show finRotate 4 (2 : Fin 4) = 3 by decide]
        dsimp [fliegendeHypSquare]; ring
      · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, show finRotate 4 (3 : Fin 4) = 0 by decide]
        dsimp [fliegendeHypSquare]; ring
      · omega))⟩

@[simp, grind =] theorem fliegendeHypTile_zero {a : ℝ} (ha : 0 < a) (k : Fin 4) :
    (fliegendeHypTile ha k).points 0 = !₂[a, a] := by rfl
@[simp, grind =] theorem fliegendeHypTile_one {a : ℝ} (ha : 0 < a) (k : Fin 4) :
    (fliegendeHypTile ha k).points 1 = fliegendeHypSquare a k := by rfl
@[simp, grind =] theorem fliegendeHypTile_two {a : ℝ} (ha : 0 < a) (k : Fin 4) :
    (fliegendeHypTile ha k).points 2 = fliegendeHypSquare a (finRotate 4 k) := by rfl

/-- Complete *Fliegende Blätter* (1868) right-isosceles tile proof of the Pythagorean theorem for
`0 < a`, decomposing the two leg squares into `2 + 2` tiles and the tilted hypotenuse square into
`4` tiles of area `a ^ 2 / 2` each. -/
theorem fliegende_pythagorean_tile_proof {a : ℝ} (ha : 0 < a) :
    (dist ((fliegendeTriangle ha).points 0) ((fliegendeTriangle ha).points 1) = a ∧
      dist ((fliegendeTriangle ha).points 0) ((fliegendeTriangle ha).points 2) = a ∧
      ∠ ((fliegendeTriangle ha).points 1) ((fliegendeTriangle ha).points 0)
        ((fliegendeTriangle ha).points 2) = π / 2 ∧
      dist ((fliegendeTriangle ha).points 1) ((fliegendeTriangle ha).points 2) = a * Real.sqrt 2 ∧
      (fliegendeTriangle ha).volume = a ^ 2 / 2) ∧
    ((fliegendeBottomLegSquare a).hull ℝ =
        (fliegendeBottomTile₁ ha).closedInterior ∪ (fliegendeBottomTile₂ ha).closedInterior ∧
      volume ((fliegendeBottomTile₁ ha).closedInterior ∩
        (fliegendeBottomTile₂ ha).closedInterior) = 0 ∧
      (fliegendeBottomTile₁ ha).volume = a ^ 2 / 2 ∧
      (fliegendeBottomTile₂ ha).volume = a ^ 2 / 2) ∧
    ((fliegendeLeftLegSquare a).hull ℝ =
        (fliegendeLeftTile₁ ha).closedInterior ∪ (fliegendeLeftTile₂ ha).closedInterior ∧
      volume ((fliegendeLeftTile₁ ha).closedInterior ∩
        (fliegendeLeftTile₂ ha).closedInterior) = 0 ∧
      (fliegendeLeftTile₁ ha).volume = a ^ 2 / 2 ∧
      (fliegendeLeftTile₂ ha).volume = a ^ 2 / 2) ∧
    ((fliegendeHypSquare a).IsStrictlyPosConvex stdPlaneOrientation ∧
      (∀ i : Fin 4, dist (fliegendeHypSquare a i) (fliegendeHypSquare a (finRotate 4 i)) =
        a * Real.sqrt 2) ∧
      (∀ i : Fin 4, ∠ (fliegendeHypSquare a i) (fliegendeHypSquare a (finRotate 4 i))
        (fliegendeHypSquare a (finRotate 4 (finRotate 4 i))) = π / 2) ∧
      (fliegendeHypSquare a).hull ℝ = ⋃ k : Fin 4, (fliegendeHypTile ha k).closedInterior ∧
      (∀ j k : Fin 4, j ≠ k → volume ((fliegendeHypTile ha j).closedInterior ∩
        (fliegendeHypTile ha k).closedInterior) = 0) ∧
      (∀ k : Fin 4, ∠ ((fliegendeHypTile ha k).points 1) ((fliegendeHypTile ha k).points 0)
        ((fliegendeHypTile ha k).points 2) = π / 2 ∧
        (fliegendeHypTile ha k).volume = a ^ 2 / 2)) ∧
    volume.real ((fliegendeBottomLegSquare a).hull ℝ) +
        volume.real ((fliegendeLeftLegSquare a).hull ℝ) =
      volume.real ((fliegendeHypSquare a).hull ℝ) := by
  have hsqrt2 : (a * Real.sqrt 2) ^ 2 = 2 * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have htri : dist ((fliegendeTriangle ha).points 0) ((fliegendeTriangle ha).points 1) = a ∧
      dist ((fliegendeTriangle ha).points 0) ((fliegendeTriangle ha).points 2) = a ∧
      ∠ ((fliegendeTriangle ha).points 1) ((fliegendeTriangle ha).points 0)
        ((fliegendeTriangle ha).points 2) = π / 2 ∧
      dist ((fliegendeTriangle ha).points 1) ((fliegendeTriangle ha).points 2) = a * Real.sqrt 2 ∧
      (fliegendeTriangle ha).volume = a ^ 2 / 2 :=
    ⟨dist_r2_eq_of_sq ha.le (by dsimp [fliegendeTriangle]; ring),
      dist_r2_eq_of_sq ha.le (by dsimp [fliegendeTriangle]; ring),
      angle_r2_eq_pi_div_two (by dsimp [fliegendeTriangle]; ring),
      dist_r2_eq_of_sq (by positivity) (by rw [hsqrt2]; dsimp [fliegendeTriangle]; ring),
      (posTriangle_volume (pos_of_eq_sq ha (by dsimp [fliegendeTriangle]; ring))).trans
        (by dsimp [fliegendeTriangle]; ring)⟩
  have hB1 : ∀ x, x ∈ (fliegendeBottomTile₁ ha).closedInterior ↔
      0 ≤ x 0 ∧ -a ≤ x 1 ∧ x 0 + x 1 ≤ 0 := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha (by dsimp [fliegendeBottomTile₁]; ring)
      (u₁ := x 0) (by dsimp [fliegendeBottomTile₁]; ring)
      (u₂ := x 1 + a) (by dsimp [fliegendeBottomTile₁]; ring)
      (u₃ := -(x 0 + x 1)) (by dsimp [fliegendeBottomTile₁]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hB2 : ∀ x, x ∈ (fliegendeBottomTile₂ ha).closedInterior ↔
      0 ≤ x 0 + x 1 ∧ x 0 ≤ a ∧ x 1 ≤ 0 := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha (by dsimp [fliegendeBottomTile₂]; ring)
      (u₁ := x 0 + x 1) (by dsimp [fliegendeBottomTile₂]; ring)
      (u₂ := a - x 0) (by dsimp [fliegendeBottomTile₂]; ring)
      (u₃ := -x 1) (by dsimp [fliegendeBottomTile₂]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hB_hull : (fliegendeBottomLegSquare a).hull ℝ =
      (fliegendeBottomTile₁ ha).closedInterior ∪ (fliegendeBottomTile₂ ha).closedInterior := by
    rw [fliegendeBottomLegSquare_def, axisRect_hull_eq ha.le (by linarith)]
    ext x; rw [mem_union, hB1, hB2, mem_ofPred_eq]
    refine ⟨fun ⟨hx0, hxa, hya, hy0⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hd : x 0 + x 1 ≤ 0
      · exact Or.inl ⟨hx0, hya, hd⟩
      · exact Or.inr ⟨by linarith, hxa, hy0⟩
    · rcases h with h | h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hB_null : volume ((fliegendeBottomTile₁ ha).closedInterior ∩
      (fliegendeBottomTile₂ ha).closedInterior) = 0 :=
    measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ by
      rw [hB1] at hx1; rw [hB2] at hx2
      change 1 * x 0 + 1 * x 1 = 0; linarith) (volume_linear_eq_zero 1 1 0 (Or.inl one_ne_zero))
  have hL1 : ∀ x, x ∈ (fliegendeLeftTile₁ ha).closedInterior ↔
      x 0 ≤ 0 ∧ x 1 ≤ a ∧ 0 ≤ x 0 + x 1 := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha (by dsimp [fliegendeLeftTile₁]; ring)
      (u₁ := -x 0) (by dsimp [fliegendeLeftTile₁]; ring)
      (u₂ := a - x 1) (by dsimp [fliegendeLeftTile₁]; ring)
      (u₃ := x 0 + x 1) (by dsimp [fliegendeLeftTile₁]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩⟩
  have hL2 : ∀ x, x ∈ (fliegendeLeftTile₂ ha).closedInterior ↔
      x 0 + x 1 ≤ 0 ∧ -a ≤ x 0 ∧ 0 ≤ x 1 := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha (by dsimp [fliegendeLeftTile₂]; ring)
      (u₁ := -(x 0 + x 1)) (by dsimp [fliegendeLeftTile₂]; ring)
      (u₂ := x 0 + a) (by dsimp [fliegendeLeftTile₂]; ring)
      (u₃ := x 1) (by dsimp [fliegendeLeftTile₂]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩⟩
  have hL_hull : (fliegendeLeftLegSquare a).hull ℝ =
      (fliegendeLeftTile₁ ha).closedInterior ∪ (fliegendeLeftTile₂ ha).closedInterior := by
    rw [fliegendeLeftLegSquare_def, axisRect_hull_eq (by linarith) ha.le]
    ext x; rw [mem_union, hL1, hL2, mem_ofPred_eq]
    refine ⟨fun ⟨hxa, hx0, hy0, hya⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hd : 0 ≤ x 0 + x 1
      · exact Or.inl ⟨hx0, hya, hd⟩
      · exact Or.inr ⟨by linarith, hxa, hy0⟩
    · rcases h with h | h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hL_null : volume ((fliegendeLeftTile₁ ha).closedInterior ∩
      (fliegendeLeftTile₂ ha).closedInterior) = 0 :=
    measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ by
      rw [hL1] at hx1; rw [hL2] at hx2
      change 1 * x 0 + 1 * x 1 = 0; linarith) (volume_linear_eq_zero 1 1 0 (Or.inl one_ne_zero))
  have hhyp_conv : (fliegendeHypSquare a).IsStrictlyPosConvex stdPlaneOrientation := by
    refine isStrictlyPosConvex_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact pos_of_eq_two_sq ha (by
        simp only [fliegendeHypSquare_zero, fliegendeHypSquare_one, fliegendeHypSquare_two,
          fliegendeHypSquare_three, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
        dsimp; ring)
  have hr0 : finRotate 4 (0 : Fin 4) = 1 := by decide
  have hr1 : finRotate 4 (1 : Fin 4) = 2 := by decide
  have hr2 : finRotate 4 (2 : Fin 4) = 3 := by decide
  have hr3 : finRotate 4 (3 : Fin 4) = 0 := by decide
  have hH0 : ∀ x, x ∈ (fliegendeHypTile ha 0).closedInterior ↔
      a ≤ x 0 ∧ x 1 ≤ a ∧ x 0 - x 1 ≤ a := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr0]
          dsimp [fliegendeHypSquare]; ring)
      (u₁ := x 0 - a)
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one]; dsimp [fliegendeHypSquare]; ring)
      (u₂ := a - (x 0 - x 1))
      (by simp only [fliegendeHypTile_one, fliegendeHypTile_two, hr0]
          dsimp [fliegendeHypSquare]; ring)
      (u₃ := a - x 1)
      (by simp only [fliegendeHypTile_two, fliegendeHypTile_zero, hr0]
          dsimp [fliegendeHypSquare]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hH1 : ∀ x, x ∈ (fliegendeHypTile ha 1).closedInterior ↔
      a ≤ x 0 ∧ a ≤ x 1 ∧ x 0 + x 1 ≤ 3 * a := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr1]
          dsimp [fliegendeHypSquare]; ring)
      (u₁ := x 1 - a)
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one]; dsimp [fliegendeHypSquare]; ring)
      (u₂ := 3 * a - x 0 - x 1)
      (by simp only [fliegendeHypTile_one, fliegendeHypTile_two, hr1]
          dsimp [fliegendeHypSquare]; ring)
      (u₃ := x 0 - a)
      (by simp only [fliegendeHypTile_two, fliegendeHypTile_zero, hr1]
          dsimp [fliegendeHypSquare]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hH2 : ∀ x, x ∈ (fliegendeHypTile ha 2).closedInterior ↔
      x 0 ≤ a ∧ a ≤ x 1 ∧ x 1 - x 0 ≤ a := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr2]
          dsimp [fliegendeHypSquare]; ring)
      (u₁ := a - x 0)
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one]; dsimp [fliegendeHypSquare]; ring)
      (u₂ := a - (x 1 - x 0))
      (by simp only [fliegendeHypTile_one, fliegendeHypTile_two, hr2]
          dsimp [fliegendeHypSquare]; ring)
      (u₃ := x 1 - a)
      (by simp only [fliegendeHypTile_two, fliegendeHypTile_zero, hr2]
          dsimp [fliegendeHypSquare]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hH3 : ∀ x, x ∈ (fliegendeHypTile ha 3).closedInterior ↔
      x 0 ≤ a ∧ x 1 ≤ a ∧ a ≤ x 0 + x 1 := fun x ↦
    mem_posTriangle_iff_of_mul_pos ha
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr3]
          dsimp [fliegendeHypSquare]; ring)
      (u₁ := a - x 1)
      (by simp only [fliegendeHypTile_zero, fliegendeHypTile_one]; dsimp [fliegendeHypSquare]; ring)
      (u₂ := x 0 + x 1 - a)
      (by simp only [fliegendeHypTile_one, fliegendeHypTile_two, hr3]
          dsimp [fliegendeHypSquare]; ring)
      (u₃ := a - x 0)
      (by simp only [fliegendeHypTile_two, fliegendeHypTile_zero, hr3]
          dsimp [fliegendeHypSquare]; ring)
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hH_hull : (fliegendeHypSquare a).hull ℝ =
      ⋃ k : Fin 4, (fliegendeHypTile ha k).closedInterior := by
    ext x; rw [mem_hull_four_iff_of_mul_pos hhyp_conv ha
      (u₁ := a - x 0 + x 1) (by dsimp [fliegendeHypSquare]; ring)
      (u₂ := 3 * a - x 0 - x 1) (by dsimp [fliegendeHypSquare]; ring)
      (u₃ := a - x 1 + x 0) (by dsimp [fliegendeHypSquare]; ring)
      (u₄ := x 0 + x 1 - a) (by dsimp [fliegendeHypSquare]; ring), mem_iUnion]
    refine ⟨fun ⟨he0, he1, he2, he3⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · by_cases hx : a ≤ x 0 <;> by_cases hy : a ≤ x 1
      · exact ⟨1, (hH1 x).mpr ⟨hx, hy, by linarith⟩⟩
      · exact ⟨0, (hH0 x).mpr ⟨hx, by linarith, by linarith⟩⟩
      · exact ⟨2, (hH2 x).mpr ⟨by linarith, hy, by linarith⟩⟩
      · exact ⟨3, (hH3 x).mpr ⟨by linarith, by linarith, by linarith⟩⟩
    · fin_cases k
      · obtain ⟨u, v, w⟩ := (hH0 x).mp hk
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨u, v, w⟩ := (hH1 x).mp hk
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨u, v, w⟩ := (hH2 x).mp hk
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨u, v, w⟩ := (hH3 x).mp hk
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hH_null : ∀ j k : Fin 4, j ≠ k →
      volume ((fliegendeHypTile ha j).closedInterior ∩
        (fliegendeHypTile ha k).closedInterior) = 0 := by
    have hvx := volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero)
    have hvy := volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero)
    have hquad : ∀ (k : Fin 4) x, x ∈ (fliegendeHypTile ha k).closedInterior →
        (![a ≤ x 0 ∧ x 1 ≤ a, a ≤ x 0 ∧ a ≤ x 1,
           x 0 ≤ a ∧ a ≤ x 1, x 0 ≤ a ∧ x 1 ≤ a] : Fin 4 → Prop) k := by
      intro k x hx; fin_cases k
      · exact ⟨((hH0 x).mp hx).1, ((hH0 x).mp hx).2.1⟩
      · exact ⟨((hH1 x).mp hx).1, ((hH1 x).mp hx).2.1⟩
      · exact ⟨((hH2 x).mp hx).1, ((hH2 x).mp hx).2.1⟩
      · exact ⟨((hH3 x).mp hx).1, ((hH3 x).mp hx).2.1⟩
    intro j k hjk; fin_cases j <;> fin_cases k
    all_goals try exact (hjk rfl).elim
    all_goals first
      | exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ by
          have q1 := hquad _ x hx1; have q2 := hquad _ x hx2; dsimp at q1 q2
          change 1 * x 0 + 0 * x 1 = a; linarith) hvx
      | exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ by
          have q1 := hquad _ x hx1; have q2 := hquad _ x hx2; dsimp at q1 q2
          change 0 * x 0 + 1 * x 1 = a; linarith) hvy
  have hB1_vol : (fliegendeBottomTile₁ ha).volume = a ^ 2 / 2 :=
    (posTriangle_volume (pos_of_eq_sq ha (by dsimp [fliegendeBottomTile₁]; ring))).trans
      (by dsimp [fliegendeBottomTile₁]; ring)
  have hB2_vol : (fliegendeBottomTile₂ ha).volume = a ^ 2 / 2 :=
    (posTriangle_volume (pos_of_eq_sq ha (by dsimp [fliegendeBottomTile₂]; ring))).trans
      (by dsimp [fliegendeBottomTile₂]; ring)
  have hL1_vol : (fliegendeLeftTile₁ ha).volume = a ^ 2 / 2 :=
    (posTriangle_volume (pos_of_eq_sq ha (by dsimp [fliegendeLeftTile₁]; ring))).trans
      (by dsimp [fliegendeLeftTile₁]; ring)
  have hL2_vol : (fliegendeLeftTile₂ ha).volume = a ^ 2 / 2 :=
    (posTriangle_volume (pos_of_eq_sq ha (by dsimp [fliegendeLeftTile₂]; ring))).trans
      (by dsimp [fliegendeLeftTile₂]; ring)
  have hH_tiles : ∀ k : Fin 4,
      ∠ ((fliegendeHypTile ha k).points 1) ((fliegendeHypTile ha k).points 0)
        ((fliegendeHypTile ha k).points 2) = π / 2 ∧
      (fliegendeHypTile ha k).volume = a ^ 2 / 2 := fun k ↦ by
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl]
      exact ⟨angle_r2_eq_pi_div_two (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr0]
          dsimp [fliegendeHypSquare]; ring),
        (posTriangle_volume (pos_of_eq_sq ha (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr0]
          dsimp [fliegendeHypSquare]; ring))).trans (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr0]
          dsimp [fliegendeHypSquare]; ring)⟩
    · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl]
      exact ⟨angle_r2_eq_pi_div_two (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr1]
          dsimp [fliegendeHypSquare]; ring),
        (posTriangle_volume (pos_of_eq_sq ha (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr1]
          dsimp [fliegendeHypSquare]; ring))).trans (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr1]
          dsimp [fliegendeHypSquare]; ring)⟩
    · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl]
      exact ⟨angle_r2_eq_pi_div_two (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr2]
          dsimp [fliegendeHypSquare]; ring),
        (posTriangle_volume (pos_of_eq_sq ha (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr2]
          dsimp [fliegendeHypSquare]; ring))).trans (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr2]
          dsimp [fliegendeHypSquare]; ring)⟩
    · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl]
      exact ⟨angle_r2_eq_pi_div_two (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr3]
          dsimp [fliegendeHypSquare]; ring),
        (posTriangle_volume (pos_of_eq_sq ha (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr3]
          dsimp [fliegendeHypSquare]; ring))).trans (by
          simp only [fliegendeHypTile_zero, fliegendeHypTile_one, fliegendeHypTile_two, hr3]
          dsimp [fliegendeHypSquare]; ring)⟩
    · omega
  have harea_eq : volume.real ((fliegendeBottomLegSquare a).hull ℝ) +
      volume.real ((fliegendeLeftLegSquare a).hull ℝ) =
      volume.real ((fliegendeHypSquare a).hull ℝ) := by
    have h1 : volume.real ((fliegendeBottomLegSquare a).hull ℝ) = a ^ 2 := by
      rw [hB_hull, measureReal_union_null_inter
        (triangle_isCompact_closedInterior _) (triangle_isCompact_closedInterior _) hB_null,
        triangle_measureReal_closedInterior, triangle_measureReal_closedInterior, hB1_vol, hB2_vol]
      ring
    have h2 : volume.real ((fliegendeLeftLegSquare a).hull ℝ) = a ^ 2 := by
      rw [hL_hull, measureReal_union_null_inter
        (triangle_isCompact_closedInterior _) (triangle_isCompact_closedInterior _) hL_null,
        triangle_measureReal_closedInterior, triangle_measureReal_closedInterior, hL1_vol, hL2_vol]
      ring
    have h3 : volume.real ((fliegendeHypSquare a).hull ℝ) = 2 * a ^ 2 := by
      rw [hhyp_conv.measureReal_hull_eq_signedArea, Polygon.signedArea_four_eq_diag]
      simp only [fliegendeHypSquare_zero, fliegendeHypSquare_one, fliegendeHypSquare_two,
        fliegendeHypSquare_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
      dsimp; ring
    rw [h1, h2, h3]; ring
  refine ⟨htri, ⟨hB_hull, hB_null, hB1_vol, hB2_vol⟩, ⟨hL_hull, hL_null, hL1_vol, hL2_vol⟩,
    ⟨hhyp_conv, fun i ↦ ?_, fun i ↦ ?_, hH_hull, hH_null, hH_tiles⟩, harea_eq⟩
  · rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, hr0]
      exact dist_r2_eq_of_sq (by positivity) (by rw [hsqrt2]; dsimp [fliegendeHypSquare]; ring)
    · rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, hr1]
      exact dist_r2_eq_of_sq (by positivity) (by rw [hsqrt2]; dsimp [fliegendeHypSquare]; ring)
    · rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, hr2]
      exact dist_r2_eq_of_sq (by positivity) (by rw [hsqrt2]; dsimp [fliegendeHypSquare]; ring)
    · rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, hr3]
      exact dist_r2_eq_of_sq (by positivity) (by rw [hsqrt2]; dsimp [fliegendeHypSquare]; ring)
    · omega
  · rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, hr0, hr1]
      exact angle_r2_eq_pi_div_two (by dsimp [fliegendeHypSquare]; ring)
    · rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, hr1, hr2]
      exact angle_r2_eq_pi_div_two (by dsimp [fliegendeHypSquare]; ring)
    · rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, hr2, hr3]
      exact angle_r2_eq_pi_div_two (by dsimp [fliegendeHypSquare]; ring)
    · rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, hr3, hr0]
      exact angle_r2_eq_pi_div_two (by dsimp [fliegendeHypSquare]; ring)
    · omega

/-! ### Section 5: Parallel Trapezoid Strips and Tablet AO 17264 Six-Brothers Division -/

section TrapezoidStrip

variable {E P : Type*}

/-- Parallel strip of `poly : Polygon P 4` cut between parameters `t₀` and `t₁` along the side
segments `poly 0 → poly 3` and `poly 1 → poly 2`. -/
def trapezoidStrip [AddCommGroup E] [Module ℝ E] [AddTorsor E P]
    (poly : Polygon P 4) (t₀ t₁ : ℝ) : Polygon P 4 :=
  ⟨![AffineMap.lineMap (poly 0) (poly 3) t₀, AffineMap.lineMap (poly 1) (poly 2) t₀,
    AffineMap.lineMap (poly 1) (poly 2) t₁, AffineMap.lineMap (poly 0) (poly 3) t₁]⟩

theorem trapezoidStrip_def [AddCommGroup E] [Module ℝ E] [AddTorsor E P]
    (poly : Polygon P 4) (t₀ t₁ : ℝ) :
    trapezoidStrip poly t₀ t₁ =
      ⟨![AffineMap.lineMap (poly 0) (poly 3) t₀, AffineMap.lineMap (poly 1) (poly 2) t₀,
        AffineMap.lineMap (poly 1) (poly 2) t₁, AffineMap.lineMap (poly 0) (poly 3) t₁]⟩ := by rfl

@[simp, grind =] theorem trapezoidStrip_zero [AddCommGroup E] [Module ℝ E] [AddTorsor E P]
    (poly : Polygon P 4) (t₀ t₁ : ℝ) :
    trapezoidStrip poly t₀ t₁ 0 = AffineMap.lineMap (poly 0) (poly 3) t₀ := by rfl
@[simp, grind =] theorem trapezoidStrip_one [AddCommGroup E] [Module ℝ E] [AddTorsor E P]
    (poly : Polygon P 4) (t₀ t₁ : ℝ) :
    trapezoidStrip poly t₀ t₁ 1 = AffineMap.lineMap (poly 1) (poly 2) t₀ := by rfl
@[simp, grind =] theorem trapezoidStrip_two [AddCommGroup E] [Module ℝ E] [AddTorsor E P]
    (poly : Polygon P 4) (t₀ t₁ : ℝ) :
    trapezoidStrip poly t₀ t₁ 2 = AffineMap.lineMap (poly 1) (poly 2) t₁ := by rfl
@[simp, grind =] theorem trapezoidStrip_three [AddCommGroup E] [Module ℝ E] [AddTorsor E P]
    (poly : Polygon P 4) (t₀ t₁ : ℝ) :
    trapezoidStrip poly t₀ t₁ 3 = AffineMap.lineMap (poly 0) (poly 3) t₁ := by rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

private lemma transversal_ratio_pos_Icc {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < ((1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2)) /
      dist (poly 0) (poly 1) := by
  refine div_pos ?_ h.base_pos
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [h.base_pos]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) h.base_pos.le)
      (mul_pos ht_pos h.topBase_pos)

/-- Linear interpolation formula for `trapezoidTransversalLength` on `t ∈ [0, 1]`. -/
theorem transversalLength_eq_of_mem_Icc {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    trapezoidTransversalLength poly t =
      (1 - t) * dist (poly 0) (poly 1) + t * dist (poly 3) (poly 2) := by
  rw [trapezoidTransversalLength_def, dist_comm, dist_eq_norm_vsub E,
    lineMap_transversal_vsub h t, norm_smul, Real.norm_eq_abs,
    abs_of_pos (transversal_ratio_pos_Icc h ht.1 ht.2),
    ← dist_eq_norm_vsub E, dist_comm (poly 1) (poly 0)]
  exact div_mul_cancel₀ _ h.base_pos.ne'

/-- Every parallel strip `trapezoidStrip poly t₀ t₁` (`0 ≤ t₀ < t₁ ≤ 1`) of a trapezoid is a
trapezoid. -/
theorem isTrapezoid_trapezoidStrip {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ 1) :
    IsTrapezoid o (trapezoidStrip poly t₀ t₁) := by
  have hu : poly 1 -ᵥ poly 0 ≠ 0 := by
    rw [← norm_pos_iff, ← dist_eq_norm_vsub E, dist_comm]; exact h.base_pos
  have hα₀ := transversal_ratio_pos_Icc h ht₀ (ht₀₁.le.trans ht₁)
  have hα₁ := transversal_ratio_pos_Icc h (ht₀.trans ht₀₁.le) ht₁
  have hside : AffineMap.lineMap (poly 0) (poly 3) t₁ -ᵥ AffineMap.lineMap (poly 0) (poly 3) t₀ =
      (t₁ - t₀) • (poly 3 -ᵥ poly 0) := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_comm, vsub_self,
      add_zero, ← sub_smul]
  rw [isTrapezoid_iff]
  simp only [trapezoidStrip_zero, trapezoidStrip_one, trapezoidStrip_two, trapezoidStrip_three,
    lineMap_transversal_vsub h t₀, lineMap_transversal_vsub h t₁, hside]
  refine ⟨by simp [o.areaForm_apply_self], ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_pos hα₀ (mul_pos hα₁ (real_inner_self_pos.mpr hu))
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (sub_pos.mpr ht₀₁) (mul_pos hα₀ h.areaForm_pos)

/-- Height of `trapezoidStrip poly t₀ t₁` (`0 ≤ t₀ < t₁ ≤ 1`) equals `(t₁ - t₀) * h.height`. -/
theorem height_trapezoidStrip {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (h : IsTrapezoid o poly) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ 1) :
    (isTrapezoid_trapezoidStrip h ht₀ ht₀₁ ht₁).height = (t₁ - t₀) * h.height := by
  have hα₀ := transversal_ratio_pos_Icc h ht₀ (ht₀₁.le.trans ht₁)
  have hb₀ : dist (trapezoidStrip poly t₀ t₁ 0) (trapezoidStrip poly t₀ t₁ 1) =
      (1 - t₀) * dist (poly 0) (poly 1) + t₀ * dist (poly 3) (poly 2) := by
    simpa [trapezoidStrip_zero, trapezoidStrip_one, trapezoidTransversalLength_def] using
      transversalLength_eq_of_mem_Icc h ⟨ht₀, ht₀₁.le.trans ht₁⟩
  have hside : AffineMap.lineMap (poly 0) (poly 3) t₁ -ᵥ AffineMap.lineMap (poly 0) (poly 3) t₀ =
      (t₁ - t₀) • (poly 3 -ᵥ poly 0) := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_comm, vsub_self,
      add_zero, ← sub_smul]
  rw [IsTrapezoid.height_def, IsTrapezoid.height_def, hb₀]
  simp only [trapezoidStrip_zero, trapezoidStrip_one, trapezoidStrip_three,
    lineMap_transversal_vsub h t₀, hside, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have ha_ne := h.base_pos.ne'
  have hnum_ne : (1 - t₀) * dist (poly 0) (poly 1) + t₀ * dist (poly 3) (poly 2) ≠ 0 := by
    have := mul_pos hα₀ h.base_pos; rw [div_mul_cancel₀ _ ha_ne] at this; exact this.ne'
  field_simp

/-- Planar Lebesgue hull area of `trapezoidStrip poly t₀ t₁` (`0 ≤ t₀ < t₁ ≤ 1`). -/
theorem trapezoidStrip_measureReal_hull_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsTrapezoid stdPlaneOrientation poly) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁ : t₁ ≤ 1) :
    volume.real ((trapezoidStrip poly t₀ t₁).hull ℝ) =
      2⁻¹ * (trapezoidTransversalLength poly t₀ + trapezoidTransversalLength poly t₁) *
        ((t₁ - t₀) * h.height) := by
  rw [(isTrapezoid_trapezoidStrip h ht₀ ht₀₁ ht₁).measureReal_hull_eq,
    height_trapezoidStrip h ht₀ ht₀₁ ht₁]
  simp only [trapezoidStrip_zero, trapezoidStrip_one, trapezoidStrip_two, trapezoidStrip_three,
    ← trapezoidTransversalLength_def]

end TrapezoidStrip

/-- Coordinate realization of the trapezoidal field on Babylonian tablet AO 17264 with parallel
bases `213` and `51`, height `18 * √14`, and slanted legs `135` and `81`. -/
noncomputable def ao17264Trapezoid : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[213, 0], !₂[168, 18 * Real.sqrt 14], !₂[117, 18 * Real.sqrt 14]]⟩

theorem ao17264Trapezoid_def :
    ao17264Trapezoid =
      ⟨![!₂[0, 0], !₂[213, 0], !₂[168, 18 * Real.sqrt 14], !₂[117, 18 * Real.sqrt 14]]⟩ := by rfl

@[simp, grind =] theorem ao17264Trapezoid_zero : ao17264Trapezoid 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem ao17264Trapezoid_one : ao17264Trapezoid 1 = !₂[213, 0] := by rfl
@[simp, grind =] theorem ao17264Trapezoid_two :
    ao17264Trapezoid 2 = !₂[168, 18 * Real.sqrt 14] := by rfl
@[simp, grind =] theorem ao17264Trapezoid_three :
    ao17264Trapezoid 3 = !₂[117, 18 * Real.sqrt 14] := by rfl

/-- `ao17264Trapezoid` satisfies `IsTrapezoid stdPlaneOrientation`. -/
theorem isTrapezoid_ao17264Trapezoid : IsTrapezoid stdPlaneOrientation ao17264Trapezoid := by
  rw [isTrapezoid_iff]
  simp only [ao17264Trapezoid_zero, ao17264Trapezoid_one, ao17264Trapezoid_two,
    ao17264Trapezoid_three, vsub_eq_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct]
  · have h14 : 0 < Real.sqrt 14 := by positivity
    linarith

/-- Dimensions of `ao17264Trapezoid`: bottom base `213`, top base `51`, slanted legs `135` and
`81`, and height `18 * √14`. -/
theorem ao17264Trapezoid_dimensions :
    dist (ao17264Trapezoid 0) (ao17264Trapezoid 1) = 213 ∧
      dist (ao17264Trapezoid 3) (ao17264Trapezoid 2) = 51 ∧
      dist (ao17264Trapezoid 0) (ao17264Trapezoid 3) = 135 ∧
      dist (ao17264Trapezoid 1) (ao17264Trapezoid 2) = 81 ∧
      isTrapezoid_ao17264Trapezoid.height = 18 * Real.sqrt 14 := by
  have hsq14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hb : dist (ao17264Trapezoid 0) (ao17264Trapezoid 1) = 213 :=
    dist_r2_eq_of_sq (by norm_num) (by norm_num)
  refine ⟨hb, dist_r2_eq_of_sq (by norm_num) (by dsimp [ao17264Trapezoid]; norm_num),
    dist_r2_eq_of_sq (by norm_num) (by dsimp [ao17264Trapezoid]; linear_combination 324 * hsq14),
    dist_r2_eq_of_sq (by norm_num) (by dsimp [ao17264Trapezoid]; linear_combination 324 * hsq14),
    ?_⟩
  rw [IsTrapezoid.height_def, hb]; simp [vsub_eq_sub]

/-- Cut parameters `![0, 5 / 27, 11 / 27, 15 / 27, 20 / 27, 23 / 27, 1]` dividing
`ao17264Trapezoid` into six parallel strips with integer transversal lengths. -/
noncomputable def ao17264CutParam : Fin 7 → ℝ :=
  ![0, 5 / 27, 11 / 27, 15 / 27, 20 / 27, 23 / 27, 1]

theorem ao17264CutParam_def :
    ao17264CutParam = ![0, 5 / 27, 11 / 27, 15 / 27, 20 / 27, 23 / 27, 1] := by rfl

/-- Integer parallel transversal lengths `![213, 183, 147, 123, 93, 75, 51]` on tablet AO 17264. -/
def ao17264Width : Fin 7 → ℕ :=
  ![213, 183, 147, 123, 93, 75, 51]

theorem ao17264Width_def : ao17264Width = ![213, 183, 147, 123, 93, 75, 51] := by rfl

/-- The `k`-th brother's trapezoidal strip on tablet AO 17264 (`k : Fin 6`). -/
noncomputable def ao17264Share (k : Fin 6) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  trapezoidStrip ao17264Trapezoid (ao17264CutParam k.castSucc) (ao17264CutParam k.succ)

theorem ao17264Share_def (k : Fin 6) :
    ao17264Share k =
      trapezoidStrip ao17264Trapezoid (ao17264CutParam k.castSucc) (ao17264CutParam k.succ) := by
  rfl

/-- Six-brothers division of `ao17264Trapezoid` on tablet AO 17264 via the three chained
Babylonian triples `(213, 183, 147)`, `(147, 123, 93)`, and `(93, 75, 51)`, giving equal Lebesgue
areas for brother pairs `(0, 1)`, `(2, 3)`, and `(4, 5)` summing to the full field area. -/
theorem ao17264_six_brothers_division :
    (IsBabylonianTriple 213 183 147 ∧ IsBabylonianTriple 147 123 93 ∧
      IsBabylonianTriple 93 75 51) ∧
    (∀ j : Fin 7, trapezoidTransversalLength ao17264Trapezoid (ao17264CutParam j) =
      (ao17264Width j : ℝ)) ∧
    (∀ k : Fin 6, IsTrapezoid stdPlaneOrientation (ao17264Share k) ∧
      dist (ao17264Share k 0) (ao17264Share k 1) = (ao17264Width k.castSucc : ℝ) ∧
      dist (ao17264Share k 3) (ao17264Share k 2) = (ao17264Width k.succ : ℝ)) ∧
    (volume.real ((ao17264Share 0).hull ℝ) = volume.real ((ao17264Share 1).hull ℝ) ∧
      volume.real ((ao17264Share 2).hull ℝ) = volume.real ((ao17264Share 3).hull ℝ) ∧
      volume.real ((ao17264Share 4).hull ℝ) = volume.real ((ao17264Share 5).hull ℝ)) ∧
    (∑ k : Fin 6, volume.real ((ao17264Share k).hull ℝ)) =
      volume.real (ao17264Trapezoid.hull ℝ) := by
  have hdim := ao17264Trapezoid_dimensions
  have hparam_Icc : ∀ j : Fin 7, ao17264CutParam j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp only [ao17264CutParam_def, Set.mem_Icc] <;> constructor <;> norm_num
  have hparam_lt : ∀ k : Fin 6, ao17264CutParam k.castSucc < ao17264CutParam k.succ := fun k ↦ by
    fin_cases k <;> simp only [ao17264CutParam_def] <;> norm_num
  have hwidths : ∀ j : Fin 7,
      trapezoidTransversalLength ao17264Trapezoid (ao17264CutParam j) = (ao17264Width j : ℝ) :=
    fun j ↦ by
      rw [transversalLength_eq_of_mem_Icc isTrapezoid_ao17264Trapezoid (hparam_Icc j),
        hdim.1, hdim.2.1]
      fin_cases j <;> simp only [ao17264CutParam_def, ao17264Width_def] <;> norm_num
  have hshares : ∀ k : Fin 6, IsTrapezoid stdPlaneOrientation (ao17264Share k) ∧
      dist (ao17264Share k 0) (ao17264Share k 1) = (ao17264Width k.castSucc : ℝ) ∧
      dist (ao17264Share k 3) (ao17264Share k 2) = (ao17264Width k.succ : ℝ) := fun k ↦ by
    rw [ao17264Share_def]
    refine ⟨isTrapezoid_trapezoidStrip isTrapezoid_ao17264Trapezoid
      (hparam_Icc k.castSucc).1 (hparam_lt k) (hparam_Icc k.succ).2, ?_, ?_⟩
    · simpa [trapezoidStrip_zero, trapezoidStrip_one, trapezoidTransversalLength_def] using
        hwidths k.castSucc
    · simpa [trapezoidStrip_two, trapezoidStrip_three, trapezoidTransversalLength_def] using
        hwidths k.succ
  have harea : ∀ k : Fin 6, volume.real ((ao17264Share k).hull ℝ) =
      2⁻¹ * ((ao17264Width k.castSucc : ℝ) + (ao17264Width k.succ : ℝ)) *
        ((ao17264CutParam k.succ - ao17264CutParam k.castSucc) *
          isTrapezoid_ao17264Trapezoid.height) := fun k ↦ by
    rw [ao17264Share_def, trapezoidStrip_measureReal_hull_eq isTrapezoid_ao17264Trapezoid
      (hparam_Icc k.castSucc).1 (hparam_lt k) (hparam_Icc k.succ).2,
      hwidths k.castSucc, hwidths k.succ]
  have htot : volume.real (ao17264Trapezoid.hull ℝ) =
      132 * isTrapezoid_ao17264Trapezoid.height := by
    rw [isTrapezoid_ao17264Trapezoid.measureReal_hull_eq, hdim.1, hdim.2.1]; ring
  refine ⟨by simp only [isBabylonianTriple_iff]; decide, hwidths, hshares, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [harea 0, harea 1]; norm_num [ao17264CutParam_def, ao17264Width_def]; ring
  · rw [harea 2, harea 3]; norm_num [ao17264CutParam_def, ao17264Width_def]; ring
  · rw [harea 4, harea 5]; norm_num [ao17264CutParam_def, ao17264Width_def]; ring
  · rw [Fin.sum_univ_six, harea 0, harea 1, harea 2, harea 3, harea 4, harea 5, htot]
    norm_num [ao17264CutParam_def, ao17264Width_def]; ring

end Papers.arxiv_2608_29659
