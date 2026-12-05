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

public import Papers.arxiv_2608_29659.FourBricks
public import Papers.arxiv_2608_29659.Triples
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Four Bricks Pythagorean Theorem, Parametric Triples, and Vieta Quadratics

Formalization of the tilted-square proof of the Euclidean Pythagorean theorem, the parametric
Pythagorean triple identity, and the Four Bricks solution of Vieta quadratic systems from
`trapez.tex` (`arXiv:2608.29659v1`), proved under standard Lean
axioms.

## Main declarations

- `fourBricksInnerSquare`, `fourBricksCornerTriangle`, `fourBricksInnerSquare_dissection`,
  `pythagorean_theorem_of_pos_legs`, `pythagorean_theorem_right_triangle`: tilted inner square in
  `[0, a + b]^2`, right angles, equal side lengths, four-triangle Lebesgue dissection, and general
  Euclidean Pythagorean theorem via isometric embedding.
- `pythagoreanTriple_of_sq_diff_two_mul`, `int_pt_eq_for_all_nat`, `nat_pythagorean_formula`,
  `isNatPythagoreanTriple_sq_sub_sq`, `isNatPythagoreanTriple_sq_sub_sq_pos`,
  `int_pythagorean_diff_neg_example`, `not_exists_nat_sq_sub_sq_counterexample`: parametric
  Pythagorean triple identity `\label{PT}` over `ℤ` and `ℕ` (`n ≤ m`), strict positivity for
  `0 < n < m`, and exact `ℤ` counterexamples when `m < n`.
- `vieta_system_iff_poly_eq`, `fourBricks_halfDiff_sq`, `quadratic_system_iff`,
  `quadratic_system_ordered_iff`, `quadratic_system_reverse_ordered_iff`,
  `fourBricks_quadratic_partition`, `fourBricks_quadratic_area`: Vieta characterization and radical
  solutions of `x + y = p`, `x * y = q` with three-piece half-scale Four Bricks
  rectangle dissection.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), subsections "Theorem of
  Pythagoras" (lines 396-439), "Pythagorean Triples" (lines 441-459), and "Quadratic Equations"
  (lines 461-514).

## Formalization Notes

- In the Pythagorean-triple proposition (`trapez.tex:454-459`), equation `\label{PT}` holds over
  `ℤ` for all natural numbers `m, n` (`int_pt_eq_for_all_nat`), whereas `m ^ 2 - n ^ 2` is
  non-negative (hence a natural number) only when `n ≤ m` (`int_pythagorean_diff_neg_example`,
  `not_exists_nat_sq_sub_sq_counterexample`).
- In the quadratic-system proposition (`trapez.tex:508-514`), real solutions exist iff
  `q ≤ p ^ 2 / 4` (`quadratic_system_no_real_sol_example`), and symmetry `(x, y) ↔ (y, x)` yields
  two branches unless `x ≤ y` or `y ≤ x` is imposed (`quadratic_system_iff`,
  `quadratic_system_ordered_iff`, `quadratic_system_reverse_ordered_iff`,
  `quadratic_system_swapped_sol_example`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_29659

open Module Set MeasureTheory EuclideanGeometry
open scoped Real RealInnerProductSpace EuclideanGeometry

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
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption


private lemma linear_comb_le (c₀ c₁ d : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hp : c₀ * p 0 + c₁ * p 1 ≤ d) (hq : c₀ * q 0 + c₁ * q 1 ≤ d) :
    c₀ * (u * p 0 + v * q 0) + c₁ * (u * p 1 + v * q 1) ≤ d := by
  calc c₀ * (u * p 0 + v * q 0) + c₁ * (u * p 1 + v * q 1)
      = u * (c₀ * p 0 + c₁ * p 1) + v * (c₀ * q 0 + c₁ * q 1) := by ring
    _ ≤ u * d + v * d := by gcongr
    _ = d := by rw [← add_mul, huv, one_mul]


/-- Every proper affine line `{p | a * p 0 + b * p 1 = c}` in `EuclideanSpace ℝ (Fin 2)` has
Lebesgue measure `0`. -/
private lemma volume_linear_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases hab with ha | hb
    · positivity
    · positivity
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
    ext p
    change p -ᵥ p₀ ∈ LinearMap.ker f ↔ a * p 0 + b * p 1 = c
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, hp₀, sub_eq_zero]
    rfl
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : p₀ + !₂[a, b] ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) := by rw [htop]; trivial
    have hker : p₀ + !₂[a, b] -ᵥ p₀ ∈ LinearMap.ker f := hmem
    rw [vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hker
    have hfa : f !₂[a, b] = a ^ 2 + b ^ 2 := by
      change a * a + b * b = a ^ 2 + b ^ 2; ring
    exact hsq (hfa ▸ hker)
  rw [← hS_set]
  exact Measure.addHaar_affineSubspace volume S hne


private lemma measureReal_union_null_inter {s t : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsCompact s) (ht : IsCompact t) (hint : volume (s ∩ t) = 0) :
    volume.real (s ∪ t) = volume.real s + volume.real t :=
  measureReal_union₀ ht.isClosed.measurableSet.nullMeasurableSet hint
    hs.measure_lt_top.ne ht.measure_lt_top.ne


/-! ### Section 3: Theorem of Pythagoras via Four Bricks -/

section Pythagoras

/-- The tilted inner square inscribed in the Four Bricks square `[0, a + b]^2`, with vertices
`(a, 0)`, `(a + b, a)`, `(b, a + b)`, `(0, b)`. -/
noncomputable def fourBricksInnerSquare (a b : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[a, 0], !₂[a + b, a], !₂[b, a + b], !₂[0, b]]⟩

/-- Definitional expansion of `fourBricksInnerSquare`. -/
theorem fourBricksInnerSquare_def (a b : ℝ) :
    fourBricksInnerSquare a b = ⟨![!₂[a, 0], !₂[a + b, a], !₂[b, a + b], !₂[0, b]]⟩ := by rfl

/-- Vertex `0` of `fourBricksInnerSquare a b` is `(a, 0)`. -/
@[simp, grind =]
theorem fourBricksInnerSquare_zero (a b : ℝ) : fourBricksInnerSquare a b 0 = !₂[a, 0] := by rfl

/-- Vertex `1` of `fourBricksInnerSquare a b` is `(a + b, a)`. -/
@[simp, grind =]
theorem fourBricksInnerSquare_one (a b : ℝ) : fourBricksInnerSquare a b 1 = !₂[a + b, a] := by rfl

/-- Vertex `2` of `fourBricksInnerSquare a b` is `(b, a + b)`. -/
@[simp, grind =]
theorem fourBricksInnerSquare_two (a b : ℝ) : fourBricksInnerSquare a b 2 = !₂[b, a + b] := by rfl

/-- Vertex `3` of `fourBricksInnerSquare a b` is `(0, b)`. -/
@[simp, grind =]
theorem fourBricksInnerSquare_three (a b : ℝ) : fourBricksInnerSquare a b 3 = !₂[0, b] := by rfl

/-- For `0 < a` and `0 < b`, `fourBricksInnerSquare a b` is strictly positively convex under
`stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_fourBricksInnerSquare {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fourBricksInnerSquare a b).IsStrictlyPosConvex stdPlaneOrientation := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  refine isStrictlyPosConvex_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [fourBricksInnerSquare_zero, fourBricksInnerSquare_one,
        fourBricksInnerSquare_two, fourBricksInnerSquare_three, PiLp.sub_apply,
        stdPlaneOrientation_areaForm_apply]
      dsimp
      linarith

/-- Every edge of `fourBricksInnerSquare a b` has Euclidean length `√(a ^ 2 + b ^ 2)`. -/
theorem fourBricksInnerSquare_edgeLength (a b : ℝ) (i : Fin 4) :
    (fourBricksInnerSquare a b).edgeLength i = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (fourBricksInnerSquare a b).edgeLength i ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          finRotate_apply, Fin.reduceAdd, fourBricksInnerSquare_zero, fourBricksInnerSquare_one,
          fourBricksInnerSquare_two, fourBricksInnerSquare_three, PiLp.sub_apply]
        dsimp
        ring
  rw [← hsq, Real.sqrt_sq ((fourBricksInnerSquare a b).edgeLength_nonneg i)]

/-- Adjacent edges of `fourBricksInnerSquare a b` are orthogonal and form right angles `π / 2`. -/
theorem fourBricksInnerSquare_right_angles (a b : ℝ) (i : Fin 4) :
    ⟪(fourBricksInnerSquare a b).edgeVec i,
      (fourBricksInnerSquare a b).edgeVec (finRotate 4 i)⟫ = 0 ∧
      ∠ (fourBricksInnerSquare a b i) (fourBricksInnerSquare a b (finRotate 4 i))
        (fourBricksInnerSquare a b (finRotate 4 (finRotate 4 i))) = Real.pi / 2 := by
  have hinner : ⟪(fourBricksInnerSquare a b).edgeVec i,
      (fourBricksInnerSquare a b).edgeVec (finRotate 4 i)⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Polygon.edgeVec_def,
          finRotate_apply, Fin.reduceAdd, fourBricksInnerSquare_zero, fourBricksInnerSquare_one,
          fourBricksInnerSquare_two, fourBricksInnerSquare_three, vsub_eq_sub, PiLp.sub_apply,
          star_trivial]
        dsimp
        ring
  refine ⟨hinner, ?_⟩
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  rw [← neg_vsub_eq_vsub_rev, inner_neg_left, neg_eq_zero]
  exact hinner

/-- The Lebesgue area of `(fourBricksInnerSquare a b).hull ℝ` equals `a ^ 2 + b ^ 2` for `0 < a`,
`0 < b`. -/
theorem fourBricksInnerSquare_area_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.real ((fourBricksInnerSquare a b).hull ℝ) = a ^ 2 + b ^ 2 := by
  rw [(isStrictlyPosConvex_fourBricksInnerSquare ha hb).measureReal_hull_eq_signedArea,
    Polygon.signedArea_four_eq_diag]
  simp only [fourBricksInnerSquare_zero, fourBricksInnerSquare_one, fourBricksInnerSquare_two,
    fourBricksInnerSquare_three, vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply]
  dsimp
  ring

private lemma three_points_affineIndependent_of_areaForm_pos
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀)) :
    AffineIndependent ℝ ![p₀, p₁, p₂] :=
  (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p₀ p₁ p₂).mp h.ne'

/-- The `k`-th corner right triangle removed from `[0, a + b]^2` around
`fourBricksInnerSquare a b`. -/
noncomputable def fourBricksCornerTriangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : Fin 4) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  match k with
  | 0 =>
    ⟨![!₂[0, 0], !₂[a, 0], !₂[0, b]], three_points_affineIndependent_of_areaForm_pos (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
        stdPlaneOrientation_areaForm_apply]
      nlinarith)⟩
  | 1 =>
    ⟨![!₂[a + b, 0], !₂[a + b, a], !₂[a, 0]], three_points_affineIndependent_of_areaForm_pos (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
        stdPlaneOrientation_areaForm_apply]
      nlinarith)⟩
  | 2 =>
    ⟨![!₂[a + b, a + b], !₂[b, a + b], !₂[a + b, a]],
      three_points_affineIndependent_of_areaForm_pos (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
          stdPlaneOrientation_areaForm_apply]
        nlinarith)⟩
  | 3 =>
    ⟨![!₂[0, a + b], !₂[0, b], !₂[b, a + b]],
      three_points_affineIndependent_of_areaForm_pos (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
          stdPlaneOrientation_areaForm_apply]
        nlinarith)⟩

/-- Evaluative formula for `fourBricksCornerTriangle` vertices at each corner `k : Fin 4`. -/
theorem fourBricksCornerTriangle_def {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fourBricksCornerTriangle ha hb 0).points = ![!₂[0, 0], !₂[a, 0], !₂[0, b]] ∧
    (fourBricksCornerTriangle ha hb 1).points = ![!₂[a + b, 0], !₂[a + b, a], !₂[a, 0]] ∧
    (fourBricksCornerTriangle ha hb 2).points = ![!₂[a + b, a + b], !₂[b, a + b], !₂[a + b, a]] ∧
    (fourBricksCornerTriangle ha hb 3).points = ![!₂[0, a + b], !₂[0, b], !₂[b, a + b]] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each of the four corner triangles around `fourBricksInnerSquare a b` has area
`2⁻¹ * a * b`. -/
theorem fourBricksCornerTriangle_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : Fin 4) :
    (fourBricksCornerTriangle ha hb k).volume = 2⁻¹ * a * b := by
  have hdet : ∀ x : ℝ, x = a * b → |(2⁻¹ : ℝ) * x| = 2⁻¹ * a * b := by
    rintro x rfl
    rw [abs_of_pos (by positivity), mul_assoc]
  rw [← (fourBricksCornerTriangle ha hb k).abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
    Polygon.signedArea_three, Affine.Triangle.toPolygon_vertices]
  fin_cases k <;>
    · simp only [Fin.isValue, fourBricksCornerTriangle, vsub_eq_sub, PiLp.sub_apply,
        stdPlaneOrientation_areaForm_apply]
      dsimp
      exact hdet _ (by ring)

private lemma fourBricksInnerSquare_hull_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fourBricksInnerSquare a b).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) |
        a * p 0 - b * p 1 ≤ a ^ 2 ∧ b * p 0 + a * p 1 ≤ a ^ 2 + a * b + b ^ 2 ∧
        -b ^ 2 ≤ a * p 0 - b * p 1 ∧ a * b ≤ b * p 0 + a * p 1} := by
  rw [(isStrictlyPosConvex_fourBricksInnerSquare ha hb).hull_eq_iInter_closedEdgeHalfPlane]
  ext p
  simp only [mem_iInter, Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
    finRotate_apply, vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
    mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.reduceAdd, fourBricksInnerSquare_zero, fourBricksInnerSquare_one,
      fourBricksInnerSquare_two, fourBricksInnerSquare_three] at h0 h1 h2 h3
    dsimp at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
          fourBricksInnerSquare_zero, fourBricksInnerSquare_one, fourBricksInnerSquare_two,
          fourBricksInnerSquare_three]
        dsimp; linarith

private lemma linComb3_eq {p₀ p₁ p₂ p : EuclideanSpace ℝ (Fin 2)} {w₀ w₁ w₂ : ℝ}
    (h0 : w₀ * p₀ 0 + w₁ * p₁ 0 + w₂ * p₂ 0 = p 0)
    (h1 : w₀ * p₀ 1 + w₁ * p₁ 1 + w₂ * p₂ 1 = p 1) :
    w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = p := by
  ext j
  fin_cases j
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1

private lemma triangle_closedInterior_eq_set {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S)
    (hV : ∀ i : Fin 3, T.points i ∈ S)
    (hR : ∀ p ∈ S, ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 = p)) :
    T.closedInterior = S := by
  refine Subset.antisymm ?_ ?_
  · rw [← T.convexHull_eq_closedInterior]
    refine convexHull_min ?_ hS
    rintro _ ⟨i, rfl⟩
    exact hV i
  · intro p hp
    obtain ⟨w, hw0, hw1, hcomb⟩ := hR p hp
    rw [← T.convexHull_eq_closedInterior]
    have haff : Finset.univ.affineCombination ℝ T.points w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
      exact hcomb
    rw [← haff]
    exact affineCombination_mem_convexHull (fun i _ ↦ hw0 i) hw1

private lemma triangle_closedInterior_eq_three_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fourBricksCornerTriangle ha hb 0).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ b * p 0 + a * p 1 ≤ a * b} ∧
    (fourBricksCornerTriangle ha hb 1).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ a + b ∧ 0 ≤ p 1 ∧ a ^ 2 ≤ a * p 0 - b * p 1} ∧
    (fourBricksCornerTriangle ha hb 2).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ≤ a + b ∧ p 1 ≤ a + b ∧ a ^ 2 + a * b + b ^ 2 ≤ b * p 0 + a * p 1} ∧
    (fourBricksCornerTriangle ha hb 3).closedInterior =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 1 ≤ a + b ∧ a * p 0 - b * p 1 ≤ -b ^ 2} := by
  refine ⟨triangle_closedInterior_eq_set ?_ ?_ ?_, triangle_closedInterior_eq_set ?_ ?_ ?_,
    triangle_closedInterior_eq_set ?_ ?_ ?_, triangle_closedInterior_eq_set ?_ ?_ ?_⟩
  · intro p hp q hq u v hu hv huv
    dsimp only [mem_ofPred_eq] at hp hq ⊢
    refine ⟨?_, ?_, linear_comb_le b a (a * b) p q hu hv huv hp.2.2 hq.2.2⟩
    · have h := linear_comb_le (-1) 0 0 p q hu hv huv (by linarith [hp.1]) (by linarith [hq.1])
      change 0 ≤ u * p.ofLp 0 + v * q.ofLp 0; linarith
    · have h := linear_comb_le 0 (-1) 0 p q hu hv huv
        (by linarith [hp.2.1]) (by linarith [hq.2.1])
      change 0 ≤ u * p.ofLp 1 + v * q.ofLp 1; linarith
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        fourBricksCornerTriangle, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; nlinarith⟩
  · rintro p ⟨hp0, hp1, hsum⟩
    let w : Fin 3 → ℝ := ![1 - p 0 / a - p 1 / b, p 0 / a, p 1 / b]
    refine ⟨w, fun i ↦ ?_, by rw [Fin.sum_univ_three]; dsimp [w]; ring, ?_⟩
    · fin_cases i <;> dsimp [w]
      · rw [sub_sub, sub_nonneg, div_add_div _ _ ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
        nlinarith
      · exact div_nonneg hp0 ha.le
      · exact div_nonneg hp1 hb.le
    · refine linComb3_eq ?_ ?_ <;>
        · simp only [w, fourBricksCornerTriangle]
          dsimp
          field_simp [ha.ne', hb.ne']
          ring
  · intro p hp q hq u v hu hv huv
    dsimp only [mem_ofPred_eq] at hp hq ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h := linear_comb_le 1 0 (a + b) p q hu hv huv
        (by linarith [hp.1]) (by linarith [hq.1])
      change u * p.ofLp 0 + v * q.ofLp 0 ≤ a + b; linarith
    · have h := linear_comb_le 0 (-1) 0 p q hu hv huv
        (by linarith [hp.2.1]) (by linarith [hq.2.1])
      change 0 ≤ u * p.ofLp 1 + v * q.ofLp 1; linarith
    · have h := linear_comb_le (-a) b (-a ^ 2) p q hu hv huv
        (by linarith [hp.2.2]) (by linarith [hq.2.2])
      change a ^ 2 ≤ a * (u * p.ofLp 0 + v * q.ofLp 0) - b * (u * p.ofLp 1 + v * q.ofLp 1)
      linarith
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        fourBricksCornerTriangle, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; nlinarith⟩
  · rintro p ⟨hp0, hp1, hdiff⟩
    let w : Fin 3 → ℝ := ![1 - p 1 / a - (a + b - p 0) / b, p 1 / a, (a + b - p 0) / b]
    refine ⟨w, fun i ↦ ?_, by rw [Fin.sum_univ_three]; dsimp [w]; ring, ?_⟩
    · fin_cases i <;> dsimp [w]
      · rw [sub_sub, sub_nonneg, div_add_div _ _ ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
        nlinarith
      · exact div_nonneg hp1 ha.le
      · exact div_nonneg (sub_nonneg.mpr hp0) hb.le
    · refine linComb3_eq ?_ ?_ <;>
        · simp only [w, fourBricksCornerTriangle]
          dsimp
          field_simp [ha.ne', hb.ne']
          ring
  · intro p hp q hq u v hu hv huv
    dsimp only [mem_ofPred_eq] at hp hq ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h := linear_comb_le 1 0 (a + b) p q hu hv huv
        (by linarith [hp.1]) (by linarith [hq.1])
      change u * p.ofLp 0 + v * q.ofLp 0 ≤ a + b; linarith
    · have h := linear_comb_le 0 1 (a + b) p q hu hv huv
        (by linarith [hp.2.1]) (by linarith [hq.2.1])
      change u * p.ofLp 1 + v * q.ofLp 1 ≤ a + b; linarith
    · have h := linear_comb_le (-b) (-a) (-(a ^ 2 + a * b + b ^ 2)) p q hu hv huv
        (by linarith [hp.2.2]) (by linarith [hq.2.2])
      change a ^ 2 + a * b + b ^ 2 ≤
        b * (u * p.ofLp 0 + v * q.ofLp 0) + a * (u * p.ofLp 1 + v * q.ofLp 1)
      linarith
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        fourBricksCornerTriangle, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; nlinarith⟩
  · rintro p ⟨hp0, hp1, hsum⟩
    let w : Fin 3 → ℝ :=
      ![1 - (a + b - p 0) / a - (a + b - p 1) / b, (a + b - p 0) / a, (a + b - p 1) / b]
    refine ⟨w, fun i ↦ ?_, by rw [Fin.sum_univ_three]; dsimp [w]; ring, ?_⟩
    · fin_cases i <;> dsimp [w]
      · rw [sub_sub, sub_nonneg, div_add_div _ _ ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
        nlinarith
      · exact div_nonneg (sub_nonneg.mpr hp0) ha.le
      · exact div_nonneg (sub_nonneg.mpr hp1) hb.le
    · refine linComb3_eq ?_ ?_ <;>
        · simp only [w, fourBricksCornerTriangle]
          dsimp
          field_simp [ha.ne', hb.ne']
          ring
  · intro p hp q hq u v hu hv huv
    dsimp only [mem_ofPred_eq] at hp hq ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h := linear_comb_le (-1) 0 0 p q hu hv huv (by linarith [hp.1]) (by linarith [hq.1])
      change 0 ≤ u * p.ofLp 0 + v * q.ofLp 0; linarith
    · have h := linear_comb_le 0 1 (a + b) p q hu hv huv
        (by linarith [hp.2.1]) (by linarith [hq.2.1])
      change u * p.ofLp 1 + v * q.ofLp 1 ≤ a + b; linarith
    · have h := linear_comb_le a (-b) (-b ^ 2) p q hu hv huv
        (by linarith [hp.2.2]) (by linarith [hq.2.2])
      change a * (u * p.ofLp 0 + v * q.ofLp 0) - b * (u * p.ofLp 1 + v * q.ofLp 1) ≤ -b ^ 2
      linarith
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        fourBricksCornerTriangle, mem_ofPred_eq] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; nlinarith⟩
  · rintro p ⟨hp0, hp1, hdiff⟩
    let w : Fin 3 → ℝ := ![1 - (a + b - p 1) / a - p 0 / b, (a + b - p 1) / a, p 0 / b]
    refine ⟨w, fun i ↦ ?_, by rw [Fin.sum_univ_three]; dsimp [w]; ring, ?_⟩
    · fin_cases i <;> dsimp [w]
      · rw [sub_sub, sub_nonneg, div_add_div _ _ ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
        nlinarith
      · exact div_nonneg (sub_nonneg.mpr hp1) ha.le
      · exact div_nonneg hp0 hb.le
    · refine linComb3_eq ?_ ?_ <;>
        · simp only [w, fourBricksCornerTriangle]
          dsimp
          field_simp [ha.ne', hb.ne']
          ring

/-- **Four Bricks dissection of the tilted square**: `[0, a + b]^2` is partitioned into
`fourBricksInnerSquare a b` and four corner right triangles of area `2⁻¹ * a * b`, yielding
`c ^ 2 = (a + b) ^ 2 - 2 * a * b = (a - b) ^ 2 + 2 * a * b = a ^ 2 + b ^ 2` for side length
`c = (fourBricksInnerSquare a b).edgeLength 3`. -/
theorem fourBricksInnerSquare_dissection {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let I := (fourBricksInnerSquare a b).hull ℝ
    let T := fun k : Fin 4 ↦ (fourBricksCornerTriangle ha hb k).closedInterior
    let S := (axisRect 0 (a + b) 0 (a + b)).hull ℝ
    (I ∪ T 0 ∪ T 1 ∪ T 2 ∪ T 3 = S) ∧
    (∀ k : Fin 4, volume (I ∩ T k) = 0) ∧
    (Pairwise (fun j k ↦ volume (T j ∩ T k) = 0)) ∧
    volume.real I = volume.real S - ∑ k : Fin 4, (fourBricksCornerTriangle ha hb k).volume ∧
    (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = (a + b) ^ 2 - 2 * a * b ∧
    (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = (a - b) ^ 2 + 2 * a * b ∧
    (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = a ^ 2 + b ^ 2 := by
  intro I T S
  have hab : 0 < a + b := by linarith
  have hI : I = {p | a * p 0 - b * p 1 ≤ a ^ 2 ∧ b * p 0 + a * p 1 ≤ a ^ 2 + a * b + b ^ 2 ∧
      -b ^ 2 ≤ a * p 0 - b * p 1 ∧ a * b ≤ b * p 0 + a * p 1} :=
    fourBricksInnerSquare_hull_eq ha hb
  obtain ⟨hT0, hT1, hT2, hT3⟩ := triangle_closedInterior_eq_three_ineq ha hb
  have hS : S = {p | 0 ≤ p 0 ∧ p 0 ≤ a + b ∧ 0 ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq hab.le hab.le
  have hpart : I ∪ T 0 ∪ T 1 ∪ T 2 ∪ T 3 = S := by
    refine Subset.antisymm ?_ ?_
    · have hSconv : Convex ℝ S := (axisRect 0 (a + b) 0 (a + b)).convex_hull ℝ
      have hIS : I ⊆ S := by
        dsimp [I]
        rw [Polygon.hull_def]
        refine convexHull_min ?_ hSconv
        rintro _ ⟨i, rfl⟩
        rw [hS]; fin_cases i <;>
          simp only [fourBricksInnerSquare_zero, fourBricksInnerSquare_one,
            fourBricksInnerSquare_two, fourBricksInnerSquare_three, mem_ofPred_eq,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
          exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
      have hTS : ∀ k : Fin 4, T k ⊆ S := fun k ↦ by
        dsimp [T]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · rw [hT0, hS]; rintro p ⟨hp0, hp1, hle⟩
          exact ⟨hp0, by nlinarith, hp1, by nlinarith⟩
        · rw [hT1, hS]; rintro p ⟨hp0, hp1, hge⟩
          exact ⟨by nlinarith, hp0, hp1, by nlinarith⟩
        · rw [hT2, hS]; rintro p ⟨hp0, hp1, hge⟩
          exact ⟨by nlinarith, hp0, by nlinarith, hp1⟩
        · rw [hT3, hS]; rintro p ⟨hp0, hp1, hle⟩
          exact ⟨hp0, by nlinarith, by nlinarith, hp1⟩
      exact union_subset (union_subset (union_subset (union_subset hIS (hTS 0)) (hTS 1))
        (hTS 2)) (hTS 3)
    · intro p hp
      rw [hS] at hp
      rcases hp with ⟨hp0, hp0', hp1, hp1'⟩
      by_cases h0 : b * p 0 + a * p 1 ≤ a * b
      · exact Or.inl (Or.inl (Or.inl (Or.inr (by dsimp [T]; rw [hT0]; exact ⟨hp0, hp1, h0⟩))))
      · by_cases h1 : a ^ 2 ≤ a * p 0 - b * p 1
        · exact Or.inl (Or.inl (Or.inr (by dsimp [T]; rw [hT1]; exact ⟨hp0', hp1, h1⟩)))
        · by_cases h2 : a ^ 2 + a * b + b ^ 2 ≤ b * p 0 + a * p 1
          · exact Or.inl (Or.inr (by dsimp [T]; rw [hT2]; exact ⟨hp0', hp1', h2⟩))
          · by_cases h3 : a * p 0 - b * p 1 ≤ -b ^ 2
            · exact Or.inr (by dsimp [T]; rw [hT3]; exact ⟨hp0, hp1', h3⟩)
            · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
              rw [hI]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hIT : ∀ k : Fin 4, volume (I ∩ T k) = 0 := fun k ↦ by
    dsimp [T]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · refine measure_mono_null (by
        rw [hI, hT0]; rintro p ⟨⟨_, _, _, hge⟩, ⟨_, _, hle⟩⟩
        change b * p 0 + a * p 1 = a * b; linarith)
        (volume_linear_eq_zero b a (a * b) (Or.inl hb.ne'))
    · refine measure_mono_null (by
        rw [hI, hT1]; rintro p ⟨⟨hle, _, _, _⟩, ⟨_, _, hge⟩⟩
        change a * p 0 + (-b) * p 1 = a ^ 2; linarith)
        (volume_linear_eq_zero a (-b) (a ^ 2) (Or.inl ha.ne'))
    · refine measure_mono_null (by
        rw [hI, hT2]; rintro p ⟨⟨_, hle, _, _⟩, ⟨_, _, hge⟩⟩
        change b * p 0 + a * p 1 = a ^ 2 + a * b + b ^ 2; linarith)
        (volume_linear_eq_zero b a (a ^ 2 + a * b + b ^ 2) (Or.inl hb.ne'))
    · refine measure_mono_null (by
        rw [hI, hT3]; rintro p ⟨⟨_, _, hge, _⟩, ⟨_, _, hle⟩⟩
        change a * p 0 + (-b) * p 1 = -b ^ 2; linarith)
        (volume_linear_eq_zero a (-b) (-b ^ 2) (Or.inl ha.ne'))
  have hTT : Pairwise (fun j k ↦ volume (T j ∩ T k) = 0) := by
    dsimp [T]
    have hn01 : volume ((fourBricksCornerTriangle ha hb 0).closedInterior ∩
        (fourBricksCornerTriangle ha hb 1).closedInterior) = 0 := measure_mono_null (by
      rw [hT0, hT1]; rintro p ⟨⟨_, hp1, hle⟩, ⟨_, hp1', hge⟩⟩
      change 1 * p 0 + 0 * p 1 = a; nlinarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
    have hn02 : volume ((fourBricksCornerTriangle ha hb 0).closedInterior ∩
        (fourBricksCornerTriangle ha hb 2).closedInterior) = 0 := by
      have hem : (fourBricksCornerTriangle ha hb 0).closedInterior ∩
          (fourBricksCornerTriangle ha hb 2).closedInterior = ∅ := by
        rw [hT0, hT2]; ext p
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, _, hle⟩, ⟨_, _, hge⟩⟩; nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
      rw [hem, measure_empty]
    have hn03 : volume ((fourBricksCornerTriangle ha hb 0).closedInterior ∩
        (fourBricksCornerTriangle ha hb 3).closedInterior) = 0 := measure_mono_null (by
      rw [hT0, hT3]; rintro p ⟨⟨hp0, _, hle⟩, ⟨hp0', _, hge⟩⟩
      change 0 * p 0 + 1 * p 1 = b; nlinarith) (volume_linear_eq_zero 0 1 b (Or.inr one_ne_zero))
    have hn12 : volume ((fourBricksCornerTriangle ha hb 1).closedInterior ∩
        (fourBricksCornerTriangle ha hb 2).closedInterior) = 0 := measure_mono_null (by
      rw [hT1, hT2]; rintro p ⟨⟨hp0, _, hge⟩, ⟨hp0', _, hle⟩⟩
      change 0 * p 0 + 1 * p 1 = a; nlinarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
    have hn13 : volume ((fourBricksCornerTriangle ha hb 1).closedInterior ∩
        (fourBricksCornerTriangle ha hb 3).closedInterior) = 0 := by
      have hem : (fourBricksCornerTriangle ha hb 1).closedInterior ∩
          (fourBricksCornerTriangle ha hb 3).closedInterior = ∅ := by
        rw [hT1, hT3]; ext p
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, _, hge⟩, ⟨_, _, hle⟩⟩; nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
      rw [hem, measure_empty]
    have hn23 : volume ((fourBricksCornerTriangle ha hb 2).closedInterior ∩
        (fourBricksCornerTriangle ha hb 3).closedInterior) = 0 := measure_mono_null (by
      rw [hT2, hT3]; rintro p ⟨⟨_, hp1, hge⟩, ⟨_, hp1', hle⟩⟩
      change 1 * p 0 + 0 * p 1 = b; nlinarith) (volume_linear_eq_zero 1 0 b (Or.inl one_ne_zero))
    intro j k hjk
    fin_cases j <;> fin_cases k <;> try exact (hjk rfl).elim
    exacts [hn01, hn02, hn03, by rw [inter_comm]; exact hn01, hn12, hn13,
      by rw [inter_comm]; exact hn02, by rw [inter_comm]; exact hn12, hn23,
      by rw [inter_comm]; exact hn03, by rw [inter_comm]; exact hn13,
      by rw [inter_comm]; exact hn23]
  have hcI : IsCompact I := (fourBricksInnerSquare a b).isCompact_hull
  have hcT : ∀ k : Fin 4, IsCompact (T k) := fun k ↦
    (fourBricksCornerTriangle ha hb k).isCompact_closedInterior
  have hS_area : volume.real S =
      volume.real I + volume.real (T 0) + volume.real (T 1) +
        volume.real (T 2) + volume.real (T 3) := by
    rw [← hpart,
      measureReal_union_null_inter (((hcI.union (hcT 0)).union (hcT 1)).union (hcT 2)) (hcT 3)
        (by
          simp only [union_inter_distrib_right, measure_union_null_iff]
          exact ⟨⟨⟨hIT 3, hTT (by decide)⟩, hTT (by decide)⟩, hTT (by decide)⟩),
      measureReal_union_null_inter ((hcI.union (hcT 0)).union (hcT 1)) (hcT 2) (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨⟨hIT 2, hTT (by decide)⟩, hTT (by decide)⟩),
      measureReal_union_null_inter (hcI.union (hcT 0)) (hcT 1) (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨hIT 1, hTT (by decide)⟩),
      measureReal_union_null_inter hcI (hcT 0) (hIT 0)]
  have hT_vol : ∀ k : Fin 4, volume.real (T k) = (fourBricksCornerTriangle ha hb k).volume :=
    fun k ↦ ((fourBricksCornerTriangle ha hb k).volume_eq_volume_real_closedInterior
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm
  have hvol_diff :
      volume.real I = volume.real S - ∑ k : Fin 4, (fourBricksCornerTriangle ha hb k).volume := by
    rw [Fin.sum_univ_four, ← hT_vol 0, ← hT_vol 1, ← hT_vol 2, ← hT_vol 3]
    linarith
  have hI_sq : (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = volume.real I := by
    rw [fourBricksInnerSquare_area_eq ha hb, fourBricksInnerSquare_edgeLength,
      Real.sq_sqrt (by positivity)]
  have hS_sq : volume.real S = (a + b) ^ 2 := by
    simpa [S, sq] using axisRect_measureReal_hull hab hab
  have hsum_T : ∑ k : Fin 4, (fourBricksCornerTriangle ha hb k).volume = 2 * a * b := by
    rw [Fin.sum_univ_four, fourBricksCornerTriangle_volume ha hb 0,
      fourBricksCornerTriangle_volume ha hb 1, fourBricksCornerTriangle_volume ha hb 2,
      fourBricksCornerTriangle_volume ha hb 3]
    ring
  have hsub1 : (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = (a + b) ^ 2 - 2 * a * b := by
    rw [hI_sq, hvol_diff, hS_sq, hsum_T]
  have hsub2 : (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = (a - b) ^ 2 + 2 * a * b := by
    rw [hsub1, add_sq_eq_sub_sq_add_four_mul]; ring
  have hsub3 : (fourBricksInnerSquare a b).edgeLength 3 ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hsub2, euclid_prop_II_7]
  exact ⟨hpart, hIT, hTT, hvol_diff, hsub1, hsub2, hsub3⟩

/-- Isometric embedding of any nondegenerate Euclidean right triangle onto the first corner
triangle of `fourBricksInnerSquare a b`, yielding
`dist p₁ p₂ ^ 2 + dist p₂ p₃ ^ 2 = dist p₁ p₃ ^ 2` directly from
`fourBricksInnerSquare_dissection`. -/
theorem pythagorean_theorem_of_pos_legs {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {p₁ p₂ p₃ : P}
    (h : ∠ p₁ p₂ p₃ = Real.pi / 2) (h₁₂ : 0 < dist p₁ p₂) (h₂₃ : 0 < dist p₂ p₃) :
    dist p₁ p₂ ^ 2 + dist p₂ p₃ ^ 2 = dist p₁ p₃ ^ 2 := by
  let a : ℝ := dist p₁ p₂
  let b : ℝ := dist p₂ p₃
  let e₀ : V := a⁻¹ • (p₁ -ᵥ p₂)
  let e₁ : V := b⁻¹ • (p₃ -ᵥ p₂)
  have hinner : ⟪p₁ -ᵥ p₂, p₃ -ᵥ p₂⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr h
  have he_orth : ⟪e₀, e₁⟫ = 0 := by
    dsimp [e₀, e₁]
    rw [inner_smul_left, inner_smul_right, hinner, mul_zero, mul_zero]
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₁₂), ← dist_eq_norm_vsub V p₁ p₂]
    exact inv_mul_cancel₀ h₁₂.ne'
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₂₃), ← dist_eq_norm_vsub' V p₂ p₃]
    exact inv_mul_cancel₀ h₂₃.ne'
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V :=
    { toFun := fun u ↦ u 0 • e₀ + u 1 • e₁
      map_add' := fun u v ↦ by
        rw [PiLp.add_apply, PiLp.add_apply, add_smul, add_smul]
        abel
      map_smul' := fun r u ↦ by
        change (r • u) 0 • e₀ + (r • u) 1 • e₁ = r • (u 0 • e₀ + u 1 • e₁)
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_add, mul_smul,
          mul_smul] }
  have hf_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖f u‖ = ‖u‖ := fun u ↦ by
    have h0 : ‖u 0 • e₀‖ = |u 0| := by rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have h1 : ‖u 1 • e₁‖ = |u 1| := by rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    have hsq : ‖u 0 • e₀ + u 1 • e₁‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, norm_add_sq_real,
        real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero,
        add_zero, h0, h1, sq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] P :=
    ⟨AffineMap.mk' (fun u ↦ f u +ᵥ p₂) f 0 fun u ↦ by
      change f u +ᵥ p₂ = f (u - 0) +ᵥ (f 0 +ᵥ p₂)
      simp only [sub_zero, map_zero, zero_vadd], fun x ↦ by
      change ‖f x‖ = ‖x‖
      exact hf_norm x⟩
  have hφa : φ !₂[a, 0] = p₁ := by
    change (a • e₀ + (0 : ℝ) • e₁) +ᵥ p₂ = p₁
    rw [zero_smul, add_zero]
    dsimp [e₀]
    rw [smul_smul, mul_inv_cancel₀ h₁₂.ne', one_smul, vsub_vadd]
  have hφb : φ !₂[0, b] = p₃ := by
    change ((0 : ℝ) • e₀ + b • e₁) +ᵥ p₂ = p₃
    rw [zero_smul, zero_add]
    dsimp [e₁]
    rw [smul_smul, mul_inv_cancel₀ h₂₃.ne', one_smul, vsub_vadd]
  have hdist : dist p₁ p₃ = (fourBricksInnerSquare a b).edgeLength 3 := by
    rw [← hφa, ← hφb, φ.isometry.dist_eq, Polygon.edgeLength_def]
    simp only [finRotate_apply, Fin.reduceAdd, fourBricksInnerSquare_three,
      fourBricksInnerSquare_zero, dist_comm]
  rw [hdist]
  exact (fourBricksInnerSquare_dissection h₁₂ h₂₃).2.2.2.2.2.2.symm

/-- **Pythagorean theorem** in an arbitrary Euclidean affine space, proved via Four Bricks
isometric embedding for nondegenerate legs and direct collapse when a leg vanishes. -/
theorem pythagorean_theorem_right_triangle {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {p₁ p₂ p₃ : P}
    (h : ∠ p₁ p₂ p₃ = Real.pi / 2) :
    dist p₁ p₂ ^ 2 + dist p₂ p₃ ^ 2 = dist p₁ p₃ ^ 2 := by
  by_cases h₁₂ : dist p₁ p₂ = 0
  · have hp : p₁ = p₂ := dist_eq_zero.mp h₁₂
    subst hp; simp
  · by_cases h₂₃ : dist p₂ p₃ = 0
    · have hp : p₂ = p₃ := dist_eq_zero.mp h₂₃
      subst hp; simp
    · exact pythagorean_theorem_of_pos_legs h (lt_of_le_of_ne dist_nonneg (Ne.symm h₁₂))
        (lt_of_le_of_ne dist_nonneg (Ne.symm h₂₃))

end Pythagoras

/-! ### Section 4: Pythagorean Triples Formula -/

section Triples

/-- For all integers `m` and `n`, `(m ^ 2 - n ^ 2, 2 * m * n, m ^ 2 + n ^ 2)` is a Pythagorean
triple, proved directly from `(a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b` at `a = m ^ 2`,
`b = n ^ 2`. -/
theorem pythagoreanTriple_of_sq_diff_two_mul (m n : ℤ) :
    PythagoreanTriple (m ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) := by
  have hid := add_sq_eq_sub_sq_add_four_mul (m ^ 2) (n ^ 2)
  change (m ^ 2 - n ^ 2) * (m ^ 2 - n ^ 2) + (2 * m * n) * (2 * m * n) =
    (m ^ 2 + n ^ 2) * (m ^ 2 + n ^ 2)
  linarith [show 4 * m ^ 2 * n ^ 2 = (2 * m * n) * (2 * m * n) by ring,
    show (m ^ 2 + n ^ 2) ^ 2 = (m ^ 2 + n ^ 2) * (m ^ 2 + n ^ 2) by ring,
    show (m ^ 2 - n ^ 2) ^ 2 = (m ^ 2 - n ^ 2) * (m ^ 2 - n ^ 2) by ring]

/-- Evaluated over `ℤ`, equation `(PT)` holds unconditionally for all natural numbers `m` and
`n`. -/
theorem int_pt_eq_for_all_nat (m n : ℕ) :
    ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2 + (2 * (m : ℤ) * n) ^ 2 =
      ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) ^ 2 := by
  ring

/-- Over `ℕ`, the parametric Pythagorean identity holds whenever `n ≤ m`. -/
theorem nat_pythagorean_formula {m n : ℕ} (hnm : n ≤ m) :
    (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
  zify [hsq]
  have hid := add_sq_eq_sub_sq_add_four_mul ((m : ℤ) ^ 2) ((n : ℤ) ^ 2)
  linarith

/-- For natural numbers `m` and `n` with `n ≤ m`, `(m ^ 2 - n ^ 2, 2 * m * n, m ^ 2 + n ^ 2)`
satisfies `IsNatPythagoreanTriple`. -/
theorem isNatPythagoreanTriple_sq_sub_sq {m n : ℕ} (hnm : n ≤ m) :
    IsNatPythagoreanTriple (m ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) := by
  rw [isNatPythagoreanTriple_iff]
  exact nat_pythagorean_formula hnm

/-- For strictly positive natural numbers `0 < n < m`, all three entries of
`(m ^ 2 - n ^ 2, 2 * m * n, m ^ 2 + n ^ 2)` are strictly positive and form a natural-number
Pythagorean triple. -/
theorem isNatPythagoreanTriple_sq_sub_sq_pos {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    0 < m ^ 2 - n ^ 2 ∧ 0 < 2 * m * n ∧ 0 < m ^ 2 + n ^ 2 ∧
      IsNatPythagoreanTriple (m ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) := by
  have hsq : n ^ 2 < m ^ 2 := by nlinarith
  exact ⟨Nat.sub_pos_of_lt hsq, by nlinarith, by nlinarith,
    isNatPythagoreanTriple_sq_sub_sq hnm.le⟩

/-- In `ℤ`, substituting `m = 1`, `n = 2` yields a negative first entry `1 ^ 2 - 2 ^ 2 < 0`, so it
does not give a triple of natural numbers. -/
theorem int_pythagorean_diff_neg_example : (1 : ℤ) ^ 2 - (2 : ℤ) ^ 2 < 0 := by norm_num

/-- Exact integer-difference counterexample (independent of `ℕ` truncated subtraction): for
positive natural numbers `m = 1` and `n = 2`, `(1 : ℤ) ^ 2 - (2 : ℤ) ^ 2 = -3` is not in the image
of `ℕ → ℤ`. -/
theorem not_exists_nat_sq_sub_sq_counterexample :
    0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ ¬ ∃ x : ℕ, (x : ℤ) = (1 : ℤ) ^ 2 - (2 : ℤ) ^ 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨x, hx⟩
  omega

end Triples

/-! ### Section 5: Quadratic Equations via Four Bricks -/

section Quadratics

/-- Vieta's equivalence: `x + y = p` and `x * y = q` if and only if
`X ^ 2 - p * X + q = (X - x) * (X - y)` for all `X : ℝ`. -/
theorem vieta_system_iff_poly_eq {x y p q : ℝ} :
    x + y = p ∧ x * y = q ↔ ∀ X : ℝ, X ^ 2 - p * X + q = (X - x) * (X - y) := by
  constructor
  · rintro ⟨hsum, hprod⟩ X
    rw [← hsum, ← hprod]
    ring
  · intro h
    have h0 := h 0
    have h1 := h 1
    exact ⟨by linarith, by linarith⟩

/-- Four Bricks half-difference relation for the Vieta system `x + y = p`, `x * y = q`. -/
theorem fourBricks_halfDiff_sq {x y p q v : ℝ} (hsum : x + y = p) (hprod : x * y = q)
    (hv : v = (y - x) / 2) :
    v ^ 2 = p ^ 2 / 4 - q ∧ x = p / 2 - v ∧ y = p / 2 + v := by
  subst hv
  rw [← hsum, ← hprod]
  exact ⟨by ring, by ring, by ring⟩

/-- Symmetric radical characterization of all real solutions to `x + y = p`, `x * y = q` when
`q ≤ p ^ 2 / 4`. -/
theorem quadratic_system_iff {x y p q : ℝ} (hq : q ≤ p ^ 2 / 4) :
    x + y = p ∧ x * y = q ↔
      (x = p / 2 - Real.sqrt (p ^ 2 / 4 - q) ∧ y = p / 2 + Real.sqrt (p ^ 2 / 4 - q)) ∨
        (x = p / 2 + Real.sqrt (p ^ 2 / 4 - q) ∧ y = p / 2 - Real.sqrt (p ^ 2 / 4 - q)) := by
  have hdisc : 0 ≤ p ^ 2 / 4 - q := sub_nonneg.mpr hq
  constructor
  · rintro ⟨hsum, hprod⟩
    obtain ⟨hv2, hx, hy⟩ := fourBricks_halfDiff_sq hsum hprod rfl
    have hsq : ((y - x) / 2) ^ 2 = Real.sqrt (p ^ 2 / 4 - q) ^ 2 := by
      rw [hv2, Real.sq_sqrt hdisc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hv | hv
    · exact Or.inl ⟨by rw [hx, hv], by rw [hy, hv]⟩
    · exact Or.inr ⟨by rw [hx, hv]; ring, by rw [hy, hv]; ring⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by ring, ?_⟩
      have hsq : Real.sqrt (p ^ 2 / 4 - q) ^ 2 = p ^ 2 / 4 - q := Real.sq_sqrt hdisc
      linarith [show (p / 2 - Real.sqrt (p ^ 2 / 4 - q)) * (p / 2 + Real.sqrt (p ^ 2 / 4 - q)) =
        p ^ 2 / 4 - Real.sqrt (p ^ 2 / 4 - q) ^ 2 by ring]
    · refine ⟨by ring, ?_⟩
      have hsq : Real.sqrt (p ^ 2 / 4 - q) ^ 2 = p ^ 2 / 4 - q := Real.sq_sqrt hdisc
      linarith [show (p / 2 + Real.sqrt (p ^ 2 / 4 - q)) * (p / 2 - Real.sqrt (p ^ 2 / 4 - q)) =
        p ^ 2 / 4 - Real.sqrt (p ^ 2 / 4 - q) ^ 2 by ring]

/-- Ordered characterization of `x + y = p`, `x * y = q`, `x ≤ y`, including the necessary and
sufficient discriminant condition `q ≤ p ^ 2 / 4`. -/
theorem quadratic_system_ordered_iff (x y p q : ℝ) :
    x + y = p ∧ x * y = q ∧ x ≤ y ↔
      q ≤ p ^ 2 / 4 ∧
        x = p / 2 - Real.sqrt (p ^ 2 / 4 - q) ∧ y = p / 2 + Real.sqrt (p ^ 2 / 4 - q) := by
  constructor
  · rintro ⟨hsum, hprod, hxy⟩
    obtain ⟨hv2, hx, hy⟩ := fourBricks_halfDiff_sq hsum hprod rfl
    have hq : q ≤ p ^ 2 / 4 := by linarith [sq_nonneg ((y - x) / 2)]
    have hv_nonneg : 0 ≤ (y - x) / 2 := by linarith
    have hv : (y - x) / 2 = Real.sqrt (p ^ 2 / 4 - q) := by
      rw [← hv2, Real.sqrt_sq hv_nonneg]
    exact ⟨hq, by rw [hx, hv], by rw [hy, hv]⟩
  · rintro ⟨hq, rfl, rfl⟩
    have hsol := (quadratic_system_iff hq).mpr (Or.inl ⟨rfl, rfl⟩)
    exact ⟨hsol.1, hsol.2, by linarith [Real.sqrt_nonneg (p ^ 2 / 4 - q)]⟩

/-- Reverse-ordered characterization of `x + y = p`, `x * y = q`, `y ≤ x`, matching the diagram
ordering `x = p / 2 + v`, `y = p / 2 - v` when `y ≤ x`. -/
theorem quadratic_system_reverse_ordered_iff (x y p q : ℝ) :
    x + y = p ∧ x * y = q ∧ y ≤ x ↔
      q ≤ p ^ 2 / 4 ∧
        x = p / 2 + Real.sqrt (p ^ 2 / 4 - q) ∧ y = p / 2 - Real.sqrt (p ^ 2 / 4 - q) := by
  have hswap := quadratic_system_ordered_iff y x p q
  exact ⟨fun ⟨hs, hp, hyx⟩ ↦ let ⟨hq, hy, hx⟩ := hswap.mp ⟨by linarith, by linarith, hyx⟩
      ⟨hq, hx, hy⟩,
    fun ⟨hq, hx, hy⟩ ↦ let ⟨hs, hp, hyx⟩ := hswap.mpr ⟨hq, hy, hx⟩
      ⟨by linarith, by linarith, hyx⟩⟩

/-- Three-piece planar rectangle dissection of the lower-left quadrant `[0, (x + y) / 2]^2`
(`0 < y ≤ x`) into `[0, (x + y) / 2] × [0, y]`, `[0, y] × [y, (x + y) / 2]`, and the central
sub-square `[y, (x + y) / 2]^2` of side `v = (x - y) / 2`, yielding `(p / 2) ^ 2 = x * y + v ^ 2`.
-/
theorem fourBricks_quadratic_partition {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    let m := (x + y) / 2
    let R₁ := (axisRect 0 m 0 y).hull ℝ
    let R₂ := (axisRect 0 y y m).hull ℝ
    let V := (axisRect y m y m).hull ℝ
    let Q := (axisRect 0 m 0 m).hull ℝ
    (R₁ ∪ R₂ ∪ V = Q) ∧
      (volume (R₁ ∩ R₂) = 0 ∧ volume (R₁ ∩ V) = 0 ∧ volume (R₂ ∩ V) = 0) ∧
      volume.real Q = (volume.real R₁ + volume.real R₂) + volume.real V ∧
      volume.real R₁ + volume.real R₂ = x * y ∧
      volume.real V = ((x - y) / 2) ^ 2 := by
  intro m R₁ R₂ V Q
  have hm : y ≤ m := by dsimp [m]; linarith
  have hm0 : 0 < m := lt_of_lt_of_le hy hm
  have hR₁ := axisRect_hull_eq hm0.le hy.le
  have hR₂ := axisRect_hull_eq hy.le hm
  have hV := axisRect_hull_eq hm hm
  have hQ := axisRect_hull_eq hm0.le hm0.le
  have hpart : R₁ ∪ R₂ ∪ V = Q := by
    dsimp [R₁, R₂, V, Q]; rw [hR₁, hR₂, hV, hQ]
    ext p; simp only [mem_union, mem_ofPred_eq]; constructor
    · rintro ((h | h) | h) <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hp0, hp0', hp1, hp1'⟩
      by_cases h1 : p 1 ≤ y
      · exact Or.inl (Or.inl ⟨hp0, hp0', hp1, h1⟩)
      · by_cases h0 : p 0 ≤ y
        · exact Or.inl (Or.inr ⟨hp0, h0, le_of_not_ge h1, hp1'⟩)
        · exact Or.inr ⟨le_of_not_ge h0, hp0', le_of_not_ge h1, hp1'⟩
  have hn12 : volume (R₁ ∩ R₂) = 0 := measure_mono_null (by
    dsimp [R₁, R₂]; rw [hR₁, hR₂]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = y; linarith) (volume_linear_eq_zero 0 1 y (Or.inr one_ne_zero))
  have hn1V : volume (R₁ ∩ V) = 0 := measure_mono_null (by
    dsimp [R₁, V]; rw [hR₁, hV]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = y; linarith) (volume_linear_eq_zero 0 1 y (Or.inr one_ne_zero))
  have hn2V : volume (R₂ ∩ V) = 0 := measure_mono_null (by
    dsimp [R₂, V]; rw [hR₂, hV]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = y; linarith) (volume_linear_eq_zero 1 0 y (Or.inl one_ne_zero))
  have hc1 : IsCompact R₁ := (axisRect 0 m 0 y).isCompact_hull
  have hc2 : IsCompact R₂ := (axisRect 0 y y m).isCompact_hull
  have hcV : IsCompact V := (axisRect y m y m).isCompact_hull
  have hvol : volume.real Q = (volume.real R₁ + volume.real R₂) + volume.real V := by
    rw [← hpart, measureReal_union_null_inter (hc1.union hc2) hcV (by
        simp only [union_inter_distrib_right, measure_union_null_iff]; exact ⟨hn1V, hn2V⟩),
      measureReal_union_null_inter hc1 hc2 hn12]
  have hxy_area : volume.real R₁ + volume.real R₂ = x * y := by
    dsimp [R₁, R₂]
    rw [axisRect_measureReal_hull_le hm0.le hy.le, axisRect_measureReal_hull_le hy.le hm]
    dsimp [m]; ring
  have hV_area : volume.real V = ((x - y) / 2) ^ 2 := by
    dsimp [V]; rw [axisRect_measureReal_hull_le hm hm]; dsimp [m]; ring
  exact ⟨hpart, ⟨hn12, hn1V, hn2V⟩, hvol, hxy_area, hV_area⟩

/-- Geometric Four Bricks area identity for the half-scale square `[0, (x + y) / 2]^2`
(`0 < y < x`):
`volume.real ([0, (x + y) / 2]^2) = (x + y) ^ 2 / 4 = x * y + ((x - y) / 2) ^ 2`. -/
theorem fourBricks_quadratic_area {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    volume.real ((axisRect 0 ((x + y) / 2) 0 ((x + y) / 2)).hull ℝ) = (x + y) ^ 2 / 4 ∧
      (x + y) ^ 2 / 4 = x * y + ((x - y) / 2) ^ 2 := by
  have hy2 : 0 < y / 2 := div_pos hy zero_lt_two
  have hyx2 : y / 2 ≤ x / 2 := div_le_div_of_nonneg_right hyx.le zero_lt_two.le
  have hmid := (fourBricks_middle_area hy2 hyx2).2.2
  have hpos : 0 < (x + y) / 2 := by linarith
  have hvol : volume.real ((axisRect 0 ((x + y) / 2) 0 ((x + y) / 2)).hull ℝ) =
      (x + y) ^ 2 / 4 := by
    rw [axisRect_measureReal_hull hpos hpos]
    ring
  refine ⟨hvol, ?_⟩
  linarith [hmid]

/-- Counterexample showing that `q ≤ p ^ 2 / 4` cannot be omitted over `ℝ` in
`quadratic_system_iff`: for `p = 0, q = 1`, `0 ^ 2 / 4 < 1` and the system `x + y = 0`, `x * y = 1`
has no real solution. -/
theorem quadratic_system_no_real_sol_example :
    (0 : ℝ) ^ 2 / 4 < 1 ∧ ¬ ∃ x y : ℝ, x + y = 0 ∧ x * y = 1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, y, hsum, hprod⟩
  have hy : y = -x := by linarith
  rw [hy] at hprod
  nlinarith [sq_nonneg x]

/-- Counterexample showing that ordering `x ≤ y` is required to single out the branch
`x = p / 2 - √(p ^ 2 / 4 - q)`: for `p = 3, q = 2`, `(2, 1)` satisfies `x + y = 3` and
`x * y = 2`, yet `2 ≠ 3 / 2 - √(3 ^ 2 / 4 - 2)`. -/
theorem quadratic_system_swapped_sol_example :
    (2 : ℝ) + 1 = 3 ∧ (2 : ℝ) * 1 = 2 ∧ (2 : ℝ) ≠ 3 / 2 - Real.sqrt (3 ^ 2 / 4 - 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hsq : Real.sqrt ((3 : ℝ) ^ 2 / 4 - 2) = 1 / 2 := by
    rw [show (3 : ℝ) ^ 2 / 4 - 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

end Quadratics

end Papers.arxiv_2608_29659
