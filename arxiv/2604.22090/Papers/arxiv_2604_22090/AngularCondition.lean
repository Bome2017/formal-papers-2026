module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Diameter-Ramsey triangles
   below the $135^\circ$ threshold", arXiv:2604.22090, https://arxiv.org/abs/2604.22090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Angular Condition for Non-Degenerate Euclidean Triangles

This module formalizes Section 3 (The angular condition) of Yaping Mao,
"Diameter-Ramsey triangles below the $135^\circ$ threshold" (`arXiv:2604.22090`), together with
the triangle interior-angle, diameter-edge, and circumradius comparisons used in Section 5.

## Main definitions and results

* `Papers.arxiv_2604_22090.triangleAngle`: the interior angle of a non-degenerate Euclidean
  triangle `T : Affine.Triangle ℝ P` at vertex `i : Fin 3`.
* `Papers.arxiv_2604_22090.maxTriangleAngle`: the largest interior angle of `T`.
* `Papers.arxiv_2604_22090.dist_points_le_diam`, `Papers.arxiv_2604_22090.exists_dist_eq_diam`,
  and `Papers.arxiv_2604_22090.angle_opposite_diam_eq_maxTriangleAngle`: pairwise vertex-distance
  bounds (`dist_points_le_diam`), attainment of the vertex-set diameter on distinct vertices, and
  equality of the opposite angle with the largest interior angle.
* `Papers.arxiv_2604_22090.angle_disk_params_bounds` and
  `Papers.arxiv_2604_22090.cos_opposite_angle_eq_normalized`: positivity/order bounds on the
  overlap parameters `L, p, q` and the normalized cosine formula (Equation (4)).
* `Papers.arxiv_2604_22090.lem_angle_disk_lt`, `Papers.arxiv_2604_22090.lem_angle_disk_eq`,
  `Papers.arxiv_2604_22090.lem_angle_disk_gt`, and `Papers.arxiv_2604_22090.lem_angle_disk`:
  the equivalence between comparing the opposite angle with `3 * π / 4` (`135°`) and comparing
  `p ^ 2 + q ^ 2` with `L ^ 2` (Lemma 3.1).
* `Papers.arxiv_2604_22090.circumradius_gt_diam_div_sqrt_two_iff` and
  `Papers.arxiv_2604_22090.circumradius_eq_diam_div_sqrt_two_iff`: characterization of the `135°`
  largest-angle regime in terms of `T.circumradius` and `Metric.diam (Set.range T.points) / √2`.

All declarations in this module are proved under standard Lean axioms.

Source correspondence: Section 3 (Lemma 3.1, Equation (4)) and the circumradius calculation in
Section 5 (Corollary 5.1) of `arXiv:2604.22090`.
-/

public section

namespace Papers.arxiv_2604_22090

open scoped EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-! ### Interior angles, largest angle, and diameter edge of a triangle -/

/-- The interior angle of a non-degenerate triangle `T : Affine.Triangle ℝ P` at vertex
`i : Fin 3`. -/
noncomputable def triangleAngle (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2))

/-- Unapplied definitional expansion of `triangleAngle`. -/
theorem triangleAngle_def (T : Affine.Triangle ℝ P) :
    triangleAngle T = fun i ↦ ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) := by
  rfl

/-- Simp expansion of `triangleAngle` at vertex `i : Fin 3`. -/
@[simp, grind =]
theorem triangleAngle_apply (T : Affine.Triangle ℝ P) (i : Fin 3) :
    triangleAngle T i = ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) := by
  rfl

/-- The largest interior angle of a non-degenerate triangle `T : Affine.Triangle ℝ P`. -/
noncomputable def maxTriangleAngle (T : Affine.Triangle ℝ P) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (triangleAngle T)

/-- Definitional expansion of `maxTriangleAngle`. -/
theorem maxTriangleAngle_def (T : Affine.Triangle ℝ P) :
    maxTriangleAngle T = Finset.univ.sup' Finset.univ_nonempty (triangleAngle T) := by
  rfl

/-- For any permutation `(i, j, k)` of `Fin 3`, the interior angle at `i` equals the unoriented
angle `∠ (T.points j) (T.points i) (T.points k)`. -/
theorem triangleAngle_eq_angle (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangleAngle T i = ∠ (T.points j) (T.points i) (T.points k) := by
  rw [triangleAngle_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | rfl | exact EuclideanGeometry.angle_comm _ _ _

/-- Any three pairwise distinct vertex indices of an `Affine.Triangle` give three non-collinear
points. -/
private theorem not_collinear_points_of_ne (T : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({T.points i, T.points j, T.points k} : Set P) :=
  (affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp T.independent

/-- Every interior angle of a non-degenerate triangle is strictly positive. -/
theorem triangleAngle_pos (T : Affine.Triangle ℝ P) (i : Fin 3) :
    0 < triangleAngle T i := by
  rw [triangleAngle_apply]
  have h10 : i + 1 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have h02 : i ≠ i + 2 := by fin_cases i <;> decide
  exact EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_points_of_ne T h10 h12 h02)

/-- Every interior angle of a non-degenerate triangle is strictly less than `π`. -/
theorem triangleAngle_lt_pi (T : Affine.Triangle ℝ P) (i : Fin 3) :
    triangleAngle T i < Real.pi := by
  rw [triangleAngle_apply]
  have h10 : i + 1 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have h02 : i ≠ i + 2 := by fin_cases i <;> decide
  exact EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_points_of_ne T h10 h12 h02)

/-- Each interior angle of `T` is bounded above by `maxTriangleAngle T`. -/
theorem le_maxTriangleAngle (T : Affine.Triangle ℝ P) (i : Fin 3) :
    triangleAngle T i ≤ maxTriangleAngle T := by
  rw [maxTriangleAngle_def]
  exact Finset.le_sup' (triangleAngle T) (Finset.mem_univ i)

/-- The largest interior angle of `T` is strictly below `θ` if and only if all three interior
angles are strictly below `θ`. -/
@[simp]
theorem maxTriangleAngle_lt_iff {T : Affine.Triangle ℝ P} {θ : ℝ} :
    maxTriangleAngle T < θ ↔ ∀ i : Fin 3, triangleAngle T i < θ := by
  rw [maxTriangleAngle_def, Finset.sup'_lt_iff]
  simp

/-- A threshold `θ` is strictly below `maxTriangleAngle T` if and only if some interior angle of
`T` exceeds `θ`. -/
@[simp]
theorem lt_maxTriangleAngle_iff {T : Affine.Triangle ℝ P} {θ : ℝ} :
    θ < maxTriangleAngle T ↔ ∃ i : Fin 3, θ < triangleAngle T i := by
  rw [maxTriangleAngle_def, Finset.lt_sup'_iff]
  simp

/-- Some vertex of `T` attains the largest interior angle `maxTriangleAngle T`. -/
theorem exists_triangleAngle_eq_maxTriangleAngle (T : Affine.Triangle ℝ P) :
    ∃ i : Fin 3, triangleAngle T i = maxTriangleAngle T := by
  rw [maxTriangleAngle_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (triangleAngle T)
  exact ⟨i, hi.symm⟩

/-- Every side length between vertices of `T` is bounded above by the diameter of its vertex set. -/
theorem dist_points_le_diam (T : Affine.Triangle ℝ P) (i j : Fin 3) :
    dist (T.points i) (T.points j) ≤ Metric.diam (Set.range T.points) :=
  Metric.dist_le_diam_of_mem (Set.finite_range T.points).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩

/-- The diameter of the vertex set of a non-degenerate triangle is strictly positive. -/
theorem diam_range_points_pos (T : Affine.Triangle ℝ P) :
    0 < Metric.diam (Set.range T.points) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hpos : 0 < dist (T.points 0) (T.points 1) :=
    dist_pos.mpr (T.independent.injective.ne h01)
  exact hpos.trans_le (dist_points_le_diam T 0 1)

/-- The diameter of the vertex set of `T` is attained on a pair of distinct vertices `i₀ ≠ i₁`,
with a distinct third vertex `i₂`. -/
theorem exists_dist_eq_diam (T : Affine.Triangle ℝ P) :
    ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points) := by
  obtain ⟨⟨i₀, i₁⟩, -, hmax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun p : Fin 3 × Fin 3 ↦ dist (T.points p.1) (T.points p.2))
  have hle_diam : dist (T.points i₀) (T.points i₁) ≤ Metric.diam (Set.range T.points) :=
    dist_points_le_diam T i₀ i₁
  have hdiam_le : Metric.diam (Set.range T.points) ≤ dist (T.points i₀) (T.points i₁) := by
    refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [← hmax]
    exact Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦ dist (T.points p.1) (T.points p.2))
      (Finset.mem_univ (i, j))
  have hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points) :=
    le_antisymm hle_diam hdiam_le
  have h01 : i₀ ≠ i₁ := by
    intro h_eq
    have hzero : Metric.diam (Set.range T.points) = 0 := by
      rw [← hdiam, h_eq, dist_self]
    exact (diam_range_points_pos T).ne' hzero
  have hex2 : ∃ i₂ : Fin 3, i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
    fin_cases i₀ <;> fin_cases i₁
    · exact absurd rfl h01
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl h01
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl h01
  obtain ⟨i₂, h02, h12⟩ := hex2
  exact ⟨i₀, i₁, i₂, h01, h02, h12, hdiam⟩

/-- In a non-degenerate triangle `T`, the interior angle opposite a diameter-attaining side equals
the largest interior angle `maxTriangleAngle T`. -/
theorem angle_opposite_diam_eq_maxTriangleAngle (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points)) :
    ∠ (T.points i₀) (T.points i₂) (T.points i₁) = maxTriangleAngle T := by
  refine le_antisymm ?_ ?_
  · rw [← triangleAngle_eq_angle T h02.symm h12.symm h01]
    exact le_maxTriangleAngle T i₂
  · rw [maxTriangleAngle_def]
    refine Finset.sup'_le Finset.univ_nonempty (triangleAngle T) (fun j _ ↦ ?_)
    have hj : j = i₀ ∨ j = i₁ ∨ j = i₂ := by
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all
    rcases hj with hj | hj | hj <;> rw [hj]
    · rw [triangleAngle_eq_angle T h01 h02 h12,
        EuclideanGeometry.angle_comm (T.points i₀) (T.points i₂) (T.points i₁)]
      refine (EuclideanGeometry.angle_le_iff_dist_le
        (not_collinear_points_of_ne T h12 h01.symm h02.symm)).mpr ?_
      rw [dist_comm (T.points i₁) (T.points i₀), hdiam]
      exact dist_points_le_diam T i₁ i₂
    · rw [triangleAngle_eq_angle T h01.symm h12 h02]
      refine (EuclideanGeometry.angle_le_iff_dist_le
        (not_collinear_points_of_ne T h02 h01 h12.symm)).mpr ?_
      rw [hdiam]
      exact dist_points_le_diam T i₀ i₂
    · rw [triangleAngle_eq_angle T h02.symm h12.symm h01]

/-! ### Overlap-disk translation of the 135-degree condition -/

/-- Bounds on the half-squared-diameter `L` and overlap parameters `p, q` associated with a
diameter-attaining side of `T`. -/
theorem angle_disk_params_bounds (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points)) :
    let a := dist (T.points i₁) (T.points i₂); let b := dist (T.points i₀) (T.points i₂)
    let c := dist (T.points i₀) (T.points i₁)
    let L := c ^ 2 / 2; let p := (c ^ 2 - b ^ 2) / 2; let q := (c ^ 2 - a ^ 2) / 2
    0 < L ∧ 0 ≤ p ∧ 0 ≤ q ∧ p < L ∧ q < L := by
  intro a b c L p q
  have ha_pos : 0 < a := dist_pos.mpr (T.independent.injective.ne h12)
  have hb_pos : 0 < b := dist_pos.mpr (T.independent.injective.ne h02)
  have hc_pos : 0 < c := dist_pos.mpr (T.independent.injective.ne h01)
  have ha_le : a ≤ c := by
    simpa only [a, c, hdiam] using dist_points_le_diam T i₁ i₂
  have hb_le : b ≤ c := by
    simpa only [b, c, hdiam] using dist_points_le_diam T i₀ i₂
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : b ^ 2 ≤ c ^ 2 := by nlinarith
    linarith [show p = (c ^ 2 - b ^ 2) / 2 from rfl]
  · have : a ^ 2 ≤ c ^ 2 := by nlinarith
    linarith [show q = (c ^ 2 - a ^ 2) / 2 from rfl]
  · have : 0 < b ^ 2 := by positivity
    linarith [show p = (c ^ 2 - b ^ 2) / 2 from rfl, show L = c ^ 2 / 2 from rfl]
  · have : 0 < a ^ 2 := by positivity
    linarith [show q = (c ^ 2 - a ^ 2) / 2 from rfl, show L = c ^ 2 / 2 from rfl]

/-- Cosine rule and normalized overlap-ratio representation for the angle opposite a side of
length `c > 0`. -/
theorem cos_opposite_angle_eq_normalized (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    let a := dist (T.points i₁) (T.points i₂); let b := dist (T.points i₀) (T.points i₂)
    let c := dist (T.points i₀) (T.points i₁); let γ := ∠ (T.points i₀) (T.points i₂) (T.points i₁)
    let L := c ^ 2 / 2; let p := (c ^ 2 - b ^ 2) / 2; let q := (c ^ 2 - a ^ 2) / 2
    Real.cos γ = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ∧
      Real.cos γ = (1 - p / L - q / L) / (2 * √((1 - p / L) * (1 - q / L))) := by
  intro a b c γ L p q
  have ha_pos : 0 < a := dist_pos.mpr (T.independent.injective.ne h12)
  have hb_pos : 0 < b := dist_pos.mpr (T.independent.injective.ne h02)
  have hc_pos : 0 < c := dist_pos.mpr (T.independent.injective.ne h01)
  have hcos_law :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points i₀) (T.points i₂) (T.points i₁)
  have hcos1 : Real.cos γ = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
    rw [eq_div_iff (by positivity)]
    change Real.cos (∠ (T.points i₀) (T.points i₂) (T.points i₁)) *
        (2 * dist (T.points i₁) (T.points i₂) * dist (T.points i₀) (T.points i₂)) =
      dist (T.points i₁) (T.points i₂) ^ 2 + dist (T.points i₀) (T.points i₂) ^ 2 -
        dist (T.points i₀) (T.points i₁) ^ 2
    linarith
  refine ⟨hcos1, ?_⟩
  have hc2_ne : c ^ 2 ≠ 0 := by positivity
  have hx : 1 - p / L = b ^ 2 / c ^ 2 := by
    change 1 - ((c ^ 2 - b ^ 2) / 2) / (c ^ 2 / 2) = b ^ 2 / c ^ 2
    field_simp
    ring
  have hy : 1 - q / L = a ^ 2 / c ^ 2 := by
    change 1 - ((c ^ 2 - a ^ 2) / 2) / (c ^ 2 / 2) = a ^ 2 / c ^ 2
    field_simp
    ring
  have hnum : 1 - p / L - q / L = (a ^ 2 + b ^ 2 - c ^ 2) / c ^ 2 := by
    have : 1 - p / L - q / L = (1 - p / L) + (1 - q / L) - 1 := by ring
    rw [this, hx, hy]
    field_simp
    ring
  have hrad : (1 - p / L) * (1 - q / L) = (a * b / c ^ 2) ^ 2 := by
    rw [hx, hy]
    ring
  have hsqrt : √((1 - p / L) * (1 - q / L)) = a * b / c ^ 2 := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  rw [hcos1, hnum, hsqrt]
  field_simp

/-- Value of `cos (3 * π / 4)` as `- (√2 / 2)`. -/
private theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
  have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]

/-- Algebraic core of the normalized cosine comparison for `0 ≤ x < 1` and `0 ≤ y < 1`. -/
private theorem normalized_cos_cmp_unit_disk {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (-(√2 / 2) < (1 - x - y) / (2 * √((1 - x) * (1 - y))) ↔ x ^ 2 + y ^ 2 < 1) ∧
      ((1 - x - y) / (2 * √((1 - x) * (1 - y))) = -(√2 / 2) ↔ x ^ 2 + y ^ 2 = 1) ∧
      ((1 - x - y) / (2 * √((1 - x) * (1 - y))) < -(√2 / 2) ↔ 1 < x ^ 2 + y ^ 2) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hprod : 0 < (1 - x) * (1 - y) := mul_pos h1x h1y
  have hs_pos : 0 < √((1 - x) * (1 - y)) := Real.sqrt_pos.mpr hprod
  have hs_sq : √((1 - x) * (1 - y)) ^ 2 = (1 - x) * (1 - y) := Real.sq_sqrt hprod.le
  have hr2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hr2_sq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  generalize √((1 - x) * (1 - y)) = s at hs_pos hs_sq ⊢
  generalize √2 = r2 at hr2_pos hr2_sq ⊢
  have h2s_pos : 0 < 2 * s := by positivity
  have h_rhs_pos : 0 < r2 * s := mul_pos hr2_pos hs_pos
  have h_rhs_sq : (r2 * s) ^ 2 = 2 * (1 - x) * (1 - y) := by
    calc
      (r2 * s) ^ 2 = r2 ^ 2 * s ^ 2 := by ring
      _ = 2 * ((1 - x) * (1 - y)) := by rw [hr2_sq, hs_sq]
      _ = 2 * (1 - x) * (1 - y) := by ring
  have h_ident : (r2 * s) ^ 2 - (x + y - 1) ^ 2 = 1 - (x ^ 2 + y ^ 2) := by
    rw [h_rhs_sq]
    ring
  have hlt_iff : -(r2 / 2) < (1 - x - y) / (2 * s) ↔ x + y - 1 < r2 * s := by
    rw [lt_div_iff₀ h2s_pos]
    constructor <;> intro h <;> linarith
  have heq_iff : (1 - x - y) / (2 * s) = -(r2 / 2) ↔ x + y - 1 = r2 * s := by
    rw [div_eq_iff h2s_pos.ne']
    constructor <;> intro h <;> linarith
  have hgt_iff : (1 - x - y) / (2 * s) < -(r2 / 2) ↔ r2 * s < x + y - 1 := by
    rw [div_lt_iff₀ h2s_pos]
    constructor <;> intro h <;> linarith
  rw [hlt_iff, heq_iff, hgt_iff]
  by_cases hsum : x + y ≤ 1
  · have hdisk_lt : x ^ 2 + y ^ 2 < 1 := by
      by_cases hx_zero : x = 0 <;> nlinarith
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ ↦ hdisk_lt, fun _ ↦ by linarith⟩
    · exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hdisk_lt.ne⟩
    · exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hdisk_lt.not_gt⟩
  · push Not at hsum
    have h_sum_pos : 0 < r2 * s + (x + y - 1) := by linarith
    have h_factor :
        (r2 * s - (x + y - 1)) * (r2 * s + (x + y - 1)) = 1 - (x ^ 2 + y ^ 2) := by
      calc
        (r2 * s - (x + y - 1)) * (r2 * s + (x + y - 1)) =
            (r2 * s) ^ 2 - (x + y - 1) ^ 2 := by ring
        _ = 1 - (x ^ 2 + y ^ 2) := h_ident
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have hpos : 0 < (r2 * s - (x + y - 1)) * (r2 * s + (x + y - 1)) :=
          mul_pos (by linarith) h_sum_pos
        linarith
      · intro h
        have hpos : 0 < (r2 * s - (x + y - 1)) * (r2 * s + (x + y - 1)) := by linarith
        have hd : 0 < r2 * s - (x + y - 1) := (mul_pos_iff_of_pos_right h_sum_pos).mp hpos
        linarith
    · constructor
      · intro h
        have hzero : (r2 * s - (x + y - 1)) * (r2 * s + (x + y - 1)) = 0 := by
          rw [show r2 * s - (x + y - 1) = 0 by linarith, zero_mul]
        linarith
      · intro h
        have hzero : (r2 * s - (x + y - 1)) * (r2 * s + (x + y - 1)) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with hd | hs0
        · linarith
        · exact absurd hs0 h_sum_pos.ne'
    · constructor
      · intro h
        have hpos : 0 < (x + y - 1 - r2 * s) * (r2 * s + (x + y - 1)) :=
          mul_pos (by linarith) h_sum_pos
        linarith
      · intro h
        have hpos : 0 < (x + y - 1 - r2 * s) * (r2 * s + (x + y - 1)) := by linarith
        have hd : 0 < x + y - 1 - r2 * s := (mul_pos_iff_of_pos_right h_sum_pos).mp hpos
        linarith

/-- Complete three-way equivalence between comparing the angle opposite the diameter side with
`3 * π / 4` and comparing `p ^ 2 + q ^ 2` with `L ^ 2`. -/
theorem lem_angle_disk (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points)) :
    let a := dist (T.points i₁) (T.points i₂); let b := dist (T.points i₀) (T.points i₂)
    let c := dist (T.points i₀) (T.points i₁); let γ := ∠ (T.points i₀) (T.points i₂) (T.points i₁)
    let L := c ^ 2 / 2; let p := (c ^ 2 - b ^ 2) / 2; let q := (c ^ 2 - a ^ 2) / 2
    (γ < 3 * Real.pi / 4 ↔ p ^ 2 + q ^ 2 < L ^ 2) ∧
      (γ = 3 * Real.pi / 4 ↔ p ^ 2 + q ^ 2 = L ^ 2) ∧
      (3 * Real.pi / 4 < γ ↔ L ^ 2 < p ^ 2 + q ^ 2) := by
  intro a b c γ L p q
  obtain ⟨hL_pos, hp_nonneg, hq_nonneg, hp_lt, hq_lt⟩ :=
    angle_disk_params_bounds T h01 h02 h12 hdiam
  obtain ⟨-, hcos_norm⟩ := cos_opposite_angle_eq_normalized T h01 h02 h12
  have hγ_mem : γ ∈ Set.Icc 0 Real.pi := by
    have hγ_eq : γ = triangleAngle T i₂ :=
      (triangleAngle_eq_angle T h02.symm h12.symm h01).symm
    exact ⟨(hγ_eq ▸ triangleAngle_pos T i₂).le, (hγ_eq ▸ triangleAngle_lt_pi T i₂).le⟩
  have h3pi4_mem : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt_iff : γ < 3 * Real.pi / 4 ↔ -(√2 / 2) < Real.cos γ := by
    rw [← cos_three_pi_div_four]
    refine ⟨fun h ↦ Real.strictAntiOn_cos hγ_mem h3pi4_mem h, fun h ↦ ?_⟩
    by_contra! hle
    rcases hle.eq_or_lt with heq | hgt
    · rw [heq] at h
      exact h.false
    · exact (Real.strictAntiOn_cos h3pi4_mem hγ_mem hgt).not_gt h
  have hcos_eq_iff : γ = 3 * Real.pi / 4 ↔ Real.cos γ = -(√2 / 2) := by
    rw [← cos_three_pi_div_four]
    exact (Real.strictAntiOn_cos.injOn.eq_iff hγ_mem h3pi4_mem).symm
  have hcos_gt_iff : 3 * Real.pi / 4 < γ ↔ Real.cos γ < -(√2 / 2) := by
    rw [← cos_three_pi_div_four]
    refine ⟨fun h ↦ Real.strictAntiOn_cos h3pi4_mem hγ_mem h, fun h ↦ ?_⟩
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at h
      exact h.false
    · exact (Real.strictAntiOn_cos hγ_mem h3pi4_mem hlt).not_gt h
  have hx0 : 0 ≤ p / L := div_nonneg hp_nonneg hL_pos.le
  have hx1 : p / L < 1 := (div_lt_one hL_pos).mpr hp_lt
  have hy0 : 0 ≤ q / L := div_nonneg hq_nonneg hL_pos.le
  have hy1 : q / L < 1 := (div_lt_one hL_pos).mpr hq_lt
  obtain ⟨hcmp_lt, hcmp_eq, hcmp_gt⟩ := normalized_cos_cmp_unit_disk hx0 hx1 hy0 hy1
  rw [hcos_lt_iff, hcos_eq_iff, hcos_gt_iff, hcos_norm, hcmp_lt, hcmp_eq, hcmp_gt]
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hscale : ((p / L) ^ 2 + (q / L) ^ 2) * L ^ 2 = p ^ 2 + q ^ 2 := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

/-- The interior angle opposite the diameter side of `T` is strictly less than `3 * π / 4`
if and only if `p ^ 2 + q ^ 2 < L ^ 2`. -/
theorem lem_angle_disk_lt (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points)) :
    let a := dist (T.points i₁) (T.points i₂); let b := dist (T.points i₀) (T.points i₂)
    let c := dist (T.points i₀) (T.points i₁); let γ := ∠ (T.points i₀) (T.points i₂) (T.points i₁)
    let L := c ^ 2 / 2; let p := (c ^ 2 - b ^ 2) / 2; let q := (c ^ 2 - a ^ 2) / 2
    γ < 3 * Real.pi / 4 ↔ p ^ 2 + q ^ 2 < L ^ 2 :=
  (lem_angle_disk T h01 h02 h12 hdiam).1

/-- The interior angle opposite the diameter side of `T` equals `3 * π / 4` if and only if
`p ^ 2 + q ^ 2 = L ^ 2`. -/
theorem lem_angle_disk_eq (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points)) :
    let a := dist (T.points i₁) (T.points i₂); let b := dist (T.points i₀) (T.points i₂)
    let c := dist (T.points i₀) (T.points i₁); let γ := ∠ (T.points i₀) (T.points i₂) (T.points i₁)
    let L := c ^ 2 / 2; let p := (c ^ 2 - b ^ 2) / 2; let q := (c ^ 2 - a ^ 2) / 2
    γ = 3 * Real.pi / 4 ↔ p ^ 2 + q ^ 2 = L ^ 2 :=
  (lem_angle_disk T h01 h02 h12 hdiam).2.1

/-- The interior angle opposite the diameter side of `T` is strictly greater than `3 * π / 4`
if and only if `L ^ 2 < p ^ 2 + q ^ 2`. -/
theorem lem_angle_disk_gt (T : Affine.Triangle ℝ P) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hdiam : dist (T.points i₀) (T.points i₁) = Metric.diam (Set.range T.points)) :
    let a := dist (T.points i₁) (T.points i₂); let b := dist (T.points i₀) (T.points i₂)
    let c := dist (T.points i₀) (T.points i₁); let γ := ∠ (T.points i₀) (T.points i₂) (T.points i₁)
    let L := c ^ 2 / 2; let p := (c ^ 2 - b ^ 2) / 2; let q := (c ^ 2 - a ^ 2) / 2
    3 * Real.pi / 4 < γ ↔ L ^ 2 < p ^ 2 + q ^ 2 :=
  (lem_angle_disk T h01 h02 h12 hdiam).2.2

/-! ### Circumradius characterization of the 135-degree largest-angle threshold -/

/-- The largest interior angle of any non-degenerate triangle is at least `π / 3` and strictly
less than `π`. -/
private theorem pi_div_three_le_and_lt_pi_maxTriangleAngle (T : Affine.Triangle ℝ P) :
    Real.pi / 3 ≤ maxTriangleAngle T ∧ maxTriangleAngle T < Real.pi := by
  obtain ⟨i, hi⟩ := exists_triangleAngle_eq_maxTriangleAngle T
  refine ⟨?_, hi ▸ triangleAngle_lt_pi T i⟩
  have h10 : i + 1 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have h02 : i ≠ i + 2 := by fin_cases i <;> decide
  have hle1 : ∠ (T.points i) (T.points (i + 2)) (T.points (i + 1)) ≤
      ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) := by
    rw [← triangleAngle_eq_angle T h02.symm h12.symm h10.symm, ← triangleAngle_apply T i, hi]
    exact le_maxTriangleAngle T (i + 2)
  have hle2 : ∠ (T.points (i + 2)) (T.points (i + 1)) (T.points i) ≤
      ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) := by
    rw [← triangleAngle_eq_angle T h12 h10 h02.symm, ← triangleAngle_apply T i, hi]
    exact le_maxTriangleAngle T (i + 1)
  rw [← hi, triangleAngle_apply]
  exact EuclideanGeometry.pi_div_three_le_angle_of_le_of_le hle1 hle2

/-- Comparison of `sin γ` with `√2 / 2` on the interval `[π / 3, π)`. -/
private theorem sin_cmp_sqrt_two_div_two_of_pi_div_three_le {γ : ℝ}
    (hlo : Real.pi / 3 ≤ γ) (hhi : γ < Real.pi) :
    (3 * Real.pi / 4 < γ ↔ Real.sin γ < √2 / 2) ∧
      (γ = 3 * Real.pi / 4 ↔ Real.sin γ = √2 / 2) := by
  by_cases hmid : Real.pi / 2 ≤ γ
  · have hsin : Real.sin γ = Real.cos (γ - Real.pi / 2) := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg, neg_sub]
    have hγ_mem : γ - Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hpi4_mem : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hsin, ← Real.cos_pi_div_four]
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        exact Real.strictAntiOn_cos hpi4_mem hγ_mem (by linarith)
      · intro h
        by_contra! hle
        have hle' : γ - Real.pi / 2 ≤ Real.pi / 4 := by linarith
        rcases hle'.eq_or_lt with heq | hlt
        · rw [heq] at h
          exact h.false
        · exact (Real.strictAntiOn_cos hγ_mem hpi4_mem hlt).not_gt h
    · constructor
      · intro h
        congr 1
        linarith
      · intro h
        have heq := (Real.strictAntiOn_cos.injOn.eq_iff hγ_mem hpi4_mem).mp h
        linarith
  · push Not at hmid
    have hsin : Real.sin γ = Real.cos (Real.pi / 2 - γ) := (Real.cos_pi_div_two_sub γ).symm
    have hγ_mem : Real.pi / 2 - γ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hpi4_mem : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt_pi4 : Real.pi / 2 - γ < Real.pi / 4 := by linarith [Real.pi_pos]
    have hsin_gt : √2 / 2 < Real.sin γ := by
      rw [hsin, ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos hγ_mem hpi4_mem hlt_pi4
    refine ⟨?_, ?_⟩
    · exact ⟨fun h ↦ absurd h (by linarith [Real.pi_pos]), fun h ↦ absurd h hsin_gt.not_gt⟩
    · exact ⟨fun h ↦ absurd h (by linarith [Real.pi_pos]), fun h ↦ absurd h hsin_gt.ne'⟩

/-- Sine-rule expression for `T.circumradius` in terms of the vertex-set diameter and
`maxTriangleAngle T`. -/
private theorem diam_div_sin_maxTriangleAngle_div_two_eq_circumradius (T : Affine.Triangle ℝ P) :
    Metric.diam (Set.range T.points) / Real.sin (maxTriangleAngle T) / 2 = T.circumradius := by
  obtain ⟨i₀, i₁, i₂, h01, h02, h12, hdiam⟩ := exists_dist_eq_diam T
  rw [← hdiam, ← angle_opposite_diam_eq_maxTriangleAngle T h01 h02 h12 hdiam]
  exact T.dist_div_sin_angle_div_two_eq_circumradius h02 h01 h12.symm

/-- The largest interior angle of `T` exceeds `3 * π / 4` (`135°`) if and only if its circumradius
exceeds `Metric.diam (Set.range T.points) / √2`. -/
theorem circumradius_gt_diam_div_sqrt_two_iff (T : Affine.Triangle ℝ P) :
    3 * Real.pi / 4 < maxTriangleAngle T ↔
      Metric.diam (Set.range T.points) / √2 < T.circumradius := by
  have hc_pos : 0 < Metric.diam (Set.range T.points) := diam_range_points_pos T
  obtain ⟨hγ_lo, hγ_hi⟩ := pi_div_three_le_and_lt_pi_maxTriangleAngle T
  have hsin_pos : 0 < Real.sin (maxTriangleAngle T) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hγ_hi
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨hsin_lt_iff, -⟩ := sin_cmp_sqrt_two_div_two_of_pi_div_three_le hγ_lo hγ_hi
  rw [hsin_lt_iff, ← diam_div_sin_maxTriangleAngle_div_two_eq_circumradius T, div_div,
    div_lt_div_iff₀ hsqrt2_pos (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The largest interior angle of `T` equals `3 * π / 4` (`135°`) if and only if its circumradius
equals `Metric.diam (Set.range T.points) / √2`. -/
theorem circumradius_eq_diam_div_sqrt_two_iff (T : Affine.Triangle ℝ P) :
    maxTriangleAngle T = 3 * Real.pi / 4 ↔
      T.circumradius = Metric.diam (Set.range T.points) / √2 := by
  have hc_pos : 0 < Metric.diam (Set.range T.points) := diam_range_points_pos T
  obtain ⟨hγ_lo, hγ_hi⟩ := pi_div_three_le_and_lt_pi_maxTriangleAngle T
  have hsin_pos : 0 < Real.sin (maxTriangleAngle T) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hγ_hi
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨-, hsin_eq_iff⟩ := sin_cmp_sqrt_two_div_two_of_pi_div_three_le hγ_lo hγ_hi
  rw [hsin_eq_iff, ← diam_div_sin_maxTriangleAngle_div_two_eq_circumradius T, div_div,
    div_eq_div_iff (by positivity) hsqrt2_pos.ne']
  constructor <;> intro h <;> nlinarith

end Papers.arxiv_2604_22090
