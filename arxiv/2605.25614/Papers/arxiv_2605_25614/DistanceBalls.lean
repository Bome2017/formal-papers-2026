module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. T. Long, N. M. Nam, "On the Strong
   Quasiconvexity of Norms and Distance Functions", arXiv:2605.25614v2,
   https://arxiv.org/abs/2605.25614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25614.Basic

import Papers.arxiv_2605_25614.Norms

/-!
# Strong Quasiconvexity of Distance Functions to Half-Planes and Balls

This module formalizes the first part of Section 3 (The `σ`-strongly quasiconvexity of distance
functions) of V. S. T. Long and N. M. Nam, *On the Strong Quasiconvexity of Norms and Distance
Functions* (`arXiv:2605.25614v2`), under standard Lean axioms.

It investigates global chord-wise and local neighborhood `σ`-strong quasiconvexity for distance
functions to closed sets in `EuclideanSpace ℝ (Fin n)`:
1. A planar counterexample showing that the Euclidean distance to the closed left half-plane
   `leftHalfPlane = {p | p 0 ≤ 0}` fails to be `σ`-strongly quasiconvex on the bounded convex
   neighborhood `halfPlaneTestBox` of `(1, 0)` disjoint from `leftHalfPlane`.
2. Uniform quadratic quasiconvexity of the Euclidean distance to a closed ball
   `Metric.closedBall 0 R` (`R > 0`) along chords joining points on any concentric sphere
   `Metric.sphere 0 r` (`r > R`) with explicit modulus
   `2 * min (1 / (2 * r)) ((r - R) / r ^ 2)`, together with `σ₁`-strong quasiconvexity on any
   segment `[x₁, x₂]` disjoint from `Metric.closedBall 0 R`.
3. Counterexamples demonstrating that the sphere-chord inequality fails for the `ℓ_∞`-norm on `ℝ²`
   and fails for distinct points lying inside `Metric.closedBall 0 R`.
4. Local `σ`-strong quasiconvexity of the `ℓ_p`-distance (`1 < p ≤ 2`) to `lpClosedBallZero p R`
   (`R > 0`) on a bounded convex neighborhood disjoint from the ball around every exterior point
   `x₀ ∉ lpClosedBallZero p R`, contrasted with failure on every neighborhood of `(2, 0)` for the
   `ℓ_1`-distance to the unit `ℓ_1`-ball in `ℝ²`.

## Main declarations

All declarations below are exported in `namespace Papers.arxiv_2605_25614`:
* `leftHalfPlane`, `halfPlaneTestBox`, `vec2_one_zero_notMem_leftHalfPlane`,
  `infDist_leftHalfPlane_eq_max`, `halfPlaneTestBox_mem_nhds`, `isBounded_halfPlaneTestBox`,
  `convex_halfPlaneTestBox`, `halfPlaneTestBox_inter_leftHalfPlane_eq_empty`,
  `not_exists_isSigmaStronglyQuasiconvexOn_infDist_leftHalfPlane`: closed left half-plane in `ℝ²`,
  bounded rectangular neighborhood of `(1, 0)`, exact Euclidean distance formula, and failure of
  `σ`-strong quasiconvexity.
* `infDist_closedBall_zero_combo_le_on_sphere`,
  `exists_sigma_infDist_closedBall_zero_combo_le_on_sphere`,
  `exists_isSigmaStronglyQuasiconvexOn_segment_closedBall_zero`,
  `infDist_closedBall_zero_sphere_and_disjoint_segment`: uniform quadratic bound for the Euclidean
  ball distance along chords of `Metric.sphere 0 r` (`0 < R < r`) and `σ₁`-strong quasiconvexity on
  chords disjoint from `Metric.closedBall 0 R`.
* `vec2_two_zero_mem_lpSphereZero_top`, `vec2_two_one_mem_lpSphereZero_top`,
  `normDist_lpClosedBallZero_top_vec2_two_zero`, `normDist_lpClosedBallZero_top_vec2_two_one`,
  `normDist_lpClosedBallZero_top_combo_eq`,
  `not_exists_sigma_lpClosedBallZero_top_sphere_finTwo`: failure of the concentric sphere-chord
  inequality for the `ℓ_∞`-norm on `ℝ²`.
* `not_exists_sigma_infDist_closedBall_zero_of_mem`: failure of the quadratic chord inequality for
  any distinct pair of points in `Metric.closedBall 0 R`.
* `exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_normDist_lpClosedBallZero`: local `σ`-strong
  quasiconvexity of the `ℓ_p`-distance to `lpClosedBallZero p R` (`1 < p ≤ 2`, `0 < R`) on a
  bounded disjoint neighborhood of any exterior point.
* `vec2_two_zero_notMem_lpClosedBallZero_one`, `normDist_lpClosedBallZero_one_vec2`,
  `exists_lpClosedBall_one_subset_of_mem_nhds`,
  `not_isSigmaStronglyQuasiconvexOn_of_nhds_lpClosedBallZero_one`,
  `not_exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_lpClosedBallZero_one`: failure of local
  `σ`-strong quasiconvexity on every neighborhood of `(2, 0)` for the `ℓ_1`-distance to
  `lpClosedBallZero 1 1` in `ℝ²`.

## Source correspondence

Read against `LN-Strong_quasiconvexity-260828_to_Arxiv.tex` (Section 3, lines 495–859):
* Example 3.1 (lines 500–531): `leftHalfPlane`, `halfPlaneTestBox`,
  `vec2_one_zero_notMem_leftHalfPlane`, `infDist_leftHalfPlane_eq_max`,
  `halfPlaneTestBox_mem_nhds`, `isBounded_halfPlaneTestBox`, `convex_halfPlaneTestBox`,
  `halfPlaneTestBox_inter_leftHalfPlane_eq_empty`,
  `not_exists_isSigmaStronglyQuasiconvexOn_infDist_leftHalfPlane`.
* Proposition 3.2 (lines 536–667):
  `infDist_closedBall_zero_combo_le_on_sphere`,
  `exists_sigma_infDist_closedBall_zero_combo_le_on_sphere`,
  `exists_isSigmaStronglyQuasiconvexOn_segment_closedBall_zero`,
  `infDist_closedBall_zero_sphere_and_disjoint_segment`.
* Remark 3.3 and Example 3.4 (lines 670–701): `vec2_two_zero_mem_lpSphereZero_top`,
  `vec2_two_one_mem_lpSphereZero_top`, `normDist_lpClosedBallZero_top_vec2_two_zero`,
  `normDist_lpClosedBallZero_top_vec2_two_one`, `normDist_lpClosedBallZero_top_combo_eq`,
  `not_exists_sigma_lpClosedBallZero_top_sphere_finTwo`.
* Remark 3.5 (lines 703–730): `not_exists_sigma_infDist_closedBall_zero_of_mem`.
* Theorem 3.6 (lines 737–798):
  `exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_normDist_lpClosedBallZero`.
* Example 3.7 (lines 803–857): `vec2_two_zero_notMem_lpClosedBallZero_one`,
  `normDist_lpClosedBallZero_one_vec2`, `exists_lpClosedBall_one_subset_of_mem_nhds`,
  `not_isSigmaStronglyQuasiconvexOn_of_nhds_lpClosedBallZero_one`,
  `not_exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_lpClosedBallZero_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_25614

/-! ### 1. Distance to a Closed Half-Plane in `ℝ²` -/

section HalfPlaneCounterexample

private lemma eq_vec2 (p : EuclideanSpace ℝ (Fin 2)) : p = vec2 (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

/-- The closed left half-plane `{p | p 0 ≤ 0}` in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def leftHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ≤ 0}

/-- Definitional unfolding of `leftHalfPlane`. -/
theorem leftHalfPlane_def :
    leftHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_leftHalfPlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ leftHalfPlane ↔ p 0 ≤ 0 := by rfl

/-- The rectangular set `{p | 1 / 2 < p 0 ∧ p 0 ≤ 2 ∧ -2 ≤ p 1 ∧ p 1 ≤ 2}` in
`EuclideanSpace ℝ (Fin 2)`, forming a bounded convex neighborhood of `(1, 0)` disjoint from
`leftHalfPlane`. -/
@[nolint defsWithUnderscore]
def halfPlaneTestBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 / 2 < p 0 ∧ p 0 ≤ 2 ∧ -2 ≤ p 1 ∧ p 1 ≤ 2}

/-- Definitional unfolding of `halfPlaneTestBox`. -/
theorem halfPlaneTestBox_def :
    halfPlaneTestBox =
      {p : EuclideanSpace ℝ (Fin 2) | 1 / 2 < p 0 ∧ p 0 ≤ 2 ∧ -2 ≤ p 1 ∧ p 1 ≤ 2} := by rfl

@[simp, grind =]
theorem mem_halfPlaneTestBox_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ halfPlaneTestBox ↔ 1 / 2 < p 0 ∧ p 0 ≤ 2 ∧ -2 ≤ p 1 ∧ p 1 ≤ 2 := by rfl

/-- The point `(1, 0)` lies outside `leftHalfPlane`. -/
theorem vec2_one_zero_notMem_leftHalfPlane : vec2 1 0 ∉ leftHalfPlane := by
  rw [mem_leftHalfPlane_iff, vec2_zero]
  norm_num

/-- For every point `p` in `EuclideanSpace ℝ (Fin 2)`, the Euclidean distance from `p` to
`leftHalfPlane` equals `max 0 (p 0)`. -/
theorem infDist_leftHalfPlane_eq_max (p : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist p leftHalfPlane = max 0 (p 0) := by
  rcases le_or_gt (p 0) 0 with hp0 | hp0
  · rw [Metric.infDist_zero_of_mem (mem_leftHalfPlane_iff.mpr hp0), max_eq_left hp0]
  · rw [max_eq_right hp0.le]
    refine le_antisymm ?_ ?_
    · let q : EuclideanSpace ℝ (Fin 2) := vec2 0 (p 1)
      have hq : q ∈ leftHalfPlane := by
        simp [q]
      have hsub : p - q = vec2 (p 0) 0 := by
        conv_lhs => rw [eq_vec2 p]
        dsimp [q]
        rw [vec2_sub, sub_zero, sub_self]
      have hdist_sq : ‖p - q‖ ^ 2 = (p 0) ^ 2 := by
        rw [hsub, norm_vec2_sq]
        ring
      have hdist : dist p q = p 0 := by
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (p - q)]
      exact (Metric.infDist_le_dist_of_mem hq).trans_eq hdist
    · have hne : leftHalfPlane.Nonempty := ⟨0, by simp⟩
      refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
      rw [mem_leftHalfPlane_iff] at hy
      rw [dist_eq_norm]
      have hcoord : ‖(p - y) 0‖ ≤ ‖p - y‖ := PiLp.norm_apply_le (p - y) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hcoord
      have hle : p 0 ≤ |p 0 - y 0| := by
        have hpos : 0 ≤ p 0 - y 0 := by linarith
        rw [abs_of_nonneg hpos]
        linarith
      exact hle.trans hcoord

/-- The set `halfPlaneTestBox` is a neighborhood of `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem halfPlaneTestBox_mem_nhds : halfPlaneTestBox ∈ nhds (vec2 1 0) := by
  rw [Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun p hp ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have hc0 : |p 0 - 1| < 1 / 2 := by
    have h0 : ‖(p - vec2 1 0) 0‖ ≤ ‖p - vec2 1 0‖ := PiLp.norm_apply_le (p - vec2 1 0) 0
    rw [PiLp.sub_apply, vec2_zero, Real.norm_eq_abs] at h0
    exact h0.trans_lt hp
  have hc1 : |p 1| < 1 / 2 := by
    have h1 : ‖(p - vec2 1 0) 1‖ ≤ ‖p - vec2 1 0‖ := PiLp.norm_apply_le (p - vec2 1 0) 1
    rw [PiLp.sub_apply, vec2_one, sub_zero, Real.norm_eq_abs] at h1
    exact h1.trans_lt hp
  rw [abs_lt] at hc0 hc1
  rw [mem_halfPlaneTestBox_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The set `halfPlaneTestBox` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_halfPlaneTestBox : Bornology.IsBounded halfPlaneTestBox := by
  refine isBounded_iff_forall_norm_le.mpr ⟨3, fun p hp ↦ ?_⟩
  rw [mem_halfPlaneTestBox_iff] at hp
  rcases hp with ⟨hp0_lo, hp0_hi, hp1_lo, hp1_hi⟩
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    conv_lhs => rw [eq_vec2 p]
    exact norm_vec2_sq (p 0) (p 1)
  have h0_sq : (p 0) ^ 2 ≤ 4 := by nlinarith
  have h1_sq : (p 1) ^ 2 ≤ 4 := by nlinarith
  nlinarith [norm_nonneg p]

/-- The set `halfPlaneTestBox` is convex over `ℝ`. -/
theorem convex_halfPlaneTestBox : Convex ℝ halfPlaneTestBox := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfPlaneTestBox_iff] at hx hy ⊢
  rcases hx with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
  rcases hy with ⟨hy0_lo, hy0_hi, hy1_lo, hy1_hi⟩
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
  rw [h0, h1]
  refine ⟨?_, by nlinarith, by nlinarith, by nlinarith⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · nlinarith

/-- The set `halfPlaneTestBox` is disjoint from `leftHalfPlane`. -/
theorem halfPlaneTestBox_inter_leftHalfPlane_eq_empty :
    halfPlaneTestBox ∩ leftHalfPlane = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, mem_halfPlaneTestBox_iff, mem_leftHalfPlane_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hp0_gt, _⟩, hp0_le⟩
  linarith

/-- The Euclidean distance function `x ↦ Metric.infDist x leftHalfPlane` is not `σ`-strongly
quasiconvex on `halfPlaneTestBox` for any `σ : ℝ`. -/
theorem not_exists_isSigmaStronglyQuasiconvexOn_infDist_leftHalfPlane :
    ¬ ∃ σ : ℝ, IsSigmaStronglyQuasiconvexOn halfPlaneTestBox σ
      (fun x ↦ Metric.infDist x leftHalfPlane) := by
  rintro ⟨σ, hstrong⟩
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hstrong
  rcases hstrong with ⟨hσ_pos, _, _, _, hqc⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  let x₂ : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  have hx₁ : x₁ ∈ halfPlaneTestBox := by
    simp only [x₁, mem_halfPlaneTestBox_iff, vec2_zero, vec2_one]
    norm_num
  have hx₂ : x₂ ∈ halfPlaneTestBox := by
    simp only [x₂, mem_halfPlaneTestBox_iff, vec2_zero, vec2_one]
    norm_num
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂ = vec2 1 (1 / 2) := by
    dsimp [x₁, x₂]
    rw [vec2_smul, vec2_smul, vec2_add]
    norm_num
  have hdiff_sq : ‖x₁ - x₂‖ ^ 2 = 1 := by
    have hsub : x₁ - x₂ = vec2 0 (-1) := by
      dsimp [x₁, x₂]
      rw [vec2_sub]
      norm_num
    rw [hsub, norm_vec2_sq]
    norm_num
  have hineq := hqc hx₁ hx₂ (lam := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [hmid_eq, hdiff_sq, infDist_leftHalfPlane_eq_max, infDist_leftHalfPlane_eq_max,
    infDist_leftHalfPlane_eq_max] at hineq
  simp only [x₁, x₂, vec2_zero] at hineq
  have hmax01 : max (0 : ℝ) 1 = 1 := by norm_num
  rw [hmax01, max_self] at hineq
  linarith

end HalfPlaneCounterexample

/-! ### 2. Chords of Concentric Spheres and Disjoint Segments Outside Euclidean Balls -/

section EuclideanBallChords

private lemma norm_combo_sq_on_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} {x₁ x₂ : E} (hx₁ : ‖x₁‖ = r) (hx₂ : ‖x₂‖ = r) (lam : ℝ) :
    ‖(1 - lam) • x₁ + lam • x₂‖ ^ 2 = r ^ 2 - lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  have hadd := norm_add_sq_real ((1 - lam) • x₁) (lam • x₂)
  have hsub := norm_sub_sq_real x₁ x₂
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hx₁, hx₂] at hadd
  rw [hx₁, hx₂] at hsub
  have hinner : 2 * inner ℝ x₁ x₂ = 2 * r ^ 2 - ‖x₁ - x₂‖ ^ 2 := by linarith
  have hmid : 2 * ((1 - lam) * (lam * inner ℝ x₁ x₂)) =
      (1 - lam) * lam * (2 * inner ℝ x₁ x₂) := by ring
  rw [hmid, hinner] at hadd
  linarith [show (1 - lam) ^ 2 * r ^ 2 + (1 - lam) * lam * (2 * r ^ 2 - ‖x₁ - x₂‖ ^ 2) +
    lam ^ 2 * r ^ 2 = r ^ 2 - lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 by ring]

private lemma IsSigmaStronglyQuasiconvexOn.congr_sub_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {σ : ℝ} {f g : E → ℝ}
    (hf : IsSigmaStronglyQuasiconvexOn C σ f) (R : ℝ) (hfg : ∀ x ∈ C, g x = f x - R) :
    IsSigmaStronglyQuasiconvexOn C σ g := by
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hf ⊢
  rcases hf with ⟨hσ_pos, hne, hconv, hσ_nn, hqc⟩
  refine ⟨hσ_pos, hne, hconv, hσ_nn, fun x hx y hy lam hlam0 hlam1 ↦ ?_⟩
  have hcomb : lam • x + (1 - lam) • y ∈ C :=
    hconv hx hy hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
  have hmax : max (f x - R) (f y - R) = max (f x) (f y) - R := by
    rcases le_total (f x) (f y) with h | h
    · rw [max_eq_right h, max_eq_right (sub_le_sub_right h R)]
    · rw [max_eq_left h, max_eq_left (sub_le_sub_right h R)]
  rw [hfg _ hcomb, hfg x hx, hfg y hy, hmax]
  linarith [hqc hx hy hlam0 hlam1]

private lemma isBounded_segment_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₁ x₂ : E) : Bornology.IsBounded (segment ℝ x₁ x₂) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨max ‖x₁‖ ‖x₂‖, fun y hy ↦ ?_⟩
  rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : ‖x₁‖ ≤ max ‖x₁‖ ‖x₂‖ := le_max_left _ _
  have h2 : ‖x₂‖ ≤ max ‖x₁‖ ‖x₂‖ := le_max_right _ _
  calc
    ‖a • x₁ + b • x₂‖ ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
    _ = a * ‖x₁‖ + b * ‖x₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * max ‖x₁‖ ‖x₂‖ + b * max ‖x₁‖ ‖x₂‖ :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = max ‖x₁‖ ‖x₂‖ := by
      rw [← add_mul, hab, one_mul]

/-- Explicit concentric-sphere chord inequality for the Euclidean distance to
`Metric.closedBall 0 R`: for `0 < R < r`, points `x₁, x₂ ∈ Metric.sphere 0 r` in
`EuclideanSpace ℝ (Fin n)`, and `lam ∈ (0, 1)`,
`Metric.infDist ((1 - lam) • x₁ + lam • x₂) (Metric.closedBall 0 R) ≤`
`max (Metric.infDist x₁ (Metric.closedBall 0 R)) (Metric.infDist x₂ (Metric.closedBall 0 R)) -`
`min (1 / (2 * r)) ((r - R) / r ^ 2) * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2`. -/
theorem infDist_closedBall_zero_combo_le_on_sphere {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : R < r) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ Metric.sphere 0 r) (hx₂ : x₂ ∈ Metric.sphere 0 r)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.infDist ((1 - lam) • x₁ + lam • x₂) (Metric.closedBall 0 R) ≤
      max (Metric.infDist x₁ (Metric.closedBall 0 R))
        (Metric.infDist x₂ (Metric.closedBall 0 R)) -
        min (1 / (2 * r)) ((r - R) / r ^ 2) * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  have hr_pos : 0 < r := hR.trans hr
  have hx₁_norm : ‖x₁‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx₁
  have hx₂_norm : ‖x₂‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx₂
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  let xLam : EuclideanSpace ℝ (Fin n) := (1 - lam) • x₁ + lam • x₂
  have hxLam_le_r : ‖xLam‖ ≤ r := by
    calc
      ‖(1 - lam) • x₁ + lam • x₂‖ ≤ ‖(1 - lam) • x₁‖ + ‖lam • x₂‖ := norm_add_le _ _
      _ = (1 - lam) * r + lam * r := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1.le),
          Real.norm_of_nonneg hlam0.le, hx₁_norm, hx₂_norm]
      _ = r := by ring
  have hxLam_sq : ‖xLam‖ ^ 2 = r ^ 2 - lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 :=
    norm_combo_sq_on_sphere hx₁_norm hx₂_norm lam
  let q : ℝ := lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2
  have hq_nn : 0 ≤ q :=
    mul_nonneg (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1.le)) (sq_nonneg _)
  have hbound1 : 1 / (2 * r) * q ≤ r - ‖xLam‖ := by
    have hprod : q ≤ (r - ‖xLam‖) * (2 * r) := by
      have h1 : q = (r - ‖xLam‖) * (r + ‖xLam‖) := by
        dsimp [q]
        linarith [hxLam_sq, show (r - ‖xLam‖) * (r + ‖xLam‖) = r ^ 2 - ‖xLam‖ ^ 2 by ring]
      have h2 : (r - ‖xLam‖) * (r + ‖xLam‖) ≤ (r - ‖xLam‖) * (2 * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact h1.le.trans h2
    have h2r_pos : 0 < 2 * r := by positivity
    have hdiv : q / (2 * r) ≤ r - ‖xLam‖ := (div_le_iff₀ h2r_pos).mpr hprod
    rwa [one_div_mul_eq_div]
  have hbound2 : (r - R) / r ^ 2 * q ≤ r - R := by
    have hq_le_r2 : q ≤ r ^ 2 := by
      dsimp [q]
      nlinarith [sq_nonneg ‖xLam‖, hxLam_sq]
    have hrR_nn : 0 ≤ (r - R) / r ^ 2 :=
      div_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg r)
    calc
      (r - R) / r ^ 2 * q ≤ (r - R) / r ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left hq_le_r2 hrR_nn
      _ = r - R := div_mul_cancel₀ (r - R) (pow_ne_zero 2 hr_pos.ne')
  let c : ℝ := min (1 / (2 * r)) ((r - R) / r ^ 2)
  have hc_q1 : c * q ≤ r - ‖xLam‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hq_nn).trans hbound1
  have hc_q2 : c * q ≤ r - R :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_nn).trans hbound2
  have hd1 : Metric.infDist x₁ (Metric.closedBall 0 R) = r - R := by
    rw [infDist_closedBall_zero_eq_max hR.le, hx₁_norm, max_eq_left (sub_nonneg.mpr hr.le)]
  have hd2 : Metric.infDist x₂ (Metric.closedBall 0 R) = r - R := by
    rw [infDist_closedBall_zero_eq_max hR.le, hx₂_norm, max_eq_left (sub_nonneg.mpr hr.le)]
  change Metric.infDist xLam (Metric.closedBall 0 R) ≤
    max (Metric.infDist x₁ (Metric.closedBall 0 R))
      (Metric.infDist x₂ (Metric.closedBall 0 R)) - c * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2
  rw [infDist_closedBall_zero_eq_max hR.le, hd1, hd2, max_self]
  have hcq_eq : c * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 = c * q := by
    dsimp [q]
    ring
  rw [hcq_eq]
  exact max_le (by linarith) (by linarith)

/-- For every `0 < R < r`, there exists a constant `σ₀ > 0` such that along every chord joining
`x₁, x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r` and every `lam ∈ (0, 1)`, the Euclidean
distance to `Metric.closedBall 0 R` satisfies the uniform `σ₀`-strong quasiconvexity inequality. -/
theorem exists_sigma_infDist_closedBall_zero_combo_le_on_sphere {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : R < r) :
    ∃ σ₀ > (0 : ℝ),
      ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        Metric.infDist ((1 - lam) • x₁ + lam • x₂) (Metric.closedBall 0 R) ≤
          max (Metric.infDist x₁ (Metric.closedBall 0 R))
            (Metric.infDist x₂ (Metric.closedBall 0 R)) -
            σ₀ / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  have hr_pos : 0 < r := hR.trans hr
  have hrR_pos : 0 < r - R := sub_pos.mpr hr
  let σ₀ : ℝ := 2 * min (1 / (2 * r)) ((r - R) / r ^ 2)
  have hσ₀_pos : 0 < σ₀ := by
    dsimp [σ₀]
    have h1 : 0 < 1 / (2 * r) := by positivity
    have h2 : 0 < (r - R) / r ^ 2 := by positivity
    exact mul_pos two_pos (lt_min h1 h2)
  refine ⟨σ₀, hσ₀_pos, fun x₁ hx₁ x₂ hx₂ lam hlam ↦ ?_⟩
  have hdiv : σ₀ / 2 = min (1 / (2 * r)) ((r - R) / r ^ 2) := by
    dsimp [σ₀]
    ring
  rw [hdiv]
  exact infDist_closedBall_zero_combo_le_on_sphere hR hr hx₁ hx₂ hlam

/-- For `0 ≤ R` and any points `x₁, x₂ : EuclideanSpace ℝ (Fin n)` whose segment `segment ℝ x₁ x₂`
is disjoint from `Metric.closedBall 0 R`, there exists `σ₁ > 0` such that the Euclidean distance
`y ↦ Metric.infDist y (Metric.closedBall 0 R)` is `σ₁`-strongly quasiconvex on
`segment ℝ x₁ x₂`. -/
theorem exists_isSigmaStronglyQuasiconvexOn_segment_closedBall_zero {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (hdisj : segment ℝ x₁ x₂ ∩ Metric.closedBall 0 R = ∅) :
    ∃ σ₁ : ℝ, IsSigmaStronglyQuasiconvexOn (segment ℝ x₁ x₂) σ₁
      (fun y ↦ Metric.infDist y (Metric.closedBall 0 R)) := by
  have hne : (segment ℝ x₁ x₂).Nonempty := ⟨x₁, left_mem_segment ℝ x₁ x₂⟩
  have hconv : Convex ℝ (segment ℝ x₁ x₂) := convex_segment x₁ x₂
  have hbdd : Bornology.IsBounded (segment ℝ x₁ x₂) := isBounded_segment_normed x₁ x₂
  obtain ⟨σ₁, hσ₁⟩ := exists_isSigmaStronglyQuasiconvexOn_lpNorm_of_isBounded
    (p := 2) (by norm_num) le_rfl hne hconv hbdd
  refine ⟨σ₁, hσ₁.congr_sub_const R fun y hy ↦ ?_⟩
  have hy_notMem : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun hyB ↦ by
    have hmem : y ∈ segment ℝ x₁ x₂ ∩ Metric.closedBall 0 R := ⟨hy, hyB⟩
    rw [hdisj] at hmem
    exact hmem
  have hy_gt : R < ‖y‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy_notMem
    exact hy_notMem
  rw [infDist_closedBall_zero_eq_max hR, lpNorm_two, max_eq_left (sub_nonneg.mpr hy_gt.le)]

/-- Combined concentric-sphere and disjoint-chord property for the Euclidean distance to
`Metric.closedBall 0 R` (`0 < R < r`): there exists `σ₀ > 0` satisfying the uniform quadratic bound
across all `x₁, x₂ ∈ Metric.sphere 0 r` and `lam ∈ (0, 1)`, and whenever
`segment ℝ x₁ x₂ ∩ Metric.closedBall 0 R = ∅`, the distance function is `σ₁`-strongly quasiconvex
on `segment ℝ x₁ x₂` for some `σ₁ > 0`. -/
theorem infDist_closedBall_zero_sphere_and_disjoint_segment {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : R < r) :
    (∃ σ₀ > (0 : ℝ),
      ∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        Metric.infDist ((1 - lam) • x₁ + lam • x₂) (Metric.closedBall 0 R) ≤
          max (Metric.infDist x₁ (Metric.closedBall 0 R))
            (Metric.infDist x₂ (Metric.closedBall 0 R)) -
            σ₀ / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2) ∧
    (∀ x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      segment ℝ x₁ x₂ ∩ Metric.closedBall 0 R = ∅ →
        ∃ σ₁ : ℝ, IsSigmaStronglyQuasiconvexOn (segment ℝ x₁ x₂) σ₁
          (fun y ↦ Metric.infDist y (Metric.closedBall 0 R))) :=
  ⟨exists_sigma_infDist_closedBall_zero_combo_le_on_sphere hR hr,
    fun x₁ _ x₂ _ hdisj ↦
      exists_isSigmaStronglyQuasiconvexOn_segment_closedBall_zero hR.le x₁ x₂ hdisj⟩

end EuclideanBallChords

/-! ### 3. Failure of the Concentric Sphere-Chord Inequality for `ℓ_∞` in `ℝ²` -/

section LInfSphereCounterexample

/-- The point `(2, 0)` lies on the `ℓ_∞`-sphere of radius `2` centered at the origin in `ℝ²`. -/
theorem vec2_two_zero_mem_lpSphereZero_top : vec2 2 0 ∈ lpSphereZero ⊤ 2 := by
  rw [mem_lpSphereZero_iff, lpNorm_top_vec2]
  norm_num

/-- The point `(2, 1)` lies on the `ℓ_∞`-sphere of radius `2` centered at the origin in `ℝ²`. -/
theorem vec2_two_one_mem_lpSphereZero_top : vec2 2 1 ∈ lpSphereZero ⊤ 2 := by
  rw [mem_lpSphereZero_iff, lpNorm_top_vec2]
  norm_num

/-- The `ℓ_∞`-distance from `(2, 0)` to `lpClosedBallZero ⊤ (1 / 2)` in `ℝ²` equals `3 / 2`. -/
theorem normDist_lpClosedBallZero_top_vec2_two_zero :
    normDist (lpSeminorm 2 ⊤ (by simp)) (lpClosedBallZero ⊤ (1 / 2)) (vec2 2 0) = 3 / 2 := by
  rw [normDist_lpClosedBallZero_eq_max (by simp) (by norm_num), lpNorm_top_vec2]
  norm_num

/-- The `ℓ_∞`-distance from `(2, 1)` to `lpClosedBallZero ⊤ (1 / 2)` in `ℝ²` equals `3 / 2`. -/
theorem normDist_lpClosedBallZero_top_vec2_two_one :
    normDist (lpSeminorm 2 ⊤ (by simp)) (lpClosedBallZero ⊤ (1 / 2)) (vec2 2 1) = 3 / 2 := by
  rw [normDist_lpClosedBallZero_eq_max (by simp) (by norm_num), lpNorm_top_vec2]
  norm_num

/-- Along the open chord joining `(2, 0)` and `(2, 1)` on `lpSphereZero ⊤ 2`, the `ℓ_∞`-distance
to `lpClosedBallZero ⊤ (1 / 2)` is identically equal to `3 / 2` for every `lam ∈ (0, 1)`. -/
theorem normDist_lpClosedBallZero_top_combo_eq {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    normDist (lpSeminorm 2 ⊤ (by simp)) (lpClosedBallZero ⊤ (1 / 2))
      ((1 - lam) • vec2 2 0 + lam • vec2 2 1) = 3 / 2 := by
  have hcomb : (1 - lam) • vec2 2 0 + lam • vec2 2 1 = vec2 2 lam := by
    rw [vec2_smul, vec2_smul, vec2_add]
    congr 1 <;> ring
  have hlam_abs : |lam| ≤ 2 := abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hnorm : lpNorm ⊤ (vec2 2 lam) = 2 := by
    rw [lpNorm_top_vec2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), max_eq_left hlam_abs]
  rw [hcomb, normDist_lpClosedBallZero_eq_max (by simp) (by norm_num), hnorm]
  norm_num

/-- For the `ℓ_∞`-norm on `ℝ²` with `R = 1 / 2` and `r = 2`, there is no positive constant `σ > 0`
for which the concentric sphere-chord inequality holds for all `x₁, x₂ ∈ lpSphereZero ⊤ 2` and
`lam ∈ (0, 1)`. -/
theorem not_exists_sigma_lpClosedBallZero_top_sphere_finTwo :
    ¬ ∃ σ > (0 : ℝ),
      ∀ x₁ ∈ lpSphereZero (n := 2) ⊤ 2,
      ∀ x₂ ∈ lpSphereZero (n := 2) ⊤ 2,
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        normDist (lpSeminorm 2 ⊤ (by simp)) (lpClosedBallZero ⊤ (1 / 2))
            ((1 - lam) • x₁ + lam • x₂) ≤
          max
            (normDist (lpSeminorm 2 ⊤ (by simp)) (lpClosedBallZero ⊤ (1 / 2)) x₁)
            (normDist (lpSeminorm 2 ⊤ (by simp)) (lpClosedBallZero ⊤ (1 / 2)) x₂) -
            σ / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  rintro ⟨σ, hσ, hall⟩
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hineq := hall (vec2 2 0) vec2_two_zero_mem_lpSphereZero_top
    (vec2 2 1) vec2_two_one_mem_lpSphereZero_top (1 / 2) hlam
  have hdiff_sq : ‖vec2 2 0 - vec2 2 1‖ ^ 2 = 1 := by
    have hsub : vec2 2 0 - vec2 2 1 = vec2 0 (-1) := by
      rw [vec2_sub]
      norm_num
    rw [hsub, norm_vec2_sq]
    norm_num
  rw [normDist_lpClosedBallZero_top_combo_eq hlam, normDist_lpClosedBallZero_top_vec2_two_zero,
    normDist_lpClosedBallZero_top_vec2_two_one, max_self, hdiff_sq] at hineq
  linarith

end LInfSphereCounterexample

/-! ### 4. Failure of the Chord Inequality Inside `Metric.closedBall 0 R` -/

section InteriorBallCounterexample

/-- For any two distinct points `x₁, x₂ ∈ Metric.closedBall 0 R` in `EuclideanSpace ℝ (Fin n)`,
no constant `σ > 0` satisfies the quadratic chord inequality for the Euclidean distance to
`Metric.closedBall 0 R` across `lam ∈ (0, 1)`. -/
theorem not_exists_sigma_infDist_closedBall_zero_of_mem {n : ℕ} {R : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ Metric.closedBall 0 R)
    (hx₂ : x₂ ∈ Metric.closedBall 0 R) (hne : x₁ ≠ x₂) :
    ¬ ∃ σ > (0 : ℝ), ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      Metric.infDist ((1 - lam) • x₁ + lam • x₂) (Metric.closedBall 0 R) ≤
        max (Metric.infDist x₁ (Metric.closedBall 0 R))
          (Metric.infDist x₂ (Metric.closedBall 0 R)) -
          σ / 2 * lam * (1 - lam) * ‖x₁ - x₂‖ ^ 2 := by
  rintro ⟨σ, hσ, hall⟩
  have hmid_mem : (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    convex_closedBall 0 R hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hineq := hall (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Metric.infDist_zero_of_mem hmid_mem, Metric.infDist_zero_of_mem hx₁,
    Metric.infDist_zero_of_mem hx₂, max_self] at hineq
  have hnorm_pos : 0 < ‖x₁ - x₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hprod_pos : 0 < σ / 2 * (1 / 2) * (1 - 1 / 2) * ‖x₁ - x₂‖ ^ 2 := by positivity
  linarith

end InteriorBallCounterexample

/-! ### 5. Local `σ`-Strong Quasiconvexity Outside `lpClosedBallZero p R` (`1 < p ≤ 2`) -/

section LocalLpBallQuasiconvexity

/-- For `1 < p ≤ 2`, `0 < R`, and every exterior point `x₀ ∉ lpClosedBallZero p R` in
`EuclideanSpace ℝ (Fin n)`, there exist a bounded neighborhood `U` of `x₀` disjoint from
`lpClosedBallZero p R` and a constant `σ > 0` such that the `ℓ_p`-distance function
`normDist (lpSeminorm n p hp1.le) (lpClosedBallZero p R)` is `σ`-strongly quasiconvex on `U`. -/
theorem exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_normDist_lpClosedBallZero
    {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∉ lpClosedBallZero p R) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), ∃ σ : ℝ,
      U ∈ nhds x₀ ∧ Bornology.IsBounded U ∧ U ∩ lpClosedBallZero p R = ∅ ∧
        IsSigmaStronglyQuasiconvexOn U σ
          (normDist (lpSeminorm n p hp1.le) (lpClosedBallZero p R)) := by
  have hx₀_gt : R < lpNorm p x₀ := by
    rwa [mem_lpClosedBallZero_iff, not_le] at hx₀
  let δ : ℝ := lpNorm p x₀ - R
  have hδ_pos : 0 < δ := sub_pos.mpr hx₀_gt
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | lpNorm p (x - x₀) < ε}
  have hx₀U : x₀ ∈ U := by
    change lpNorm p (x₀ - x₀) < ε
    rw [sub_self, lpNorm_zero]
    exact hε_pos
  have hU_nhds : U ∈ nhds x₀ := (isOpen_lpBall hp1.le x₀ ε).mem_nhds hx₀U
  have hU_bdd : Bornology.IsBounded U := isBounded_lpBall hp1.le x₀ ε
  have hU_conv : Convex ℝ U := convex_lpBall hp1.le x₀ ε
  have hU_gt_R : ∀ x ∈ U, R < lpNorm p x := fun x hx ↦ by
    have hx_lt : lpNorm p (x - x₀) < ε := hx
    have htri : lpNorm p x₀ ≤ lpNorm p x + lpNorm p (x - x₀) := by
      have h := lpNorm_add_le hp1.le x (x₀ - x)
      have hneg : lpNorm p (x₀ - x) = lpNorm p (x - x₀) := by
        rw [← neg_sub x x₀, lpNorm_neg]
      rwa [add_sub_cancel, hneg] at h
    dsimp [ε, δ] at hx_lt
    linarith
  have hU_disj : U ∩ lpClosedBallZero p R = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_lpClosedBallZero_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxU, hxle⟩
    linarith [hU_gt_R x hxU]
  obtain ⟨σ, hσ⟩ := exists_isSigmaStronglyQuasiconvexOn_lpNorm_of_isBounded
    hp1 hp2 ⟨x₀, hx₀U⟩ hU_conv hU_bdd
  refine ⟨U, σ, hU_nhds, hU_bdd, hU_disj, hσ.congr_sub_const R fun x hx ↦ ?_⟩
  rw [normDist_lpClosedBallZero_eq_max hp1.le hR.le,
    max_eq_left (sub_nonneg.mpr (hU_gt_R x hx).le)]

end LocalLpBallQuasiconvexity

/-! ### 6. Failure of Local `σ`-Strong Quasiconvexity for `ℓ_1` in `ℝ²` -/

section LOneBallCounterexample

/-- The point `(2, 0)` lies outside the closed unit `ℓ_1`-ball `lpClosedBallZero 1 1` in `ℝ²`. -/
theorem vec2_two_zero_notMem_lpClosedBallZero_one :
    vec2 2 0 ∉ lpClosedBallZero 1 1 := by
  rw [mem_lpClosedBallZero_iff, lpNorm_one_vec2]
  norm_num

/-- Explicit `ℓ_1`-distance formula to `lpClosedBallZero 1 1` in `ℝ²`: for all `u, v : ℝ`,
`normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1) (vec2 u v) = max (|u| + |v| - 1) 0`. -/
theorem normDist_lpClosedBallZero_one_vec2 (u v : ℝ) :
    normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1) (vec2 u v) =
      max (|u| + |v| - 1) 0 := by
  rw [normDist_lpClosedBallZero_eq_max le_rfl zero_le_one, lpNorm_one_vec2]

/-- Every neighborhood `U` of `x₀` in `EuclideanSpace ℝ (Fin n)` contains a closed `ℓ_1`-ball
`lpClosedBall 1 x₀ ρ` of positive radius `ρ > 0`. -/
theorem exists_lpClosedBall_one_subset_of_mem_nhds {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ nhds x₀) :
    ∃ ρ > (0 : ℝ), lpClosedBall 1 x₀ ρ ⊆ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r / 2, half_pos hr_pos, fun y hy ↦ hr_sub ?_⟩
  rw [mem_lpClosedBall_iff] at hy
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : ‖y - x₀‖ ≤ lpNorm 1 (y - x₀) :=
    norm_le_lpNorm le_rfl (by norm_num) (y - x₀)
  linarith

/-- On every neighborhood `U` of `(2, 0)` in `EuclideanSpace ℝ (Fin 2)` and for every `σ : ℝ`,
the `ℓ_1`-distance function to `lpClosedBallZero 1 1` is not `σ`-strongly quasiconvex on `U`. -/
theorem not_isSigmaStronglyQuasiconvexOn_of_nhds_lpClosedBallZero_one
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ nhds (vec2 2 0)) {σ : ℝ} :
    ¬ IsSigmaStronglyQuasiconvexOn U σ
      (normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1)) := by
  intro hstrong
  rw [isSigmaStronglyQuasiconvexOn_iff, isSigmaQuasiconvexOn_iff] at hstrong
  rcases hstrong with ⟨hσ_pos, _, _, _, hqc⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_lpClosedBall_one_subset_of_mem_nhds hU
  let ε : ℝ := min ρ 1 / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact half_pos (lt_min hρ_pos zero_lt_one)
  have hε_le_ρ : ε ≤ ρ := by
    dsimp [ε]
    linarith [min_le_left ρ 1]
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    linarith [min_le_right ρ 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := vec2 2 0
  let x₂ : EuclideanSpace ℝ (Fin 2) := vec2 (2 - ε / 2) (ε / 2)
  have hx₁U : x₁ ∈ U := hρ_sub (by simp [x₁, hρ_pos.le])
  have hx₂U : x₂ ∈ U := by
    refine hρ_sub ?_
    rw [mem_lpClosedBall_iff]
    have hsub : x₂ - vec2 2 0 = vec2 (-(ε / 2)) (ε / 2) := by
      dsimp [x₂]
      rw [vec2_sub]
      congr 1 <;> ring
    rw [hsub, lpNorm_one_vec2, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
    linarith
  have hd1 : normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1) x₁ = 1 := by
    dsimp [x₁]
    rw [normDist_lpClosedBallZero_one_vec2]
    norm_num
  have hd2 : normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1) x₂ = 1 := by
    dsimp [x₂]
    rw [normDist_lpClosedBallZero_one_vec2, abs_of_nonneg (by linarith),
      abs_of_nonneg (by positivity)]
    have h1 : 2 - ε / 2 + ε / 2 - 1 = 1 := by ring
    rw [h1]
    norm_num
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂ = vec2 (2 - ε / 4) (ε / 4) := by
    dsimp [x₁, x₂]
    rw [vec2_smul, vec2_smul, vec2_add]
    congr 1 <;> ring
  have hdm :
      normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1)
        ((1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂) = 1 := by
    rw [hmid_eq, normDist_lpClosedBallZero_one_vec2, abs_of_nonneg (by linarith),
      abs_of_nonneg (by positivity)]
    have h1 : 2 - ε / 4 + ε / 4 - 1 = 1 := by ring
    rw [h1]
    norm_num
  have hdiff_sq : ‖x₁ - x₂‖ ^ 2 = ε ^ 2 / 2 := by
    have hsub : x₁ - x₂ = vec2 (ε / 2) (-(ε / 2)) := by
      dsimp [x₁, x₂]
      rw [vec2_sub]
      congr 1 <;> ring
    rw [hsub, norm_vec2_sq]
    ring
  have hineq := hqc hx₁U hx₂U (lam := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [hdm, hd1, hd2, max_self, hdiff_sq] at hineq
  have hprod_pos : 0 < σ * ε ^ 2 / 16 := by positivity
  linarith

/-- There do not exist a bounded neighborhood `U` of `(2, 0)` in `EuclideanSpace ℝ (Fin 2)`
disjoint from `lpClosedBallZero 1 1` and a constant `σ : ℝ` such that the `ℓ_1`-distance function
to `lpClosedBallZero 1 1` is `σ`-strongly quasiconvex on `U`. -/
theorem not_exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_lpClosedBallZero_one :
    ¬ ∃ U : Set (EuclideanSpace ℝ (Fin 2)), ∃ σ : ℝ,
      U ∈ nhds (vec2 2 0) ∧ Bornology.IsBounded U ∧ U ∩ lpClosedBallZero 1 1 = ∅ ∧
        IsSigmaStronglyQuasiconvexOn U σ
          (normDist (lpSeminorm 2 1 le_rfl) (lpClosedBallZero 1 1)) := by
  rintro ⟨U, σ, hU, _, _, hqc⟩
  exact not_isSigmaStronglyQuasiconvexOn_of_nhds_lpClosedBallZero_one hU hqc

end LOneBallCounterexample

end Papers.arxiv_2605_25614
