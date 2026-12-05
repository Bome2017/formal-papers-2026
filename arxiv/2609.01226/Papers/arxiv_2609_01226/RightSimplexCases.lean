module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Hung Tran, "A Projection Identity for
   Simplices: Sharp Inequalities, Converse Results, and Affine Projections", arXiv:2609.01226
   (v1), https://arxiv.org/abs/2609.01226. Original paper copyright (c) 2026 Quang Hung Tran,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2609_01226.RightSimplex

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Special Parameter Values for Right Simplices

This module formalizes the motivating line-projection inequality (`\eqref{eq:motivating}` in
Section 1) and Section 3.1 ("Special values of `λ`") of Quang Hung Tran, *A Projection Identity
for Simplices: Sharp Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`):
the `λ = 1` vertex-projection case (including `k = 1` and `k = n - 1`), the `λ = 0`
origin-projection case (including Pythagorean complementarity and the `k = 1` direction-cosines
identity), the optimal parameter `λ = k / n`, and the midpoint degeneracy `λ = 1 / 2`.

## Main declarations

* `Papers.«arxiv-2609.01226».rightSimplex_dist_sub_sq_sum`,
  `Papers.«arxiv-2609.01226».rightSimplex_dist_sub_sum_le`,
  `Papers.«arxiv-2609.01226».rightSimplex_dist_sub_sharp`,
  `Papers.«arxiv-2609.01226».rightSimplex_line_dist_sum_le`,
  `Papers.«arxiv-2609.01226».rightSimplex_hyperplane_dist_sum_le`: the `λ = 1` specialization, its
  sharpness, the motivating `k = 1` inequality, and the `k = n - 1` hyperplane bound.
* `Papers.«arxiv-2609.01226».rightSimplex_dist_origin_sq_sum`,
  `Papers.«arxiv-2609.01226».rightSimplex_dist_origin_sum_le`,
  `Papers.«arxiv-2609.01226».rightSimplex_dist_origin_sharp`,
  `Papers.«arxiv-2609.01226».dist_sub_starProjection_sq_add_dist_origin_sq`,
  `Papers.«arxiv-2609.01226».sum_cos_angle_edge_sq_eq_one`: the `λ = 0` specialization, its
  sharpness, the Pythagorean complementarity relation, and the `k = 1` direction-cosines identity.
* `Papers.«arxiv-2609.01226».rightSimplex_coeff_complete_sq`,
  `Papers.«arxiv-2609.01226».rightSimplex_coeff_min_le`,
  `Papers.«arxiv-2609.01226».rightSimplex_optimal_param_inequality`,
  `Papers.«arxiv-2609.01226».rightSimplex_optimal_param_sharp`: minimization at `λ = k / n` and
  universal attainment for every `k`-dimensional subspace when `1 ≤ k < n`.
* `Papers.«arxiv-2609.01226».norm_starProjection_sub_half_unitEdge_sq`,
  `Papers.«arxiv-2609.01226».dist_midpoint_starProjection_eq_half`,
  `Papers.«arxiv-2609.01226».rightSimplex_sum_edge_le`: the `λ = 1 / 2` midpoint identity and
  edge-sum bound.

## Source correspondence

`projection_identity_simplices.tex` (`arXiv:2609.01226v1`):
* Section 1 (`\eqref{eq:motivating}`, lines 84–89) and Section 3.1 (`\label{cor:lambda1}`,
  `\eqref{eq:lambda1}`, lines 301–312) → `rightSimplex_dist_sub_sq_sum`,
  `rightSimplex_dist_sub_sum_le`, `rightSimplex_dist_sub_sharp`, `rightSimplex_line_dist_sum_le`,
  `rightSimplex_hyperplane_dist_sum_le`.
* Section 3.1 (`\label{cor:lambda0}`, `\eqref{eq:lambda0}`, lines 314–327) →
  `rightSimplex_dist_origin_sq_sum`, `rightSimplex_dist_origin_sum_le`,
  `rightSimplex_dist_origin_sharp`, `dist_sub_starProjection_sq_add_dist_origin_sq`,
  `sum_cos_angle_edge_sq_eq_one`.
* Section 3.1 (`\label{cor:optimal}`, lines 329–343) → `rightSimplex_coeff_complete_sq`,
  `rightSimplex_coeff_min_le`, `rightSimplex_optimal_param_inequality`,
  `rightSimplex_optimal_param_sharp`.
* Section 3.1 (`\label{rem:midpoint}`, lines 345–357) → `norm_starProjection_sub_half_unitEdge_sq`,
  `dist_midpoint_starProjection_eq_half`, `rightSimplex_sum_edge_le`.
-/

public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace

private lemma isRightEdgeSystem_smul_of_orthonormal' {n : ℕ}
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsRightEdgeSystem (fun i ↦ a i • e i) := by
  rw [isRightEdgeSystem_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hei : e i ≠ 0 := fun h0 ↦ by
      have h1 := he.1 i
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    exact smul_ne_zero (ha i).ne' hei
  · change ⟪a i • e i, a j • e j⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, he.inner_eq_zero hij, mul_zero, mul_zero]

private lemma dist_orthotopeOpposite_pos' {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    0 < dist 0 (orthotopeOpposite u) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsq : 0 < dist 0 (orthotopeOpposite u) ^ 2 := by
    rw [dist_orthotopeOpposite_sq_eq_sum_sq hu.pairwise_inner_eq_zero]
    have hterm : 0 < dist 0 (u i₀) ^ 2 := by
      rw [dist_zero_left]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hu.ne_zero i₀))
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist 0 (u j))) (Finset.mem_univ i₀))
  nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin n))) (y := orthotopeOpposite u)]

/-! ### Special Values of `λ` (`λ = 1`, `λ = 0`, `λ = k / n`, `λ = 1 / 2`) -/

section SpecialValues

/-- **The `λ = 1` normalized projection identity**: for a right edge system `u` and a
`k`-dimensional subspace `L`, `∑ i, dist (u_i) (Q u_i) ^ 2 / dist 0 (u_i) ^ 2 = n - k`. -/
theorem rightSimplex_dist_sub_sq_sum {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) :
    ∑ i, dist (u i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 = (n : ℝ) - (k : ℝ) := by
  have h := rightSimplex_dist_sq_div_sum hu hL 1
  simp only [scaledEdgePt_one] at h
  linarith

/-- **The `λ = 1` projection inequality**: for a right edge system `u` and a `k`-dimensional
subspace `L`, `∑ i, dist (u_i) (Q u_i) ≤ √(n - k) * dist 0 P`. -/
theorem rightSimplex_dist_sub_sum_le {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) :
    ∑ i, dist (u i) (L.starProjection (u i)) ≤
      √((n : ℝ) - (k : ℝ)) * dist 0 (orthotopeOpposite u) := by
  have h := rightSimplex_projection_inequality hu hL 1
  simp only [scaledEdgePt_one] at h
  have hcoeff : (n : ℝ) * (1 : ℝ) ^ 2 - 2 * (k : ℝ) * (1 : ℝ) + (k : ℝ) = (n : ℝ) - (k : ℝ) := by
    ring
  rwa [hcoeff] at h

/-- **Sharpness of `√(n - k)`**: for `1 ≤ k < n`, there exist a right edge system `u` in `ℝ^n`
with `0 < dist 0 P` and a `k`-dimensional subspace `L` attaining equality in the `λ = 1`
projection inequality. -/
theorem rightSimplex_dist_sub_sharp {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    ∃ (u : Fin n → EuclideanSpace ℝ (Fin n)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      IsRightEdgeSystem u ∧ Module.finrank ℝ L = k ∧ 0 < dist 0 (orthotopeOpposite u) ∧
      ∑ i, dist (u i) (L.starProjection (u i)) =
        √((n : ℝ) - (k : ℝ)) * dist 0 (orthotopeOpposite u) := by
  obtain ⟨L, a, hL, _, hu, hpos, heq⟩ :=
    rightSimplex_constant_sharp hk_lo hk_hi (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal 1
  have hcoeff : (n : ℝ) * (1 : ℝ) ^ 2 - 2 * (k : ℝ) * (1 : ℝ) + (k : ℝ) = (n : ℝ) - (k : ℝ) := by
    ring
  simp only [scaledEdgePt_one, hcoeff] at heq
  exact ⟨_, L, hu, hL, hpos, heq⟩

/-- **Motivating line-projection inequality (`k = 1`, `λ = 1`)**: for a right edge system `u` and
any line `L` through the origin, `∑ i, dist (u_i) (Q u_i) ≤ √(n - 1) * dist 0 P`. -/
theorem rightSimplex_line_dist_sum_le {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = 1) :
    ∑ i, dist (u i) (L.starProjection (u i)) ≤
      √((n : ℝ) - 1) * dist 0 (orthotopeOpposite u) := by
  have h := rightSimplex_dist_sub_sum_le hu hL
  rwa [Nat.cast_one] at h

/-- **Hyperplane projection inequality (`k = n - 1`, `λ = 1`)**: for a right edge system `u` in
`ℝ^n` and any `(n - 1)`-dimensional subspace `L`,
`∑ i, dist (u_i) (Q u_i) ≤ dist 0 P`. -/
theorem rightSimplex_hyperplane_dist_sum_le {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = n - 1) :
    ∑ i, dist (u i) (L.starProjection (u i)) ≤ dist 0 (orthotopeOpposite u) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [orthotopeOpposite_def]
  · have h := rightSimplex_dist_sub_sum_le hu hL
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hcoeff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      ring
    rwa [hcoeff, Real.sqrt_one, one_mul] at h

/-- **The `λ = 0` normalized projection identity**: for a right edge system `u` and a
`k`-dimensional subspace `L`, `∑ i, dist 0 (Q u_i) ^ 2 / dist 0 (u_i) ^ 2 = k`. -/
theorem rightSimplex_dist_origin_sq_sum {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) :
    ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 = (k : ℝ) := by
  have h := rightSimplex_dist_sq_div_sum hu hL 0
  simp only [scaledEdgePt_zero] at h
  linarith

/-- **The `λ = 0` projection inequality**: for a right edge system `u` and a `k`-dimensional
subspace `L`, `∑ i, dist 0 (Q u_i) ≤ √k * dist 0 P`. -/
theorem rightSimplex_dist_origin_sum_le {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) :
    ∑ i, dist 0 (L.starProjection (u i)) ≤ √(k : ℝ) * dist 0 (orthotopeOpposite u) := by
  have h := rightSimplex_projection_inequality hu hL 0
  simp only [scaledEdgePt_zero] at h
  have hcoeff : (n : ℝ) * (0 : ℝ) ^ 2 - 2 * (k : ℝ) * (0 : ℝ) + (k : ℝ) = (k : ℝ) := by ring
  rwa [hcoeff] at h

/-- **Sharpness of `√k`**: for `1 ≤ k < n`, there exist a right edge system `u` in `ℝ^n` with
`0 < dist 0 P` and a `k`-dimensional subspace `L` attaining equality in the `λ = 0` projection
inequality. -/
theorem rightSimplex_dist_origin_sharp {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    ∃ (u : Fin n → EuclideanSpace ℝ (Fin n)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      IsRightEdgeSystem u ∧ Module.finrank ℝ L = k ∧ 0 < dist 0 (orthotopeOpposite u) ∧
      ∑ i, dist 0 (L.starProjection (u i)) = √(k : ℝ) * dist 0 (orthotopeOpposite u) := by
  obtain ⟨L, a, hL, _, hu, hpos, heq⟩ :=
    rightSimplex_constant_sharp hk_lo hk_hi (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal 0
  have hcoeff : (n : ℝ) * (0 : ℝ) ^ 2 - 2 * (k : ℝ) * (0 : ℝ) + (k : ℝ) = (k : ℝ) := by ring
  simp only [scaledEdgePt_zero, hcoeff] at heq
  exact ⟨_, L, hu, hL, hpos, heq⟩

/-- **Complementary Pythagorean identity for orthogonal projection**:
`dist (u_i) (Q u_i) ^ 2 + dist 0 (Q u_i) ^ 2 = dist 0 (u_i) ^ 2`. -/
theorem dist_sub_starProjection_sq_add_dist_origin_sq {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) :
    dist (u i) (L.starProjection (u i)) ^ 2 + dist 0 (L.starProjection (u i)) ^ 2 =
      dist 0 (u i) ^ 2 := by
  rw [dist_eq_norm, dist_zero_left, dist_zero_left]
  have horth : ⟪u i - L.starProjection (u i), L.starProjection (u i)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal (u i) (L.starProjection (u i))
      (L.starProjection_apply_mem _)
  have hsum : (u i - L.starProjection (u i)) + L.starProjection (u i) = u i := sub_add_cancel _ _
  conv_rhs => rw [← hsum, norm_add_sq_real, horth]
  ring

/-- **Direction-cosines identity (`k = 1`, `λ = 0`)**: for a right edge system `u` and any nonzero
direction vector `w`, the squared cosines of the angles `α_i = angle (u_i) w` satisfy
`∑ i, cos(α_i) ^ 2 = 1`. -/
theorem sum_cos_angle_edge_sq_eq_one {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ∑ i, Real.cos (InnerProductGeometry.angle (u i) w) ^ 2 = 1 := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ w
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hw
  have hline := rightSimplex_dist_origin_sq_sum hu hL
  rw [Nat.cast_one] at hline
  rw [← hline]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : L.starProjection (u i) = (⟪w, u i⟫_ℝ / ‖w‖ ^ 2) • w := by
    rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
  have hcos : Real.cos (InnerProductGeometry.angle (u i) w) =
      ⟪u i, w⟫_ℝ / (‖u i‖ * ‖w‖) := by
    have hnorm : ‖u i‖ * ‖w‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr (hu.ne_zero i))
      (norm_ne_zero_iff.mpr hw)
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (u i) w, mul_div_cancel_right₀ _ hnorm]
  rw [dist_zero_left, dist_zero_left, hproj, hcos, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    div_pow, real_inner_comm w (u i)]
  have hnorm_w : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hnorm_u : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr (hu.ne_zero i)
  field_simp [hnorm_w, hnorm_u]

/-- **Completing the square on the projection polynomial**: for `n ≠ 0`,
`n λ^2 - 2 k λ + k = n (λ - k / n)^2 + k (n - k) / n`. -/
theorem rightSimplex_coeff_complete_sq {n : ℕ} (k : ℕ) (hn : n ≠ 0) (lam : ℝ) :
    (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) =
      (n : ℝ) * (lam - (k : ℝ) / (n : ℝ)) ^ 2 + (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']
  ring

/-- **Minimum of the projection polynomial**: for `1 ≤ n` and every `λ : ℝ`,
`k (n - k) / n ≤ n λ^2 - 2 k λ + k`. -/
theorem rightSimplex_coeff_min_le {n : ℕ} (k : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ≤
      (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  rw [rightSimplex_coeff_complete_sq k (Nat.ne_of_gt hn) lam]
  have hsq : 0 ≤ (n : ℝ) * (lam - (k : ℝ) / (n : ℝ)) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  linarith

/-- **Optimal-parameter projection inequality (`λ = k / n`)**: for `1 ≤ n`, a right edge system
`u`, and a `k`-dimensional subspace `L`,
`∑ i, dist ((k / n) u_i) (Q u_i) ≤ √(k (n - k) / n) * dist 0 P`. -/
theorem rightSimplex_optimal_param_inequality {n k : ℕ} (hn : 1 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k) :
    ∑ i, dist (scaledEdgePt u ((k : ℝ) / (n : ℝ)) i) (L.starProjection (u i)) ≤
      √((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) * dist 0 (orthotopeOpposite u) := by
  have h := rightSimplex_projection_inequality hu hL ((k : ℝ) / (n : ℝ))
  have hcomp := rightSimplex_coeff_complete_sq k (Nat.ne_of_gt hn) ((k : ℝ) / (n : ℝ))
  rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hcomp
  rwa [hcomp] at h

/-- **Universal sharpness at `λ = k / n`**: when `1 ≤ k < n`, for any orthonormal edge directions
`e` and **every** `k`-dimensional subspace `L`, positive edge lengths exist with `0 < dist 0 P`
attaining equality at `λ = k / n`. -/
theorem rightSimplex_optimal_param_sharp {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ IsRightEdgeSystem (fun i ↦ a i • e i) ∧
      0 < dist 0 (orthotopeOpposite (fun j ↦ a j • e j)) ∧
      ∑ i, dist (scaledEdgePt (fun j ↦ a j • e j) ((k : ℝ) / (n : ℝ)) i)
          (L.starProjection (a i • e i)) =
        √((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) *
          dist 0 (orthotopeOpposite (fun j ↦ a j • e j)) := by
  have hn : 1 ≤ n := hk_lo.trans hk_hi.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkn_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_hi
  have hlam0 : (k : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero hk_pos.ne' hn_pos.ne'
  have hlam1 : (k : ℝ) / (n : ℝ) ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hn_pos.ne'] at h1
    exact hkn_lt.ne h1
  obtain ⟨a, ha, hu, heq⟩ :=
    rightSimplex_exists_lengths_eq_of_ne hk_lo hk_hi he hL hlam0 hlam1
  have hcomp := rightSimplex_coeff_complete_sq k (Nat.ne_of_gt hn) ((k : ℝ) / (n : ℝ))
  rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hcomp
  rw [hcomp] at heq
  exact ⟨a, ha, hu, dist_orthotopeOpposite_pos' hn hu, heq⟩

/-- **Midpoint operator norm identity (`λ = 1 / 2`)**: for any nonzero vector `u_i` and any
subspace `L`, `‖Q e_i - (1 / 2) e_i‖ ^ 2 = 1 / 4`. -/
theorem norm_starProjection_sub_half_unitEdge_sq {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} {i : Fin n} (hui : u i ≠ 0)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ‖L.starProjection (unitEdge u i) - (1 / 2 : ℝ) • unitEdge u i‖ ^ 2 = 1 / 4 := by
  let e := unitEdge u i
  have hnorm : ‖e‖ = 1 := norm_unitEdge hui
  have hid : L.starProjection (L.starProjection e) = L.starProjection e :=
    Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem e)
  have hinn_eq : ⟪L.starProjection e, e⟫_ℝ = ‖L.starProjection e‖ ^ 2 := by
    calc
      ⟪L.starProjection e, e⟫_ℝ
          = ⟪L.starProjection (L.starProjection e), e⟫_ℝ := by rw [hid]
      _ = ⟪L.starProjection e, L.starProjection e⟫_ℝ := L.inner_starProjection_left_eq_right _ _
      _ = ‖L.starProjection e‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hinn : ⟪L.starProjection e, (1 / 2 : ℝ) • e⟫_ℝ = (1 / 2 : ℝ) * ‖L.starProjection e‖ ^ 2 := by
    rw [real_inner_smul_right, hinn_eq]
  rw [norm_sub_sq_real, hinn, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm, mul_one]
  ring

/-- **Midpoint distance identity (`λ = 1 / 2`)**: for any edge vector `u_i` and any subspace `L`,
the distance from the midpoint `(1 / 2) u_i` to `Q u_i` equals `dist 0 (u_i) / 2`. -/
theorem dist_midpoint_starProjection_eq_half {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) :
    dist (scaledEdgePt u (1 / 2) i) (L.starProjection (u i)) = dist 0 (u i) / 2 := by
  by_cases hui : u i = 0
  · simp [scaledEdgePt_def, hui]
  · have hproj : L.starProjection (u i) = ‖u i‖ • L.starProjection (unitEdge u i) := by
      conv_lhs => rw [← smul_unitEdge hui]
      exact map_smul L.starProjection ‖u i‖ (unitEdge u i)
    have hscaled : scaledEdgePt u (1 / 2) i = ‖u i‖ • ((1 / 2 : ℝ) • unitEdge u i) := by
      rw [scaledEdgePt_def]
      conv_lhs => rw [← smul_unitEdge hui]
      rw [smul_comm]
    have hdiff : scaledEdgePt u (1 / 2) i - L.starProjection (u i) =
        ‖u i‖ • ((1 / 2 : ℝ) • unitEdge u i - L.starProjection (unitEdge u i)) := by
      rw [hscaled, hproj, ← smul_sub]
    have hsq : ‖L.starProjection (unitEdge u i) - (1 / 2 : ℝ) • unitEdge u i‖ = 1 / 2 := by
      have hsq4 := norm_starProjection_sub_half_unitEdge_sq hui L
      have hnonneg : 0 ≤ ‖L.starProjection (unitEdge u i) - (1 / 2 : ℝ) • unitEdge u i‖ :=
        norm_nonneg _
      nlinarith
    rw [dist_eq_norm, dist_zero_left, hdiff, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      norm_sub_rev, hsq]
    ring

/-- **Right-simplex edge sum bound**: for a right edge system `u` with opposite orthotope vertex
`P = ∑ i, u_i`, `∑ i, dist 0 (u_i) ≤ √n * dist 0 P`. -/
theorem rightSimplex_sum_edge_le {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) :
    ∑ i, dist 0 (u i) ≤ √(n : ℝ) * dist 0 (orthotopeOpposite u) := by
  have h := rightSimplex_projection_inequality hu
    (finrank_bot ℝ (EuclideanSpace ℝ (Fin n))) (1 / 2 : ℝ)
  have hcoeff : (n : ℝ) * (1 / 2 : ℝ) ^ 2 - 2 * ((0 : ℕ) : ℝ) * (1 / 2 : ℝ) + ((0 : ℕ) : ℝ) =
      (n : ℝ) / 4 := by
    simp
    ring
  rw [hcoeff, Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h
  simp_rw [dist_midpoint_starProjection_eq_half u ⊥, ← Finset.sum_div] at h
  linarith

end SpecialValues

end Papers.arxiv_2609_01226

end
