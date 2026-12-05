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

public import Mathlib.Geometry.Euclidean.Altitude
public import Papers.arxiv_2609_01226.MasterIdentity

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Affine Projection Subspaces, General Affine Identity, and Right-Simplex Altitude

This module formalizes the affine projection setup, general affine master identity, and
opposite-facet altitude lemma of Section 6 ("Affine projection subspaces") of Quang Hung Tran,
*A Projection Identity for Simplices: Sharp Inequalities, Converse Results, and Affine Projections*
(`arXiv:2609.01226v1`). Specialization to right simplices, sharp lower bounds, and equality
characterizations appear in `Papers.«arxiv-2609.01226».AffineProjectionBounds`.

## Main declarations

* `Papers.«arxiv-2609.01226».affineStarProjection`,
  `Papers.«arxiv-2609.01226».affineOriginFoot`,
  `Papers.«arxiv-2609.01226».affineOriginDist`: orthogonal projection onto a nonempty affine
  subspace `L'`, perpendicular foot from `0` onto `L'`, and distance `dist(0, L')`.
* `Papers.«arxiv-2609.01226».reciprocalEdgeSum`, `Papers.«arxiv-2609.01226».simplexAltitude`:
  the reciprocal-squared edge sum `z = ∑ i, (dist 0 (u i) ^ 2)⁻¹ • u i` and the altitude `h` from
  `0` to `affineSpan ℝ (Set.range u)`, connected to `Affine.Simplex.height`.
* `Papers.«arxiv-2609.01226».affine_master_projection_identity`: the affine master projection
  identity for arbitrary nonzero edge vectors.
* `Papers.«arxiv-2609.01226».inner_reciprocalEdgeSum_edge`,
  `Papers.«arxiv-2609.01226».coe_affineSpan_range_eq_hyperplane`,
  `Papers.«arxiv-2609.01226».norm_reciprocalEdgeSum_sq_eq_sum_inv_sq`,
  `Papers.«arxiv-2609.01226».norm_reciprocalEdgeSum_eq_inv_simplexAltitude`,
  `Papers.«arxiv-2609.01226».sum_inv_edge_sq_eq_inv_simplexAltitude_sq`: opposite-facet normal and
  reciprocal-square altitude relations for right edge systems.

## Source correspondence

`projection_identity_simplices.tex` (Section 6, `\label{sec:affine}`,
`arXiv:2609.01226v1`):
* Standing affine setup (lines 649–666) and altitude notation (lines 694–695) →
  `affineStarProjection`, `affineOriginFoot`, `affineOriginDist`, `reciprocalEdgeSum`,
  `simplexAltitude`, `affineStarProjection_eq_add_starProjection`, `affineStarProjection_mem`,
  `sub_affineStarProjection_mem_direction_orthogonal`, `eq_affineStarProjection_iff`,
  `dist_affineStarProjection_eq_infDist`, `affineOriginFoot_eq_sub_starProjection`,
  `affineStarProjection_eq_starProjection_add_affineOriginFoot`,
  `norm_affineOriginFoot_eq_affineOriginDist`, `simplexAltitude_eq_originSimplex_height`,
  `simplexAltitude_pos`.
* `\label{lem:affinegeneral}` (`\eqref{eq:affinegeneral}`, lines 668–692) →
  `affine_master_projection_identity`.
* `\label{lem:altitude}` (lines 697–716) → `inner_reciprocalEdgeSum_edge`,
  `coe_affineSpan_range_eq_hyperplane`, `norm_reciprocalEdgeSum_sq_eq_sum_inv_sq`,
  `norm_reciprocalEdgeSum_eq_inv_simplexAltitude`, `sum_inv_edge_sq_eq_inv_simplexAltitude_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset AffineSubspace
open scoped InnerProductSpace

/-! ### Affine Projection Carriers and Simplex Altitude -/

section AffineCarriers

/-- The orthogonal projection of a point `x ∈ ℝ^n` onto a nonempty affine subspace `L'`, defined as
the midpoint of `x` and its affine reflection `reflection L' x`. -/
noncomputable def affineStarProjection {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  midpoint ℝ x (EuclideanGeometry.reflection L' x)

/-- Unfolding identity for `affineStarProjection`. -/
theorem affineStarProjection_def {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (x : EuclideanSpace ℝ (Fin n)) :
    affineStarProjection L' x = midpoint ℝ x (EuclideanGeometry.reflection L' x) :=
  rfl

/-- For any reference point `p₀ ∈ L'`, the affine orthogonal projection `affineStarProjection L' x`
equals `p₀ + L'.direction.starProjection (x - p₀)`. -/
theorem affineStarProjection_eq_add_starProjection {n : ℕ}
    {L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty L']
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ L') (x : EuclideanSpace ℝ (Fin n)) :
    affineStarProjection L' x = p₀ + L'.direction.starProjection (x - p₀) := by
  rw [affineStarProjection_def, EuclideanGeometry.reflection_apply_of_mem L' x hp₀, vsub_eq_sub,
    vadd_eq_add, Submodule.reflection_apply, midpoint_eq_smul_add, invOf_eq_inv]
  have h : x + (2 • L'.direction.starProjection (x - p₀) - (x - p₀) + p₀) =
      (2 : ℝ) • (p₀ + L'.direction.starProjection (x - p₀)) := by
    rw [two_smul, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- The affine orthogonal projection `affineStarProjection L' x` lies in `L'`. -/
@[simp]
theorem affineStarProjection_mem {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (x : EuclideanSpace ℝ (Fin n)) :
    affineStarProjection L' x ∈ L' := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty L'›
  rw [affineStarProjection_eq_add_starProjection hp₀ x, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (L'.direction.starProjection_apply_mem _) hp₀

/-- The residual vector `x - affineStarProjection L' x` is orthogonal to `L'.direction`. -/
theorem sub_affineStarProjection_mem_direction_orthogonal {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (x : EuclideanSpace ℝ (Fin n)) :
    x - affineStarProjection L' x ∈ L'.directionᗮ := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty L'›
  rw [affineStarProjection_eq_add_starProjection hp₀ x]
  have hsub : x - (p₀ + L'.direction.starProjection (x - p₀)) =
      (x - p₀) - L'.direction.starProjection (x - p₀) := by abel
  rw [hsub]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- A point `q` equals `affineStarProjection L' x` if and only if `q ∈ L'` and `x - q` is
orthogonal to `L'.direction`. -/
theorem eq_affineStarProjection_iff {n : ℕ}
    {L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty L']
    {x q : EuclideanSpace ℝ (Fin n)} :
    q = affineStarProjection L' x ↔ q ∈ L' ∧ x - q ∈ L'.directionᗮ := by
  constructor
  · rintro rfl
    exact ⟨affineStarProjection_mem L' x, sub_affineStarProjection_mem_direction_orthogonal L' x⟩
  · rintro ⟨hq_mem, hq_orth⟩
    have hdir : q - affineStarProjection L' x ∈ L'.direction :=
      AffineSubspace.vsub_mem_direction hq_mem (affineStarProjection_mem L' x)
    have horth : q - affineStarProjection L' x ∈ L'.directionᗮ := by
      have heq : q - affineStarProjection L' x = (x - affineStarProjection L' x) - (x - q) := by
        abel
      rw [heq]
      exact L'.directionᗮ.sub_mem (sub_affineStarProjection_mem_direction_orthogonal L' x) hq_orth
    have h0 : ⟪q - affineStarProjection L' x, q - affineStarProjection L' x⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hdir horth
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- The distance from `x` to `affineStarProjection L' x` equals `Metric.infDist x L'`. -/
theorem dist_affineStarProjection_eq_infDist {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (x : EuclideanSpace ℝ (Fin n)) :
    dist x (affineStarProjection L' x) =
      Metric.infDist x (L' : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty L'›
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (affineStarProjection_mem L' x))
  rw [Metric.le_infDist ⟨p₀, hp₀⟩]
  intro y hy
  refine le_of_sq_le_sq ?_ dist_nonneg
  have hdir : affineStarProjection L' x - y ∈ L'.direction :=
    AffineSubspace.vsub_mem_direction (affineStarProjection_mem L' x) hy
  have horth : x - affineStarProjection L' x ∈ L'.directionᗮ :=
    sub_affineStarProjection_mem_direction_orthogonal L' x
  have hinner : ⟪affineStarProjection L' x - y, x - affineStarProjection L' x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hdir horth
  have hsplit : x - y = (affineStarProjection L' x - y) + (x - affineStarProjection L' x) := by
    abel
  rw [dist_eq_norm, dist_eq_norm, hsplit, norm_add_sq_real, hinner]
  nlinarith [sq_nonneg ‖affineStarProjection L' x - y‖]

/-- The foot of the perpendicular from the origin `S = 0` to a nonempty affine subspace `L'` of
`ℝ^n`, coinciding with the position vector `q` from `0` to that foot. -/
noncomputable def affineOriginFoot {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    EuclideanSpace ℝ (Fin n) :=
  affineStarProjection L' 0

/-- Unfolding identity for `affineOriginFoot`. -/
theorem affineOriginFoot_def {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    affineOriginFoot L' = affineStarProjection L' 0 :=
  rfl

/-- The perpendicular foot `affineOriginFoot L'` lies in `L'`. -/
@[simp]
theorem affineOriginFoot_mem {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    affineOriginFoot L' ∈ L' :=
  affineStarProjection_mem L' 0

/-- The perpendicular foot vector `affineOriginFoot L'` is orthogonal to `L'.direction`. -/
theorem affineOriginFoot_mem_direction_orthogonal {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    affineOriginFoot L' ∈ L'.directionᗮ := by
  have h := sub_affineStarProjection_mem_direction_orthogonal L' 0
  rw [zero_sub, Submodule.neg_mem_iff] at h
  exact h

/-- For any point `p ∈ L'`, the perpendicular foot from the origin decomposes as
`p - L'.direction.starProjection p`. -/
theorem affineOriginFoot_eq_sub_starProjection {n : ℕ}
    {L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty L']
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ L') :
    affineOriginFoot L' = p - L'.direction.starProjection p := by
  rw [affineOriginFoot_def, affineStarProjection_eq_add_starProjection hp 0, zero_sub, map_neg,
    sub_eq_add_neg]

/-- Decomposition of the affine orthogonal projection onto `L'` into the linear orthogonal
projection onto `L'.direction` plus `affineOriginFoot L'`. -/
theorem affineStarProjection_eq_starProjection_add_affineOriginFoot {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (x : EuclideanSpace ℝ (Fin n)) :
    affineStarProjection L' x = L'.direction.starProjection x + affineOriginFoot L' := by
  have hmem : affineOriginFoot L' ∈ L' := affineOriginFoot_mem L'
  have hzero : L'.direction.starProjection (affineOriginFoot L') = 0 := by
    change affineOriginFoot L' ∈ LinearMap.ker L'.direction.starProjection.toLinearMap
    rw [L'.direction.ker_starProjection]
    exact affineOriginFoot_mem_direction_orthogonal L'
  rw [affineStarProjection_eq_add_starProjection hmem x, map_sub, hzero, sub_zero, add_comm]

/-- The Euclidean distance `dist(0, L')` from the origin to an affine subspace `L'`. -/
noncomputable def affineOriginDist {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (L' : Set (EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `affineOriginDist`. -/
theorem affineOriginDist_def {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    affineOriginDist L' =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (L' : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- The distance `affineOriginDist L'` from the origin to `L'` is nonnegative. -/
theorem affineOriginDist_nonneg {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ affineOriginDist L' :=
  Metric.infDist_nonneg

/-- For a nonempty affine subspace `L'`, the norm of `affineOriginFoot L'` equals
`affineOriginDist L'`. -/
theorem norm_affineOriginFoot_eq_affineOriginDist {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    ‖affineOriginFoot L'‖ = affineOriginDist L' := by
  rw [affineOriginFoot_def, affineOriginDist_def, ← dist_zero_left,
    dist_affineStarProjection_eq_infDist]

/-- The perpendicular foot from `0` to `L'` equals `0` if and only if `0 ∈ L'`. -/
theorem affineOriginFoot_eq_zero_iff {n : ℕ}
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    affineOriginFoot L' = 0 ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ L' := by
  rw [affineOriginFoot_def, eq_comm, eq_affineStarProjection_iff, sub_zero]
  exact and_iff_left L'.directionᗮ.zero_mem

/-- The reciprocal-squared edge vector sum `z = ∑ i, (dist 0 (u i) ^ 2)⁻¹ • u i`. -/
noncomputable def reciprocalEdgeSum {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i, (dist 0 (u i) ^ 2)⁻¹ • u i

/-- Unfolding identity for `reciprocalEdgeSum`. -/
theorem reciprocalEdgeSum_def {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    reciprocalEdgeSum u = ∑ i, (dist 0 (u i) ^ 2)⁻¹ • u i :=
  rfl

/-- The altitude `h` from the origin `S = 0` to the affine span of the opposite facet vertices
`u 0, ..., u (n - 1)`. -/
noncomputable def simplexAltitude {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
    (affineSpan ℝ (Set.range u) : Set (EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `simplexAltitude`. -/
theorem simplexAltitude_def {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    simplexAltitude u =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (affineSpan ℝ (Set.range u) : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- For a linearly independent family `u` in `ℝ^n` with `n ≠ 0`, `simplexAltitude u` coincides with
the height `(originSimplex u hu).height 0` of `originSimplex u hu` from vertex `0`. -/
theorem simplexAltitude_eq_originSimplex_height {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) :
    simplexAltitude u = (originSimplex u hu).height 0 := by
  let s := originSimplex u hu
  have himg : s.points '' {(0 : Fin (n + 1))}ᶜ = Set.range u := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      cases j using Fin.cases with
      | zero => exact (hj (Set.mem_singleton 0)).elim
      | succ i => exact ⟨i, originSimplex_points_succ u hu i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.succ, Fin.succ_ne_zero i, originSimplex_points_succ u hu i⟩
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := affineSpan ℝ (Set.range u)
  have : Nonempty H := ⟨⟨u ⟨0, NeZero.pos n⟩, mem_affineSpan ℝ ⟨⟨0, NeZero.pos n⟩, rfl⟩⟩⟩
  have hmem : s.altitudeFoot 0 ∈ H := by
    have hm := s.altitudeFoot_mem_affineSpan_image_compl 0
    rwa [himg] at hm
  have horth : (0 : EuclideanSpace ℝ (Fin n)) - s.altitudeFoot 0 ∈ H.directionᗮ := by
    have ha := ((s.affineSpan_pair_eq_altitude_iff 0 (s.altitudeFoot 0)).mp
      (s.affineSpan_pair_altitudeFoot_eq_altitude 0)).2.2
    rw [himg, originSimplex_points_zero, vsub_eq_sub] at ha
    have hneg : (0 : EuclideanSpace ℝ (Fin n)) - s.altitudeFoot 0 = -(s.altitudeFoot 0 - 0) := by
      abel
    rw [hneg, Submodule.neg_mem_iff]
    exact ha
  have hfoot : s.altitudeFoot 0 = affineStarProjection H 0 :=
    eq_affineStarProjection_iff.mpr ⟨hmem, horth⟩
  rw [Affine.Simplex.height, originSimplex_points_zero, hfoot,
    dist_affineStarProjection_eq_infDist, simplexAltitude_def]

/-- For a linearly independent family `u` in `ℝ^n` with `n ≠ 0`, `simplexAltitude u` is strictly
positive. -/
theorem simplexAltitude_pos {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) :
    0 < simplexAltitude u := by
  rw [simplexAltitude_eq_originSimplex_height hu]
  exact Affine.Simplex.height_pos (originSimplex u hu) 0

end AffineCarriers

/-! ### General Affine Master Projection Identity -/

section AffineMasterIdentity

/-- **Affine master projection identity**: for arbitrary nonzero vectors `u_1, ..., u_n ∈ ℝ^n`, any
nonempty affine subspace `L'`, and any real parameter `λ`, the normalized sum of squared distances
from `λ u_i` to the orthogonal projection of `u_i` onto `L'` equals the linear master projection
sum onto `L'.direction` plus the two affine correction terms `-2 λ ⟪z, q⟫` and
`d^2 ∑ i, 1 / dist 0 (u_i)^2`. -/
theorem affine_master_projection_identity {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * subspaceProjTrace u L'.direction -
        2 * lam * ⟪reciprocalEdgeSum u, affineOriginFoot L'⟫_ℝ +
        affineOriginDist L' ^ 2 * ∑ i, 1 / dist 0 (u i) ^ 2 := by
  let Q := L'.direction.starProjection
  let q := affineOriginFoot L'
  have hq_orth : q ∈ L'.directionᗮ := affineOriginFoot_mem_direction_orthogonal L'
  have hq_norm : ‖q‖ ^ 2 = affineOriginDist L' ^ 2 := by
    rw [norm_affineOriginFoot_eq_affineOriginDist]
  have hterm : ∀ i,
      dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
        dist (scaledEdgePt u lam i) (Q (u i)) ^ 2 / dist 0 (u i) ^ 2 -
          2 * lam * ⟪(dist 0 (u i) ^ 2)⁻¹ • u i, q⟫_ℝ +
          affineOriginDist L' ^ 2 * (1 / dist 0 (u i) ^ 2) := by
    intro i
    have horth_i : ⟪Q (u i), q⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (L'.direction.starProjection_apply_mem (u i)) hq_orth
    have hvec : scaledEdgePt u lam i - affineStarProjection L' (u i) =
        (scaledEdgePt u lam i - Q (u i)) - q := by
      rw [affineStarProjection_eq_starProjection_add_affineOriginFoot, sub_add_eq_sub_sub]
    have hinn : ⟪scaledEdgePt u lam i - Q (u i), q⟫_ℝ = lam * ⟪u i, q⟫_ℝ := by
      rw [scaledEdgePt_def, inner_sub_left, real_inner_smul_left, horth_i, sub_zero]
    have hdist_sq : dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 =
        dist (scaledEdgePt u lam i) (Q (u i)) ^ 2 - 2 * lam * ⟪u i, q⟫_ℝ +
          affineOriginDist L' ^ 2 := by
      rw [dist_eq_norm, hvec, norm_sub_sq_real, hinn, hq_norm, ← dist_eq_norm]
      ring
    rw [hdist_sq, real_inner_smul_left]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    ← reciprocalEdgeSum_def]
  rw [sum_dist_scaledEdgePt_starProjection_sq_div_sq hu L'.direction lam]

end AffineMasterIdentity

/-! ### Opposite-Facet Normal and Reciprocal-Square Altitude Formula -/

section RightSimplexAltitude

/-- For a right edge system `u`, the reciprocal-squared edge sum `reciprocalEdgeSum u` has inner
product `1` with every edge vector `u j`. -/
theorem inner_reciprocalEdgeSum_edge {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) (j : Fin n) :
    ⟪reciprocalEdgeSum u, u j⟫_ℝ = 1 := by
  rw [reciprocalEdgeSum_def, sum_inner, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, dist_zero_left,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu.ne_zero j)))]
  · intro i _ hij
    rw [real_inner_smul_left, hu.pairwise_inner_eq_zero hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For a right edge system `u`, the squared norm of `reciprocalEdgeSum u` equals the sum of
reciprocal squared edge lengths `∑ i, 1 / dist 0 (u i) ^ 2`. -/
theorem norm_reciprocalEdgeSum_sq_eq_sum_inv_sq {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    ‖reciprocalEdgeSum u‖ ^ 2 = ∑ i, 1 / dist 0 (u i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    ⟪reciprocalEdgeSum u, reciprocalEdgeSum u⟫_ℝ
        = ⟪reciprocalEdgeSum u, ∑ i, (dist 0 (u i) ^ 2)⁻¹ • u i⟫_ℝ := by
            rw [← reciprocalEdgeSum_def]
    _ = ∑ i, (dist 0 (u i) ^ 2)⁻¹ * ⟪reciprocalEdgeSum u, u i⟫_ℝ := by
            simp only [inner_sum, real_inner_smul_right]
    _ = ∑ i, 1 / dist 0 (u i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_reciprocalEdgeSum_edge hu i, mul_one, one_div]

/-- For a right edge system in `ℝ^n` with `n ≠ 0`, `reciprocalEdgeSum u` is nonzero. -/
theorem reciprocalEdgeSum_ne_zero {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    reciprocalEdgeSum u ≠ 0 := by
  intro hz
  have h1 := inner_reciprocalEdgeSum_edge hu ⟨0, NeZero.pos n⟩
  rw [hz, inner_zero_left] at h1
  exact zero_ne_one h1

private lemma inner_reciprocalEdgeSum_direction_eq_zero {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (affineSpan ℝ (Set.range u)).direction) :
    ⟪reciprocalEdgeSum u, v⟫_ℝ = 0 := by
  rw [direction_affineSpan] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, inner_sub_right, inner_reciprocalEdgeSum_edge hu i,
      inner_reciprocalEdgeSum_edge hu j, sub_self]
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [real_inner_smul_right, hx, mul_zero]

/-- For a right edge system `u` in `ℝ^n` with `n ≠ 0`, the affine span of the opposite facet
vertices `Set.range u` is the hyperplane `{x | ⟪reciprocalEdgeSum u, x⟫_ℝ = 1}`. -/
theorem coe_affineSpan_range_eq_hyperplane {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    (affineSpan ℝ (Set.range u) : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ⟪reciprocalEdgeSum u, x⟫_ℝ = 1} := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hi₀_mem : u i₀ ∈ affineSpan ℝ (Set.range u) := mem_affineSpan ℝ ⟨i₀, rfl⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hsub : x - u i₀ ∈ (affineSpan ℝ (Set.range u)).direction :=
      vsub_mem_direction hx hi₀_mem
    have h0 : ⟪reciprocalEdgeSum u, x - u i₀⟫_ℝ = 0 :=
      inner_reciprocalEdgeSum_direction_eq_zero hu hsub
    rw [inner_sub_right, inner_reciprocalEdgeSum_edge hu i₀, sub_eq_zero] at h0
    exact h0
  · intro hx1
    let c : Fin n → ℝ := hu.basis.repr x
    have hx_sum : x = ∑ i, c i • u i := by
      have hb := hu.basis.sum_repr x
      rw [hu.coe_basis] at hb
      exact hb.symm
    have hc_sum : ∑ i, c i = 1 := by
      have h1 : ⟪reciprocalEdgeSum u, x⟫_ℝ = ∑ i, c i := by
        rw [hx_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, inner_reciprocalEdgeSum_edge hu i, mul_one]
      exact h1.symm.trans hx1
    have hdiff_mem : x -ᵥ u i₀ ∈ (affineSpan ℝ (Set.range u)).direction := by
      have hdiff_eq : x -ᵥ u i₀ = ∑ i, c i • (u i -ᵥ u i₀) := by
        simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum,
          one_smul, ← hx_sum]
      rw [hdiff_eq, direction_affineSpan]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨i₀, rfl⟩)
    simpa [vsub_vadd] using vadd_mem_of_mem_direction hdiff_mem hi₀_mem

/-- For a right edge system `u` in `ℝ^n` with `n ≠ 0`, the norm of `reciprocalEdgeSum u` equals the
reciprocal of the altitude `1 / simplexAltitude u`. -/
theorem norm_reciprocalEdgeSum_eq_inv_simplexAltitude {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    ‖reciprocalEdgeSum u‖ = 1 / simplexAltitude u := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := affineSpan ℝ (Set.range u)
  let z := reciprocalEdgeSum u
  have hz_ne : z ≠ 0 := reciprocalEdgeSum_ne_zero hu
  have hz_norm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
  have : Nonempty H :=
    ⟨⟨u ⟨0, NeZero.pos n⟩, mem_affineSpan ℝ ⟨⟨0, NeZero.pos n⟩, rfl⟩⟩⟩
  let f : EuclideanSpace ℝ (Fin n) := (‖z‖ ^ 2)⁻¹ • z
  have hf_mem : f ∈ H := by
    have hmem : f ∈ (H : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [coe_affineSpan_range_eq_hyperplane hu, Set.mem_ofPred_eq]
      dsimp only [f]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        inv_mul_cancel₀ (pow_ne_zero 2 hz_norm_ne)]
    exact hmem
  have hf_orth : (0 : EuclideanSpace ℝ (Fin n)) - f ∈ H.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hvz : ⟪z, v⟫_ℝ = 0 := inner_reciprocalEdgeSum_direction_eq_zero hu hv
    rw [zero_sub, inner_neg_right]
    dsimp only [f]
    rw [real_inner_smul_right, real_inner_comm z v, hvz, mul_zero, neg_zero]
  have hproj : affineStarProjection H 0 = f :=
    (eq_affineStarProjection_iff.mpr ⟨hf_mem, hf_orth⟩).symm
  have halt : simplexAltitude u = ‖z‖⁻¹ := by
    rw [simplexAltitude_def, ← dist_affineStarProjection_eq_infDist H 0, hproj, dist_zero_left]
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖)), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hz_norm_ne, mul_one]
  rw [halt, one_div, inv_inv]

/-- **Reciprocal-square altitude formula for right simplices**: for a right edge system `u` in
`ℝ^n` with `n ≠ 0`, `∑ i, 1 / dist 0 (u i) ^ 2 = 1 / simplexAltitude u ^ 2`. -/
theorem sum_inv_edge_sq_eq_inv_simplexAltitude_sq {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    ∑ i, 1 / dist 0 (u i) ^ 2 = 1 / simplexAltitude u ^ 2 := by
  rw [← norm_reciprocalEdgeSum_sq_eq_sum_inv_sq hu,
    norm_reciprocalEdgeSum_eq_inv_simplexAltitude hu, div_pow, one_pow]

end RightSimplexAltitude

end Papers.arxiv_2609_01226

end
