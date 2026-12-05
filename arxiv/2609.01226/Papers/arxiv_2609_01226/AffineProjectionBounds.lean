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
public import Papers.arxiv_2609_01226.AffineProjection

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Affine Projection Identity and Sharp Lower Bounds for Right Simplices

This module formalizes the right-simplex affine projection theorem, sharp lower bounds,
equality characterizations, midpoint identity, and concrete `n = 3` right-tetrahedron benchmark of
Section 6 ("Affine projection subspaces") of Quang Hung Tran, *A Projection Identity for Simplices:
Sharp Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`).

## Main declarations

* `Papers.«arxiv-2609.01226».rightSimplex_affine_projection_identity`: the affine projection
  identity for right simplices in terms of `d / h` and `cos(angle q z)`.
* `Papers.«arxiv-2609.01226».rightSimplex_affine_dist_origin_sq_sum`: the `λ = 0` affine sum.
* `Papers.«arxiv-2609.01226».rightSimplex_affine_projection_lower_bound`,
  `Papers.«arxiv-2609.01226».rightSimplex_affine_projection_eq_lower_iff_of_ne_zero`,
  `Papers.«arxiv-2609.01226».rightSimplex_affine_projection_eq_lower_iff_at_zero`,
  `Papers.«arxiv-2609.01226».rightSimplex_affine_lower_sharp`,
  `Papers.«arxiv-2609.01226».rightSimplex_affine_dist_sub_lower_bound`: the sharp affine lower
  bound `(n - 1) λ^2 - 2 k λ + k`, equality criteria for `λ ≠ 0` and `λ = 0`, sharpness for
  `k < n`, and the `λ = 1` bound `n - k - 1`.
* `Papers.«arxiv-2609.01226».rightSimplex_affine_midpoint_identity`: the `λ = 1 / 2` midpoint
  correction identity.
* `Papers.«arxiv-2609.01226».rightTetraEdges123`,
  `Papers.«arxiv-2609.01226».isRightEdgeSystem_rightTetraEdges123`,
  `Papers.«arxiv-2609.01226».simplexAltitude_rightTetraEdges123`: concrete `ℝ³` right-tetrahedron
  benchmark with edge lengths `1, 2, 3` and altitude `6 / 7`.

## Source correspondence

`projection_identity_simplices.tex` (Section 6, `\label{sec:affine}`,
`arXiv:2609.01226v1`):
* `\label{thm:affine}` (`\eqref{eq:affine}`, lines 720–736) →
  `rightSimplex_affine_projection_identity`.
* `\label{cor:affinezero}` (lines 738–743) → `rightSimplex_affine_dist_origin_sq_sum`.
* `\label{cor:affinelower}` (lines 745–778) → `rightSimplex_affine_projection_lower_bound`,
  `rightSimplex_affine_projection_eq_lower_iff_of_ne_zero`,
  `rightSimplex_affine_projection_eq_lower_iff_at_zero`, `rightSimplex_affine_lower_sharp`,
  `rightSimplex_affine_dist_sub_lower_bound`.
* `\label{rem:noaffine}` (lines 780–792) → `rightSimplex_affine_midpoint_identity`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset AffineSubspace
open scoped InnerProductSpace

/-! ### Affine Projection Identity and Sharp Lower Bound for Right Simplices -/

section RightSimplexAffine

/-- **Affine projection identity for right simplices**: for a right edge system `u` in `ℝ^n`
(`n ≠ 0`), a nonempty `k`-dimensional affine subspace `L'`, and any real `λ`, the normalized sum of
squared projection distances equals
`n λ^2 - 2 k λ + k + d^2 / h^2 - 2 λ (d / h) cos(angle q z)`. -/
theorem rightSimplex_affine_projection_identity {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) +
        affineOriginDist L' ^ 2 / simplexAltitude u ^ 2 -
        2 * lam * (affineOriginDist L' / simplexAltitude u) *
          Real.cos (InnerProductGeometry.angle (affineOriginFoot L') (reciprocalEdgeSum u)) := by
  have htr : subspaceProjTrace u L'.direction = (k : ℝ) := by
    rw [subspaceProjTrace_of_isRightEdgeSystem hu L'.direction, hL']
  have hinv : ∑ i, 1 / dist 0 (u i) ^ 2 = 1 / simplexAltitude u ^ 2 :=
    sum_inv_edge_sq_eq_inv_simplexAltitude_sq hu
  have hcos : ⟪reciprocalEdgeSum u, affineOriginFoot L'⟫_ℝ =
      (affineOriginDist L' / simplexAltitude u) *
        Real.cos (InnerProductGeometry.angle (affineOriginFoot L') (reciprocalEdgeSum u)) := by
    rw [real_inner_comm,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm (affineOriginFoot L')
        (reciprocalEdgeSum u),
      norm_affineOriginFoot_eq_affineOriginDist,
      norm_reciprocalEdgeSum_eq_inv_simplexAltitude hu]
    ring
  rw [affine_master_projection_identity hu.ne_zero L' lam, htr, hinv, hcos]
  ring

/-- **Origin-projection sum for affine subspaces (`λ = 0`)**: for a right edge system `u` in `ℝ^n`
(`n ≠ 0`) and a nonempty `k`-dimensional affine subspace `L'`,
`∑ i, dist 0 (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 = k + d^2 / h^2`. -/
theorem rightSimplex_affine_dist_origin_sq_sum {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) :
    ∑ i, dist 0 (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      (k : ℝ) + affineOriginDist L' ^ 2 / simplexAltitude u ^ 2 := by
  have h := rightSimplex_affine_projection_identity hu L' hL' 0
  simp only [scaledEdgePt_zero] at h
  linarith

private lemma rightSimplex_affine_complete_sq {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      ((n : ℝ) - 1) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) +
        ‖affineOriginFoot L' - (lam * simplexAltitude u ^ 2) • reciprocalEdgeSum u‖ ^ 2 /
          simplexAltitude u ^ 2 := by
  let q := affineOriginFoot L'
  let z := reciprocalEdgeSum u
  let h := simplexAltitude u
  have hh_pos : 0 < h := simplexAltitude_pos hu.linearIndependent
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have htr : subspaceProjTrace u L'.direction = (k : ℝ) := by
    rw [subspaceProjTrace_of_isRightEdgeSystem hu L'.direction, hL']
  have hq_norm : ‖q‖ ^ 2 = affineOriginDist L' ^ 2 := by
    rw [norm_affineOriginFoot_eq_affineOriginDist]
  have hz_norm : ‖z‖ ^ 2 = 1 / h ^ 2 := by
    rw [norm_reciprocalEdgeSum_sq_eq_sum_inv_sq hu, sum_inv_edge_sq_eq_inv_simplexAltitude_sq hu]
  have hsq : ‖q - (lam * h ^ 2) • z‖ ^ 2 / h ^ 2 =
      affineOriginDist L' ^ 2 / h ^ 2 - 2 * lam * ⟪z, q⟫_ℝ + lam ^ 2 := by
    have hexp : ‖q - (lam * h ^ 2) • z‖ ^ 2 =
        affineOriginDist L' ^ 2 - 2 * (lam * h ^ 2) * ⟪z, q⟫_ℝ +
          (lam * h ^ 2) ^ 2 * (1 / h ^ 2) := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm q z, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hq_norm, hz_norm]
      ring
    rw [hexp]
    field_simp [hh_ne]
  rw [affine_master_projection_identity hu.ne_zero L' lam, htr,
    sum_inv_edge_sq_eq_inv_simplexAltitude_sq hu, mul_one_div]
  dsimp only [q, z, h] at hsq ⊢
  linarith

/-- **Sharp affine projection lower bound for right simplices**: for a right edge system `u` in
`ℝ^n` (`n ≠ 0`), any nonempty `k`-dimensional affine subspace `L'`, and any real `λ`,
`(n - 1) λ^2 - 2 k λ + k` bounds the normalized squared projection distance sum from below. -/
theorem rightSimplex_affine_projection_lower_bound {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) (lam : ℝ) :
    ((n : ℝ) - 1) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) ≤
      ∑ i, dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 := by
  rw [rightSimplex_affine_complete_sq hu L' hL' lam]
  have hnonneg : 0 ≤
      ‖affineOriginFoot L' - (lam * simplexAltitude u ^ 2) • reciprocalEdgeSum u‖ ^ 2 /
        simplexAltitude u ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- **Equality case in the affine lower bound for `λ ≠ 0`**: equality holds in
`rightSimplex_affine_projection_lower_bound` for `λ ≠ 0` if and only if `reciprocalEdgeSum u` is
orthogonal to `L'.direction` and `affineOriginFoot L' = (λ * h^2) • reciprocalEdgeSum u`. -/
theorem rightSimplex_affine_projection_eq_lower_iff_of_ne_zero {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) {lam : ℝ} (hlam : lam ≠ 0) :
    ∑ i, dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      ((n : ℝ) - 1) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) ↔
      reciprocalEdgeSum u ∈ L'.directionᗮ ∧
        affineOriginFoot L' = (lam * simplexAltitude u ^ 2) • reciprocalEdgeSum u := by
  have hh_pos : 0 < simplexAltitude u := simplexAltitude_pos hu.linearIndependent
  have hh_sq_ne : simplexAltitude u ^ 2 ≠ 0 := pow_ne_zero 2 hh_pos.ne'
  rw [rightSimplex_affine_complete_sq hu L' hL' lam]
  constructor
  · intro heq
    have hdiv :
        ‖affineOriginFoot L' - (lam * simplexAltitude u ^ 2) • reciprocalEdgeSum u‖ ^ 2 /
          simplexAltitude u ^ 2 = 0 := by linarith
    have hnorm0 :
        ‖affineOriginFoot L' - (lam * simplexAltitude u ^ 2) • reciprocalEdgeSum u‖ ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right hh_sq_ne
    have hfoot : affineOriginFoot L' = (lam * simplexAltitude u ^ 2) • reciprocalEdgeSum u :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hc_ne : lam * simplexAltitude u ^ 2 ≠ 0 := mul_ne_zero hlam hh_sq_ne
    have hz_eq : reciprocalEdgeSum u = (lam * simplexAltitude u ^ 2)⁻¹ • affineOriginFoot L' := by
      rw [hfoot, inv_smul_smul₀ hc_ne]
    refine ⟨?_, hfoot⟩
    rw [hz_eq]
    exact Submodule.smul_mem _ _ (affineOriginFoot_mem_direction_orthogonal L')
  · rintro ⟨_, hfoot⟩
    rw [hfoot, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero]

/-- **Equality case in the affine lower bound at `λ = 0`**: equality holds at `λ = 0` if and only
if `L'` passes through the origin `0`. -/
theorem rightSimplex_affine_projection_eq_lower_iff_at_zero {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) :
    ∑ i, dist 0 (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 = (k : ℝ) ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ L' := by
  have hh_sq_ne : simplexAltitude u ^ 2 ≠ 0 :=
    pow_ne_zero 2 (simplexAltitude_pos hu.linearIndependent).ne'
  rw [rightSimplex_affine_dist_origin_sq_sum hu L' hL']
  constructor
  · intro heq
    have hdiv : affineOriginDist L' ^ 2 / simplexAltitude u ^ 2 = 0 := by linarith
    have hd0 : affineOriginDist L' = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv).resolve_right hh_sq_ne)
    rw [← norm_affineOriginFoot_eq_affineOriginDist, norm_eq_zero, affineOriginFoot_eq_zero_iff]
      at hd0
    exact hd0
  · intro hmem
    have hd0 : affineOriginDist L' = 0 := by
      rw [← norm_affineOriginFoot_eq_affineOriginDist, norm_eq_zero, affineOriginFoot_eq_zero_iff]
      exact hmem
    rw [hd0, zero_pow two_ne_zero, zero_div, add_zero]

/-- **Sharpness of the affine lower bound**: for any right edge system `u` in `ℝ^n` (`n ≠ 0`), any
dimension `k < n`, and any real `λ`, there exists a nonempty `k`-dimensional affine subspace `L'`
attaining `(n - 1) λ^2 - 2 k λ + k`. -/
theorem rightSimplex_affine_lower_sharp {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) (hk_hi : k < n) (lam : ℝ) :
    ∃ (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (_ : Nonempty L'),
      Module.finrank ℝ L'.direction = k ∧
      ∑ i, dist (scaledEdgePt u lam i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
        ((n : ℝ) - 1) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  let z := reciprocalEdgeSum u
  have hz_ne : z ≠ 0 := reciprocalEdgeSum_ne_zero hu
  have hH_dim : Module.finrank ℝ (ℝ ∙ z)ᗮ = n - 1 := by
    have hsum := (ℝ ∙ z).finrank_add_finrank_orthogonal
    have hambient : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have hline : Module.finrank ℝ (ℝ ∙ z) = 1 := finrank_span_singleton hz_ne
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := (ℝ ∙ z)ᗮ)
    (by omega : k ≤ Module.finrank ℝ (ℝ ∙ z)ᗮ)
  let L₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Submodule.span ℝ (Set.range v)).map (ℝ ∙ z)ᗮ.subtype
  have hL₀_le : L₀ ≤ (ℝ ∙ z)ᗮ := Submodule.map_subtype_le (ℝ ∙ z)ᗮ _
  have hL₀_dim : Module.finrank ℝ L₀ = k := by
    let e := Submodule.equivMapOfInjective (ℝ ∙ z)ᗮ.subtype (ℝ ∙ z)ᗮ.injective_subtype
      (Submodule.span ℝ (Set.range v))
    rw [e.symm.finrank_eq, finrank_span_eq_card hv, Fintype.card_fin]
  let p₀ : EuclideanSpace ℝ (Fin n) := (lam * simplexAltitude u ^ 2) • z
  let L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' p₀ L₀
  have hdir : L'.direction = L₀ := AffineSubspace.direction_mk' p₀ L₀
  have hL'_dim : Module.finrank ℝ L'.direction = k := by rw [hdir, hL₀_dim]
  have hz_orth : z ∈ L'.directionᗮ := by
    rw [hdir, Submodule.mem_orthogonal]
    intro w hw
    have hw' : w ∈ (ℝ ∙ z)ᗮ := hL₀_le hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw'
    rwa [real_inner_comm]
  have hfoot : affineOriginFoot L' = p₀ := by
    rw [affineOriginFoot_def, eq_comm, eq_affineStarProjection_iff]
    refine ⟨AffineSubspace.self_mem_mk' p₀ L₀, ?_⟩
    rw [zero_sub]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hz_orth)
  refine ⟨L', inferInstance, hL'_dim, ?_⟩
  rw [rightSimplex_affine_complete_sq hu L' hL'_dim lam, hfoot]
  dsimp only [p₀, z]
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero]

/-- **Vertex-to-affine-subspace projection lower bound (`λ = 1`)**: for a right edge system `u` in
`ℝ^n` (`n ≠ 0`) and any nonempty `k`-dimensional affine subspace `L'`, the normalized sum of
squared distances from the vertices `u i` to `L'` is at least `n - k - 1`. -/
theorem rightSimplex_affine_dist_sub_lower_bound {n k : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L']
    (hL' : Module.finrank ℝ L'.direction = k) :
    (n : ℝ) - (k : ℝ) - 1 ≤
      ∑ i, dist (u i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 := by
  have h := rightSimplex_affine_projection_lower_bound hu L' hL' 1
  simp only [scaledEdgePt_one] at h
  linarith

/-- **Affine midpoint projection identity (`λ = 1 / 2`)**: for a right edge system `u` in `ℝ^n`
(`n ≠ 0`) and any nonempty affine subspace `L'`, the normalized sum of squared distances from the
edge midpoints `(1 / 2) • u i` to the projections of `u i` onto `L'` equals
`n / 4 + d^2 / h^2 - (d / h) cos(angle q z)`, independent of `dim L'`. -/
theorem rightSimplex_affine_midpoint_identity {n : ℕ} [NeZero n]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u)
    (L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty L'] :
    ∑ i, dist (scaledEdgePt u (1 / 2) i) (affineStarProjection L' (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      (n : ℝ) / 4 + affineOriginDist L' ^ 2 / simplexAltitude u ^ 2 -
        (affineOriginDist L' / simplexAltitude u) *
          Real.cos (InnerProductGeometry.angle (affineOriginFoot L') (reciprocalEdgeSum u)) := by
  have h := rightSimplex_affine_projection_identity hu L' rfl (1 / 2)
  linarith

end RightSimplexAffine

/-! ### Three-Dimensional Right Tetrahedron Benchmark (`1, 2, 3`) -/

section Benchmark

/-- Orthogonal edge vectors `(1, 0, 0)`, `(0, 2, 0)`, `(0, 0, 3)` of the right tetrahedron in `ℝ^3`
with edge lengths `1, 2, 3`. -/
noncomputable def rightTetraEdges123 : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 2
  | 2 => EuclideanSpace.single 2 3

/-- First edge vector of `rightTetraEdges123`. -/
@[simp]
theorem rightTetraEdges123_zero :
    rightTetraEdges123 0 = EuclideanSpace.single 0 1 :=
  rfl

/-- Second edge vector of `rightTetraEdges123`. -/
@[simp]
theorem rightTetraEdges123_one :
    rightTetraEdges123 1 = EuclideanSpace.single 1 2 :=
  rfl

/-- Third edge vector of `rightTetraEdges123`. -/
@[simp]
theorem rightTetraEdges123_two :
    rightTetraEdges123 2 = EuclideanSpace.single 2 3 :=
  rfl

private lemma norm_single_of_nonneg {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n))‖ = a := by
  have hsq : ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n))‖ ^ 2 = a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp [sq]
  nlinarith [norm_nonneg (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n))]

private lemma inner_single_single_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℝ) :
    ⟪(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.single j b⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [hij.symm]

/-- The `(1, 2, 3)` edge system in `ℝ^3` is a right edge system. -/
theorem isRightEdgeSystem_rightTetraEdges123 : IsRightEdgeSystem rightTetraEdges123 := by
  rw [isRightEdgeSystem_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · change rightTetraEdges123 0 ≠ 0
      rw [← norm_ne_zero_iff, rightTetraEdges123_zero, norm_single_of_nonneg 0 (by norm_num)]
      norm_num
    · change rightTetraEdges123 1 ≠ 0
      rw [← norm_ne_zero_iff, rightTetraEdges123_one, norm_single_of_nonneg 1 (by norm_num)]
      norm_num
    · change rightTetraEdges123 2 ≠ 0
      rw [← norm_ne_zero_iff, rightTetraEdges123_two, norm_single_of_nonneg 2 (by norm_num)]
      norm_num
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact inner_single_single_of_ne (by decide) 1 2
    · exact inner_single_single_of_ne (by decide) 1 3
    · exact inner_single_single_of_ne (by decide) 2 1
    · exact (hij rfl).elim
    · exact inner_single_single_of_ne (by decide) 2 3
    · exact inner_single_single_of_ne (by decide) 3 1
    · exact inner_single_single_of_ne (by decide) 3 2
    · exact (hij rfl).elim

/-- The altitude from the right-angle vertex to the opposite facet of the `(1, 2, 3)` right
tetrahedron in `ℝ^3` equals `6 / 7`. -/
theorem simplexAltitude_rightTetraEdges123 :
    simplexAltitude rightTetraEdges123 = 6 / 7 := by
  have hpos : 0 < simplexAltitude rightTetraEdges123 :=
    simplexAltitude_pos isRightEdgeSystem_rightTetraEdges123.linearIndependent
  have hinv := sum_inv_edge_sq_eq_inv_simplexAltitude_sq isRightEdgeSystem_rightTetraEdges123
  rw [Fin.sum_univ_three] at hinv
  have hd0 : dist 0 (rightTetraEdges123 0) = 1 := by
    rw [dist_zero_left, rightTetraEdges123_zero, norm_single_of_nonneg 0 (by norm_num)]
  have hd1 : dist 0 (rightTetraEdges123 1) = 2 := by
    rw [dist_zero_left, rightTetraEdges123_one, norm_single_of_nonneg 1 (by norm_num)]
  have hd2 : dist 0 (rightTetraEdges123 2) = 3 := by
    rw [dist_zero_left, rightTetraEdges123_two, norm_single_of_nonneg 2 (by norm_num)]
  rw [hd0, hd1, hd2] at hinv
  have hsq : simplexAltitude rightTetraEdges123 ^ 2 = (6 / 7 : ℝ) ^ 2 := by
    have hne : simplexAltitude rightTetraEdges123 ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have h49 : 1 / simplexAltitude rightTetraEdges123 ^ 2 = 49 / 36 := by linarith
    rw [div_eq_div_iff hne (by norm_num)] at h49
    linarith
  nlinarith

end Benchmark

end Papers.arxiv_2609_01226

end
