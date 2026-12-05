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

public import Papers.arxiv_2609_01226.MasterIdentity

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Right Simplices and the Sharp One-Parameter Projection Inequality

This module formalizes the main theorem and universal sharpness analysis of Section 3 ("Right
simplices and the sharp inequality") of Quang Hung Tran, *A Projection Identity for Simplices: Sharp
Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`).

For a right edge system `u : Fin n → EuclideanSpace ℝ (Fin n)` and a `k`-dimensional subspace
`L ⊆ ℝ^n`, the frame operator equals the identity, so the trace term in the master projection
identity reduces to `k`, yielding the exact polynomial identity `n λ^2 - 2 k λ + k`, the sharp
Cauchy–Schwarz distance inequality, a characterization of equality in terms of positive edge
lengths when `1 ≤ k < n`, and an analysis of sharpness for every `λ` (including the exceptional
values `λ = 0` and `λ = 1`).

## Main declarations

* `Papers.«arxiv-2609.01226».rightSimplex_projection_identity`,
  `Papers.«arxiv-2609.01226».rightSimplex_dist_sq_div_sum`: the normalized squared projection
  distance identity `n λ^2 - 2 k λ + k` for a right simplex.
* `Papers.«arxiv-2609.01226».rightSimplex_projection_inequality`: the sharp one-parameter
  projection distance inequality for a right simplex.
* `Papers.«arxiv-2609.01226».rightSimplex_projection_eq_iff`: equality characterization when
  `1 ≤ k < n`.
* `Papers.«arxiv-2609.01226».rightSimplex_exists_lengths_eq_of_ne`,
  `Papers.«arxiv-2609.01226».rightSimplex_exists_lengths_eq_at_zero_iff`,
  `Papers.«arxiv-2609.01226».rightSimplex_exists_lengths_eq_at_one_iff`,
  `Papers.«arxiv-2609.01226».rightSimplex_constant_sharp`: sharpness and attainability of equality
  for every real parameter `λ`.

## Source correspondence

`projection_identity_simplices.tex` (Section 3,
`arXiv:2609.01226v1`):
* `\label{thm:right}` (`\eqref{eq:identity}`, `\eqref{eq:inequality}`, `\eqref{eq:equalitycase}`,
  lines 241–274) → `rightSimplex_projection_identity`, `rightSimplex_dist_sq_div_sum`,
  `rightSimplex_projection_inequality`, `rightSimplex_projection_eq_iff` (the identity and
  inequality are stated for all subspace dimensions `k` without requiring `1 ≤ k < n`).
* `\label{cor:sharp}` (lines 276–297) → `rightSimplex_exists_lengths_eq_of_ne`,
  `rightSimplex_exists_lengths_eq_at_zero_iff`, `rightSimplex_exists_lengths_eq_at_one_iff`,
  `rightSimplex_constant_sharp`.
-/

public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace

/-! ### Helper Lemmas -/

private lemma quad_coeff_pos {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) (lam : ℝ) :
    0 < (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_lo
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk_hi)
  have hid : (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) =
      (k : ℝ) * (1 - lam) ^ 2 + ((n : ℝ) - (k : ℝ)) * lam ^ 2 := by ring
  rw [hid]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa using hk
  · have h1 : 0 ≤ (k : ℝ) * (1 - lam) ^ 2 := mul_nonneg hk.le (sq_nonneg _)
    have h2 : 0 < ((n : ℝ) - (k : ℝ)) * lam ^ 2 := mul_pos hnk (sq_pos_of_ne_zero hlam)
    linarith

private lemma isRightEdgeSystem_smul_of_orthonormal {n : ℕ}
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsRightEdgeSystem (fun i ↦ a i • e i) := by
  rw [isRightEdgeSystem_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hei : e i ≠ 0 := by
      intro h0
      have h1 := he.1 i
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    exact smul_ne_zero (ha i).ne' hei
  · change ⟪a i • e i, a j • e j⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, he.inner_eq_zero hij, mul_zero, mul_zero]

private lemma unitEdge_smul_of_orthonormal {n : ℕ}
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (i : Fin n) :
    unitEdge (fun j ↦ a j • e j) i = e i := by
  rw [unitEdge_def, norm_smul, Real.norm_of_nonneg (ha i).le, he.1 i, mul_one,
    inv_smul_smul₀ (ha i).ne']

private lemma dist_zero_smul_of_orthonormal {n : ℕ}
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (i : Fin n) :
    dist 0 (a i • e i) = a i := by
  rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (ha i).le, he.1 i, mul_one]

private lemma dist_orthotopeOpposite_pos {n : ℕ} (hn : 1 ≤ n)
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

private lemma exists_subspace_finrank_eq {n : ℕ}
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {d : ℕ} (hd : d ≤ Module.finrank ℝ H) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), L ≤ H ∧ Module.finrank ℝ L = d := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := H) hd
  refine ⟨(Submodule.span ℝ (Set.range v)).map H.subtype, Submodule.map_subtype_le H _, ?_⟩
  rw [(Submodule.equivMapOfInjective H.subtype H.injective_subtype _).symm.finrank_eq,
    finrank_span_eq_card hv, Fintype.card_fin]

private lemma projDiff_norm_sq {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam : ℝ) (i : Fin n) :
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      L.starProjection.toLinearMap - lam • LinearMap.id
    ‖T (u i)‖ = dist (scaledEdgePt u lam i) (L.starProjection (u i)) := by
  intro T
  rw [dist_comm, dist_eq_norm, scaledEdgePt_def]
  rfl

private lemma starProjection_eq_zero_iff {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    L.starProjection x = 0 ↔ x ∈ Lᗮ := by
  rw [← L.ker_starProjection]
  rfl

/-! ### Right-Simplex Projection Identity, Inequality, and Equality Case -/

section RightSimplexMain

/-- **Right-simplex projection identity (normalized form)**: for a right edge system `u` in
`ℝ^n` and any `k`-dimensional subspace `L`, the normalized squared projection distance sum equals
`n λ^2 - 2 k λ + k`. -/
theorem rightSimplex_projection_identity {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (lam : ℝ) :
    normalizedProjDistSqSum u L lam = (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  rw [master_projection_identity hu.ne_zero L lam, subspaceProjTrace_of_isRightEdgeSystem hu L, hL]
  ring

/-- **Right-simplex projection identity (expanded distance form)**: for a right edge system `u` in
`ℝ^n` and any `k`-dimensional subspace `L`,
`∑ i, dist (λ u_i) (Q u_i) ^ 2 / dist 0 (u_i) ^ 2 = n λ^2 - 2 k λ + k`. -/
theorem rightSimplex_dist_sq_div_sum {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  rw [← normalizedProjDistSqSum_def]
  exact rightSimplex_projection_identity hu hL lam

private lemma hsNorm_projDiff_eq {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (lam : ℝ) :
    hilbertSchmidtNorm (L.starProjection.toLinearMap - lam • LinearMap.id) ^ 2 =
      (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.starProjection.toLinearMap - lam • LinearMap.id
  rw [← operator_hilbertSchmidt_identity (by simp) hu.ne_zero hu.pairwise_inner_eq_zero T,
    ← rightSimplex_dist_sq_div_sum hu hL lam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projDiff_norm_sq u L lam i, dist_zero_left]

/-- **Right-simplex projection inequality**: for a right edge system `u` in `ℝ^n` with opposite
orthotope vertex `P = ∑ i, u i`, any `k`-dimensional subspace `L`, and any real `λ`,
`∑ i, dist (λ u_i) (Q u_i) ≤ √(n λ^2 - 2 k λ + k) * dist 0 P`. -/
theorem rightSimplex_projection_inequality {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ≤
      √((n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) * dist 0 (orthotopeOpposite u) := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.starProjection.toLinearMap - lam • LinearMap.id
  have hhs_sq : hilbertSchmidtNorm T ^ 2 = (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) :=
    hsNorm_projDiff_eq hu hL lam
  have hhs : hilbertSchmidtNorm T = √((n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) := by
    rw [← Real.sqrt_sq (hilbertSchmidtNorm_nonneg T), hhs_sq]
  have hsqrt_sum : √(∑ i, ‖u i‖ ^ 2) = dist 0 (orthotopeOpposite u) := by
    rw [← edgeRmsRadius_def, dist_orthotopeOpposite_eq_edgeRmsRadius hu.pairwise_inner_eq_zero]
  have hineq := operator_hilbertSchmidt_inequality (by simp) hu.ne_zero
    hu.pairwise_inner_eq_zero T
  rw [hhs, hsqrt_sum] at hineq
  have hsum_eq : ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) = ∑ i, ‖T (u i)‖ :=
    Finset.sum_congr rfl fun i _ ↦ (projDiff_norm_sq u L lam i).symm
  rw [hsum_eq]
  exact hineq

/-- **Equality characterization in the right-simplex projection inequality**: when `1 ≤ k < n`,
equality holds if and only if there exists `c > 0` such that
`dist 0 (u_i) = c * ‖Q e_i - λ e_i‖` for all `i`. -/
theorem rightSimplex_projection_eq_iff {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (hk_lo : 1 ≤ k) (hk_hi : k < n) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) =
        √((n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) * dist 0 (orthotopeOpposite u) ↔
      ∃ c > 0, ∀ i, dist 0 (u i) = c * ‖L.starProjection (unitEdge u i) - lam • unitEdge u i‖ := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.starProjection.toLinearMap - lam • LinearMap.id
  have hhs_sq : hilbertSchmidtNorm T ^ 2 = (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) :=
    hsNorm_projDiff_eq hu hL lam
  have hhs : hilbertSchmidtNorm T = √((n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) := by
    rw [← Real.sqrt_sq (hilbertSchmidtNorm_nonneg T), hhs_sq]
  have hsqrt_sum : √(∑ i, ‖u i‖ ^ 2) = dist 0 (orthotopeOpposite u) := by
    rw [← edgeRmsRadius_def, dist_orthotopeOpposite_eq_edgeRmsRadius hu.pairwise_inner_eq_zero]
  have heq := operator_hilbertSchmidt_eq_iff (by simp) hu.ne_zero hu.pairwise_inner_eq_zero T
  rw [hhs, hsqrt_sum] at heq
  have hsum_eq : ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) = ∑ i, ‖T (u i)‖ :=
    Finset.sum_congr rfl fun i _ ↦ (projDiff_norm_sq u L lam i).symm
  rw [hsum_eq, heq]
  have hTu : ∀ i, ‖T (u i)‖ = ‖u i‖ * ‖L.starProjection (unitEdge u i) - lam • unitEdge u i‖ := by
    intro i
    have h1 : T (u i) = ‖u i‖ • T (unitEdge u i) := by
      conv_lhs => rw [← smul_unitEdge (hu.ne_zero i)]
      exact map_smul T ‖u i‖ (unitEdge u i)
    rw [h1, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    rfl
  constructor
  · rintro ⟨c, hc0, hc⟩
    have hc_ne : c ≠ 0 := by
      rintro rfl
      have hzero : hilbertSchmidtNorm T ^ 2 = 0 := by
        rw [← operator_hilbertSchmidt_identity (by simp) hu.ne_zero hu.pairwise_inner_eq_zero T]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := hc i
        rw [zero_mul] at hi
        simp [hi]
      rw [hhs_sq] at hzero
      exact (quad_coeff_pos hk_lo hk_hi lam).ne' hzero
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_ne)
    refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun i ↦ ?_⟩
    have hi := hc i
    rw [hTu i, sq] at hi
    have hnorm_pos : 0 < ‖u i‖ := norm_pos_iff.mpr (hu.ne_zero i)
    have hcancel : ‖L.starProjection (unitEdge u i) - lam • unitEdge u i‖ = c * ‖u i‖ := by
      nlinarith
    rw [dist_zero_left, hcancel, inv_mul_cancel_left₀ hc_ne]
  · rintro ⟨c, hc_pos, hc⟩
    refine ⟨c⁻¹, (inv_pos.mpr hc_pos).le, fun i ↦ ?_⟩
    have hi := hc i
    rw [dist_zero_left] at hi
    have hcancel : ‖L.starProjection (unitEdge u i) - lam • unitEdge u i‖ = c⁻¹ * ‖u i‖ := by
      rw [hi, inv_mul_cancel_left₀ hc_pos.ne']
    rw [hTu i, hcancel, sq]
    ring

end RightSimplexMain

/-! ### Sharpness for Fixed Directions and All Real Parameters -/

section Sharpness

/-- For orthonormal edge directions `e` and any `k`-dimensional subspace `L` with `1 ≤ k < n`, if
`λ ≠ 0` and `λ ≠ 1`, then positive edge lengths exist attaining equality in the projection
inequality. -/
theorem rightSimplex_exists_lengths_eq_of_ne {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k)
    {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ IsRightEdgeSystem (fun i ↦ a i • e i) ∧
      ∑ i, dist (scaledEdgePt (fun j ↦ a j • e j) lam i) (L.starProjection (a i • e i)) =
        √((n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) *
          dist 0 (orthotopeOpposite (fun j ↦ a j • e j)) := by
  let a : Fin n → ℝ := fun i ↦ ‖L.starProjection (e i) - lam • e i‖
  have ha : ∀ i, 0 < a i := by
    intro i
    rw [norm_pos_iff]
    intro h0
    have hproj : L.starProjection (e i) = lam • e i := sub_eq_zero.mp h0
    have hidem : L.starProjection (L.starProjection (e i)) = L.starProjection (e i) :=
      Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem _)
    have hlam_eq : (lam * lam) • e i = lam • e i := by
      calc
        (lam * lam) • e i = lam • (lam • e i) := mul_smul lam lam (e i)
        _ = lam • L.starProjection (e i) := by rw [hproj]
        _ = L.starProjection (lam • e i) := (map_smul L.starProjection lam (e i)).symm
        _ = L.starProjection (L.starProjection (e i)) := by rw [hproj]
        _ = L.starProjection (e i) := hidem
        _ = lam • e i := hproj
    have hei : e i ≠ 0 := by
      intro hz
      have hnorm := he.1 i
      rw [hz, norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    have hscalar : lam * lam = lam := smul_left_injective ℝ hei hlam_eq
    have hfac : lam * (lam - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | hsub
    · exact hlam0 rfl
    · exact hlam1 (sub_eq_zero.mp hsub)
  have hu : IsRightEdgeSystem (fun i ↦ a i • e i) := isRightEdgeSystem_smul_of_orthonormal he ha
  refine ⟨a, ha, hu, ?_⟩
  refine (rightSimplex_projection_eq_iff hu hL hk_lo hk_hi lam).mpr ⟨1, one_pos, fun i ↦ ?_⟩
  rw [one_mul, unitEdge_smul_of_orthonormal he ha i, dist_zero_smul_of_orthonormal he ha i]

/-- When `λ = 0` and `1 ≤ k < n`, equality in the projection inequality is attainable by positive
edge lengths along orthonormal directions `e` for a `k`-dimensional subspace `L` if and only if
no direction `e_i` is orthogonal to `L`. -/
theorem rightSimplex_exists_lengths_eq_at_zero_iff {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k) :
    (∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      ∑ i, dist 0 (L.starProjection (a i • e i)) =
        √(k : ℝ) * dist 0 (orthotopeOpposite (fun j ↦ a j • e j))) ↔
      ∀ i, e i ∉ Lᗮ := by
  have hcoeff : (n : ℝ) * (0 : ℝ) ^ 2 - 2 * (k : ℝ) * (0 : ℝ) + (k : ℝ) = (k : ℝ) := by ring
  constructor
  · rintro ⟨a, ha, heq⟩ i hi_orth
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ a j • e j
    have hu : IsRightEdgeSystem u := isRightEdgeSystem_smul_of_orthonormal he ha
    have heq' : ∑ j, dist (scaledEdgePt u 0 j) (L.starProjection (u j)) =
        √((n : ℝ) * (0 : ℝ) ^ 2 - 2 * (k : ℝ) * (0 : ℝ) + (k : ℝ)) *
          dist 0 (orthotopeOpposite u) := by
      simpa only [scaledEdgePt_zero, hcoeff] using heq
    obtain ⟨c, _, hc⟩ := (rightSimplex_projection_eq_iff hu hL hk_lo hk_hi 0).mp heq'
    have hci := hc i
    rw [unitEdge_smul_of_orthonormal he ha i, dist_zero_smul_of_orthonormal he ha i, zero_smul,
      sub_zero] at hci
    have hzero : L.starProjection (e i) = 0 := (starProjection_eq_zero_iff L (e i)).mpr hi_orth
    rw [hzero, norm_zero, mul_zero] at hci
    exact (ha i).ne' hci
  · intro hnot
    have hpos : ∀ i, 0 < ‖L.starProjection (e i)‖ := fun i ↦ by
      rw [norm_pos_iff]
      intro hz
      exact hnot i ((starProjection_eq_zero_iff L (e i)).mp hz)
    let a : Fin n → ℝ := fun i ↦ ‖L.starProjection (e i)‖
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ a j • e j
    have hu : IsRightEdgeSystem u := isRightEdgeSystem_smul_of_orthonormal he hpos
    refine ⟨a, hpos, ?_⟩
    have heq' : ∑ j, dist (scaledEdgePt u 0 j) (L.starProjection (u j)) =
        √((n : ℝ) * (0 : ℝ) ^ 2 - 2 * (k : ℝ) * (0 : ℝ) + (k : ℝ)) *
          dist 0 (orthotopeOpposite u) := by
      refine (rightSimplex_projection_eq_iff hu hL hk_lo hk_hi 0).mpr ⟨1, one_pos, fun i ↦ ?_⟩
      rw [one_mul, unitEdge_smul_of_orthonormal he hpos i,
        dist_zero_smul_of_orthonormal he hpos i, zero_smul, sub_zero]
    simpa only [scaledEdgePt_zero, hcoeff] using heq'

/-- When `λ = 1` and `1 ≤ k < n`, equality in the projection inequality is attainable by positive
edge lengths along orthonormal directions `e` for a `k`-dimensional subspace `L` if and only if
no direction `e_i` lies in `L`. -/
theorem rightSimplex_exists_lengths_eq_at_one_iff {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k) :
    (∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      ∑ i, dist (a i • e i) (L.starProjection (a i • e i)) =
        √((n : ℝ) - (k : ℝ)) * dist 0 (orthotopeOpposite (fun j ↦ a j • e j))) ↔
      ∀ i, e i ∉ L := by
  have hcoeff : (n : ℝ) * (1 : ℝ) ^ 2 - 2 * (k : ℝ) * (1 : ℝ) + (k : ℝ) = (n : ℝ) - (k : ℝ) := by
    ring
  constructor
  · rintro ⟨a, ha, heq⟩ i hi_mem
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ a j • e j
    have hu : IsRightEdgeSystem u := isRightEdgeSystem_smul_of_orthonormal he ha
    have heq' : ∑ j, dist (scaledEdgePt u 1 j) (L.starProjection (u j)) =
        √((n : ℝ) * (1 : ℝ) ^ 2 - 2 * (k : ℝ) * (1 : ℝ) + (k : ℝ)) *
          dist 0 (orthotopeOpposite u) := by
      simpa only [scaledEdgePt_one, hcoeff] using heq
    obtain ⟨c, _, hc⟩ := (rightSimplex_projection_eq_iff hu hL hk_lo hk_hi 1).mp heq'
    have hci := hc i
    rw [unitEdge_smul_of_orthonormal he ha i, dist_zero_smul_of_orthonormal he ha i, one_smul,
      Submodule.starProjection_eq_self_iff.mpr hi_mem, sub_self, norm_zero, mul_zero] at hci
    exact (ha i).ne' hci
  · intro hnot
    have hpos : ∀ i, 0 < ‖L.starProjection (e i) - (1 : ℝ) • e i‖ := fun i ↦ by
      rw [norm_pos_iff, one_smul, sub_ne_zero]
      intro hself
      exact hnot i (Submodule.starProjection_eq_self_iff.mp hself)
    let a : Fin n → ℝ := fun i ↦ ‖L.starProjection (e i) - (1 : ℝ) • e i‖
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ a j • e j
    have hu : IsRightEdgeSystem u := isRightEdgeSystem_smul_of_orthonormal he hpos
    refine ⟨a, hpos, ?_⟩
    have heq' : ∑ j, dist (scaledEdgePt u 1 j) (L.starProjection (u j)) =
        √((n : ℝ) * (1 : ℝ) ^ 2 - 2 * (k : ℝ) * (1 : ℝ) + (k : ℝ)) *
          dist 0 (orthotopeOpposite u) := by
      refine (rightSimplex_projection_eq_iff hu hL hk_lo hk_hi 1).mpr ⟨1, one_pos, fun i ↦ ?_⟩
      rw [one_mul, unitEdge_smul_of_orthonormal he hpos i,
        dist_zero_smul_of_orthonormal he hpos i]
    simpa only [scaledEdgePt_one, hcoeff] using heq'

/-- **Universal sharpness of the right-simplex projection constant**: for `1 ≤ k < n`, any
orthonormal directions `e`, and every `λ : ℝ` (including `λ = 0` and `λ = 1`), there exist a
`k`-dimensional subspace `L` and positive edge lengths `a` with `0 < dist 0 P` attaining equality in
the right-simplex projection inequality. -/
theorem rightSimplex_constant_sharp {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e) (lam : ℝ) :
    ∃ (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ),
      Module.finrank ℝ L = k ∧ (∀ i, 0 < a i) ∧ IsRightEdgeSystem (fun i ↦ a i • e i) ∧
      0 < dist 0 (orthotopeOpposite (fun j ↦ a j • e j)) ∧
      ∑ i, dist (scaledEdgePt (fun j ↦ a j • e j) lam i) (L.starProjection (a i • e i)) =
        √((n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) *
          dist 0 (orthotopeOpposite (fun j ↦ a j • e j)) := by
  have hn : 1 ≤ n := hk_lo.trans hk_hi.le
  let f : EuclideanSpace ℝ (Fin n) := (√(n : ℝ))⁻¹ • ∑ i, e i
  have hinner : ∀ i, ⟪f, e i⟫_ℝ = (√(n : ℝ))⁻¹ := fun i ↦ by
    dsimp [f]
    rw [real_inner_smul_left, sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, he.1 i, one_pow, mul_one]
    · intro j _ hji
      exact he.inner_eq_zero hji
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsqrt_ne : (√(n : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h := hinner ⟨0, hn⟩
    rw [h0, inner_zero_left] at h
    exact hsqrt_ne h.symm
  have hH_dim : Module.finrank ℝ (ℝ ∙ f)ᗮ = n - 1 := by
    have hsum := (ℝ ∙ f).finrank_add_finrank_orthogonal
    have hambient : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have hline : Module.finrank ℝ (ℝ ∙ f) = 1 := finrank_span_singleton hf_ne
    omega
  by_cases hlam1 : lam = 1
  · subst hlam1
    obtain ⟨L, hLH, hL⟩ := exists_subspace_finrank_eq (ℝ ∙ f)ᗮ (by omega : k ≤ Module.finrank ℝ _)
    have hnot : ∀ i, e i ∉ L := fun i hiL ↦ by
      have h0 : ⟪f, e i⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hLH hiL)
      exact hsqrt_ne ((hinner i).symm.trans h0)
    obtain ⟨a, ha, heq⟩ :=
      (rightSimplex_exists_lengths_eq_at_one_iff hk_lo hk_hi he hL).mpr hnot
    have hu := isRightEdgeSystem_smul_of_orthonormal he ha
    have hcoeff : (n : ℝ) * (1 : ℝ) ^ 2 - 2 * (k : ℝ) * (1 : ℝ) + (k : ℝ) = (n : ℝ) - (k : ℝ) := by
      ring
    refine ⟨L, a, hL, ha, hu, dist_orthotopeOpposite_pos hn hu, ?_⟩
    simpa only [scaledEdgePt_one, hcoeff] using heq
  · obtain ⟨L', hL'H, hL'⟩ :=
      exists_subspace_finrank_eq (ℝ ∙ f)ᗮ (by omega : k - 1 ≤ Module.finrank ℝ _)
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ f) ⊔ L'
    have hdisj : (ℝ ∙ f) ⊓ L' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hinner_x : ⟪x, x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp (hL'H hx.2) x hx.1
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hinner_x)
    have hL : Module.finrank ℝ L = k := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ f) L'
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hf_ne, hL'] at hsum
      dsimp only [L]
      omega
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hnot : ∀ i, e i ∉ Lᗮ := fun i hi_orth ↦ by
        have hfL : f ∈ L := Submodule.mem_sup_left (Submodule.mem_span_singleton_self f)
        have h0 : ⟪f, e i⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hi_orth f hfL
        exact hsqrt_ne ((hinner i).symm.trans h0)
      obtain ⟨a, ha, heq⟩ :=
        (rightSimplex_exists_lengths_eq_at_zero_iff hk_lo hk_hi he hL).mpr hnot
      have hu := isRightEdgeSystem_smul_of_orthonormal he ha
      have hcoeff : (n : ℝ) * (0 : ℝ) ^ 2 - 2 * (k : ℝ) * (0 : ℝ) + (k : ℝ) = (k : ℝ) := by ring
      refine ⟨L, a, hL, ha, hu, dist_orthotopeOpposite_pos hn hu, ?_⟩
      simpa only [scaledEdgePt_zero, hcoeff] using heq
    · obtain ⟨a, ha, hu, heq⟩ :=
        rightSimplex_exists_lengths_eq_of_ne hk_lo hk_hi he hL hlam0 hlam1
      exact ⟨L, a, hL, ha, hu, dist_orthotopeOpposite_pos hn hu, heq⟩

end Sharpness

end Papers.arxiv_2609_01226

end
