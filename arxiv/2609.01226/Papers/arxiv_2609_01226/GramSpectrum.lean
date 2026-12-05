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

public import PaperLib.Analysis.InnerProductSpace.RayleighTrace
public import Papers.arxiv_2609_01226.MasterIdentity

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# General Simplices and the Gram Spectrum: Eigenvalues and Ky Fan Bounds

This module formalizes the eigenvalues, extreme spectral partial sums, Ky Fan trace and
normalized distance bounds, and Cauchy–Schwarz distance inequalities of Section 4 ("General
simplices and the Gram spectrum") of Quang Hung Tran, *A Projection Identity for Simplices: Sharp
Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`). Equality
characterizations and attainment appear in `Papers.«arxiv-2609.01226».KyFanEquality`, and
spectral interval collapse appears in `Papers.«arxiv-2609.01226».SpectralCollapse`.

## Main declarations

* `Papers.«arxiv-2609.01226».frameEigenvalues`,
  `Papers.«arxiv-2609.01226».frameEigenvalues_eq_unitGramEigenvalues`: decreasingly sorted
  eigenvalues of `frameEnd u`, coinciding with the unit Gram spectrum.
* `Papers.«arxiv-2609.01226».spectralSumUpper`, `Papers.«arxiv-2609.01226».spectralSumLower`: the
  upper and lower `k`-partial sums `σ_k⁺` and `σ_k⁻` of the frame/Gram eigenvalues.
* `Papers.«arxiv-2609.01226».kyFan_subspaceProjTrace_bounds`,
  `Papers.«arxiv-2609.01226».normalizedProjDistSqSum_bounds_of_lt_half`,
  `Papers.«arxiv-2609.01226».normalizedProjDistSqSum_eq_of_eq_half`,
  `Papers.«arxiv-2609.01226».normalizedProjDistSqSum_bounds_of_gt_half`: Ky Fan trace and
  normalized distance-square bounds.
* `Papers.«arxiv-2609.01226».gram_dist_origin_sq_bounds`,
  `Papers.«arxiv-2609.01226».gram_dist_sub_sq_bounds`,
  `Papers.«arxiv-2609.01226».gram_dist_sum_le_of_lt_half`,
  `Papers.«arxiv-2609.01226».gram_dist_sum_le_of_gt_half`: `λ = 0` and `λ = 1` bounds and
  Cauchy–Schwarz distance bounds.

## Source correspondence

`projection_identity_simplices.tex` (Section 4,
`arXiv:2609.01226v1`):
* Section 4 preamble (lines 359–371) → `frameEigenvalues`, `frameEigenvalues_antitone`,
  `frameEigenvalues_nonneg`, `frameEigenvalues_pos`, `sum_frameEigenvalues`,
  `frameEigenvalues_eq_unitGramEigenvalues`, `spectralSumUpper`, `spectralSumUpper_self`,
  `spectralSumLower`, `spectralSumLower_eq_sum_tail`, `spectralSumLower_self`,
  `spectralSumUpper_add_spectralSumLower_compl`.
* `\label{thm:kyfan}` (`\eqref{eq:kyfan}`, inequality part, lines 373–398) →
  `kyFan_subspaceProjTrace_bounds`, `normalizedProjDistSqSum_bounds_of_lt_half`,
  `normalizedProjDistSqSum_eq_of_eq_half`, `normalizedProjDistSqSum_bounds_of_gt_half`.
* `\label{cor:gramcases}` (inequality part, lines 414–427) → `gram_dist_origin_sq_bounds`,
  `gram_dist_sub_sq_bounds`, `gram_dist_sum_le_of_lt_half`, `gram_dist_sum_le_of_gt_half`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Frame Eigenvalues and Extreme Spectral Partial Sums -/

section EigenvaluesAndPartialSums

/-- The decreasingly sorted eigenvalues `μ₀ ≥ μ₁ ≥ ⋯ ≥ μ_{n-1}` of the frame operator
`frameEnd u`. -/
noncomputable def frameEigenvalues {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    Fin n → ℝ :=
  (isSymmetric_frameEnd u).eigenvalues finrank_euclideanSpace_fin

/-- Definitional characterization of `frameEigenvalues`. -/
theorem frameEigenvalues_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    frameEigenvalues u = (isSymmetric_frameEnd u).eigenvalues finrank_euclideanSpace_fin :=
  rfl

/-- The eigenvalues `frameEigenvalues u` are sorted in nonincreasing (antitone) order. -/
theorem frameEigenvalues_antitone {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    Antitone (frameEigenvalues u) :=
  (isSymmetric_frameEnd u).eigenvalues_antitone finrank_euclideanSpace_fin

/-- Every frame eigenvalue is nonnegative. -/
theorem frameEigenvalues_nonneg {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 ≤ frameEigenvalues u j := by
  let b := (isSymmetric_frameEnd u).eigenvectorBasis finrank_euclideanSpace_fin
  have hval : frameEigenvalues u j = ⟪b j, frameEnd u (b j)⟫_ℝ := by
    rw [frameEigenvalues_def,
      (isSymmetric_frameEnd u).apply_eigenvectorBasis finrank_euclideanSpace_fin j,
      RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 j, one_pow, mul_one]
  rw [hval, frameEnd_apply, inner_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm (b j) (unitEdge u i), ← sq]
  exact sq_nonneg _

/-- For a linearly independent edge family `u`, every frame eigenvalue is strictly positive. -/
theorem frameEigenvalues_pos {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) (j : Fin n) : 0 < frameEigenvalues u j := by
  refine lt_of_le_of_ne (frameEigenvalues_nonneg u j) ?_
  intro h0
  let b := (isSymmetric_frameEnd u).eigenvectorBasis finrank_euclideanSpace_fin
  have hsum0 : ∑ i : Fin n, ⟪unitEdge u i, b j⟫_ℝ ^ 2 = 0 := by
    have hinner : ⟪b j, frameEnd u (b j)⟫_ℝ = 0 := by
      rw [(isSymmetric_frameEnd u).apply_eigenvectorBasis finrank_euclideanSpace_fin j,
        ← frameEigenvalues_def u, ← h0]
      simp
    rw [frameEnd_apply, inner_sum] at hinner
    have hsum_eq : ∑ i : Fin n, ⟪unitEdge u i, b j⟫_ℝ ^ 2 =
        ∑ i : Fin n, ⟪b j, ⟪unitEdge u i, b j⟫_ℝ • unitEdge u i⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (b j) (unitEdge u i), sq]
    exact hsum_eq.trans hinner
  have horth_e : ∀ i : Fin n, ⟪unitEdge u i, b j⟫_ℝ = 0 := fun i ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_univ i))
  have horth_u : ∀ i : Fin n, ⟪u i, b j⟫_ℝ = 0 := fun i ↦ by
    have hi := horth_e i
    rw [unitEdge_def, real_inner_smul_left, mul_eq_zero] at hi
    exact hi.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hu.ne_zero i)))
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ :=
    hu.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem_orth : b j ∈ (Submodule.span ℝ (Set.range u))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact horth_u i
    | zero => exact inner_zero_left _
    | add a b' _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  rw [hspan] at hmem_orth
  have h00 : ⟪b j, b j⟫_ℝ = 0 := hmem_orth (b j) Submodule.mem_top
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j] at h00
  norm_num at h00

/-- For arbitrary nonzero edge vectors `u`, the frame eigenvalues sum to `n`. -/
theorem sum_frameEigenvalues {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) : ∑ j, frameEigenvalues u j = (n : ℝ) := by
  rw [frameEigenvalues_def,
    ← (isSymmetric_frameEnd u).re_trace_eq_sum_eigenvalues finrank_euclideanSpace_fin]
  simpa only [RCLike.re_to_real] using trace_frameEnd hu

/-- The sorted eigenvalues of the frame operator coincide with the sorted eigenvalues of the unit
Gram matrix `Matrix.gram ℝ (unitEdge u)`. -/
theorem frameEigenvalues_eq_unitGramEigenvalues {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    frameEigenvalues u j =
      (Matrix.isHermitian_gram ℝ (unitEdge u)).eigenvalues₀ ⟨j.1, by simp⟩ := by
  have hchar_end : (frameEnd u).charpoly = (frameMatrix u).charpoly := by
    rw [frameEnd_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.charpoly_toLin (frameMatrix u) _
  have hchar : (frameEnd u).charpoly = (Matrix.gram ℝ (unitEdge u)).charpoly := by
    rw [hchar_end, charpoly_frameMatrix_eq_unitGramMatrix u, unitGramMatrix_def]
  have hlist :
      List.ofFn (frameEigenvalues u) =
        List.ofFn (Matrix.isHermitian_gram ℝ (unitEdge u)).eigenvalues₀ := by
    rw [frameEigenvalues_def,
      ← (isSymmetric_frameEnd u).sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin,
      ← (Matrix.isHermitian_gram ℝ (unitEdge u)).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hget := congrArg (fun l : List ℝ ↦ l[j.1]?) hlist
  have hj_card : j.1 < Fintype.card (Fin n) := by simp
  simp only [List.getElem?_ofFn, j.2, ↓reduceDIte, hj_card, Option.some.injEq] at hget
  exact hget

/-- The sum `σ_k⁺ = μ₀ + ⋯ + μ_{k-1}` of the `k` largest frame/Gram eigenvalues. -/
noncomputable def spectralSumUpper {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), frameEigenvalues u j

/-- Definitional characterization of `spectralSumUpper`. -/
theorem spectralSumUpper_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    spectralSumUpper u k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), frameEigenvalues u j :=
  rfl

/-- For nonzero edge vectors `u`, `σ_n⁺ = n`. -/
theorem spectralSumUpper_self {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) : spectralSumUpper u n = (n : ℝ) := by
  rw [spectralSumUpper_def]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ := by
    ext j
    simp
  rw [hfilt]
  exact sum_frameEigenvalues hu

/-- The sum `σ_k⁻` of the `k` smallest frame/Gram eigenvalues. -/
noncomputable def spectralSumLower {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
    (isSymmetric_frameEnd u).eigenvaluesAsc finrank_euclideanSpace_fin j

/-- Definitional characterization of `spectralSumLower`. -/
theorem spectralSumLower_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    spectralSumLower u k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
        (isSymmetric_frameEnd u).eigenvaluesAsc finrank_euclideanSpace_fin j :=
  rfl

/-- For `k ≤ n`, `σ_k⁻` equals the sum of the `k` tail eigenvalues `μ_{n-k} + ⋯ + μ_{n-1}`. -/
theorem spectralSumLower_eq_sum_tail {n k : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hk : k ≤ n) :
    spectralSumLower u k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - k ≤ (j : ℕ)), frameEigenvalues u j := by
  rw [spectralSumLower_def]
  refine Finset.sum_equiv Fin.revPerm (fun j ↦ ?_) (fun j _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
    omega
  · rw [LinearMap.IsSymmetric.eigenvaluesAsc_def, frameEigenvalues_def, Fin.revPerm_apply]

/-- For nonzero edge vectors `u`, `σ_n⁻ = n`. -/
theorem spectralSumLower_self {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) : spectralSumLower u n = (n : ℝ) := by
  rw [spectralSumLower_eq_sum_tail u le_rfl]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ n - n ≤ (j : ℕ)) = Finset.univ := by
    ext j
    simp
  rw [hfilt]
  exact sum_frameEigenvalues hu

/-- Complementary spectral sum identity: for nonzero edge vectors `u` and `k ≤ n`,
`σ_k⁺ + σ_{n-k}⁻ = n`. -/
theorem spectralSumUpper_add_spectralSumLower_compl {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) (hk : k ≤ n) :
    spectralSumUpper u k + spectralSumLower u (n - k) = (n : ℝ) := by
  rw [spectralSumUpper_def, spectralSumLower_eq_sum_tail u (Nat.sub_le n k)]
  have hfilt :
      Finset.univ.filter (fun j : Fin n ↦ n - (n - k) ≤ (j : ℕ)) =
        Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_sub_self hk]
  rw [hfilt, ← Finset.sum_union]
  · have hunion :
        Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) ∪
          Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (j : ℕ) k
    rw [hunion]
    exact sum_frameEigenvalues hu
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega

end EigenvaluesAndPartialSums

/-! ### Ky Fan Trace and Distance Bounds -/

section KyFanBounds

/-- **Ky Fan trace bounds for the frame operator**: for any edge family `u` and any
`k`-dimensional subspace `L ⊆ ℝ^n`, `σ_k⁻ ≤ tr(Q M) ≤ σ_k⁺`. -/
theorem kyFan_subspaceProjTrace_bounds {n k : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k) :
    spectralSumLower u k ≤ subspaceProjTrace u L ∧
      subspaceProjTrace u L ≤ spectralSumUpper u k := by
  have htr : subspaceProjTrace u L =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (L.starProjection.toLinearMap ∘ₗ frameEnd u ∘ₗ L.starProjection.toLinearMap) := by
    rw [subspaceProjTrace_def, LinearMap.trace_starProjection_comp_starProjection]
  constructor
  · have hlow := (isSymmetric_frameEnd u).sum_eigenvaluesAsc_le_trace_orthogonalProjection
      finrank_euclideanSpace_fin L
    rw [hL, ← spectralSumLower_def, ← htr] at hlow
    exact hlow
  · let b := stdOrthonormalBasis ℝ L
    have hw : Orthonormal ℝ (fun i ↦ (b i : EuclideanSpace ℝ (Fin n))) :=
      b.orthonormal.comp_linearIsometry L.subtypeₗᵢ
    have hup := (isSymmetric_frameEnd u).sum_re_inner_apply_self_le_sum_eigenvalues
      finrank_euclideanSpace_fin hw
    simp only [RCLike.re_to_real, Fintype.card_fin, hL] at hup
    rw [← (isSymmetric_frameEnd u).trace_starProjection_comp_eq_sum_inner L b, ← htr] at hup
    exact hup

/-- **Normalized squared distance bounds (`λ < 1 / 2`)**: for any simplex `u`, any `k`-dimensional
subspace `L`, and `λ < 1 / 2`,
`n λ^2 + (1 - 2 λ) σ_k⁻ ≤ ∑ i, dist (λ u_i) (Q u_i)^2 / dist 0 (u_i)^2 ≤ n λ^2 + (1 - 2 λ) σ_k⁺`.
-/
theorem normalizedProjDistSqSum_bounds_of_lt_half {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k)
    {lam : ℝ} (hlam : lam < 1 / 2) :
    (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumLower u k ≤
        normalizedProjDistSqSum u L lam ∧
      normalizedProjDistSqSum u L lam ≤
        (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumUpper u k := by
  rw [master_projection_identity hu.ne_zero L lam]
  have hpos : 0 ≤ 1 - 2 * lam := by linarith
  obtain ⟨hlo, hhi⟩ := kyFan_subspaceProjTrace_bounds u hL
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Midpoint invariance (`λ = 1 / 2`)**: for any simplex `u` and any subspace `L`,
`∑ i, dist ((1 / 2) • u_i) (Q u_i)^2 / dist 0 (u_i)^2 = n / 4`. -/
theorem normalizedProjDistSqSum_eq_of_eq_half {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    normalizedProjDistSqSum u L (1 / 2) = (n : ℝ) / 4 := by
  rw [master_projection_identity hu.ne_zero L (1 / 2)]
  ring

/-- **Normalized squared distance bounds (`1 / 2 < λ`)**: for any simplex `u`, any
`k`-dimensional subspace `L`, and `1 / 2 < λ`,
`n λ^2 + (1 - 2 λ) σ_k⁺ ≤ ∑ i, dist (λ u_i) (Q u_i)^2 / dist 0 (u_i)^2 ≤ n λ^2 + (1 - 2 λ) σ_k⁻`.
-/
theorem normalizedProjDistSqSum_bounds_of_gt_half {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k)
    {lam : ℝ} (hlam : 1 / 2 < lam) :
    (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumUpper u k ≤
        normalizedProjDistSqSum u L lam ∧
      normalizedProjDistSqSum u L lam ≤
        (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumLower u k := by
  rw [master_projection_identity hu.ne_zero L lam]
  have hneg : 1 - 2 * lam ≤ 0 := by linarith
  obtain ⟨hlo, hhi⟩ := kyFan_subspaceProjTrace_bounds u hL
  exact ⟨by nlinarith, by nlinarith⟩

end KyFanBounds

/-! ### Special Cases `λ = 0`, `λ = 1`, and Cauchy–Schwarz Distance Bounds -/

section GramCasesBounds

/-- **Origin projection case (`λ = 0`)**: for any simplex `u` and `k`-dimensional subspace `L`,
`σ_k⁻ ≤ ∑ i, dist 0 (Q u_i)^2 / dist 0 (u_i)^2 ≤ σ_k⁺`. -/
theorem gram_dist_origin_sq_bounds {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) :
    spectralSumLower u k ≤
        ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 ∧
      ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 ≤
        spectralSumUpper u k := by
  have h := normalizedProjDistSqSum_bounds_of_lt_half hu hL (lam := 0) (by norm_num)
  rw [normalizedProjDistSqSum_def] at h
  simpa only [scaledEdgePt_zero, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, one_mul]
    using h

/-- **Vertex distance case (`λ = 1`)**: for any simplex `u` and `k`-dimensional subspace `L`,
`n - σ_k⁺ ≤ ∑ i, dist (u_i) (Q u_i)^2 / dist 0 (u_i)^2 ≤ n - σ_k⁻`. -/
theorem gram_dist_sub_sq_bounds {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) :
    (n : ℝ) - spectralSumUpper u k ≤
        ∑ i, dist (u i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 ∧
      ∑ i, dist (u i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 ≤
        (n : ℝ) - spectralSumLower u k := by
  have h := normalizedProjDistSqSum_bounds_of_gt_half hu hL (lam := 1) (by norm_num)
  rw [normalizedProjDistSqSum_def] at h
  simp only [scaledEdgePt_one] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma sum_dist_scaledEdgePt_le_sqrt_normalizedProjDistSqSum {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ≤
      √(normalizedProjDistSqSum u L lam) * edgeRmsRadius u := by
  let x : Fin n → ℝ := fun i ↦
    dist (scaledEdgePt u lam i) (L.starProjection (u i)) / dist 0 (u i)
  let y : Fin n → ℝ := fun i ↦ dist 0 (u i)
  have hxy (i : Fin n) : x i * y i = dist (scaledEdgePt u lam i) (L.starProjection (u i)) := by
    have hne : dist 0 (u i) ≠ 0 := by
      rw [dist_zero_left]
      exact norm_ne_zero_iff.mpr (hu i)
    exact div_mul_cancel₀ _ hne
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have hsum_eq :
      ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) = ∑ i, x i * y i :=
    Finset.sum_congr rfl fun i _ ↦ (hxy i).symm
  have hx_sq : ∑ i, x i ^ 2 = normalizedProjDistSqSum u L lam := by
    rw [normalizedProjDistSqSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]
  have hy_sq : √(∑ i, y i ^ 2) = edgeRmsRadius u := by
    rw [edgeRmsRadius_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [y, dist_zero_left]
  rw [hsum_eq, ← hx_sq, ← hy_sq]
  exact hcs

/-- **Distance sum inequality (`λ < 1 / 2`)**: for any simplex `u`, `k`-dimensional subspace
`L`, and `λ < 1 / 2`,
`∑ i, dist (λ u_i) (Q u_i) ≤ √(n λ^2 + (1 - 2 λ) σ_k⁺) * ρ`. -/
theorem gram_dist_sum_le_of_lt_half {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) {lam : ℝ} (hlam : lam < 1 / 2) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ≤
      √((n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumUpper u k) * edgeRmsRadius u := by
  calc
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i))
        ≤ √(normalizedProjDistSqSum u L lam) * edgeRmsRadius u :=
          sum_dist_scaledEdgePt_le_sqrt_normalizedProjDistSqSum hu.ne_zero L lam
    _ ≤ √((n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumUpper u k) * edgeRmsRadius u :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (normalizedProjDistSqSum_bounds_of_lt_half hu hL hlam).2)
            (edgeRmsRadius_nonneg u)

/-- **Distance sum inequality (`1 / 2 < λ`)**: for any simplex `u`, `k`-dimensional subspace
`L`, and `1 / 2 < λ`,
`∑ i, dist (λ u_i) (Q u_i) ≤ √(n λ^2 + (1 - 2 λ) σ_k⁻) * ρ`. -/
theorem gram_dist_sum_le_of_gt_half {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ≤
      √((n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumLower u k) * edgeRmsRadius u := by
  calc
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i))
        ≤ √(normalizedProjDistSqSum u L lam) * edgeRmsRadius u :=
          sum_dist_scaledEdgePt_le_sqrt_normalizedProjDistSqSum hu.ne_zero L lam
    _ ≤ √((n : ℝ) * lam ^ 2 + (1 - 2 * lam) * spectralSumLower u k) * edgeRmsRadius u :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (normalizedProjDistSqSum_bounds_of_gt_half hu hL hlam).2)
            (edgeRmsRadius_nonneg u)

end GramCasesBounds

end Papers.arxiv_2609_01226

end
