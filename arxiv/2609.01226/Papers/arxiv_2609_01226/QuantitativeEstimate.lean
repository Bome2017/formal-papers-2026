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
public import Papers.arxiv_2609_01226.ConverseCharacterization

import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Quantitative Orthogonality Defect Estimate and Sharp Constants

This module formalizes Section 5.3 ("A sharp quantitative estimate") of Quang Hung Tran,
*A Projection Identity for Simplices: Sharp Inequalities, Converse Results, and Affine Projections*
(`arXiv:2609.01226v1`).

For nonzero vectors `u_0, ..., u_{n-1} ∈ ℝ^n` (`n ≥ 2`), let
`Θ = √(∑_{i ≠ j} cos(angle u_i u_j) ^ 2)` measure the departure from mutual orthogonality and let
`Δ(L) = (∑ i, dist 0 (Q u_i) ^ 2 / dist 0 (u_i) ^ 2) - 1` measure the relative projection defect on
a line `L` through the origin. We prove:

* `Θ ^ 2 = ‖frameEnd u - LinearMap.id‖_HS ^ 2 = tr(M^2) - n = tr(G^2) - n`;
* `max_L |Δ(L)| = ‖(frameEnd u - LinearMap.id).toContinuousLinearMap‖`, attained on a
  one-dimensional eigenspace of `frameEnd u`;
* the optimal two-sided quantitative bound `c_n * Θ ≤ max_L |Δ(L)| ≤ √((n - 1) / n) * Θ`, where
  `c_n = (√n)⁻¹` for `n` even and `c_n = (√(n - 1))⁻¹` for `n` odd;
* sharpness of both constants realized by non-orthogonal simplices (`0 < Θ` and
  `LinearIndependent ℝ u`) via Schur–Horn frame realization.

## Main declarations

* `Papers.«arxiv-2609.01226».orthogonalityDefect`: the orthogonality defect `Θ`.
* `Papers.«arxiv-2609.01226».lineNormalizedGap`: the line defect `Δ(L)`.
* `Papers.«arxiv-2609.01226».quantitativeLowerConst`: the sharp lower constant `c_n`.
* `Papers.«arxiv-2609.01226».orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq`,
  `Papers.«arxiv-2609.01226».lineNormalizedGap_eq_rayleigh`,
  `Papers.«arxiv-2609.01226».isGreatest_abs_lineNormalizedGap`,
  `Papers.«arxiv-2609.01226».sSup_abs_lineNormalizedGap_eq_opNorm`: exact Hilbert–Schmidt and
  operator-norm formulas (with attainment of the maximum).
* `Papers.«arxiv-2609.01226».quantitative_upper_bound`,
  `Papers.«arxiv-2609.01226».quantitative_lower_bound`,
  `Papers.«arxiv-2609.01226».quantitative_bounds`: the sharp two-sided quantitative estimates.
* `Papers.«arxiv-2609.01226».quantitative_upper_sharp`,
  `Papers.«arxiv-2609.01226».quantitative_lower_sharp`: sharpness of both constants on genuine
  non-orthogonal simplices.

## Source correspondence

`projection_identity_simplices.tex` (Section 5.3,
`\label{sec:converse}`, `arXiv:2609.01226v1`):
* Definitions of `Θ` and `Δ(L)` (lines 560–567) → `orthogonalityDefect`, `lineNormalizedGap`.
* `\label{thm:quantitative}` (`\eqref{eq:quantitative}`, lines 569–645) →
  `quantitativeLowerConst`, `orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq`,
  `lineNormalizedGap_eq_rayleigh`, `isGreatest_abs_lineNormalizedGap`,
  `sSup_abs_lineNormalizedGap_eq_opNorm`, `quantitative_upper_bound`, `quantitative_lower_bound`,
  `quantitative_bounds`, `quantitative_upper_sharp`, `quantitative_lower_sharp`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Quantitative Defect Carriers and Exact Norm Identities -/

section DefectDefinitions

/-- The orthogonality defect `Θ = √(∑_{i ≠ j} cos(angle u_i u_j) ^ 2)` of an edge family `u`. -/
noncomputable def orthogonalityDefect {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
    Real.cos (InnerProductGeometry.angle (u p.1) (u p.2)) ^ 2)

theorem orthogonalityDefect_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    orthogonalityDefect u =
      √(∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        Real.cos (InnerProductGeometry.angle (u p.1) (u p.2)) ^ 2) :=
  rfl

theorem orthogonalityDefect_nonneg {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    0 ≤ orthogonalityDefect u :=
  Real.sqrt_nonneg _

/-- The line-normalized projection gap `Δ(L) = (∑ i, dist 0 (Q u_i)^2 / dist 0 (u_i)^2) - 1`. -/
noncomputable def lineNormalizedGap {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2) - 1

theorem lineNormalizedGap_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    lineNormalizedGap u L =
      (∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2) - 1 :=
  rfl

/-- The sharp lower constant `c_n`: `1 / √n` when `n` is even and `1 / √(n - 1)` when `n` is
odd. -/
noncomputable def quantitativeLowerConst (n : ℕ) : ℝ :=
  if Even n then (√(n : ℝ))⁻¹ else (√((n : ℝ) - 1))⁻¹

theorem quantitativeLowerConst_even {n : ℕ} (hn : Even n) :
    quantitativeLowerConst n = (√(n : ℝ))⁻¹ := by
  simp [quantitativeLowerConst, hn]

theorem quantitativeLowerConst_odd {n : ℕ} (hn : ¬ Even n) :
    quantitativeLowerConst n = (√((n : ℝ) - 1))⁻¹ := by
  simp [quantitativeLowerConst, hn]

theorem quantitativeLowerConst_nonneg (n : ℕ) : 0 ≤ quantitativeLowerConst n := by
  by_cases hn : Even n
  · rw [quantitativeLowerConst_even hn]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · rw [quantitativeLowerConst_odd hn]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- For nonzero edge vectors `u`, `Θ ^ 2 = ‖frameEnd u - LinearMap.id‖_HS ^ 2`. -/
theorem orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    orthogonalityDefect u ^ 2 = hilbertSchmidtNorm (frameEnd u - LinearMap.id) ^ 2 := by
  let X := frameEnd u - LinearMap.id
  have hX_symm : X.IsSymmetric := (isSymmetric_frameEnd u).sub LinearMap.IsSymmetric.id
  have hhs : hilbertSchmidtNorm X ^ 2 =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (frameEnd u ∘ₗ frameEnd u) - (n : ℝ) := by
    rw [hilbertSchmidtNorm_sq, hX_symm.adjoint_eq]
    have hcomp : X ∘ₗ X = frameEnd u ∘ₗ frameEnd u - (2 : ℝ) • frameEnd u + LinearMap.id := by
      dsimp [X]
      ext1 x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
        map_sub, two_smul]
      abel
    rw [hcomp, map_add, map_sub, map_smul, trace_frameEnd hu, LinearMap.trace_id,
      finrank_euclideanSpace_fin, smul_eq_mul]
    ring
  have htr_M2 :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (frameEnd u ∘ₗ frameEnd u) =
        (unitGramMatrix u * unitGramMatrix u).trace := by
    rw [frameEnd_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      Matrix.trace_toLin_eq, frameMatrix_def, unitGramMatrix_eq_transpose_mul]
    let E := unitEdgeMatrix u
    have hmul : (E * Eᵀ * (E * Eᵀ)).trace = (Eᵀ * E * (Eᵀ * E)).trace := by
      rw [Matrix.mul_assoc E Eᵀ (E * Eᵀ), Matrix.trace_mul_comm E (Eᵀ * (E * Eᵀ)),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact hmul
  have htr_G2 : (unitGramMatrix u * unitGramMatrix u).trace =
      ∑ i : Fin n, ∑ j : Fin n, unitGramMatrix u i j ^ 2 := by
    change ∑ i : Fin n, (unitGramMatrix u * unitGramMatrix u) i i =
      ∑ i : Fin n, ∑ j : Fin n, unitGramMatrix u i j ^ 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : unitGramMatrix u j i = unitGramMatrix u i j := by
      simp [unitGramMatrix_def, Matrix.gram_apply, real_inner_comm]
    rw [hsymm, sq]
  have hoff_sum :
      ∑ i : Fin n, ∑ j : Fin n, unitGramMatrix u i j ^ 2 =
        (n : ℝ) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          Real.cos (InnerProductGeometry.angle (u p.1) (u p.2)) ^ 2 := by
    have hdiag (i : Fin n) : unitGramMatrix u i i ^ 2 = 1 := by
      rw [unitGramMatrix_def, Matrix.gram_apply, real_inner_self_eq_norm_sq, norm_unitEdge (hu i)]
      norm_num
    have hoff (i j : Fin n) :
        unitGramMatrix u i j ^ 2 = Real.cos (InnerProductGeometry.angle (u i) (u j)) ^ 2 := by
      rw [unitGramMatrix_def, Matrix.gram_apply, unitEdge_def, unitEdge_def, real_inner_smul_left,
        real_inner_smul_right]
      have hi : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr (hu i)
      have hj : ‖u j‖ ≠ 0 := norm_ne_zero_iff.mpr (hu j)
      have hcos : Real.cos (InnerProductGeometry.angle (u i) (u j)) =
          ⟪u i, u j⟫_ℝ / (‖u i‖ * ‖u j‖) := by
        rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (u i) (u j),
          mul_div_cancel_right₀ _ (mul_ne_zero hi hj)]
      rw [hcos]
      congr 1
      field_simp [hi, hj]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, unitGramMatrix u i j ^ 2 =
        (∑ i : Fin n, unitGramMatrix u i i ^ 2) +
          ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, unitGramMatrix u p.1 p.2 ^ 2 := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, unitGramMatrix u i j ^ 2
            = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ,
                unitGramMatrix u p.1 p.2 ^ 2 :=
              (Finset.sum_product' Finset.univ Finset.univ
                (fun i j ↦ unitGramMatrix u i j ^ 2)).symm
        _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).diag ∪ (Finset.univ : Finset (Fin n)).offDiag,
              unitGramMatrix u p.1 p.2 ^ 2 := by rw [Finset.diag_union_offDiag]
        _ = (∑ p ∈ (Finset.univ : Finset (Fin n)).diag, unitGramMatrix u p.1 p.2 ^ 2) +
              ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
                unitGramMatrix u p.1 p.2 ^ 2 :=
              Finset.sum_union (Finset.disjoint_diag_offDiag _)
        _ = (∑ i : Fin n, unitGramMatrix u i i ^ 2) +
              ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
                unitGramMatrix u p.1 p.2 ^ 2 := by
              rw [Finset.sum_diag]
    rw [hsplit]
    simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ hoff p.1 p.2
  rw [orthogonalityDefect_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hhs,
    htr_M2, htr_G2, hoff_sum]
  ring

/-- For nonzero edge vectors `u` and any unit vector `w`,
`Δ(ℝ ∙ w) = ⟪w, (frameEnd u - LinearMap.id) w⟫_ℝ`. -/
theorem lineNormalizedGap_eq_rayleigh {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) :
    lineNormalizedGap u (ℝ ∙ w) =
      ⟪w, (frameEnd u - LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) w⟫_ℝ := by
  have hid := master_projection_identity hu (ℝ ∙ w) 0
  rw [normalizedProjDistSqSum_def] at hid
  simp only [scaledEdgePt_zero, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, one_mul]
    at hid
  rw [lineNormalizedGap_def, hid, subspaceProjTrace_def,
    trace_span_singleton_comp (isSymmetric_frameEnd u) hw, LinearMap.sub_apply, LinearMap.id_apply,
    inner_sub_right, real_inner_self_eq_norm_sq, hw, one_pow]

/-- Any symmetric operator `T` on `ℝ^n` has Hilbert–Schmidt squared norm equal to the sum of
squares of its eigenvalues. -/
theorem hilbertSchmidtNorm_sq_eq_sum_eigenvalues_sq {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric) :
    hilbertSchmidtNorm T ^ 2 = ∑ j : Fin n, hT.eigenvalues finrank_euclideanSpace_fin j ^ 2 := by
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  rw [hilbertSchmidtNorm_sq]
  have htr := T.trace_adjoint_comp_self_eq_sum_norm_apply_sq b
  rw [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [htr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin j, RCLike.ofReal_real_eq_id, id_eq,
    norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one, sq_abs]

private lemma opNorm_le_of_isSymmetric_eigenvalues {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric)
    {M : ℝ} (hbound : ∀ j : Fin n, |hT.eigenvalues finrank_euclideanSpace_fin j| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    |⟪x, T x⟫_ℝ| ≤ M * ‖x‖ ^ 2 := by
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  have hdiag := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace_fin x
  rw [RCLike.re_to_real, real_inner_comm] at hdiag
  rw [hdiag]
  calc
    |∑ j : Fin n, hT.eigenvalues finrank_euclideanSpace_fin j * ‖b.repr x j‖ ^ 2|
        ≤ ∑ j : Fin n, |hT.eigenvalues finrank_euclideanSpace_fin j * ‖b.repr x j‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |hT.eigenvalues finrank_euclideanSpace_fin j| * ‖b.repr x j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b.repr x j‖)]
    _ ≤ ∑ j : Fin n, M * ‖b.repr x j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbound j) (sq_nonneg _)
    _ = M * ‖x‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [b.repr_apply_apply]
          exact b.sum_sq_norm_inner_right x

private lemma opNorm_eq_sup'_abs_of_eigenbasis {n : ℕ} (hn : 1 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (hT : ∀ j : Fin n, T (b j) = μ j • b j) :
    ‖T.toContinuousLinearMap‖ =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ |μ j|) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.sup' hne (fun j : Fin n ↦ |μ j|)
  have hm_nonneg : 0 ≤ m :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin n ↦ |μ j|) (Finset.mem_univ ⟨0, hn⟩))
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ |μ j|)
  have hm_eq : m = |μ j₀| := hj₀
  refine le_antisymm ?_ ?_
  · refine T.toContinuousLinearMap.opNorm_le_bound hm_nonneg fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (m * ‖x‖) ^ 2 := by
      rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis T b hT x, mul_pow]
      have hsum_le : ∑ j : Fin n, ‖μ j‖ ^ 2 * ‖b.repr x j‖ ^ 2 ≤
          ∑ j : Fin n, m ^ 2 * ‖b.repr x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : |μ j| ≤ m := Finset.le_sup' (fun i : Fin n ↦ |μ i|) (Finset.mem_univ j)
        have hsq_le : ‖μ j‖ ^ 2 ≤ m ^ 2 := by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      have hparseval : ∑ j : Fin n, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
        simp_rw [b.repr_apply_apply]
        exact b.sum_sq_norm_inner_right x
      rw [← Finset.mul_sum, hparseval] at hsum_le
      exact hsum_le
    exact le_of_sq_le_sq hsq (mul_nonneg hm_nonneg (norm_nonneg x))
  · have hnorm : ‖T (b j₀)‖ = m := by
      rw [hT j₀, norm_smul, Real.norm_eq_abs, b.orthonormal.1 j₀, mul_one, hm_eq]
    calc
      m = ‖T.toContinuousLinearMap (b j₀)‖ := hnorm.symm
      _ ≤ ‖T.toContinuousLinearMap‖ * ‖b j₀‖ := T.toContinuousLinearMap.le_opNorm _
      _ = ‖T.toContinuousLinearMap‖ := by rw [b.orthonormal.1 j₀, mul_one]

/-- For `1 ≤ n` and nonzero `u`, `{ |Δ(L)| | dim L = 1 }` has a maximum (`IsGreatest`), equal to
the operator norm `‖(frameEnd u - LinearMap.id).toContinuousLinearMap‖` and to
`max_j |μ_j(frameEnd u - LinearMap.id)|`. -/
theorem isGreatest_abs_lineNormalizedGap {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := frameEnd u - LinearMap.id
    let hX : X.IsSymmetric := (isSymmetric_frameEnd u).sub LinearMap.IsSymmetric.id
    let m : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j : Fin n ↦ |hX.eigenvalues finrank_euclideanSpace_fin j|)
    IsGreatest
        { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r }
        m ∧
      m = ‖X.toContinuousLinearMap‖ := by
  let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := frameEnd u - LinearMap.id
  have hX : X.IsSymmetric := (isSymmetric_frameEnd u).sub LinearMap.IsSymmetric.id
  let μ : Fin n → ℝ := hX.eigenvalues finrank_euclideanSpace_fin
  let b := hX.eigenvectorBasis finrank_euclideanSpace_fin
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.sup' hne (fun j : Fin n ↦ |μ j|)
  have hm_nonneg : 0 ≤ m :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin n ↦ |μ j|) (Finset.mem_univ ⟨0, hn⟩))
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ |μ j|)
  have hm_eq : m = |μ j₀| := hj₀
  have hmem : m ∈ { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } := by
    let w : EuclideanSpace ℝ (Fin n) := b j₀
    have hw_norm : ‖w‖ = 1 := b.orthonormal.1 j₀
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; norm_num)
    refine ⟨ℝ ∙ w, finrank_span_singleton hw_ne, ?_⟩
    rw [lineNormalizedGap_eq_rayleigh hu hw_norm]
    have hXw : X w = μ j₀ • w := by
      dsimp [w, b, μ]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        hX.apply_eigenvectorBasis finrank_euclideanSpace_fin j₀
    rw [hXw, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one,
      hm_eq]
  have hupper : ∀ r ∈ { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r }, r ≤ m := by
    rintro r ⟨L, hL, rfl⟩
    have hL_pos : 0 < Module.finrank ℝ L := by omega
    have hL_ne : L ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hL_pos
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
    let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hw_mem : w ∈ L := L.smul_mem _ hv_mem
    have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hv_ne
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; norm_num)
    have hLw : L = ℝ ∙ w := by
      have hwL : ℝ ∙ w ≤ L := (Submodule.span_singleton_le_iff_mem w L).mpr hw_mem
      exact (Submodule.eq_of_le_of_finrank_eq hwL (by rw [finrank_span_singleton hw_ne, hL])).symm
    rw [hLw, lineNormalizedGap_eq_rayleigh hu hw_norm]
    have hle := opNorm_le_of_isSymmetric_eigenvalues hX
      (fun j ↦ show |hX.eigenvalues finrank_euclideanSpace_fin j| ≤ m from
        Finset.le_sup' (fun i : Fin n ↦ |μ i|) (Finset.mem_univ j)) w
    simpa only [hw_norm, one_pow, mul_one] using hle
  have hop_norm : m = ‖X.toContinuousLinearMap‖ := by
    refine (opNorm_eq_sup'_abs_of_eigenbasis hn X b μ fun j ↦ ?_).symm
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hX.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  exact ⟨⟨hmem, hupper⟩, hop_norm⟩

/-- For `1 ≤ n` and nonzero `u`,
`sSup { |Δ(L)| | dim L = 1 } = ‖(frameEnd u - LinearMap.id).toContinuousLinearMap‖`. -/
theorem sSup_abs_lineNormalizedGap_eq_opNorm {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } =
      ‖(frameEnd u - LinearMap.id).toContinuousLinearMap‖ := by
  obtain ⟨hgreat, hop⟩ := isGreatest_abs_lineNormalizedGap hn hu
  exact hgreat.csSup_eq.trans hop

end DefectDefinitions

/-! ### Optimal Upper and Lower Quantitative Bounds -/

section QuantitativeBounds

private lemma eigensum_upper_bound {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (htr : ∑ j : Fin n, μ j = 0) :
    let m : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ |μ j|)
    m ^ 2 ≤ (((n : ℝ) - 1) / (n : ℝ)) * ∑ j : Fin n, μ j ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.sup' hne (fun j : Fin n ↦ |μ j|)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ |μ j|)
  have hm_eq : m = |μ j₀| := hj₀
  let s : ℝ := if 0 ≤ μ j₀ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  let y : Fin n → ℝ := fun j ↦ s * μ j
  have hy_j₀ : y j₀ = m := by
    dsimp [y, s]
    rw [hm_eq]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
  have hy_sum : ∑ j : Fin n, y j = 0 := by
    simp_rw [y, ← Finset.mul_sum, htr, mul_zero]
  have hy_tail : ∑ j ∈ Finset.univ.erase j₀, y j = -m := by
    have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j₀)
    rw [hy_sum, hy_j₀] at hsplit
    linarith
  have hy_sq_sum : ∑ j ∈ Finset.univ.erase j₀, y j ^ 2 = (∑ j : Fin n, μ j ^ 2) - m ^ 2 := by
    have hysq : ∀ j, y j ^ 2 = μ j ^ 2 := fun j ↦ by
      dsimp [y]
      rw [mul_pow, hs_sq, one_mul]
    simp_rw [hysq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ μ j ^ 2) (Finset.mem_univ j₀)
    have hj₀_sq : μ j₀ ^ 2 = m ^ 2 := by
      rw [hm_eq, sq_abs]
    linarith
  have hcard : ((Finset.univ.erase j₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase j₀) (f := y)
  rw [hy_tail, neg_sq, hcard, hy_sq_sum] at hcs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  nlinarith

private lemma eigensum_lower_bound {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (htr : ∑ j : Fin n, μ j = 0) :
    let m : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ |μ j|)
    quantitativeLowerConst n ^ 2 * ∑ j : Fin n, μ j ^ 2 ≤ m ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.sup' hne (fun j : Fin n ↦ |μ j|)
  have hm_nonneg : 0 ≤ m :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin n ↦ |μ j|) (Finset.mem_univ ⟨0, by omega⟩))
  have hm_le (j : Fin n) : |μ j| ≤ m :=
    Finset.le_sup' (fun i : Fin n ↦ |μ i|) (Finset.mem_univ j)
  by_cases heven : Even n
  · rw [quantitativeLowerConst_even heven]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_const : (√(n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hsq_const]
    have hsum_le : ∑ j : Fin n, μ j ^ 2 ≤ (n : ℝ) * m ^ 2 := by
      calc
        ∑ j : Fin n, μ j ^ 2
            ≤ ∑ _j : Fin n, m ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs (μ j)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hm_le j) 2
        _ = (n : ℝ) * m ^ 2 := by simp
    rw [inv_mul_eq_div, div_le_iff₀ hn_pos]
    nlinarith
  · rw [quantitativeLowerConst_odd heven]
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq_const : (√((n : ℝ) - 1))⁻¹ ^ 2 = ((n : ℝ) - 1)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hnm1_pos.le]
    rw [hsq_const]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
    have hnr : n = 2 * r + 1 := hr
    let P := Finset.univ.filter (fun j : Fin n ↦ 0 ≤ μ j)
    let N := Finset.univ.filter (fun j : Fin n ↦ μ j < 0)
    have hdisj : Disjoint P N := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith
    have hunion : P ∪ N = Finset.univ := by
      ext j
      simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt 0 (μ j)
    have hcard_tot : P.card + N.card = 2 * r + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin, hnr]
    have hsum_abs_eq : ∑ j ∈ P, |μ j| = ∑ j ∈ N, |μ j| := by
      have hP : ∑ j ∈ P, |μ j| = ∑ j ∈ P, μ j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact abs_of_nonneg hj
      have hN : ∑ j ∈ N, |μ j| = -∑ j ∈ N, μ j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact abs_of_neg hj
      have hPN : ∑ j ∈ P, μ j + ∑ j ∈ N, μ j = 0 := by
        rw [← Finset.sum_union hdisj, hunion, htr]
      linarith
    have htot_abs : ∑ j : Fin n, |μ j| = 2 * ∑ j ∈ P, |μ j| := by
      rw [← hunion, Finset.sum_union hdisj, hsum_abs_eq]
      ring
    have hclass_le : ∑ j ∈ P, |μ j| ≤ (r : ℝ) * m := by
      rcases le_or_gt P.card r with hP | hP
      · calc
          ∑ j ∈ P, |μ j| ≤ ∑ _j ∈ P, m := Finset.sum_le_sum fun j _ ↦ hm_le j
          _ = (P.card : ℝ) * m := by simp
          _ ≤ (r : ℝ) * m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP) hm_nonneg
      · have hN : N.card ≤ r := by omega
        calc
          ∑ j ∈ P, |μ j| = ∑ j ∈ N, |μ j| := hsum_abs_eq
          _ ≤ ∑ _j ∈ N, m := Finset.sum_le_sum fun j _ ↦ hm_le j
          _ = (N.card : ℝ) * m := by simp
          _ ≤ (r : ℝ) * m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hm_nonneg
    have h2r : (2 : ℝ) * (r : ℝ) = (n : ℝ) - 1 := by
      have hnr_cast : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hnr
      linarith
    have hsum_sq_le : ∑ j : Fin n, μ j ^ 2 ≤ ((n : ℝ) - 1) * m ^ 2 := by
      calc
        ∑ j : Fin n, μ j ^ 2
            = ∑ j : Fin n, |μ j| * |μ j| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← sq_abs (μ j), sq]
        _ ≤ ∑ j : Fin n, m * |μ j| :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hm_le j) (abs_nonneg _)
        _ = m * ∑ j : Fin n, |μ j| := by rw [Finset.mul_sum]
        _ ≤ m * (((n : ℝ) - 1) * m) := by
              refine mul_le_mul_of_nonneg_left ?_ hm_nonneg
              rw [htot_abs, ← h2r]
              linarith
        _ = ((n : ℝ) - 1) * m ^ 2 := by ring
    rw [inv_mul_eq_div, div_le_iff₀ hnm1_pos]
    nlinarith

/-- **Quantitative upper bound**: for `n ≥ 2` and nonzero vectors `u_0, ..., u_{n-1} ∈ ℝ^n`,
`max_L |Δ(L)| ≤ √((n - 1) / n) * Θ`. -/
theorem quantitative_upper_bound {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } ≤
      √(((n : ℝ) - 1) / (n : ℝ)) * orthogonalityDefect u := by
  let X := frameEnd u - LinearMap.id
  have hX : X.IsSymmetric := (isSymmetric_frameEnd u).sub LinearMap.IsSymmetric.id
  let μ := hX.eigenvalues finrank_euclideanSpace_fin
  have htr : ∑ j : Fin n, μ j = 0 := by
    have hre := hX.re_trace_eq_sum_eigenvalues finrank_euclideanSpace_fin
    have hXtr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X = 0 := by
      dsimp [X]
      rw [map_sub, trace_frameEnd hu, LinearMap.trace_id, finrank_euclideanSpace_fin, sub_self]
    rw [RCLike.re_to_real, hXtr] at hre
    exact hre.symm
  obtain ⟨hgreat, _⟩ := isGreatest_abs_lineNormalizedGap (by omega : 1 ≤ n) hu
  rw [hgreat.csSup_eq]
  have hsq_le := eigensum_upper_bound hn htr
  dsimp only at hsq_le
  rw [← hilbertSchmidtNorm_sq_eq_sum_eigenvalues_sq hX,
    ← orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq hu] at hsq_le
  have hnm1 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have hnm1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact div_nonneg hnm1_nonneg (Nat.cast_nonneg n)
  have hsq' : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |μ j|)) ^ 2 ≤
      (√(((n : ℝ) - 1) / (n : ℝ)) * orthogonalityDefect u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnm1]
    exact hsq_le
  exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (orthogonalityDefect_nonneg u))

/-- **Quantitative lower bound**: for `n ≥ 2` and nonzero vectors `u_0, ..., u_{n-1} ∈ ℝ^n`,
`c_n * Θ ≤ max_L |Δ(L)|`. -/
theorem quantitative_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    quantitativeLowerConst n * orthogonalityDefect u ≤
      sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } := by
  let X := frameEnd u - LinearMap.id
  have hX : X.IsSymmetric := (isSymmetric_frameEnd u).sub LinearMap.IsSymmetric.id
  let μ := hX.eigenvalues finrank_euclideanSpace_fin
  have htr : ∑ j : Fin n, μ j = 0 := by
    have hre := hX.re_trace_eq_sum_eigenvalues finrank_euclideanSpace_fin
    have hXtr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X = 0 := by
      dsimp [X]
      rw [map_sub, trace_frameEnd hu, LinearMap.trace_id, finrank_euclideanSpace_fin, sub_self]
    rw [RCLike.re_to_real, hXtr] at hre
    exact hre.symm
  obtain ⟨hgreat, _⟩ := isGreatest_abs_lineNormalizedGap (by omega : 1 ≤ n) hu
  rw [hgreat.csSup_eq]
  have hsq_le := eigensum_lower_bound hn htr
  dsimp only at hsq_le
  rw [← hilbertSchmidtNorm_sq_eq_sum_eigenvalues_sq hX,
    ← orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq hu] at hsq_le
  have hm_nonneg : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |μ j|) :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j : Fin n ↦ |μ j|) (Finset.mem_univ ⟨0, by omega⟩))
  rw [← mul_pow] at hsq_le
  exact le_of_sq_le_sq hsq_le hm_nonneg

/-- **Two-sided quantitative orthogonality defect estimate**: for `n ≥ 2` and nonzero vectors
`u_0, ..., u_{n-1} ∈ ℝ^n`, `c_n * Θ ≤ max_L |Δ(L)| ≤ √((n - 1) / n) * Θ`. -/
theorem quantitative_bounds {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    let m := sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r }
    quantitativeLowerConst n * orthogonalityDefect u ≤ m ∧
      m ≤ √(((n : ℝ) - 1) / (n : ℝ)) * orthogonalityDefect u :=
  ⟨quantitative_lower_bound hn hu, quantitative_upper_bound hn hu⟩

end QuantitativeBounds

/-! ### Sharpness of Both Quantitative Constants via Extremal Spectra -/

section Sharpness

private lemma diagonal_toEuclideanLin_basisFun {n : ℕ} (d : Fin n → ℝ) (j : Fin n) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ j) =
      d j • EuclideanSpace.basisFun (Fin n) ℝ j := by
  ext i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.basisFun_apply]
  change d i * (EuclideanSpace.single j (1 : ℝ)) i = d j * (EuclideanSpace.single j (1 : ℝ)) i
  rw [EuclideanSpace.single, PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma exists_unit_simplex_with_spectrum {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (hy_sum : ∑ j : Fin n, y j = 0) (hy_pos : ∀ j : Fin n, 0 < 1 + (1 / 2 : ℝ) * y j)
    (hy_ne : ∃ j : Fin n, y j ≠ 0) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧ 0 < orthogonalityDefect u ∧
      sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } =
        (1 / 2 : ℝ) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |y j|) ∧
      orthogonalityDefect u = (1 / 2 : ℝ) * √(∑ j : Fin n, y j ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let d : Fin n → ℝ := fun j ↦ 1 + (1 / 2 : ℝ) * y j
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.diagonal d).toEuclideanLin
  have hT_symm : T.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    exact Matrix.isHermitian_diagonal d
  have hT_diag (j : Fin n) : T (b j) = d j • b j := diagonal_toEuclideanLin_basisFun d j
  have hT_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪x, T x⟫_ℝ := by
    intro x hx
    have hquad := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis T b hT_diag x
    rw [RCLike.re_to_real, real_inner_comm] at hquad
    rw [hquad]
    have hx_sq : 0 < ∑ j : Fin n, ‖b.repr x j‖ ^ 2 := by
      have hpars : ∑ j : Fin n, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
        simp_rw [b.repr_apply_apply]
        exact b.sum_sq_norm_inner_right x
      rw [hpars]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_sq.ne'
    have hterm_pos : 0 < d j₁ * ‖b.repr x j₁‖ ^ 2 :=
      mul_pos (hy_pos j₁) (lt_of_le_of_ne (sq_nonneg _) hj₁.symm)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun j ↦ d j * ‖b.repr x j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (show 0 ≤ d j from (hy_pos j).le) (sq_nonneg _))
        (Finset.mem_univ j₁))
  have hT_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) T = (n : ℝ) := by
    rw [LinearMap.trace_eq_sum_inner T b]
    have hterm (j : Fin n) : ⟪b j, T (b j)⟫_ℝ = d j := by
      rw [hT_diag j, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j,
        one_pow, mul_one]
    simp_rw [hterm, d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, hy_sum, mul_zero, add_zero]
  obtain ⟨u, hu_norm, hu_li, hframe⟩ := exists_unit_frame_of_posDef_trace_eq hT_symm hT_pos hT_tr
  have hu_ne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
    have h1 := hu_norm i
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := frameEnd u - LinearMap.id
  have hX_diag (j : Fin n) : X (b j) = ((1 / 2 : ℝ) * y j) • b j := by
    rw [show X (b j) = frameEnd u (b j) - b j from rfl, hframe, hT_diag j]
    dsimp [d]
    rw [add_smul, one_smul, add_sub_cancel_left]
  have hhs_sq : hilbertSchmidtNorm X ^ 2 = (1 / 4 : ℝ) * ∑ j : Fin n, y j ^ 2 := by
    rw [hilbertSchmidtNorm_sq]
    have htr := X.trace_adjoint_comp_self_eq_sum_norm_apply_sq b
    rw [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX_diag j, norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one, sq_abs, mul_pow]
    ring
  have hTheta : orthogonalityDefect u = (1 / 2 : ℝ) * √(∑ j : Fin n, y j ^ 2) := by
    have hsq : orthogonalityDefect u ^ 2 = ((1 / 2 : ℝ) * √(∑ j : Fin n, y j ^ 2)) ^ 2 := by
      rw [orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq hu_ne, hhs_sq, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      norm_num
    have hrhs : 0 ≤ (1 / 2 : ℝ) * √(∑ j : Fin n, y j ^ 2) := by positivity
    rw [← Real.sqrt_sq (orthogonalityDefect_nonneg u), hsq, Real.sqrt_sq hrhs]
  have hTheta_pos : 0 < orthogonalityDefect u := by
    rw [hTheta]
    obtain ⟨j₁, hj₁⟩ := hy_ne
    have hsum_pos : 0 < ∑ j : Fin n, y j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₁)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ j₁))
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hsum_pos)
  have hop_eq :
      sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } =
        (1 / 2 : ℝ) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |y j|) := by
    rw [sSup_abs_lineNormalizedGap_eq_opNorm (by omega : 1 ≤ n) hu_ne,
      opNorm_eq_sup'_abs_of_eigenbasis (by omega : 1 ≤ n) X b (fun j ↦ (1 / 2 : ℝ) * y j) hX_diag]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ |y j|)
    have h1 : Finset.univ.sup' hne (fun j : Fin n ↦ |(1 / 2 : ℝ) * y j|) ≤
        (1 / 2 : ℝ) * Finset.univ.sup' hne (fun j : Fin n ↦ |y j|) := by
      refine Finset.sup'_le hne _ fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ |y i|) (Finset.mem_univ j))
        (by norm_num)
    have h2 : (1 / 2 : ℝ) * Finset.univ.sup' hne (fun j : Fin n ↦ |y j|) ≤
        Finset.univ.sup' hne (fun j : Fin n ↦ |(1 / 2 : ℝ) * y j|) := by
      rw [hj₁]
      have hle := Finset.le_sup' (fun i ↦ |(1 / 2 : ℝ) * y i|) (Finset.mem_univ j₁)
      rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
    exact le_antisymm h1 h2
  exact ⟨u, hu_norm, hu_li, hTheta_pos, hop_eq, hTheta⟩

/-- **Sharpness of the quantitative upper constant `√((n - 1) / n)`**: for every `n ≥ 2`, there
exists a non-orthogonal simplex edge family `u` of unit vectors attaining equality in
`quantitative_upper_bound` with `0 < Θ`. -/
theorem quantitative_upper_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧ 0 < orthogonalityDefect u ∧
      sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } =
        √(((n : ℝ) - 1) / (n : ℝ)) * orthogonalityDefect u := by
  let y : Fin n → ℝ := fun j ↦ if j = ⟨0, by omega⟩ then 1 else -((n : ℝ) - 1)⁻¹
  have hnm1_ge : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinv_le : ((n : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnm1_ge
  have hy_sum : ∑ j : Fin n, y j = 0 := by
    let j₀ : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ j₀)]
    have hy0 : y j₀ = 1 := by simp [y, j₀]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, y j = ∑ _j ∈ Finset.univ.erase j₀, -((n : ℝ) - 1)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by simp [y, j₀, (Finset.mem_erase.mp hj).1]
    have hcard : ((Finset.univ.erase j₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hy0, hrest, Finset.sum_const, nsmul_eq_mul, hcard, mul_neg, mul_inv_cancel₀ hnm1_pos.ne',
      add_neg_cancel]
  have hy_pos : ∀ j : Fin n, 0 < 1 + (1 / 2 : ℝ) * y j := fun j ↦ by
    dsimp [y]
    split_ifs
    · norm_num
    · have hinv_nonneg : 0 ≤ ((n : ℝ) - 1)⁻¹ := inv_nonneg.mpr hnm1_pos.le
      linarith
  have hy_ne : ∃ j : Fin n, y j ≠ 0 := ⟨⟨0, by omega⟩, by simp [y]⟩
  obtain ⟨u, hu_norm, hu_li, hTheta_pos, hop, hTheta⟩ :=
    exists_unit_simplex_with_spectrum hn y hy_sum hy_pos hy_ne
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |y j|) = 1 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine le_antisymm (Finset.sup'_le hne _ fun j _ ↦ ?_) ?_
    · dsimp [y]
      split_ifs
      · norm_num
      · rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr hnm1_pos.le)]
        exact hinv_le
    · have h0 := Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      simpa [y] using h0
  have hsum_sq : ∑ j : Fin n, y j ^ 2 = (n : ℝ) / ((n : ℝ) - 1) := by
    let j₀ : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ y j ^ 2) (Finset.mem_univ j₀)]
    have hy0 : y j₀ ^ 2 = 1 := by simp [y, j₀]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, y j ^ 2 =
        ∑ _j ∈ Finset.univ.erase j₀, (((n : ℝ) - 1)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [show y j = -((n : ℝ) - 1)⁻¹ from by simp [y, j₀, (Finset.mem_erase.mp hj).1], neg_sq]
    have hcard : ((Finset.univ.erase j₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hy0, hrest, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [hnm1_pos.ne']
    ring
  refine ⟨u, hu_norm, hu_li, hTheta_pos, ?_⟩
  rw [hop, hsup, mul_one, hTheta, hsum_sq, mul_left_comm, ← Real.sqrt_mul (by positivity)]
  have hprod : (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) = 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [hn_pos.ne', hnm1_pos.ne']
  rw [hprod, Real.sqrt_one, mul_one]

/-- **Sharpness of the quantitative lower constant `c_n`**: for every `n ≥ 2`, there exists a
non-orthogonal simplex edge family `u` of unit vectors attaining equality in
`quantitative_lower_bound` with `0 < Θ`. -/
theorem quantitative_lower_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧ 0 < orthogonalityDefect u ∧
      sSup { r : ℝ | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ L = 1 ∧ |lineNormalizedGap u L| = r } =
        quantitativeLowerConst n * orthogonalityDefect u := by
  by_cases heven : Even n
  · obtain ⟨r, hr⟩ := heven
    have hn2r : n = 2 * r := by omega
    have hr_pos : 0 < r := by omega
    let y : Fin n → ℝ := fun j ↦ if (j : ℕ) < r then 1 else -1
    have hcard_lt : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r)).card = r := by
      have heq : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r) =
          Finset.univ.map ⟨Fin.castLE (by omega : r ≤ n), Fin.castLE_injective _⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hcard_ge : (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ))).card = r := by
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r))
          (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ))) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hunion : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r) ∪
          Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge (j : ℕ) r
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin, hcard_lt] at htot
      omega
    have hy_sum : ∑ j : Fin n, y j = 0 := by
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r))
          (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ))) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hunion : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r) ∪
          Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge (j : ℕ) r
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r), y j = (r : ℝ) := by
        have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r), y j =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r), (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
            simp [y, hj']
        rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_lt]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), y j = -(r : ℝ) := by
        have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), y j =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), (-1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' : r ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
            simp [y, not_lt.mpr hj']
        rw [hs, Finset.sum_const, nsmul_eq_mul, hcard_ge, mul_neg_one]
      rw [h1, h2, add_neg_cancel]
    have hy_pos : ∀ j : Fin n, 0 < 1 + (1 / 2 : ℝ) * y j := fun j ↦ by
      dsimp [y]
      split_ifs <;> norm_num
    have hy_ne : ∃ j : Fin n, y j ≠ 0 := ⟨⟨0, by omega⟩, by simp [y, hr_pos]⟩
    obtain ⟨u, hu_norm, hu_li, hTheta_pos, hop, hTheta⟩ :=
      exists_unit_simplex_with_spectrum hn y hy_sum hy_pos hy_ne
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |y j|) = 1 := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine le_antisymm (Finset.sup'_le hne _ fun j _ ↦ ?_) ?_
      · dsimp [y]
        split_ifs <;> norm_num
      · have h0 := Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
        have hy0 : y ⟨0, by omega⟩ = 1 := by simp [y, hr_pos]
        rw [hy0, abs_one] at h0
        exact h0
    have hsum_sq : ∑ j : Fin n, y j ^ 2 = (n : ℝ) := by
      have hysq : ∀ j : Fin n, y j ^ 2 = 1 := fun j ↦ by
        dsimp [y]
        split_ifs <;> norm_num
      simp_rw [hysq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨u, hu_norm, hu_li, hTheta_pos, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [hop, hsup, mul_one, quantitativeLowerConst_even ⟨r, hr⟩, hTheta, hsum_sq, mul_left_comm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', mul_one]
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
    have hr_pos : 0 < r := by omega
    let y : Fin n → ℝ := fun j ↦
      if (j : ℕ) < r then 1 else if (j : ℕ) < 2 * r then -1 else 0
    have hS1_card : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r)).card = r := by
      have heq : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r) =
          Finset.univ.map ⟨Fin.castLE (by omega : r ≤ n), Fin.castLE_injective _⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hS2_card :
        (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < 2 * r)).card = r := by
      let f : Fin r ↪ Fin n :=
        ⟨fun i ↦ ⟨r + i.1, by omega⟩, fun i₁ i₂ h ↦ Fin.ext (by simp at h; omega)⟩
      have heq : Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < 2 * r) =
          Finset.univ.map f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨j.1 - r, by omega⟩, Fin.ext ?_⟩
          change r + (j.1 - r) = j.1
          omega
        · rintro ⟨i, rfl⟩
          change r ≤ r + i.1 ∧ r + i.1 < 2 * r
          omega
      rw [heq, Finset.card_map, Finset.card_fin]
    have hy_sum : ∑ j : Fin n, y j = 0 := by
      let S1 := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r)
      let S2 := Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < 2 * r)
      let last : Fin n := ⟨2 * r, by omega⟩
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hlast_not : last ∉ S1 ∪ S2 := by
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        change ¬ ((2 * r < r) ∨ (r ≤ 2 * r ∧ 2 * r < 2 * r))
        omega
      have hunion : insert last (S1 ∪ S2) = Finset.univ := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
        have hj_lt : j.1 < 2 * r + 1 := by omega
        by_cases h1 : j.1 < r
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        · by_cases h2 : j.1 < 2 * r
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩))
          · exact Or.inl (Fin.ext (by change j.1 = 2 * r; omega))
      rw [← hunion, Finset.sum_insert hlast_not, Finset.sum_union hdisj]
      have hy_last : y last = 0 := by
        dsimp [y, last]
        split_ifs <;> first | rfl | omega
      have hS1_sum : ∑ j ∈ S1, y j = (r : ℝ) := by
        have hs : ∑ j ∈ S1, y j = ∑ _j ∈ S1, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
            simp [y, hj']
        rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]
      have hS2_sum : ∑ j ∈ S2, y j = -(r : ℝ) := by
        have hs : ∑ j ∈ S2, y j = ∑ _j ∈ S2, (-1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            simp [y, not_lt.mpr hj'.1, hj'.2]
        rw [hs, Finset.sum_const, nsmul_eq_mul, hS2_card, mul_neg_one]
      rw [hy_last, hS1_sum, hS2_sum, zero_add, add_neg_cancel]
    have hy_pos : ∀ j : Fin n, 0 < 1 + (1 / 2 : ℝ) * y j := fun j ↦ by
      dsimp [y]
      split_ifs <;> norm_num
    have hy_ne : ∃ j : Fin n, y j ≠ 0 := ⟨⟨0, by omega⟩, by simp [y, hr_pos]⟩
    obtain ⟨u, hu_norm, hu_li, hTheta_pos, hop, hTheta⟩ :=
      exists_unit_simplex_with_spectrum hn y hy_sum hy_pos hy_ne
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |y j|) = 1 := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine le_antisymm (Finset.sup'_le hne _ fun j _ ↦ ?_) ?_
      · dsimp [y]
        split_ifs <;> norm_num
      · have h0 := Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
        have hy0 : y ⟨0, by omega⟩ = 1 := by simp [y, hr_pos]
        rw [hy0, abs_one] at h0
        exact h0
    have hsum_sq : ∑ j : Fin n, y j ^ 2 = (n : ℝ) - 1 := by
      let S1 := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r)
      let S2 := Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < 2 * r)
      let last : Fin n := ⟨2 * r, by omega⟩
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hlast_not : last ∉ S1 ∪ S2 := by
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        change ¬ ((2 * r < r) ∨ (r ≤ 2 * r ∧ 2 * r < 2 * r))
        omega
      have hunion : insert last (S1 ∪ S2) = Finset.univ := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
        have hj_lt : j.1 < 2 * r + 1 := by omega
        by_cases h1 : j.1 < r
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        · by_cases h2 : j.1 < 2 * r
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩))
          · exact Or.inl (Fin.ext (by change j.1 = 2 * r; omega))
      rw [← hunion, Finset.sum_insert hlast_not, Finset.sum_union hdisj]
      have hy_last : y last ^ 2 = 0 := by
        have hy_last0 : y last = 0 := by
          dsimp [y, last]
          split_ifs <;> first | rfl | omega
        rw [hy_last0, zero_pow two_ne_zero]
      have hS1_sum : ∑ j ∈ S1, y j ^ 2 = (r : ℝ) := by
        have hs : ∑ j ∈ S1, y j ^ 2 = ∑ _j ∈ S1, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
            simp [y, hj']
        rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]
      have hS2_sum : ∑ j ∈ S2, y j ^ 2 = (r : ℝ) := by
        have hs : ∑ j ∈ S2, y j ^ 2 = ∑ _j ∈ S2, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            rw [show y j = -1 from by simp [y, not_lt.mpr hj'.1, hj'.2]]
            norm_num
        rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one, hS2_card]
      have hnr_cast : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
      rw [hy_last, hS1_sum, hS2_sum]
      linarith
    refine ⟨u, hu_norm, hu_li, hTheta_pos, ?_⟩
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hop, hsup, mul_one, quantitativeLowerConst_odd heven, hTheta, hsum_sq, mul_left_comm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hnm1_pos).ne', mul_one]

end Sharpness

end Papers.arxiv_2609_01226

end
