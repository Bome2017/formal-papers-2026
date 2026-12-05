/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.Operators
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.TFAE
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simultaneous Localization, Sampling Conditions, and Perfect Signal Recovery

Simultaneous vertex-spectral localization, rank obstruction for unconstrained graph signals,
necessary and sufficient conditions for perfect recovery of graph fractional bandlimited signals,
and Neumann-series and Moore–Penrose reconstruction operators from Section 3.1–3.2 and Appendices
A–B of *Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory*
(`arXiv:2605.26180v1`) under standard Lean axioms.

## Main declarations

* `l2_opNorm_conjTranspose`, `l2_opNorm_spectralLimiting_mul_vertexLimiting_eq`,
  `l2_opNorm_spectralLimiting_mul_vertexLimiting_le_one`,
  `l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_eq`,
  `l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_le_one`.
* `isVertexLimited_and_isFracBandlimited_tfae`, `isVertexLimited_and_isFracBandlimited_iff`,
  `isVertexLimited_and_isFracBandlimited_iff_comm`,
  `isVertexLimited_and_isFracBandlimited_iff_sandwich`,
  `isVertexLimited_and_isFracBandlimited_iff_norm_eq`, `thm1_perfectLocalization_iff`,
  `thm1_perfectLocalization_iff_comm`, `thm1_perfectLocalization_canonicalGfrft_one_iff`.
* `reconstruct_sampled_eq`, `forall_reconstruct_eq_iff_mul_eq_one`, `rank_vertexLimiting`,
  `rank_mul_vertexLimiting_le`, `mul_vertexLimiting_ne_one_of_card_lt`,
  `not_forall_reconstruct_eq_of_card_lt`.
* `PermitsPerfectRecovery`, `thm2_perfectRecovery_iff`, `thm2_perfectRecovery_iff_comm`,
  `permitsPerfectRecovery_iff_no_compl_localized`,
  `permitsPerfectRecovery_iff_injective_submatrixSlice`,
  `permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin`,
  `card_le_of_permitsPerfectRecovery`, `exists_samplingSet_card_eq_permitsPerfectRecovery`,
  `exists_samplingSet_permitsPerfectRecovery`, `rank_spectralLimiting`,
  `rank_vertexLimiting_mul_spectralLimiting`, `permitsPerfectRecovery_iff_rank_eq`.
* `one_sub_compl_mul_spectralLimiting_apply_of_isFracBandlimited`,
  `one_sub_compl_mul_spectralLimiting_eq_mul_of_isFracBandlimited`,
  `isUnit_one_sub_compl_mul_spectralLimiting`, `inv_one_sub_compl_mul_spectralLimiting_eq_tsum`,
  `neumann_inv_reconstruct_eq`, `spectralLimiting_mul_neumann_inv_reconstruct_eq`,
  `mpReconMatrix`, `mpReconMatrix_eq_submatrixSlice_pinv`,
  `mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv`, `submatrixSlice_mpReconMatrix_univ_eq`,
  `permitsPerfectRecovery_iff_mpReconMatrix_mul_eq`, `mpReconMatrix_reconstruct_eq`.

## Source correspondence

* `elsarticle-template.tex`: Section 3.1 (`\label{sec3.1}`, Theorem 1 `\label{thm1}`,
  Eq. `\eqref{eq:norm1}`), Section 3.2 (`\label{sec3.2}`, Eq. `\eqref{xR=RDx}`, lines 303–306,
  line 317, Theorem 2 `\label{thm2}`, lines 330–350, Eq. `\eqref{R}`), Appendix A (`\label{AA}`,
  lines 1288–1314), and Appendix B (`\label{AB}`, lines 1317–1335).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-! ### 1. Operator Norm Symmetry and Contraction of Limiting Products -/

section NormBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma toEuclideanLin_mul_apply (A B : Matrix V V ℂ) (x : EuclideanSpace ℂ V) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℂ V) :
    (1 : Matrix V V ℂ).toEuclideanLin x = x := by
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

/-- The `L²` operator norm of a square complex matrix is invariant under conjugate transposition. -/
theorem l2_opNorm_conjTranspose (M : Matrix V V ℂ) : ‖Mᴴ‖ = ‖M‖ := by
  exact Matrix.l2_opNorm_conjTranspose M

/-- Conjugate transpose of `spectralLimiting Fα F * vertexLimiting S` reverses the product order. -/
theorem conjTranspose_spectralLimiting_mul_vertexLimiting (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (spectralLimiting Fα F * vertexLimiting S)ᴴ = vertexLimiting S * spectralLimiting Fα F := by
  rw [conjTranspose_mul, (isHermitian_vertexLimiting S).eq, (isHermitian_spectralLimiting Fα F).eq]

/-- Conjugate transpose of `spectralLimiting Fα F * vertexLimitingCompl S` reverses the product. -/
theorem conjTranspose_spectralLimiting_mul_vertexLimitingCompl (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    (spectralLimiting Fα F * vertexLimitingCompl S)ᴴ =
      vertexLimitingCompl S * spectralLimiting Fα F := by
  rw [conjTranspose_mul, (isHermitian_vertexLimitingCompl S).eq,
    (isHermitian_spectralLimiting Fα F).eq]

/-- Operator norm symmetry `‖B_F^α * D_S‖ = ‖D_S * B_F^α‖`. -/
theorem l2_opNorm_spectralLimiting_mul_vertexLimiting_eq (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    ‖spectralLimiting Fα F * vertexLimiting S‖ = ‖vertexLimiting S * spectralLimiting Fα F‖ := by
  rw [← conjTranspose_spectralLimiting_mul_vertexLimiting, l2_opNorm_conjTranspose]

/-- Contraction bound `‖B_F^α * D_S‖ ≤ 1`. -/
theorem l2_opNorm_spectralLimiting_mul_vertexLimiting_le_one (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : ‖spectralLimiting Fα F * vertexLimiting S‖ ≤ 1 := by
  simpa only [one_mul] using (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_spectralLimiting_le_one Fα F) (l2_opNorm_vertexLimiting_le_one S)
      (norm_nonneg _) zero_le_one)

/-- Contraction bound `‖D_S * B_F^α‖ ≤ 1`. -/
theorem l2_opNorm_vertexLimiting_mul_spectralLimiting_le_one (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : ‖vertexLimiting S * spectralLimiting Fα F‖ ≤ 1 := by
  rw [← l2_opNorm_spectralLimiting_mul_vertexLimiting_eq]
  exact l2_opNorm_spectralLimiting_mul_vertexLimiting_le_one Fα S F

/-- Operator norm symmetry `‖B_F^α * D̄_S‖ = ‖D̄_S * B_F^α‖`. -/
theorem l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_eq (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    ‖spectralLimiting Fα F * vertexLimitingCompl S‖ =
      ‖vertexLimitingCompl S * spectralLimiting Fα F‖ := by
  rw [← conjTranspose_spectralLimiting_mul_vertexLimitingCompl, l2_opNorm_conjTranspose]

/-- Contraction bound `‖B_F^α * D̄_S‖ ≤ 1`. -/
theorem l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_le_one (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : ‖spectralLimiting Fα F * vertexLimitingCompl S‖ ≤ 1 := by
  simpa only [one_mul] using (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_spectralLimiting_le_one Fα F) (l2_opNorm_vertexLimitingCompl_le_one S)
      (norm_nonneg _) zero_le_one)

/-- Contraction bound `‖D̄_S * B_F^α‖ ≤ 1`. -/
theorem l2_opNorm_vertexLimitingCompl_mul_spectralLimiting_le_one (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : ‖vertexLimitingCompl S * spectralLimiting Fα F‖ ≤ 1 := by
  rw [← l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_eq]
  exact l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_le_one Fα S F

end NormBounds

/-! ### 2. Simultaneous Vertex-Spectral Localization and Unit Operator Norm -/

section PerfectLocalization

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fixed_of_norm_mul_projectors_eq {P Q : Matrix V V ℂ}
    (hPH : P.IsHermitian) (hPidem : P * P = P) (hQH : Q.IsHermitian) (hQidem : Q * Q = Q)
    {x : EuclideanSpace ℂ V} (hnorm : ‖(P * Q).toEuclideanLin x‖ = ‖x‖) :
    Q.toEuclideanLin x = x ∧ P.toEuclideanLin x = x := by
  have hPQ : ‖P.toEuclideanLin (Q.toEuclideanLin x)‖ = ‖x‖ := by rwa [← toEuclideanLin_mul_apply]
  have hle1 := norm_toEuclideanLin_le_of_isHermitian_idempotent hPH hPidem (Q.toEuclideanLin x)
  have hle2 := norm_toEuclideanLin_le_of_isHermitian_idempotent hQH hQidem x
  have hQfix := (norm_toEuclideanLin_eq_iff_of_isHermitian_idempotent hQH hQidem x).mp
    (le_antisymm hle2 (hPQ ▸ hle1))
  rw [hQfix] at hPQ
  exact ⟨hQfix, (norm_toEuclideanLin_eq_iff_of_isHermitian_idempotent hPH hPidem x).mp hPQ⟩

/-- Equivalence of simultaneous vertex and fractional spectral localization with unit-eigenvalue
fixed-point equations and norm preservation under `B_F^α * D_S`. -/
theorem isVertexLimited_and_isFracBandlimited_tfae (Fα : unitaryGroup V ℂ) (S F : Finset V)
    (x : EuclideanSpace ℂ V) :
    List.TFAE
      [IsVertexLimited S x ∧ IsFracBandlimited Fα F x,
       (spectralLimiting Fα F * vertexLimiting S).toEuclideanLin x = x,
       (vertexLimiting S * spectralLimiting Fα F).toEuclideanLin x = x,
       (spectralLimiting Fα F * vertexLimiting S * spectralLimiting Fα F).toEuclideanLin x = x,
       ‖(spectralLimiting Fα F * vertexLimiting S).toEuclideanLin x‖ = ‖x‖] := by
  have hBH := isHermitian_spectralLimiting Fα F; have hBi := spectralLimiting_mul_self Fα F
  have hDH := isHermitian_vertexLimiting S; have hDi := vertexLimiting_mul_self S
  tfae_have 1 → 2 := fun ⟨hD, hB⟩ ↦ by
    rw [toEuclideanLin_mul_apply, (isVertexLimited_iff S x).mp hD,
      (isFracBandlimited_iff Fα F x).mp hB]
  tfae_have 2 → 5 := fun hfix ↦ by rw [hfix]
  tfae_have 5 → 1 := fun hnorm ↦ by
    obtain ⟨hD, hB⟩ := fixed_of_norm_mul_projectors_eq hBH hBi hDH hDi hnorm
    exact ⟨(isVertexLimited_iff S x).mpr hD, (isFracBandlimited_iff Fα F x).mpr hB⟩
  tfae_have 1 → 3 := fun ⟨hD, hB⟩ ↦ by
    rw [toEuclideanLin_mul_apply, (isFracBandlimited_iff Fα F x).mp hB,
      (isVertexLimited_iff S x).mp hD]
  tfae_have 3 → 1 := fun hfix ↦ by
    obtain ⟨hB, hD⟩ := fixed_of_norm_mul_projectors_eq hDH hDi hBH hBi (by rw [hfix])
    exact ⟨(isVertexLimited_iff S x).mpr hD, (isFracBandlimited_iff Fα F x).mpr hB⟩
  tfae_have 1 → 4 := fun ⟨hD, hB⟩ ↦ by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, (isFracBandlimited_iff Fα F x).mp hB,
      (isVertexLimited_iff S x).mp hD, (isFracBandlimited_iff Fα F x).mp hB]
  tfae_have 4 → 1 := fun hfix ↦ by
    have hnorm : ‖(spectralLimiting Fα F * vertexLimiting S).toEuclideanLin
        ((spectralLimiting Fα F).toEuclideanLin x)‖ = ‖x‖ := by
      rw [← toEuclideanLin_mul_apply, hfix]
    have hle1 : ‖(spectralLimiting Fα F * vertexLimiting S).toEuclideanLin
        ((spectralLimiting Fα F).toEuclideanLin x)‖ ≤
        ‖(spectralLimiting Fα F).toEuclideanLin x‖ := by
      rw [toEuclideanLin_mul_apply]
      exact (norm_toEuclideanLin_le_of_isHermitian_idempotent hBH hBi _).trans
        (norm_toEuclideanLin_le_of_isHermitian_idempotent hDH hDi _)
    have hBfix := (norm_toEuclideanLin_eq_iff_of_isHermitian_idempotent hBH hBi x).mp
      (le_antisymm (norm_toEuclideanLin_le_of_isHermitian_idempotent hBH hBi x) (hnorm ▸ hle1))
    rw [hBfix] at hnorm
    exact ⟨(isVertexLimited_iff S x).mpr
      (fixed_of_norm_mul_projectors_eq hBH hBi hDH hDi hnorm).1,
      (isFracBandlimited_iff Fα F x).mpr hBfix⟩
  tfae_finish

/-- Simultaneous localization on `(S, F)` is equivalent to being fixed by `B_F^α * D_S`. -/
theorem isVertexLimited_and_isFracBandlimited_iff (Fα : unitaryGroup V ℂ) (S F : Finset V)
    (x : EuclideanSpace ℂ V) :
    (IsVertexLimited S x ∧ IsFracBandlimited Fα F x) ↔
      (spectralLimiting Fα F * vertexLimiting S).toEuclideanLin x = x := by
  exact (isVertexLimited_and_isFracBandlimited_tfae Fα S F x).out 1 2

/-- Simultaneous localization on `(S, F)` is equivalent to being fixed by `D_S * B_F^α`. -/
theorem isVertexLimited_and_isFracBandlimited_iff_comm (Fα : unitaryGroup V ℂ) (S F : Finset V)
    (x : EuclideanSpace ℂ V) :
    (IsVertexLimited S x ∧ IsFracBandlimited Fα F x) ↔
      (vertexLimiting S * spectralLimiting Fα F).toEuclideanLin x = x := by
  exact (isVertexLimited_and_isFracBandlimited_tfae Fα S F x).out 1 3

/-- Simultaneous localization on `(S, F)` is equivalent to being fixed by `B_F^α * D_S * B_F^α`. -/
theorem isVertexLimited_and_isFracBandlimited_iff_sandwich (Fα : unitaryGroup V ℂ)
    (S F : Finset V) (x : EuclideanSpace ℂ V) :
    (IsVertexLimited S x ∧ IsFracBandlimited Fα F x) ↔
      (spectralLimiting Fα F * vertexLimiting S * spectralLimiting Fα F).toEuclideanLin x = x := by
  exact (isVertexLimited_and_isFracBandlimited_tfae Fα S F x).out 1 4

/-- Simultaneous localization on `(S, F)` is equivalent to norm preservation by `B_F^α * D_S`. -/
theorem isVertexLimited_and_isFracBandlimited_iff_norm_eq (Fα : unitaryGroup V ℂ)
    (S F : Finset V) (x : EuclideanSpace ℂ V) :
    (IsVertexLimited S x ∧ IsFracBandlimited Fα F x) ↔
      ‖(spectralLimiting Fα F * vertexLimiting S).toEuclideanLin x‖ = ‖x‖ := by
  exact (isVertexLimited_and_isFracBandlimited_tfae Fα S F x).out 1 5

/-- A nonzero graph signal is perfectly localized over `(S, F)` iff `‖B_F^α * D_S‖ = 1`. -/
theorem thm1_perfectLocalization_iff (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (∃ x : EuclideanSpace ℂ V, x ≠ 0 ∧ IsVertexLimited S x ∧ IsFracBandlimited Fα F x) ↔
      ‖spectralLimiting Fα F * vertexLimiting S‖ = 1 := by
  let M : Matrix V V ℂ := spectralLimiting Fα F * vertexLimiting S
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ?_, fun hnorm ↦ ?_⟩
  · have hfix : M.toEuclideanLin x = x :=
      (isVertexLimited_and_isFracBandlimited_iff Fα S F x).mp hx
    refine le_antisymm (l2_opNorm_spectralLimiting_mul_vertexLimiting_le_one Fα S F) ?_
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hbound : ‖x‖ ≤ ‖M‖ * ‖x‖ := by
      simpa only [Matrix.toEuclideanCLM_apply, hfix, Matrix.l2_opNorm_toEuclideanCLM] using
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M) x
    nlinarith
  · by_cases hV : Nonempty V
    · obtain ⟨v, hv1, -, hMv⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self M
      have hv0 : v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hv1; exact hv1)
      exact ⟨v, hv0, (isVertexLimited_and_isFracBandlimited_iff_norm_eq Fα S F v).mpr
        (by rw [hMv, hnorm, hv1])⟩
    · rw [not_nonempty_iff] at hV; change ‖M‖ = 1 at hnorm
      rw [Subsingleton.elim M 0, norm_zero] at hnorm; exact (zero_ne_one hnorm).elim

/-- Commuted norm form: a nonzero signal is localized over `(S, F)` iff `‖D_S * B_F^α‖ = 1`. -/
theorem thm1_perfectLocalization_iff_comm (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (∃ x : EuclideanSpace ℂ V, x ≠ 0 ∧ IsVertexLimited S x ∧ IsFracBandlimited Fα F x) ↔
      ‖vertexLimiting S * spectralLimiting Fα F‖ = 1 := by
  rw [thm1_perfectLocalization_iff, l2_opNorm_spectralLimiting_mul_vertexLimiting_eq]

/-- Classical `α = 1` specialization of simultaneous localization via `canonicalGfrft F 1 = F`. -/
theorem thm1_perfectLocalization_canonicalGfrft_one_iff (F : unitaryGroup V ℂ)
    (S Fset : Finset V) :
    (∃ x : EuclideanSpace ℂ V,
        x ≠ 0 ∧ IsVertexLimited S x ∧ IsFracBandlimited (canonicalGfrft F 1) Fset x) ↔
      ‖spectralLimiting F Fset * vertexLimiting S‖ = 1 := by
  rw [canonicalGfrft_one, thm1_perfectLocalization_iff]

end PerfectLocalization

/-! ### 3. Rank Obstruction for Unconstrained Signal Recovery -/

section RankObstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Applying a linear reconstruction matrix `R` to `D_S x` coincides with `(R * D_S) x`. -/
theorem reconstruct_sampled_eq (R : Matrix V V ℂ) (S : Finset V) (x : EuclideanSpace ℂ V) :
    R.toEuclideanLin ((vertexLimiting S).toEuclideanLin x) =
      (R * vertexLimiting S).toEuclideanLin x := by
  rw [toEuclideanLin_mul_apply]

/-- Unconstrained recovery holds for all signals `x` if and only if `R * vertexLimiting S = 1`. -/
theorem forall_reconstruct_eq_iff_mul_eq_one (R : Matrix V V ℂ) (S : Finset V) :
    (∀ x : EuclideanSpace ℂ V, (R * vertexLimiting S).toEuclideanLin x = x) ↔
      R * vertexLimiting S = 1 := by
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [h, toEuclideanLin_one_apply]⟩
  apply (Matrix.toEuclideanLin (𝕜 := ℂ) (m := V) (n := V)).injective
  ext x : 1; rw [h x, toEuclideanLin_one_apply]

/-- The rank of `vertexLimiting S` equals `S.card`. -/
@[simp]
theorem rank_vertexLimiting (S : Finset V) : (vertexLimiting S).rank = S.card := by
  classical
  rw [vertexLimiting_def, Matrix.rank_diagonal, ← Fintype.card_coe S]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, by by_contra hx; exact x.2 (by simp [hx])⟩
      invFun := fun s ↦ ⟨s.1, by simp [s.2]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Right multiplication by `vertexLimiting S` bounds the rank by `S.card`. -/
theorem rank_mul_vertexLimiting_le (R : Matrix V V ℂ) (S : Finset V) :
    (R * vertexLimiting S).rank ≤ S.card := by
  exact (Matrix.rank_mul_le_right R (vertexLimiting S)).trans_eq (rank_vertexLimiting S)

/-- When `S.card < Fintype.card V`, no matrix `R` satisfies `R * vertexLimiting S = 1`. -/
theorem mul_vertexLimiting_ne_one_of_card_lt (R : Matrix V V ℂ) {S : Finset V}
    (hS : S.card < Fintype.card V) : R * vertexLimiting S ≠ 1 := by
  intro h; have hle := rank_mul_vertexLimiting_le R S
  rw [h, Matrix.rank_one] at hle; omega

/-- When `S.card < Fintype.card V`, no linear operator recovers all unconstrained signals on `V`. -/
theorem not_forall_reconstruct_eq_of_card_lt (R : Matrix V V ℂ) {S : Finset V}
    (hS : S.card < Fintype.card V) :
    ¬ ∀ x : EuclideanSpace ℂ V, (R * vertexLimiting S).toEuclideanLin x = x := by
  rw [forall_reconstruct_eq_iff_mul_eq_one]; exact mul_vertexLimiting_ne_one_of_card_lt R hS

end RankObstruction

/-! ### 4. Necessary and Sufficient Conditions for Perfect Bandlimited Recovery -/

section PerfectRecovery

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A sampling set `S` permits perfect linear recovery of all `(Fα, F)`-bandlimited signals if some
matrix `R` satisfies `(R * D_S) x = x` for every `(Fα, F)`-bandlimited signal `x`. -/
def PermitsPerfectRecovery (Fα : unitaryGroup V ℂ) (S F : Finset V) : Prop :=
  ∃ R : Matrix V V ℂ, ∀ x : EuclideanSpace ℂ V,
    IsFracBandlimited Fα F x → (R * vertexLimiting S).toEuclideanLin x = x

/-- Definitional expansion of `PermitsPerfectRecovery`. -/
theorem permitsPerfectRecovery_def (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      ∃ R : Matrix V V ℂ, ∀ x : EuclideanSpace ℂ V,
        IsFracBandlimited Fα F x → (R * vertexLimiting S).toEuclideanLin x = x := by
  rw [PermitsPerfectRecovery]

/-- Characterization of `PermitsPerfectRecovery`. -/
@[simp]
theorem permitsPerfectRecovery_iff (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      ∃ R : Matrix V V ℂ, ∀ x : EuclideanSpace ℂ V,
        IsFracBandlimited Fα F x → (R * vertexLimiting S).toEuclideanLin x = x := by
  rw [PermitsPerfectRecovery]

/-- On any `(Fα, F)`-bandlimited signal `x`, the operator `1 - D̄_S * B_F^α` agrees with `D_S`. -/
theorem one_sub_compl_mul_spectralLimiting_apply_of_isFracBandlimited
    {Fα : unitaryGroup V ℂ} {S F : Finset V} {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) :
    (1 - vertexLimitingCompl S * spectralLimiting Fα F).toEuclideanLin x =
      (vertexLimiting S).toEuclideanLin x := by
  have h1 : (1 - vertexLimitingCompl S : Matrix V V ℂ) = vertexLimiting S := by
    rw [vertexLimitingCompl_def, sub_sub_cancel]
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
    (isFracBandlimited_iff Fα F x).mp hx, ← h1, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one_apply]

/-- On any `(Fα, F)`-bandlimited signal `x`, `1 - D̄_S * B_F^α` agrees with `D_S * B_F^α`. -/
theorem one_sub_compl_mul_spectralLimiting_eq_mul_of_isFracBandlimited
    {Fα : unitaryGroup V ℂ} {S F : Finset V} {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) :
    (1 - vertexLimitingCompl S * spectralLimiting Fα F).toEuclideanLin x =
      (vertexLimiting S * spectralLimiting Fα F).toEuclideanLin x := by
  rw [one_sub_compl_mul_spectralLimiting_apply_of_isFracBandlimited hx, toEuclideanLin_mul_apply,
    (isFracBandlimited_iff Fα F x).mp hx]

private lemma neumann_reconstruct_of_norm_lt_one {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hlt : ‖vertexLimitingCompl S * spectralLimiting Fα F‖ < 1)
    {x : EuclideanSpace ℂ V} (hx : IsFracBandlimited Fα F x) :
    ((1 - vertexLimitingCompl S * spectralLimiting Fα F)⁻¹ *
        vertexLimiting S).toEuclideanLin x = x := by
  let M : Matrix V V ℂ := vertexLimitingCompl S * spectralLimiting Fα F
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hlt)
  rw [toEuclideanLin_mul_apply,
    ← one_sub_compl_mul_spectralLimiting_apply_of_isFracBandlimited (S := S) hx,
    ← toEuclideanLin_mul_apply, (1 - M).nonsing_inv_mul hdet, toEuclideanLin_one_apply]

/-- Perfect recovery of all `(Fα, F)`-bandlimited signals from samples on `S` holds if and only if
`‖B_F^α * D̄_S‖ < 1`. -/
theorem thm2_perfectRecovery_iff (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      ‖spectralLimiting Fα F * vertexLimitingCompl S‖ < 1 := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · refine lt_of_le_of_ne (l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_le_one Fα S F) ?_
    intro heq; rw [vertexLimitingCompl_eq_vertexLimiting_sdiff] at heq
    obtain ⟨w, hw0, hwS, hwF⟩ := (thm1_perfectLocalization_iff Fα (Finset.univ \ S) F).mpr heq
    have hwCompl : (vertexLimitingCompl S).toEuclideanLin w = w := by
      rw [vertexLimitingCompl_eq_vertexLimiting_sdiff]
      exact (isVertexLimited_iff (Finset.univ \ S) w).mp hwS
    have hDw : (vertexLimiting S).toEuclideanLin w = 0 := by
      rw [← hwCompl, ← toEuclideanLin_mul_apply, vertexLimiting_mul_vertexLimitingCompl,
        map_zero, LinearMap.zero_apply]
    have hw_rec := hR w hwF
    rw [toEuclideanLin_mul_apply, hDw, map_zero] at hw_rec; exact hw0 hw_rec.symm
  · rw [l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_eq] at hlt
    exact ⟨(1 - vertexLimitingCompl S * spectralLimiting Fα F)⁻¹,
      fun _ hx ↦ neumann_reconstruct_of_norm_lt_one hlt hx⟩

/-- Commuted norm form of perfect recovery: `PermitsPerfectRecovery Fα S F ↔ ‖D̄_S * B_F^α‖ < 1`. -/
theorem thm2_perfectRecovery_iff_comm (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      ‖vertexLimitingCompl S * spectralLimiting Fα F‖ < 1 := by
  rw [thm2_perfectRecovery_iff, l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_eq]

/-- Perfect recovery holds if and only if no nonzero `(Fα, F)`-bandlimited signal is supported
entirely on `Finset.univ \ S`. -/
theorem permitsPerfectRecovery_iff_no_compl_localized (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      ¬ ∃ w : EuclideanSpace ℂ V,
        w ≠ 0 ∧ IsVertexLimited (Finset.univ \ S) w ∧ IsFracBandlimited Fα F w := by
  rw [thm2_perfectRecovery_iff, thm1_perfectLocalization_iff,
    ← vertexLimitingCompl_eq_vertexLimiting_sdiff]
  exact ⟨fun h heq ↦ ne_of_lt h heq, fun hne ↦
    lt_of_le_of_ne (l2_opNorm_spectralLimiting_mul_vertexLimitingCompl_le_one Fα S F) hne⟩

private lemma spectralLimiting_eq_mul_inclMatrix_conjTranspose (Fα : unitaryGroup V ℂ)
    (F : Finset V) :
    spectralLimiting Fα F =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ := by
  rw [spectralLimiting_def, vertexLimiting_eq_inclMatrix_mul_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]

private lemma spectralBasis_conjTranspose_mul_self (Fα : unitaryGroup V ℂ) (F : Finset V) :
    ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) = 1 := by
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  calc ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)
      = (inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ) * inclMatrix F := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 1 := by rw [hFFh, Matrix.mul_one, inclMatrix_conjTranspose_mul_self]

private lemma vertexLimiting_mul_spectralLimiting_factor (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    vertexLimiting S * spectralLimiting Fα F =
      inclMatrix S * submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ := by
  rw [vertexLimiting_eq_inclMatrix_mul_conjTranspose,
    spectralLimiting_eq_mul_inclMatrix_conjTranspose,
    ← inclMatrix_conjTranspose_mul_mul_inclMatrix]; simp only [Matrix.mul_assoc]

/-- Perfect recovery holds if and only if `submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F` has injective
`mulVec` action. -/
theorem permitsPerfectRecovery_iff_injective_submatrixSlice (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      Function.Injective (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).mulVec := by
  rw [permitsPerfectRecovery_iff_no_compl_localized]
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let M : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hUU : Uᴴ * U = 1 := spectralBasis_conjTranspose_mul_self Fα F
  have hB := spectralLimiting_eq_mul_inclMatrix_conjTranspose Fα F
  refine ⟨fun hno c₁ c₂ hc ↦ ?_, fun hinj ⟨w, hw0, hwS, hwF⟩ ↦ ?_⟩
  · by_contra hne; change M *ᵥ c₁ = M *ᵥ c₂ at hc
    let c : F → ℂ := c₁ - c₂
    have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
    have hMc : M *ᵥ c = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
    let w : EuclideanSpace ℂ V := WithLp.toLp 2 (U *ᵥ c)
    have hw_ne : w ≠ 0 := fun hw ↦ hc0 <| by
      have hUw : U *ᵥ c = 0 := congrArg WithLp.ofLp hw
      rw [← Matrix.one_mulVec c, ← hUU, ← Matrix.mulVec_mulVec, hUw, Matrix.mulVec_zero]
    have hwF' : IsFracBandlimited Fα F w := by
      rw [isFracBandlimited_iff]; apply PiLp.ext; intro v
      change (spectralLimiting Fα F *ᵥ (U *ᵥ c)) v = (U *ᵥ c) v
      rw [hB, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have hDw : vertexLimiting S *ᵥ (U *ᵥ c) = 0 := by
      rw [vertexLimiting_eq_inclMatrix_mul_conjTranspose, Matrix.mulVec_mulVec]
      have hassoc : inclMatrix S * (inclMatrix S)ᴴ * U = inclMatrix S * M := by
        simp only [U, M, ← inclMatrix_conjTranspose_mul_mul_inclMatrix, Matrix.mul_assoc]
      rw [hassoc, ← Matrix.mulVec_mulVec, hMc, Matrix.mulVec_zero]
    have hwS' : IsVertexLimited (Finset.univ \ S) w := by
      rw [isVertexLimited_iff, ← vertexLimitingCompl_eq_vertexLimiting_sdiff]
      apply PiLp.ext; intro v; change (vertexLimitingCompl S *ᵥ (U *ᵥ c)) v = (U *ᵥ c) v
      rw [vertexLimitingCompl_def, Matrix.sub_mulVec, Matrix.one_mulVec, hDw, sub_zero]
    exact hno ⟨w, hw_ne, hwS', hwF'⟩
  · let c : F → ℂ := Uᴴ *ᵥ w.ofLp
    have hw_eq : U *ᵥ c = w.ofLp := by
      have hBw := congrArg WithLp.ofLp ((isFracBandlimited_iff Fα F w).mp hwF)
      change spectralLimiting Fα F *ᵥ w.ofLp = w.ofLp at hBw
      rwa [hB, ← Matrix.mulVec_mulVec] at hBw
    have hc0 : c ≠ 0 := fun hc ↦ hw0 <| PiLp.ext fun v ↦ by
      have hv := congrFun hw_eq v; rw [hc, Matrix.mulVec_zero] at hv; exact hv.symm
    have hCompl : vertexLimitingCompl S *ᵥ w.ofLp = w.ofLp := by
      rw [vertexLimitingCompl_eq_vertexLimiting_sdiff]
      exact congrArg WithLp.ofLp ((isVertexLimited_iff (Finset.univ \ S) w).mp hwS)
    have hDw : vertexLimiting S *ᵥ w.ofLp = 0 := by
      rw [← hCompl, Matrix.mulVec_mulVec, vertexLimiting_mul_vertexLimitingCompl,
        Matrix.zero_mulVec]
    have hMc : M *ᵥ c = 0 := by
      calc M *ᵥ c = ((inclMatrix S)ᴴ * (Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *ᵥ c := by
            rw [inclMatrix_conjTranspose_mul_mul_inclMatrix]
        _ = (inclMatrix S)ᴴ *ᵥ w.ofLp := by
            rw [← hw_eq]; simp only [U, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = ((inclMatrix S)ᴴ * inclMatrix S) *ᵥ ((inclMatrix S)ᴴ *ᵥ w.ofLp) := by
            rw [inclMatrix_conjTranspose_mul_self, Matrix.one_mulVec]
        _ = (inclMatrix S)ᴴ *ᵥ (vertexLimiting S *ᵥ w.ofLp) := by
            rw [vertexLimiting_eq_inclMatrix_mul_conjTranspose]
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hDw, Matrix.mulVec_zero]
    exact hc0 (hinj (by rw [hMc, Matrix.mulVec_zero]))

/-- Euclidean linear map form of the submatrix injectivity criterion for perfect recovery. -/
theorem permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin
    (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      Function.Injective (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).toEuclideanLin := by
  rw [permitsPerfectRecovery_iff_injective_submatrixSlice]
  refine ⟨fun hinj x y hxy ↦ PiLp.ext (congrFun (hinj (congrArg WithLp.ofLp hxy))),
    fun hinj x y hxy ↦ congrArg WithLp.ofLp
      (hinj (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y) (congrArg (WithLp.toLp 2) hxy))⟩

/-- Perfect recovery requires at least as many sample vertices as frequencies: `F.card ≤ S.card`. -/
theorem card_le_of_permitsPerfectRecovery {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (h : PermitsPerfectRecovery Fα S F) : F.card ≤ S.card := by
  have hinj := (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp h
  have hle : (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).rank ≤ Fintype.card S :=
    Matrix.rank_le_card_height _
  rwa [(Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj, Fintype.card_coe,
    Fintype.card_coe] at hle

/-- For every unitary transform `Fα` and frequency support `F`, there exists a sampling set `S` of
exact minimal cardinality `S.card = F.card` permitting perfect recovery. -/
theorem exists_samplingSet_card_eq_permitsPerfectRecovery (Fα : unitaryGroup V ℂ)
    (F : Finset V) : ∃ S : Finset V, S.card = F.card ∧ PermitsPerfectRecovery Fα S F := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  have hUU : Uᴴ * U = 1 := spectralBasis_conjTranspose_mul_self Fα F
  have hinjU : Function.Injective U.mulVec := fun x y h ↦ by
    simpa only [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] using congrArg (Uᴴ *ᵥ ·) h
  have hrank : F.card ≤ U.rank := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective U).mpr hinjU, Fintype.card_coe]
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank
  let S : Finset V := Finset.univ.map r
  refine ⟨S, by simp [S], (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mpr ?_⟩
  let eC : Fin F.card ≃ F := Equiv.ofBijective c
    ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, by simp⟩)
  have hU_entry : ∀ (v : V) (f : F), U v f = (Fα : Matrix V V ℂ)ᴴ v f.1 := fun v f ↦ by
    simp only [U, Matrix.mul_apply, inclMatrix_apply]
    rw [Finset.sum_eq_single f.1]
    · simp
    · intro w _ hwf; simp [hwf]
    · intro hf; exact (hf (Finset.mem_univ _)).elim
  have hinjSub : Function.Injective (U.submatrix r eC).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa only [eC, Equiv.coe_ofBijective] using hdet.isUnit))
  intro x y hxy
  have hsub_xy : (U.submatrix r eC) *ᵥ (x ∘ eC) = (U.submatrix r eC) *ᵥ (y ∘ eC) := by
    ext i
    have hi := congrFun hxy ⟨r i, Finset.mem_map_of_mem r (Finset.mem_univ i)⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      hU_entry, submatrixSlice_apply] at hi ⊢
    exact (eC.sum_comp (fun f : F ↦ (Fα : Matrix V V ℂ)ᴴ (r i) f.1 * x f)).trans
      (hi.trans (eC.sum_comp (fun f : F ↦ (Fα : Matrix V V ℂ)ᴴ (r i) f.1 * y f)).symm)
  exact eC.surjective.right_cancellable.mp (hinjSub hsub_xy)

/-- For every unitary transform `Fα` and frequency support `F`, there exists a sampling set `S` of
cardinality `S.card ≥ F.card` permitting perfect recovery of all `(Fα, F)`-bandlimited signals. -/
theorem exists_samplingSet_permitsPerfectRecovery (Fα : unitaryGroup V ℂ) (F : Finset V) :
    ∃ S : Finset V, F.card ≤ S.card ∧ PermitsPerfectRecovery Fα S F := by
  obtain ⟨S, hS, hrec⟩ := exists_samplingSet_card_eq_permitsPerfectRecovery Fα F
  exact ⟨S, hS.ge, hrec⟩

/-- The rank of `spectralLimiting Fα F` equals `F.card`. -/
@[simp]
theorem rank_spectralLimiting (Fα : unitaryGroup V ℂ) (F : Finset V) :
    (spectralLimiting Fα F).rank = F.card := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  have hUU : Uᴴ * U = 1 := spectralBasis_conjTranspose_mul_self Fα F
  rw [spectralLimiting_eq_mul_inclMatrix_conjTranspose]
  refine le_antisymm
    ((Matrix.rank_mul_le_left U Uᴴ).trans
      ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_coe F))) ?_
  have h1 : (1 : Matrix F F ℂ) = Uᴴ * (U * Uᴴ) * U := by
    calc (1 : Matrix F F ℂ) = (Uᴴ * U) * (Uᴴ * U) := by rw [hUU, Matrix.mul_one]
      _ = Uᴴ * (U * Uᴴ) * U := by simp only [Matrix.mul_assoc]
  calc F.card = (1 : Matrix F F ℂ).rank := by rw [Matrix.rank_one, Fintype.card_coe]
    _ = (Uᴴ * (U * Uᴴ) * U).rank := congrArg Matrix.rank h1
    _ ≤ (U * Uᴴ).rank :=
      (Matrix.rank_mul_le_left _ U).trans (Matrix.rank_mul_le_right Uᴴ (U * Uᴴ))

/-- The rank of `vertexLimiting S * spectralLimiting Fα F` equals the rank of
`submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F`. -/
theorem rank_vertexLimiting_mul_spectralLimiting (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (vertexLimiting S * spectralLimiting Fα F).rank =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).rank := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let M : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hUU : Uᴴ * U = 1 := spectralBasis_conjTranspose_mul_self Fα F
  have hfac := vertexLimiting_mul_spectralLimiting_factor Fα S F
  refine le_antisymm ?_ ?_
  · rw [hfac]
    exact (Matrix.rank_mul_le_left (inclMatrix S * M) Uᴴ).trans
      (Matrix.rank_mul_le_right (inclMatrix S) M)
  · have hM : M = (inclMatrix S)ᴴ * (vertexLimiting S * spectralLimiting Fα F) * U := by
      rw [hfac]
      calc M = (1 : Matrix S S ℂ) * M * (1 : Matrix F F ℂ) := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((inclMatrix S)ᴴ * inclMatrix S) * M * (Uᴴ * U) := by
            rw [inclMatrix_conjTranspose_mul_self, hUU]
        _ = (inclMatrix S)ᴴ * (inclMatrix S * M * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    exact (congrArg Matrix.rank hM).trans_le
      ((Matrix.rank_mul_le_left _ U).trans (Matrix.rank_mul_le_right (inclMatrix S)ᴴ _))

/-- Perfect recovery holds if and only if
`(vertexLimiting S * spectralLimiting Fα F).rank = (spectralLimiting Fα F).rank`. -/
theorem permitsPerfectRecovery_iff_rank_eq (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      (vertexLimiting S * spectralLimiting Fα F).rank = (spectralLimiting Fα F).rank := by
  rw [permitsPerfectRecovery_iff_injective_submatrixSlice,
    ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_coe,
    rank_vertexLimiting_mul_spectralLimiting, rank_spectralLimiting]

end PerfectRecovery

/-! ### 5. Neumann-Series and Moore–Penrose Reconstruction Operators -/

section ReconstructionOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `PermitsPerfectRecovery Fα S F`, `1 - D̄_S * B_F^α` is invertible. -/
theorem isUnit_one_sub_compl_mul_spectralLimiting {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    IsUnit (1 - vertexLimitingCompl S * spectralLimiting Fα F) := by
  exact isUnit_one_sub_of_norm_lt_one ((thm2_perfectRecovery_iff_comm Fα S F).mp hrec)

/-- Under `PermitsPerfectRecovery Fα S F`, `(1 - D̄_S * B_F^α)⁻¹` equals the convergent Neumann
series `∑' k : ℕ, (D̄_S * B_F^α) ^ k`. -/
theorem inv_one_sub_compl_mul_spectralLimiting_eq_tsum {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    (1 - vertexLimitingCompl S * spectralLimiting Fα F)⁻¹ =
      ∑' k : ℕ, (vertexLimitingCompl S * spectralLimiting Fα F) ^ k := by
  exact Matrix.inv_eq_left_inv
    (geom_series_mul_neg _ ((thm2_perfectRecovery_iff_comm Fα S F).mp hrec))

/-- Exact reconstruction of any `(Fα, F)`-bandlimited signal `x` by `(1 - D̄_S * B_F^α)⁻¹`. -/
theorem neumann_inv_reconstruct_eq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) :
    ((1 - vertexLimitingCompl S * spectralLimiting Fα F)⁻¹ *
        vertexLimiting S).toEuclideanLin x = x := by
  exact neumann_reconstruct_of_norm_lt_one ((thm2_perfectRecovery_iff_comm Fα S F).mp hrec) hx

/-- Exact reconstruction of any `(Fα, F)`-bandlimited signal `x` by `B_F^α * (1 - D̄_S * B_F^α)⁻¹`.
-/
theorem spectralLimiting_mul_neumann_inv_reconstruct_eq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) :
    (spectralLimiting Fα F * (1 - vertexLimitingCompl S * spectralLimiting Fα F)⁻¹ *
        vertexLimiting S).toEuclideanLin x = x := by
  rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, neumann_inv_reconstruct_eq hrec hx,
    (isFracBandlimited_iff Fα F x).mp hx]

/-- Canonical Moore–Penrose reconstruction matrix `R = (D_S * B_F^α)†`. -/
def mpReconMatrix (Fα : unitaryGroup V ℂ) (S F : Finset V) : Matrix V V ℂ :=
  (vertexLimiting S * spectralLimiting Fα F).pinv

/-- Definitional expansion of `mpReconMatrix`. -/
theorem mpReconMatrix_def (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    mpReconMatrix Fα S F = (vertexLimiting S * spectralLimiting Fα F).pinv := by
  rw [mpReconMatrix]

private lemma pinv_isometry_mul_mul_conjTranspose {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    {L : Matrix m p ℂ} {M : Matrix p q ℂ} {R₀ : Matrix n q ℂ}
    (hL : Lᴴ * L = 1) (hR : R₀ᴴ * R₀ = 1) :
    (L * M * R₀ᴴ).pinv = R₀ * M.pinv * Lᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAG : (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ) = L * (M * M.pinv) * Lᴴ := by
    calc (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ)
        = L * M * (R₀ᴴ * R₀) * M.pinv * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = L * (M * M.pinv) * Lᴴ := by rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGA : (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ) = R₀ * (M.pinv * M) * R₀ᴴ := by
    calc (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ)
        = R₀ * M.pinv * (Lᴴ * L) * M * R₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = R₀ * (M.pinv * M) * R₀ᴴ := by rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ)
        = L * (M * M.pinv) * (Lᴴ * L) * M * R₀ᴴ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = L * (M * M.pinv * M) * R₀ᴴ := by rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L * M * R₀ᴴ := by rw [Matrix.mul_pinv_mul_self]
  · calc (R₀ * M.pinv * Lᴴ) * (L * M * R₀ᴴ) * (R₀ * M.pinv * Lᴴ)
        = R₀ * (M.pinv * M) * (R₀ᴴ * R₀) * M.pinv * Lᴴ := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = R₀ * (M.pinv * M * M.pinv) * Lᴴ := by
          rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R₀ * M.pinv * Lᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG]; exact Matrix.isHermitian_mul_mul_conjTranspose L (Matrix.isHermitian_mul_pinv M)
  · rw [hGA]; exact Matrix.isHermitian_mul_mul_conjTranspose R₀ (Matrix.isHermitian_pinv_mul M)

private lemma inclMatrix_univ_mul_conjTranspose :
    inclMatrix (Finset.univ : Finset V) * (inclMatrix (Finset.univ : Finset V))ᴴ = 1 := by
  rw [← vertexLimiting_eq_inclMatrix_mul_conjTranspose]
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Matrix.one_apply_ne huv]

/-- Unconditional submatrix factorization of `mpReconMatrix` via `inclMatrix F`:
`mpReconMatrix Fα S F = ((Fα)ᴴ * inclMatrix F) * (submatrixSlice (Fα)ᴴ S F).pinv * (inclMatrix S)ᴴ`.
-/
theorem mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    mpReconMatrix Fα S F =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv * (inclMatrix S)ᴴ := by
  rw [mpReconMatrix_def, vertexLimiting_mul_spectralLimiting_factor]
  exact pinv_isometry_mul_mul_conjTranspose (inclMatrix_conjTranspose_mul_self S)
    (spectralBasis_conjTranspose_mul_self Fα F)

/-- Unconditional submatrix-slice factorization of `mpReconMatrix`:
`mpReconMatrix Fα S F = inclMatrix univ * F^{-α}_{V F} * (F^{-α}_{S F})† * (inclMatrix S)ᴴ`. -/
theorem mpReconMatrix_eq_submatrixSlice_pinv (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    mpReconMatrix Fα S F =
      inclMatrix Finset.univ * submatrixSlice (Fα : Matrix V V ℂ)ᴴ Finset.univ F *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv * (inclMatrix S)ᴴ := by
  rw [mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv]; congr 2
  rw [← inclMatrix_conjTranspose_mul_mul_inclMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    inclMatrix_univ_mul_conjTranspose, Matrix.one_mul]

/-- Compressed `V × S` submatrix form of the Moore–Penrose reconstruction operator:
`submatrixSlice (mpReconMatrix Fα S F) Finset.univ S = F^{-α}_{V F} * (F^{-α}_{S F})†`. -/
theorem submatrixSlice_mpReconMatrix_univ_eq (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    submatrixSlice (mpReconMatrix Fα S F) Finset.univ S =
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ Finset.univ F *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv := by
  rw [← inclMatrix_conjTranspose_mul_mul_inclMatrix, mpReconMatrix_eq_submatrixSlice_pinv]
  have hu := inclMatrix_conjTranspose_mul_self (Finset.univ : Finset V)
  have hs := inclMatrix_conjTranspose_mul_self S
  simp only [Matrix.mul_assoc, hs, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- `PermitsPerfectRecovery Fα S F` holds if and only if left-multiplying `D_S * B_F^α` by its
Moore–Penrose pseudoinverse recovers `B_F^α`. -/
theorem permitsPerfectRecovery_iff_mpReconMatrix_mul_eq (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    PermitsPerfectRecovery Fα S F ↔
      mpReconMatrix Fα S F * (vertexLimiting S * spectralLimiting Fα F) =
        spectralLimiting Fα F := by
  refine ⟨fun hrec ↦ ?_, fun hmul ↦ ⟨mpReconMatrix Fα S F, fun x hx ↦ ?_⟩⟩
  · let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
    let M : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
    have hinj := (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hinj)
    have hpinvM : M.pinv * M = 1 := by
      rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, (Mᴴ * M).nonsing_inv_mul hdet]
    calc mpReconMatrix Fα S F * (vertexLimiting S * spectralLimiting Fα F)
        = U * (M.pinv * ((inclMatrix S)ᴴ * inclMatrix S) * M) * Uᴴ := by
          rw [mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv,
            vertexLimiting_mul_spectralLimiting_factor]; simp only [U, M, Matrix.mul_assoc]
      _ = spectralLimiting Fα F := by
          rw [inclMatrix_conjTranspose_mul_self, Matrix.mul_one, hpinvM, Matrix.mul_one,
            spectralLimiting_eq_mul_inclMatrix_conjTranspose]
  · have hx' := (isFracBandlimited_iff Fα F x).mp hx
    rw [toEuclideanLin_mul_apply, ← hx', ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc, hmul, hx']

/-- Under `PermitsPerfectRecovery Fα S F`, `mpReconMatrix Fα S F` perfectly reconstructs every
`(Fα, F)`-bandlimited signal `x` from its samples `D_S x`. -/
theorem mpReconMatrix_reconstruct_eq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) :
    (mpReconMatrix Fα S F * vertexLimiting S).toEuclideanLin x = x := by
  have hx' := (isFracBandlimited_iff Fα F x).mp hx
  have hmul := (permitsPerfectRecovery_iff_mpReconMatrix_mul_eq Fα S F).mp hrec
  rw [toEuclideanLin_mul_apply, ← hx', ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    Matrix.mul_assoc, hmul, hx']

end ReconstructionOperators

end Papers.arxiv_2605_26180
