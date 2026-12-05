module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian,
   "Classification in Active Dimension 2 for Weighted Residual Dynamics",
   arXiv:2603.15291 (v1), https://arxiv.org/abs/2603.15291v1.
   Original paper copyright (c) 2026 James Tian, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology

/-!
# Weighted Residual Dynamics, Monotone SOT Limits, and Reducing-Subspace Reductions

This module formalizes the foundational definitions, order-theoretic properties, strong and norm
convergence, unitary/block-diagonal intertwining, largest reducing subspace in `uᗮ`, and
two-dimensional rank-one projection dichotomy for weighted residual dynamics on complex Hilbert
spaces from Sections 1 and 2 of James Tian, *Classification in Active Dimension 2 for Weighted
Residual Dynamics*, `arXiv:2603.15291v1`.

Given bounded operators `W, R : H →L[ℂ] H` on a complex Hilbert space `H`, the weighted residual
map is `weightedResidual W R = R^{1/2} (1 - W) R^{1/2}`, generating the nonlinear operator
iteration `R_0 = R`, `R_{n+1} = weightedResidual W R_n`. When `0 ≤ W ≤ 1` and `0 ≤ R`, the
sequence `(R_n)` is nonnegative and antitone in the Loewner order, hence converges in the strong
operator topology (and in operator norm when `H` is finite-dimensional) to a positive limit
`weightedResidualLimit W R`.

## Main declarations

* `Papers.arxiv_2603_15291.isStarProjection_rankOne_self`,
  `Papers.arxiv_2603_15291.rankOne_self_nonneg`, `Papers.arxiv_2603_15291.rankOne_self_le_one`,
  `Papers.arxiv_2603_15291.smul_rankOne_normalize`,
  `Papers.arxiv_2603_15291.range_rankOne_self`,
  `Papers.arxiv_2603_15291.finrank_range_rankOne_self`, `Papers.arxiv_2603_15291.conj_rankOne`,
  `Papers.arxiv_2603_15291.subtypeL_adjoint_comp_rankOne_comp_subtypeL`: rank-one operator
  helpers.
* `Papers.arxiv_2603_15291.weightedResidual`,
  `Papers.arxiv_2603_15291.self_sub_weightedResidual`,
  `Papers.arxiv_2603_15291.weightedResidual_nonneg`,
  `Papers.arxiv_2603_15291.weightedResidual_le_self`,
  `Papers.arxiv_2603_15291.weightedResidual_eq_compression_of_commute`: the weighted residual map
  and
  its Loewner order and commuting compression identities.
* `Papers.arxiv_2603_15291.weightedResidualIter`,
  `Papers.arxiv_2603_15291.weightedResidualIter_nonneg`,
  `Papers.arxiv_2603_15291.weightedResidualIter_sub_succ`,
  `Papers.arxiv_2603_15291.antitone_weightedResidualIter`,
  `Papers.arxiv_2603_15291.weightedResidualIter_le_initial`: the weighted residual iteration.
* `Papers.arxiv_2603_15291.weightedResidualLimit`,
  `Papers.arxiv_2603_15291.eq_weightedResidualLimit_of_tendsto_pointwise`,
  `Papers.arxiv_2603_15291.eq_weightedResidualLimit_of_tendsto_norm`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_pointwise`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_nonneg`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_le_iter`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_norm`: strong and norm convergence of the
  weighted residual iteration via Vigier's theorem.
* `Papers.arxiv_2603_15291.weightedResidual_conj`,
  `Papers.arxiv_2603_15291.weightedResidualIter_conj`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_conj`,
  `Papers.arxiv_2603_15291.cfcSqrt_blockOp_diag`,
  `Papers.arxiv_2603_15291.weightedResidual_blockOp_diag`,
  `Papers.arxiv_2603_15291.weightedResidualIter_blockOp_diag`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_blockOp_diag`: unitary conjugation and `2 × 2`
  block-diagonal intertwining.
* `Papers.arxiv_2603_15291.isReducing_cfcSqrt`,
  `Papers.arxiv_2603_15291.isReducing_of_tendsto_pointwise`,
  `Papers.arxiv_2603_15291.maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.isReducing_maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.maxReducingOrthogonal_le_orthogonal`,
  `Papers.arxiv_2603_15291.le_maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.isClosed_maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.isReducing_maxReducingOrthogonal_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_maxReducingOrthogonal_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_maxReducingOrthogonal_weightedResidualLimit`: reducing-subspace
  propagation and block-diagonal decoupling along the largest `R`-reducing subspace inside `uᗮ`.
* `Papers.arxiv_2603_15291.weightedResidualLimit_eq_zero_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_zero_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_if_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_rankOne_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_rankOne_if_of_finrank_eq_two`: complete
  norm-convergence dichotomy for rank-one orthogonal projections in Hilbert dimension `2`.

## Source correspondence

Corresponds to `arXiv:2603.15291v1` (`wr-limit.tex`):
* `\label{sec:1}` (lines 90–141): `Papers.arxiv_2603_15291.weightedResidual`,
  `Papers.arxiv_2603_15291.weightedResidualIter`,
  `Papers.arxiv_2603_15291.weightedResidual_eq_compression_of_commute`,
  `Papers.arxiv_2603_15291.smul_rankOne_normalize`.
* `\label{sec:2}` (lines 188–204): `Papers.arxiv_2603_15291.weightedResidualIter_sub_succ`,
  `Papers.arxiv_2603_15291.antitone_weightedResidualIter`,
  `Papers.arxiv_2603_15291.weightedResidualLimit`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_pointwise`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_norm`.
* `\label{sec:2}`, first lemma (lines 221–277):
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_eq_zero_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_zero_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.weightedResidualIter_of_commute_isStarProjection`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_of_commute_isStarProjection`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_if_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_rankOne_eq_zero_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_rankOne_zero_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_rankOne_of_finrank_eq_two`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_rankOne_if_of_finrank_eq_two`.
* `\label{sec:2}`, second lemma (lines 279–323):
  `Papers.arxiv_2603_15291.maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.isReducing_maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.maxReducingOrthogonal_le_orthogonal`,
  `Papers.arxiv_2603_15291.le_maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.isClosed_maxReducingOrthogonal`,
  `Papers.arxiv_2603_15291.isReducing_maxReducingOrthogonal_weightedResidualIter`,
  `Papers.arxiv_2603_15291.isReducing_maxReducingOrthogonal_weightedResidualLimit`,
  `Papers.arxiv_2603_15291.conj_maxReducingOrthogonal_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_maxReducingOrthogonal_weightedResidualLimit`,
  `Papers.arxiv_2603_15291.tendsto_restrict_orthogonal_maxReducingOrthogonal_pointwise`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15291

open Filter InnerProductSpace Topology
open ContinuousLinearMap Submodule
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Rank-One Operator Helpers -/

section RankOneBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a unit vector `u` in a complex Hilbert space, the rank-one operator `rankOne ℂ u u` is a
star projection. -/
protected theorem isStarProjection_rankOne_self [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) :
    IsStarProjection (rankOne ℂ u u) :=
  InnerProductSpace.isStarProjection_rankOne_self hu

/-- Every self-outer-product `rankOne ℂ u u` is nonnegative in the Loewner order. -/
theorem rankOne_self_nonneg (u : H) : 0 ≤ rankOne ℂ u u :=
  nonneg_iff_isPositive.mpr (isPositive_rankOne_self u)

/-- For a vector `u` with `‖u‖ ≤ 1`, the rank-one operator `rankOne ℂ u u` is bounded above by `1`
in the Loewner order. -/
theorem rankOne_self_le_one {u : H} (hu : ‖u‖ ≤ 1) : rankOne ℂ u u ≤ 1 := by
  rw [ContinuousLinearMap.le_def, isPositive_def]
  refine ⟨LinearMap.IsSymmetric.id.sub (isSymmetric_rankOne_self u), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, rankOne_apply, inner_sub_left,
    inner_smul_left, map_sub, inner_self_eq_norm_sq]
  have hterm : RCLike.re (starRingEnd ℂ ⟪u, x⟫_ℂ * ⟪u, x⟫_ℂ) = ‖⟪u, x⟫_ℂ‖ ^ 2 := by
    rw [mul_comm, RCLike.mul_conj]; simp [← Complex.ofReal_pow]
  rw [hterm, sub_nonneg]
  have hcs : ‖⟪u, x⟫_ℂ‖ ≤ ‖x‖ :=
    (norm_inner_le_norm u x).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg x)).trans_eq
      (one_mul ‖x‖))
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Normalizing a nonzero vector `u` rewrites `rankOne ℂ u u` as `‖u‖ ^ 2` times the rank-one
orthogonal projection onto `(‖u‖⁻¹ : ℝ) • u`. -/
theorem smul_rankOne_normalize {u : H} (hu : u ≠ 0) :
    (‖u‖ ^ 2 : ℝ) • rankOne ℂ ((‖u‖⁻¹ : ℝ) • u) ((‖u‖⁻¹ : ℝ) • u) = rankOne ℂ u u := by
  have hnorm : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  ext z
  rw [smul_apply, rankOne_apply, rankOne_apply, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_left, Complex.conj_ofReal, smul_smul, smul_smul]
  refine congrArg (· • u) ?_
  push_cast; field_simp [hnorm]

/-- For a nonzero vector `u`, the range of `rankOne ℂ u u` is the complex line `ℂ ∙ u`. -/
theorem range_rankOne_self {u : H} (hu : u ≠ 0) :
    LinearMap.range (rankOne ℂ u u).toLinearMap = ℂ ∙ u := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨⟪u, z⟫_ℂ, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hnorm : (⟪u, u⟫_ℂ : ℂ) ≠ 0 := inner_self_ne_zero.mpr hu
    refine ⟨(⟪u, u⟫_ℂ)⁻¹ • u, ?_⟩
    change rankOne ℂ u u ((⟪u, u⟫_ℂ)⁻¹ • u) = u
    rw [rankOne_apply, inner_smul_right, inv_mul_cancel₀ hnorm, one_smul]

/-- For a nonzero vector `u`, the range of `rankOne ℂ u u` has complex dimension `1`. -/
theorem finrank_range_rankOne_self {u : H} (hu : u ≠ 0) :
    Module.finrank ℂ (LinearMap.range (rankOne ℂ u u).toLinearMap) = 1 := by
  rw [range_rankOne_self hu]; exact finrank_span_singleton hu

/-- Conjugating a rank-one operator by a linear isometric equivalence maps the defining vectors by
the equivalence. -/
theorem conj_rankOne {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (e : H ≃ₗᵢ[ℂ] H') (u v : H) :
    (e : H →L[ℂ] H') ∘L rankOne ℂ u v ∘L (e.symm : H' →L[ℂ] H) = rankOne ℂ (e u) (e v) := by
  ext y
  change e (rankOne ℂ u v (e.symm y)) = rankOne ℂ (e u) (e v) y
  rw [rankOne_apply, rankOne_apply, map_smul, ← e.inner_map_map v (e.symm y), e.apply_symm_apply]

/-- Compressing `rankOne ℂ u u` to a complete subspace `N` yields the rank-one operator associated
with `N.orthogonalProjectionOnto u`. -/
theorem subtypeL_adjoint_comp_rankOne_comp_subtypeL [CompleteSpace H]
    (N : Submodule ℂ H) [CompleteSpace N] (u : H) :
    N.subtypeL.adjoint ∘L rankOne ℂ u u ∘L N.subtypeL =
      rankOne ℂ (N.orthogonalProjectionOnto u) (N.orthogonalProjectionOnto u) := by
  ext x : 1
  simp only [comp_apply, Submodule.subtypeL_apply, Submodule.adjoint_subtypeL, rankOne_apply,
    map_smul]
  exact congrArg (· • N.orthogonalProjectionOnto u)
    (N.inner_orthogonalProjectionOnto_eq_of_mem_right x u).symm

end RankOneBasic

/-! ### Section 2: Weighted Residual Map, Iteration, and Vigier Convergence -/

section WeightedResidual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **weighted residual map** `Φ_W(R) = R^{1/2} (1 - W) R^{1/2}` on bounded operators on a
complex Hilbert space `H`. -/
noncomputable def weightedResidual (W R : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt R ∘L (1 - W) ∘L CFC.sqrt R

/-- Unfolds `Papers.arxiv_2603_15291.weightedResidual`. -/
theorem weightedResidual_def (W R : H →L[ℂ] H) :
    weightedResidual W R = CFC.sqrt R ∘L (1 - W) ∘L CFC.sqrt R := rfl

@[simp, grind =]
theorem weightedResidual_zero_left {R : H →L[ℂ] H} (hR : 0 ≤ R) :
    weightedResidual 0 R = R := by
  rw [weightedResidual_def, sub_zero, one_def, id_comp]
  exact CFC.sqrt_mul_sqrt_self R hR

@[simp, grind =]
theorem weightedResidual_zero_right (W : H →L[ℂ] H) : weightedResidual W 0 = 0 := by
  simp [weightedResidual, CFC.sqrt_zero]

@[simp, grind =]
theorem weightedResidual_one_left (R : H →L[ℂ] H) : weightedResidual 1 R = 0 := by
  simp [weightedResidual]

/-- For a positive operator `R`, the step decrement `R - Φ_W(R)` equals `R^{1/2} W R^{1/2}`. -/
theorem self_sub_weightedResidual {W R : H →L[ℂ] H} (hR : 0 ≤ R) :
    R - weightedResidual W R = CFC.sqrt R ∘L W ∘L CFC.sqrt R := by
  have hsq : CFC.sqrt R ∘L CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR
  rw [weightedResidual_def, sub_comp, one_def, id_comp, comp_sub, hsq, sub_sub_cancel]

/-- Expansion `Φ_W(R) = R - R^{1/2} W R^{1/2}` for `0 ≤ R`. -/
theorem weightedResidual_eq_sub {W R : H →L[ℂ] H} (hR : 0 ≤ R) :
    weightedResidual W R = R - CFC.sqrt R ∘L W ∘L CFC.sqrt R := by
  rw [← self_sub_weightedResidual hR, sub_sub_cancel]

/-- Whenever `W ≤ 1` in the Loewner order, `weightedResidual W R` is nonnegative. -/
theorem weightedResidual_nonneg {W R : H →L[ℂ] H} (hW : W ≤ 1) :
    0 ≤ weightedResidual W R := by
  rw [weightedResidual_def, nonneg_iff_isPositive]
  have h := (le_def.mp hW).conj_adjoint (CFC.sqrt R)
  rwa [(nonneg_iff_isPositive.mp (CFC.sqrt_nonneg R)).isSelfAdjoint.adjoint_eq] at h

/-- Whenever `0 ≤ W` and `0 ≤ R`, `weightedResidual W R ≤ R` in the Loewner order. -/
theorem weightedResidual_le_self {W R : H →L[ℂ] H} (hW : 0 ≤ W) (hR : 0 ≤ R) :
    weightedResidual W R ≤ R := by
  rw [ContinuousLinearMap.le_def, self_sub_weightedResidual hR]
  have h := (nonneg_iff_isPositive.mp hW).conj_adjoint (CFC.sqrt R)
  rwa [(nonneg_iff_isPositive.mp (CFC.sqrt_nonneg R)).isSelfAdjoint.adjoint_eq] at h

/-- **Commuting compression identity.** If `P` is a star projection commuting with a positive
operator `R`, then `weightedResidual P R = (1 - P) ∘L R ∘L (1 - P)`. -/
theorem weightedResidual_eq_compression_of_commute {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hR : 0 ≤ R) (hPR : Commute P R) :
    weightedResidual P R = (1 - P) ∘L R ∘L (1 - P) := by
  have hcomm_sqrt : Commute P (CFC.sqrt R) := by
    rw [CFC.sqrt_eq_cfc]; exact (hPR.symm.cfc_nnreal NNReal.sqrt).symm
  have hcomm_compl : (1 - P) * CFC.sqrt R = CFC.sqrt R * (1 - P) :=
    (Commute.one_left (CFC.sqrt R)).sub_left hcomm_sqrt
  have hidem : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have hsq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR
  change CFC.sqrt R * ((1 - P) * CFC.sqrt R) = (1 - P) * (R * (1 - P))
  calc CFC.sqrt R * ((1 - P) * CFC.sqrt R)
      = CFC.sqrt R * (((1 - P) * (1 - P)) * CFC.sqrt R) := by rw [hidem]
    _ = (CFC.sqrt R * (1 - P)) * ((1 - P) * CFC.sqrt R) := by simp only [mul_assoc]
    _ = ((1 - P) * CFC.sqrt R) * (CFC.sqrt R * (1 - P)) := by rw [hcomm_compl]
    _ = (1 - P) * ((CFC.sqrt R * CFC.sqrt R) * (1 - P)) := by simp only [mul_assoc]
    _ = (1 - P) * (R * (1 - P)) := by rw [hsq]

/-- The **weighted residual iteration** `R_0 = R`, `R_{n+1} = weightedResidual W R_n`. -/
noncomputable def weightedResidualIter (W R : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => R
  | n + 1 => weightedResidual W (weightedResidualIter W R n)

@[simp, grind =]
theorem weightedResidualIter_zero (W R : H →L[ℂ] H) : weightedResidualIter W R 0 = R := rfl

@[simp, grind =]
theorem weightedResidualIter_succ (W R : H →L[ℂ] H) (n : ℕ) :
    weightedResidualIter W R (n + 1) = weightedResidual W (weightedResidualIter W R n) := rfl

/-- Semigroup shift property of `weightedResidualIter`: `R_{m + n}` equals the `n`-th iterate
starting from `R_m`. -/
theorem weightedResidualIter_add (W R : H →L[ℂ] H) (m n : ℕ) :
    weightedResidualIter W R (m + n) = weightedResidualIter W (weightedResidualIter W R m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, weightedResidualIter_succ, ih, weightedResidualIter_succ]

@[simp, grind =]
theorem weightedResidualIter_zero_left {R : H →L[ℂ] H} (hR : 0 ≤ R) (n : ℕ) :
    weightedResidualIter 0 R n = R := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, hR]

@[simp, grind =]
theorem weightedResidualIter_zero_right (W : H →L[ℂ] H) (n : ℕ) :
    weightedResidualIter W 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- When `W ≤ 1` and `0 ≤ R`, every iterate `weightedResidualIter W R n` is nonnegative. -/
theorem weightedResidualIter_nonneg {W R : H →L[ℂ] H} (hW : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ weightedResidualIter W R n := by
  induction n with
  | zero => exact hR
  | succ _ _ => exact weightedResidual_nonneg hW

/-- One-step difference identity `R_n - R_{n+1} = R_n^{1/2} W R_n^{1/2}` along the iteration. -/
theorem weightedResidualIter_sub_succ {W R : H →L[ℂ] H} (hW : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    weightedResidualIter W R n - weightedResidualIter W R (n + 1) =
      CFC.sqrt (weightedResidualIter W R n) ∘L W ∘L CFC.sqrt (weightedResidualIter W R n) :=
  self_sub_weightedResidual (weightedResidualIter_nonneg hW hR n)

/-- When `0 ≤ W ≤ 1` and `0 ≤ R`, the sequence `weightedResidualIter W R` is antitone in the
Loewner order. -/
theorem antitone_weightedResidualIter {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) :
    Antitone (weightedResidualIter W R) :=
  antitone_nat_of_succ_le fun n ↦
    weightedResidual_le_self hW0 (weightedResidualIter_nonneg hW1 hR n)

/-- Every iterate `weightedResidualIter W R n` is bounded above by the initial operator `R` when
`0 ≤ W ≤ 1` and `0 ≤ R`. -/
theorem weightedResidualIter_le_initial {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    weightedResidualIter W R n ≤ R :=
  antitone_weightedResidualIter hW0 hW1 hR (Nat.zero_le n)

/-- The **weighted residual limit** `R_∞ = SOT-lim_{n → ∞} R_n`, defined as the unique strong
operator limit of `weightedResidualIter W R` when such a limit exists, and `0` otherwise. -/
noncomputable def weightedResidualLimit (W R : H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact if h : ∃ L : H →L[ℂ] H,
      ∀ x, Tendsto (fun n ↦ weightedResidualIter W R n x) atTop (𝓝 (L x))
    then h.choose else 0

/-- Unfolds `Papers.arxiv_2603_15291.weightedResidualLimit`. -/
theorem weightedResidualLimit_def (W R : H →L[ℂ] H) :
    weightedResidualLimit W R =
      @dite _ (∃ L : H →L[ℂ] H,
          ∀ x, Tendsto (fun n ↦ weightedResidualIter W R n x) atTop (𝓝 (L x)))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Uniqueness of `weightedResidualLimit W R` under strong operator convergence. -/
theorem eq_weightedResidualLimit_of_tendsto_pointwise {W R L : H →L[ℂ] H}
    (hL : ∀ x, Tendsto (fun n ↦ weightedResidualIter W R n x) atTop (𝓝 (L x))) :
    L = weightedResidualLimit W R := by
  classical
  unfold weightedResidualLimit
  split_ifs with hex
  · exact ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique (hL x) (hex.choose_spec x)
  · exact absurd ⟨L, hL⟩ hex

/-- Uniqueness of `weightedResidualLimit W R` under operator-norm convergence. -/
theorem eq_weightedResidualLimit_of_tendsto_norm {W R L : H →L[ℂ] H}
    (hL : Tendsto (weightedResidualIter W R) atTop (𝓝 L)) :
    L = weightedResidualLimit W R :=
  eq_weightedResidualLimit_of_tendsto_pointwise fun x ↦
    ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto L).comp hL

@[simp, grind =]
theorem weightedResidualLimit_zero_left {R : H →L[ℂ] H} (hR : 0 ≤ R) :
    weightedResidualLimit 0 R = R := by
  refine (eq_weightedResidualLimit_of_tendsto_pointwise fun x ↦ ?_).symm
  simp [weightedResidualIter_zero_left hR]

@[simp, grind =]
theorem weightedResidualLimit_zero_right (W : H →L[ℂ] H) :
    weightedResidualLimit W 0 = 0 := by
  refine (eq_weightedResidualLimit_of_tendsto_pointwise fun x ↦ ?_).symm
  simp [weightedResidualIter_zero_right]

/-- **Vigier strong convergence of the weighted residual iteration.** When `0 ≤ W ≤ 1` and
`0 ≤ R`, `weightedResidualIter W R n x` converges in norm to `weightedResidualLimit W R x` for
every `x : H`. -/
theorem tendsto_weightedResidualIter_pointwise {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) (x : H) :
    Tendsto (fun n ↦ weightedResidualIter W R n x) atTop (𝓝 (weightedResidualLimit W R x)) := by
  obtain ⟨L, -, hlim, -, -⟩ := exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero (R := H →L[ℂ] H))
    (antitone_weightedResidualIter hW0 hW1 hR) (weightedResidualIter_nonneg hW1 hR)
  rw [← eq_weightedResidualLimit_of_tendsto_pointwise hlim]
  exact hlim x

/-- When `0 ≤ W ≤ 1` and `0 ≤ R`, `weightedResidualLimit W R` is nonnegative in the Loewner
order. -/
theorem weightedResidualLimit_nonneg {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) :
    0 ≤ weightedResidualLimit W R :=
  le_of_tendsto_pointwise (Eventually.of_forall (weightedResidualIter_nonneg hW1 hR))
    (fun _ ↦ tendsto_const_nhds) (tendsto_weightedResidualIter_pointwise hW0 hW1 hR)

/-- When `0 ≤ W ≤ 1` and `0 ≤ R`, `weightedResidualLimit W R` is bounded above by every iterate
`weightedResidualIter W R n`. -/
theorem weightedResidualLimit_le_iter {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    weightedResidualLimit W R ≤ weightedResidualIter W R n :=
  le_of_tendsto_pointwise
    ((eventually_ge_atTop n).mono fun _ hmn ↦ antitone_weightedResidualIter hW0 hW1 hR hmn)
    (tendsto_weightedResidualIter_pointwise hW0 hW1 hR) (fun _ ↦ tendsto_const_nhds)

/-- **Finite-dimensional norm convergence of the weighted residual iteration.** On a
finite-dimensional complex Hilbert space, `weightedResidualIter W R` converges in operator norm to
`weightedResidualLimit W R` whenever `0 ≤ W ≤ 1` and `0 ≤ R`. -/
theorem tendsto_weightedResidualIter_norm [FiniteDimensional ℂ H] {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) :
    Tendsto (weightedResidualIter W R) atTop (𝓝 (weightedResidualLimit W R)) :=
  tendsto_of_forall_inner_apply_tendsto fun x _ ↦
    tendsto_const_nhds.inner (tendsto_weightedResidualIter_pointwise hW0 hW1 hR x)

end WeightedResidual

/-! ### Section 3: Unitary Conjugation and Block-Diagonal Intertwining -/

section UnitaryAndBlockDiag

variable {H H' E₁ E₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

private lemma conj_nonneg_of_nonneg (e : H ≃ₗᵢ[ℂ] H') {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ (e : H →L[ℂ] H') ∘L T ∘L (e.symm : H' →L[ℂ] H) := by
  rw [nonneg_iff_isPositive]
  simpa only [LinearIsometryEquiv.adjoint_eq_symm] using
    (nonneg_iff_isPositive.mp hT).conj_adjoint (e : H →L[ℂ] H')

private lemma conj_le_one_of_le_one (e : H ≃ₗᵢ[ℂ] H') {W : H →L[ℂ] H} (hW : W ≤ 1) :
    (e : H →L[ℂ] H') ∘L W ∘L (e.symm : H' →L[ℂ] H) ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  have hsub : (1 : H' →L[ℂ] H') - (e : H →L[ℂ] H') ∘L W ∘L (e.symm : H' →L[ℂ] H) =
      (e : H →L[ℂ] H') ∘L (1 - W) ∘L (e.symm : H' →L[ℂ] H) := by ext y; simp
  rw [hsub, ← nonneg_iff_isPositive]
  exact conj_nonneg_of_nonneg e (sub_nonneg.mpr hW)

/-- Conjugating `W` and a positive operator `R` by a linear isometric equivalence intertwines
`weightedResidual`. -/
theorem weightedResidual_conj (e : H ≃ₗᵢ[ℂ] H') {W R : H →L[ℂ] H} (hR : 0 ≤ R) :
    weightedResidual ((e : H →L[ℂ] H') ∘L W ∘L (e.symm : H' →L[ℂ] H))
        ((e : H →L[ℂ] H') ∘L R ∘L (e.symm : H' →L[ℂ] H)) =
      (e : H →L[ℂ] H') ∘L weightedResidual W R ∘L (e.symm : H' →L[ℂ] H) := by
  have hsqrt : CFC.sqrt ((e : H →L[ℂ] H') ∘L R ∘L (e.symm : H' →L[ℂ] H)) =
      (e : H →L[ℂ] H') ∘L CFC.sqrt R ∘L (e.symm : H' →L[ℂ] H) := by
    rw [← posSqrt_eq_sqrt (conj_nonneg_of_nonneg e hR), posSqrt_conj e hR, posSqrt_eq_sqrt hR]
  rw [weightedResidual_def, weightedResidual_def, hsqrt]; ext y; simp

/-- Conjugating `W ≤ 1` and `0 ≤ R` by a linear isometric equivalence intertwines every step of
`weightedResidualIter`. -/
theorem weightedResidualIter_conj (e : H ≃ₗᵢ[ℂ] H') {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    weightedResidualIter ((e : H →L[ℂ] H') ∘L W ∘L (e.symm : H' →L[ℂ] H))
        ((e : H →L[ℂ] H') ∘L R ∘L (e.symm : H' →L[ℂ] H)) n =
      (e : H →L[ℂ] H') ∘L weightedResidualIter W R n ∘L (e.symm : H' →L[ℂ] H) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedResidualIter_succ, ih,
      weightedResidual_conj e (weightedResidualIter_nonneg hW hR n), weightedResidualIter_succ]

/-- Conjugating `0 ≤ W ≤ 1` and `0 ≤ R` by a linear isometric equivalence intertwines
`weightedResidualLimit`. -/
theorem weightedResidualLimit_conj (e : H ≃ₗᵢ[ℂ] H') {W R : H →L[ℂ] H}
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hR : 0 ≤ R) :
    weightedResidualLimit ((e : H →L[ℂ] H') ∘L W ∘L (e.symm : H' →L[ℂ] H))
        ((e : H →L[ℂ] H') ∘L R ∘L (e.symm : H' →L[ℂ] H)) =
      (e : H →L[ℂ] H') ∘L weightedResidualLimit W R ∘L (e.symm : H' →L[ℂ] H) := by
  refine (eq_weightedResidualLimit_of_tendsto_pointwise fun y ↦ ?_).symm
  have heq : (fun n ↦ weightedResidualIter ((e : H →L[ℂ] H') ∘L W ∘L (e.symm : H' →L[ℂ] H))
        ((e : H →L[ℂ] H') ∘L R ∘L (e.symm : H' →L[ℂ] H)) n y) =
      fun n ↦ e (weightedResidualIter W R n (e.symm y)) :=
    funext fun n ↦ congr($(weightedResidualIter_conj e hW1 hR n) y)
  rw [heq]
  change Tendsto (⇑e ∘ fun n ↦ weightedResidualIter W R n (e.symm y)) atTop
    (𝓝 (e (weightedResidualLimit W R (e.symm y))))
  exact (e.continuous.tendsto _).comp
    (tendsto_weightedResidualIter_pointwise hW0 hW1 hR (e.symm y))

/-- A diagonal `2 × 2` block operator `blockOp A 0 0 B` is nonnegative if and only if both `A` and
`B` are nonnegative. -/
theorem blockOp_diag_nonneg_iff {A : E₁ →L[ℂ] E₁} {B : E₂ →L[ℂ] E₂} :
    0 ≤ blockOp A 0 0 B ↔ 0 ≤ A ∧ 0 ≤ B := by
  have h0adj : (0 : E₂ →L[ℂ] E₁) = (0 : E₁ →L[ℂ] E₂).adjoint := by simp
  rw [nonneg_iff_isPositive, nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def',
    isPositive_def', isPositive_def', isSelfAdjoint_blockOp_iff, and_iff_left h0adj]
  refine ⟨fun ⟨⟨hAsa, hBsa⟩, hpos⟩ ↦ ⟨⟨hAsa, fun x₁ ↦ ?_⟩, ⟨hBsa, fun x₂ ↦ ?_⟩⟩,
    fun ⟨⟨hAsa, hApos⟩, ⟨hBsa, hBpos⟩⟩ ↦ ⟨⟨hAsa, hBsa⟩, fun x ↦ ?_⟩⟩
  · simpa [reApplyInnerSelf_apply] using hpos (WithLp.toLp 2 (x₁, 0))
  · simpa [reApplyInnerSelf_apply] using hpos (WithLp.toLp 2 (0, x₂))
  · have hsum : RCLike.re ⟪blockOp A 0 0 B x, x⟫_ℂ =
        RCLike.re ⟪A x.fst, x.fst⟫_ℂ + RCLike.re ⟪B x.snd, x.snd⟫_ℂ := by
      rw [inner_re_symm, inner_blockOp_apply]
      simp only [zero_apply, inner_zero_right, add_zero, map_add]
      rw [inner_re_symm (𝕜 := ℂ) x.fst (A x.fst), inner_re_symm (𝕜 := ℂ) x.snd (B x.snd)]
    rw [reApplyInnerSelf_apply, hsum]
    exact add_nonneg (hApos x.fst) (hBpos x.snd)

/-- Loewner order comparison of diagonal `2 × 2` block operators splits entrywise. -/
theorem blockOp_diag_le_iff {A₁ A₂ : E₁ →L[ℂ] E₁} {B₁ B₂ : E₂ →L[ℂ] E₂} :
    blockOp A₁ 0 0 B₁ ≤ blockOp A₂ 0 0 B₂ ↔ A₁ ≤ A₂ ∧ B₁ ≤ B₂ := by
  have hsub : blockOp A₂ 0 0 B₂ - blockOp A₁ 0 0 B₁ = blockOp (A₂ - A₁) 0 0 (B₂ - B₁) := by
    simpa using (blockOp_sub A₂ A₁ (0 : E₂ →L[ℂ] E₁) 0 (0 : E₁ →L[ℂ] E₂) 0 B₂ B₁).symm
  rw [ContinuousLinearMap.le_def, ← nonneg_iff_isPositive, hsub, blockOp_diag_nonneg_iff,
    nonneg_iff_isPositive, nonneg_iff_isPositive, ← ContinuousLinearMap.le_def,
    ← ContinuousLinearMap.le_def]

/-- The positive square root `CFC.sqrt` distributes across a diagonal `2 × 2` block operator with
nonnegative blocks. -/
theorem cfcSqrt_blockOp_diag {A : E₁ →L[ℂ] E₁} {B : E₂ →L[ℂ] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CFC.sqrt (blockOp A 0 0 B) = blockOp (CFC.sqrt A) 0 0 (CFC.sqrt B) := by
  have hAB : 0 ≤ blockOp A 0 0 B := blockOp_diag_nonneg_iff.mpr ⟨hA, hB⟩
  have hS : 0 ≤ blockOp (CFC.sqrt A) 0 0 (CFC.sqrt B) :=
    blockOp_diag_nonneg_iff.mpr ⟨CFC.sqrt_nonneg A, CFC.sqrt_nonneg B⟩
  rw [CFC.sqrt_eq_iff (blockOp A 0 0 B) (blockOp (CFC.sqrt A) 0 0 (CFC.sqrt B)) hAB hS,
    blockOp_mul_blockOp, blockOp_eq_iff]
  exact ⟨by simpa [ContinuousLinearMap.mul_def] using CFC.sqrt_mul_sqrt_self A hA, by simp, by simp,
    by simpa [ContinuousLinearMap.mul_def] using CFC.sqrt_mul_sqrt_self B hB⟩

/-- `weightedResidual` distributes across diagonal `2 × 2` block operators when the state blocks
are nonnegative. -/
theorem weightedResidual_blockOp_diag {W₁ A : E₁ →L[ℂ] E₁} {W₂ B : E₂ →L[ℂ] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedResidual (blockOp W₁ 0 0 W₂) (blockOp A 0 0 B) =
      blockOp (weightedResidual W₁ A) 0 0 (weightedResidual W₂ B) := by
  have hone : (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) - blockOp W₁ 0 0 W₂ =
      blockOp (1 - W₁) 0 0 (1 - W₂) := by
    rw [← blockOp_one, ← blockOp_sub]; simp only [sub_zero]
  rw [weightedResidual_def, cfcSqrt_blockOp_diag hA hB, hone, blockOp_comp_blockOp,
    blockOp_comp_blockOp, blockOp_eq_iff]
  exact ⟨by simp [weightedResidual_def], by simp, by simp, by simp [weightedResidual_def]⟩

/-- `weightedResidualIter` distributes across diagonal `2 × 2` block operators whenever `Wᵢ ≤ 1`
and `0 ≤ A`, `0 ≤ B`. -/
theorem weightedResidualIter_blockOp_diag {W₁ A : E₁ →L[ℂ] E₁} {W₂ B : E₂ →L[ℂ] E₂}
    (hW₁ : W₁ ≤ 1) (hW₂ : W₂ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    weightedResidualIter (blockOp W₁ 0 0 W₂) (blockOp A 0 0 B) n =
      blockOp (weightedResidualIter W₁ A n) 0 0 (weightedResidualIter W₂ B n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedResidualIter_succ, ih,
      weightedResidual_blockOp_diag (weightedResidualIter_nonneg hW₁ hA n)
        (weightedResidualIter_nonneg hW₂ hB n),
      weightedResidualIter_succ, weightedResidualIter_succ]

/-- `weightedResidualLimit` distributes across diagonal `2 × 2` block operators whenever
`0 ≤ Wᵢ ≤ 1` and `0 ≤ A`, `0 ≤ B`. -/
theorem weightedResidualLimit_blockOp_diag {W₁ A : E₁ →L[ℂ] E₁} {W₂ B : E₂ →L[ℂ] E₂}
    (hW₁0 : 0 ≤ W₁) (hW₁1 : W₁ ≤ 1) (hW₂0 : 0 ≤ W₂) (hW₂1 : W₂ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedResidualLimit (blockOp W₁ 0 0 W₂) (blockOp A 0 0 B) =
      blockOp (weightedResidualLimit W₁ A) 0 0 (weightedResidualLimit W₂ B) := by
  refine (eq_weightedResidualLimit_of_tendsto_pointwise fun x ↦ ?_).symm
  have heq : (fun n ↦ weightedResidualIter (blockOp W₁ 0 0 W₂) (blockOp A 0 0 B) n x) =
      fun n ↦ WithLp.toLp 2
        (weightedResidualIter W₁ A n x.fst, weightedResidualIter W₂ B n x.snd) := by
    ext n; simp [weightedResidualIter_blockOp_diag hW₁1 hW₂1 hA hB n]
  rw [heq, blockOp_apply]
  simp only [zero_apply, add_zero, zero_add]
  have hcont : Continuous (fun p : E₁ × E₂ ↦ WithLp.toLp 2 p) :=
    WithLp.prod_continuous_toLp 2 E₁ E₂
  exact (hcont.tendsto _).comp
    ((tendsto_weightedResidualIter_pointwise hW₁0 hW₁1 hA x.fst).prodMk_nhds
      (tendsto_weightedResidualIter_pointwise hW₂0 hW₂1 hB x.snd))

end UnitaryAndBlockDiag

/-! ### Section 4: Reducing Subspaces, `maxReducingOrthogonal`, and Block Decoupling -/

section ReducingHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Closed subspaces reducing every operator in a strongly convergent family also reduce the strong
limit. -/
theorem isReducing_of_tendsto_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {M : Submodule ℂ H} (hMcl : IsClosed (M : Set H)) {A : ι → H →L[ℂ] H} {L : H →L[ℂ] H}
    (hred : ∀ i, M.IsReducing (A i : Module.End ℂ H))
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (L x))) :
    M.IsReducing (L : Module.End ℂ H) := by
  rw [isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨fun x hx ↦ hMcl.mem_of_tendsto (hlim x) (Eventually.of_forall fun i ↦ ?_),
    fun x hx ↦ M.isClosed_orthogonal.mem_of_tendsto (hlim x) (Eventually.of_forall fun i ↦ ?_)⟩
  · exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (hred i).mem_invtSubmodule x hx
  · exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (hred i).orthogonal_mem_invtSubmodule x hx

/-- If a subspace admitting an orthogonal projection reduces `R`, then it also reduces
`CFC.sqrt R`. -/
theorem isReducing_cfcSqrt [CompleteSpace H] {M : Submodule ℂ H} [M.HasOrthogonalProjection]
    {R : H →L[ℂ] H} (hM : M.IsReducing (R : Module.End ℂ H)) :
    M.IsReducing ((CFC.sqrt R : H →L[ℂ] H) : Module.End ℂ H) := by
  rw [isReducing_coe_iff_commute_starProjection (U := M) (A := R)] at hM
  rw [isReducing_coe_iff_commute_starProjection (U := M) (A := CFC.sqrt R), CFC.sqrt_eq_cfc]
  exact (hM.symm.cfc_nnreal NNReal.sqrt).symm

end ReducingHelpers


section ReducingPropagation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma mem_orthogonal_of_le_span_orthogonal {M : Submodule ℂ H} {u : H}
    (hMu : M ≤ (ℂ ∙ u)ᗮ) : u ∈ Mᗮ := by
  rw [Submodule.mem_orthogonal]; intro m hm; rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal (ℂ ∙ u) m).mp (hMu hm) u (Submodule.mem_span_singleton_self u)

private lemma mapsTo_smul_rankOne_mem {M : Submodule ℂ H} {u : H}
    (hMu : M ≤ (ℂ ∙ u)ᗮ) (c : ℝ) : ∀ x ∈ M, (c • rankOne ℂ u u) x ∈ M := by
  have huM : u ∈ Mᗮ := mem_orthogonal_of_le_span_orthogonal hMu
  intro x hx
  have h0 : ⟪u, x⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]; exact (Submodule.mem_orthogonal M u).mp huM x hx
  simp [h0]

private lemma mapsTo_orth_smul_rankOne_mem {M : Submodule ℂ H} {u : H}
    (hMu : M ≤ (ℂ ∙ u)ᗮ) (c : ℝ) : ∀ x ∈ Mᗮ, (c • rankOne ℂ u u) x ∈ Mᗮ := by
  have huM : u ∈ Mᗮ := mem_orthogonal_of_le_span_orthogonal hMu
  intro x _; rw [smul_apply, rankOne_apply]; exact Mᗮ.smul_mem _ (Mᗮ.smul_mem _ huM)

private lemma isReducing_smul_rankOne_of_le_orthogonal {M : Submodule ℂ H} {u : H}
    (hMu : M ≤ (ℂ ∙ u)ᗮ) (c : ℝ) :
    M.IsReducing ((c • rankOne ℂ u u : H →L[ℂ] H) : Module.End ℂ H) := by
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  exact ⟨mapsTo_smul_rankOne_mem hMu c, mapsTo_orth_smul_rankOne_mem hMu c⟩

private lemma restrict_orth_smul_rankOne_eq {M : Submodule ℂ H} [M.HasOrthogonalProjection]
    {u : H} (hMu : M ≤ (ℂ ∙ u)ᗮ) (c : ℝ) :
    (c • rankOne ℂ u u).restrict (mapsTo_orth_smul_rankOne_mem hMu c) =
      c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u) := by
  have huM : u ∈ Mᗮ := mem_orthogonal_of_le_span_orthogonal hMu
  have hproj : (Mᗮ.orthogonalProjectionOnto u : H) = u := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
    exact huM
  ext y
  simp only [coe_restrict_apply, smul_apply, rankOne_apply, Submodule.coe_smul_of_tower]
  rw [Submodule.coe_inner, hproj]

section CompletePropagation

variable [CompleteSpace H]

private lemma conj_smul_rankOne_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} (hMu : M ≤ (ℂ ∙ u)ᗮ) (c : ℝ) :
    (M.orthogonalDecomposition : H →L[ℂ] WithLp 2 (↥M × ↥Mᗮ)) ∘L (c • rankOne ℂ u u) ∘L
        (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[ℂ] H) =
      blockOp 0 0 0
        (c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u)) := by
  rw [conj_orthogonalDecomposition_of_isReducing (c • rankOne ℂ u u) M
    (isReducing_smul_rankOne_of_le_orthogonal hMu c), blockOp_eq_iff]
  refine ⟨?_, rfl, rfl, restrict_orth_smul_rankOne_eq hMu c⟩
  have huM : u ∈ Mᗮ := mem_orthogonal_of_le_span_orthogonal hMu
  ext x
  have h0 : ⟪u, (x : H)⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]; exact (Submodule.mem_orthogonal M u).mp huM x.1 x.2
  simp [h0]

/-- If a complete subspace `M ≤ (ℂ ∙ u)ᗮ` reduces `R ≥ 0` and `c • rankOne ℂ u u ≤ 1`, then
`M.orthogonalDecomposition` conjugates `weightedResidualIter (c • rankOne ℂ u u) R n` to the
block-diagonal operator preserving `R` on `M` and running the restricted weighted recursion on
`Mᗮ`. -/
theorem conj_weightedResidualIter_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    (M.orthogonalDecomposition : H →L[ℂ] WithLp 2 (↥M × ↥Mᗮ)) ∘L
        weightedResidualIter (c • rankOne ℂ u u) R n ∘L
        (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[ℂ] H) =
      blockOp
        (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.mem_invtSubmodule))
        0 0
        (weightedResidualIter
          (c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u))
          (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
            hMR.orthogonal_mem_invtSubmodule)) n) := by
  have hW_conj := conj_smul_rankOne_of_le_orthogonal hMu c
  have hR_conj := conj_orthogonalDecomposition_of_isReducing R M hMR
  have hR_pos : 0 ≤ R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      hMR.mem_invtSubmodule) ∧
      0 ≤ R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hMR.orthogonal_mem_invtSubmodule) := by
    rw [← blockOp_diag_nonneg_iff, ← hR_conj]
    exact conj_nonneg_of_nonneg M.orthogonalDecomposition hR
  have hW_le : (0 : ↥M →L[ℂ] ↥M) ≤ 1 ∧
      c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u) ≤ 1 := by
    rw [← blockOp_diag_le_iff, blockOp_one, ← hW_conj]
    exact conj_le_one_of_le_one M.orthogonalDecomposition hW1
  rw [← weightedResidualIter_conj M.orthogonalDecomposition hW1 hR n, hW_conj, hR_conj,
    weightedResidualIter_blockOp_diag hW_le.1 hW_le.2 hR_pos.1 hR_pos.2 n,
    weightedResidualIter_zero_left hR_pos.1 n]

/-- If a complete subspace `M ≤ (ℂ ∙ u)ᗮ` reduces `R ≥ 0` and `0 ≤ c` with
`c • rankOne ℂ u u ≤ 1`, then `M.orthogonalDecomposition` conjugates
`weightedResidualLimit (c • rankOne ℂ u u) R` to the block-diagonal operator preserving `R` on `M`
and taking the weighted residual limit on `Mᗮ`. -/
theorem conj_weightedResidualLimit_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hc0 : 0 ≤ c) (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) :
    (M.orthogonalDecomposition : H →L[ℂ] WithLp 2 (↥M × ↥Mᗮ)) ∘L
        weightedResidualLimit (c • rankOne ℂ u u) R ∘L
        (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[ℂ] H) =
      blockOp
        (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.mem_invtSubmodule))
        0 0
        (weightedResidualLimit
          (c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u))
          (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
            hMR.orthogonal_mem_invtSubmodule))) := by
  have hW0 : 0 ≤ c • rankOne ℂ u u := smul_nonneg hc0 (rankOne_self_nonneg u)
  have hW_conj := conj_smul_rankOne_of_le_orthogonal hMu c
  have hR_conj := conj_orthogonalDecomposition_of_isReducing R M hMR
  have hR_pos : 0 ≤ R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      hMR.mem_invtSubmodule) ∧
      0 ≤ R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hMR.orthogonal_mem_invtSubmodule) := by
    rw [← blockOp_diag_nonneg_iff, ← hR_conj]
    exact conj_nonneg_of_nonneg M.orthogonalDecomposition hR
  have hW_le : (0 : ↥M →L[ℂ] ↥M) ≤ 1 ∧
      c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u) ≤ 1 := by
    rw [← blockOp_diag_le_iff, blockOp_one, ← hW_conj]
    exact conj_le_one_of_le_one M.orthogonalDecomposition hW1
  have hW2_0 : 0 ≤ c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u)
      (Mᗮ.orthogonalProjectionOnto u) := smul_nonneg hc0 (rankOne_self_nonneg _)
  rw [← weightedResidualLimit_conj M.orthogonalDecomposition hW0 hW1 hR, hW_conj, hR_conj,
    weightedResidualLimit_blockOp_diag le_rfl hW_le.1 hW2_0 hW_le.2 hR_pos.1 hR_pos.2,
    weightedResidualLimit_zero_left hR_pos.1]

/-- If a complete subspace `M ≤ (ℂ ∙ u)ᗮ` reduces `R ≥ 0` and `c • rankOne ℂ u u ≤ 1`, then `M`
reduces every iterate `weightedResidualIter (c • rankOne ℂ u u) R n`. -/
theorem isReducing_weightedResidualIter_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    M.IsReducing (weightedResidualIter (c • rankOne ℂ u u) R n : Module.End ℂ H) := by
  rw [isReducing_iff_subspaceBlock_eq_zero]
  have h := conj_orthogonalDecomposition_eq_blockOp
    (weightedResidualIter (c • rankOne ℂ u u) R n) M
  rw [conj_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR n, eq_comm, blockOp_eq_iff] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- If a complete subspace `M ≤ (ℂ ∙ u)ᗮ` reduces `R ≥ 0` and `0 ≤ c` with
`c • rankOne ℂ u u ≤ 1`, then `M` reduces `weightedResidualLimit (c • rankOne ℂ u u) R`. -/
theorem isReducing_weightedResidualLimit_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hc0 : 0 ≤ c) (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) :
    M.IsReducing (weightedResidualLimit (c • rankOne ℂ u u) R : Module.End ℂ H) := by
  rw [isReducing_iff_subspaceBlock_eq_zero]
  have h := conj_orthogonalDecomposition_eq_blockOp
    (weightedResidualLimit (c • rankOne ℂ u u) R) M
  rw [conj_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1 hR, eq_comm, blockOp_eq_iff] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- Under `M ≤ (ℂ ∙ u)ᗮ`, the restriction of `weightedResidualIter (c • rankOne ℂ u u) R n` to `M`
remains identically equal to the restriction of `R`. -/
theorem restrict_weightedResidualIter_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    (weightedResidualIter (c • rankOne ℂ u u) R n).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR n).mem_invtSubmodule) =
      R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hMR.mem_invtSubmodule) := by
  have h1 := conj_orthogonalDecomposition_of_isReducing
    (weightedResidualIter (c • rankOne ℂ u u) R n) M
    (isReducing_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR n)
  rw [conj_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR n, eq_comm, blockOp_eq_iff] at h1
  exact h1.1

/-- Under `M ≤ (ℂ ∙ u)ᗮ`, the restriction of `weightedResidualLimit (c • rankOne ℂ u u) R` to `M`
equals the restriction of `R`. -/
theorem restrict_weightedResidualLimit_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hc0 : 0 ≤ c) (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) :
    (weightedResidualLimit (c • rankOne ℂ u u) R).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1 hR).mem_invtSubmodule)
      = R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.mem_invtSubmodule) := by
  have h1 := conj_orthogonalDecomposition_of_isReducing
    (weightedResidualLimit (c • rankOne ℂ u u) R) M
    (isReducing_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1 hR)
  rw [conj_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1 hR, eq_comm,
    blockOp_eq_iff] at h1
  exact h1.1

/-- Under `M ≤ (ℂ ∙ u)ᗮ`, the restriction of `weightedResidualIter (c • rankOne ℂ u u) R n` to
`Mᗮ` equals the `n`-th weighted residual iterate of `R.restrict` on `Mᗮ` driven by the restriction
of `c • rankOne ℂ u u` to `Mᗮ`. -/
theorem restrict_orth_weightedResidualIter_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    (weightedResidualIter (c • rankOne ℂ u u) R n).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR
            n).orthogonal_mem_invtSubmodule) =
      weightedResidualIter
        (c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u))
        (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.orthogonal_mem_invtSubmodule)) n := by
  have h1 := conj_orthogonalDecomposition_of_isReducing
    (weightedResidualIter (c • rankOne ℂ u u) R n) M
    (isReducing_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR n)
  rw [conj_weightedResidualIter_of_le_orthogonal hMR hMu hW1 hR n, eq_comm, blockOp_eq_iff] at h1
  exact h1.2.2.2

/-- Under `M ≤ (ℂ ∙ u)ᗮ`, the restriction of `weightedResidualLimit (c • rankOne ℂ u u) R` to
`Mᗮ` equals `weightedResidualLimit` of the restricted iteration on `Mᗮ`. -/
theorem restrict_orth_weightedResidualLimit_of_le_orthogonal {M : Submodule ℂ H} [CompleteSpace M]
    {u : H} {R : H →L[ℂ] H} {c : ℝ}
    (hMR : M.IsReducing (R : Module.End ℂ H)) (hMu : M ≤ (ℂ ∙ u)ᗮ)
    (hc0 : 0 ≤ c) (hW1 : c • rankOne ℂ u u ≤ 1) (hR : 0 ≤ R) :
    (weightedResidualLimit (c • rankOne ℂ u u) R).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1
            hR).orthogonal_mem_invtSubmodule) =
      weightedResidualLimit
        (c • rankOne ℂ (Mᗮ.orthogonalProjectionOnto u) (Mᗮ.orthogonalProjectionOnto u))
        (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hMR.orthogonal_mem_invtSubmodule)) := by
  have h1 := conj_orthogonalDecomposition_of_isReducing
    (weightedResidualLimit (c • rankOne ℂ u u) R) M
    (isReducing_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1 hR)
  rw [conj_weightedResidualLimit_of_le_orthogonal hMR hMu hc0 hW1 hR, eq_comm,
    blockOp_eq_iff] at h1
  exact h1.2.2.2

end CompletePropagation

end ReducingPropagation

section MaxReducingOrthogonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **largest `R`-reducing subspace contained in `uᗮ`**, defined as the supremum of all
submodules of `H` that reduce `R` and lie in `(ℂ ∙ u)ᗮ`. -/
def maxReducingOrthogonal (R : H →L[ℂ] H) (u : H) : Submodule ℂ H :=
  sSup {U : Submodule ℂ H | U.IsReducing (R : Module.End ℂ H) ∧ U ≤ (ℂ ∙ u)ᗮ}

/-- Unfolds `Papers.arxiv_2603_15291.maxReducingOrthogonal`. -/
theorem maxReducingOrthogonal_def (R : H →L[ℂ] H) (u : H) :
    maxReducingOrthogonal R u =
      sSup {U : Submodule ℂ H | U.IsReducing (R : Module.End ℂ H) ∧ U ≤ (ℂ ∙ u)ᗮ} := rfl

/-- `maxReducingOrthogonal R u` reduces `R`. -/
theorem isReducing_maxReducingOrthogonal (R : H →L[ℂ] H) (u : H) :
    (maxReducingOrthogonal R u).IsReducing (R : Module.End ℂ H) := by
  rw [maxReducingOrthogonal_def, sSup_eq_iSup']
  exact Submodule.IsReducing.iSup fun U ↦ U.2.1

/-- `maxReducingOrthogonal R u` is contained in `(ℂ ∙ u)ᗮ`. -/
theorem maxReducingOrthogonal_le_orthogonal (R : H →L[ℂ] H) (u : H) :
    maxReducingOrthogonal R u ≤ (ℂ ∙ u)ᗮ :=
  sSup_le fun _ hU ↦ hU.2

/-- Maximality of `maxReducingOrthogonal R u`: every `R`-reducing subspace contained in `(ℂ ∙ u)ᗮ`
is contained in `maxReducingOrthogonal R u`. -/
theorem le_maxReducingOrthogonal {R : H →L[ℂ] H} {u : H} {U : Submodule ℂ H}
    (hU : U.IsReducing (R : Module.End ℂ H)) (hu : U ≤ (ℂ ∙ u)ᗮ) :
    U ≤ maxReducingOrthogonal R u :=
  le_sSup ⟨hU, hu⟩

/-- `maxReducingOrthogonal R u` is closed in `H`. -/
theorem isClosed_maxReducingOrthogonal (R : H →L[ℂ] H) (u : H) :
    IsClosed (maxReducingOrthogonal R u : Set H) := by
  set M := maxReducingOrthogonal R u
  have hMred : M.IsReducing (R : Module.End ℂ H) := isReducing_maxReducingOrthogonal R u
  have hcl_orth : M.topologicalClosure ≤ (ℂ ∙ u)ᗮ :=
    M.topologicalClosure_minimal (maxReducingOrthogonal_le_orthogonal R u)
      (Submodule.isClosed_orthogonal (ℂ ∙ u))
  have hcl_inv : M.topologicalClosure ∈ Module.End.invtSubmodule (R : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    have hclosed : IsClosed {z : H | R z ∈ M.topologicalClosure} :=
      M.isClosed_topologicalClosure.preimage R.continuous
    exact hclosed.closure_subset_iff.mpr
      (fun z hz ↦ M.le_topologicalClosure
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hMred.mem_invtSubmodule z hz))
      hx
  have horth_eq : M.topologicalClosureᗮ = Mᗮ := by
    refine le_antisymm (Submodule.orthogonal_le M.le_topologicalClosure) fun y hy ↦ ?_
    rw [Submodule.mem_orthogonal]; intro x hx
    have hclosed : IsClosed {z : H | ⟪z, y⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact hclosed.closure_subset_iff.mpr
      (fun z hz ↦ (Submodule.mem_orthogonal M y).mp hy z hz) hx
  have hcl_red : M.topologicalClosure.IsReducing (R : Module.End ℂ H) :=
    (Submodule.isReducing_iff _ _).mpr ⟨hcl_inv, horth_eq ▸ hMred.orthogonal_mem_invtSubmodule⟩
  have hcl_eq : M.topologicalClosure = M :=
    le_antisymm (le_maxReducingOrthogonal hcl_red hcl_orth) M.le_topologicalClosure
  rw [← hcl_eq]; exact M.isClosed_topologicalClosure

/-- On a Hilbert space `H`, `maxReducingOrthogonal R u` is complete. -/
instance instCompleteSpaceMaxReducingOrthogonal [CompleteSpace H] (R : H →L[ℂ] H) (u : H) :
    CompleteSpace (maxReducingOrthogonal R u) :=
  (isClosed_maxReducingOrthogonal R u).completeSpace_coe

/-- On a Hilbert space `H`, `maxReducingOrthogonal R u` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionMaxReducingOrthogonal [CompleteSpace H]
    (R : H →L[ℂ] H) (u : H) :
    (maxReducingOrthogonal R u).HasOrthogonalProjection :=
  inferInstance

section MaxReducingDynamics

variable [CompleteSpace H]

/-- For a unit vector `u` and positive operator `R`, the largest `R`-reducing subspace inside `uᗮ`
reduces every weighted residual iterate `weightedResidualIter (rankOne ℂ u u) R n`. -/
theorem isReducing_maxReducingOrthogonal_weightedResidualIter {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (n : ℕ) :
    (maxReducingOrthogonal R u).IsReducing
      (weightedResidualIter (rankOne ℂ u u) R n : Module.End ℂ H) := by
  have hW1 : (1 : ℝ) • rankOne ℂ u u ≤ 1 := by rw [one_smul]; exact rankOne_self_le_one hu.le
  simpa only [one_smul] using isReducing_weightedResidualIter_of_le_orthogonal
    (isReducing_maxReducingOrthogonal R u) (maxReducingOrthogonal_le_orthogonal R u) hW1 hR n

/-- For a unit vector `u` and positive operator `R`, the largest `R`-reducing subspace inside `uᗮ`
reduces `weightedResidualLimit (rankOne ℂ u u) R`. -/
theorem isReducing_maxReducingOrthogonal_weightedResidualLimit {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    (maxReducingOrthogonal R u).IsReducing
      (weightedResidualLimit (rankOne ℂ u u) R : Module.End ℂ H) := by
  have hW1 : (1 : ℝ) • rankOne ℂ u u ≤ 1 := by rw [one_smul]; exact rankOne_self_le_one hu.le
  simpa only [one_smul] using isReducing_weightedResidualLimit_of_le_orthogonal
    (isReducing_maxReducingOrthogonal R u) (maxReducingOrthogonal_le_orthogonal R u)
    zero_le_one hW1 hR

/-- With respect to `H = M ⊕ Mᗮ` for `M = maxReducingOrthogonal R u`, each iterate
`weightedResidualIter (rankOne ℂ u u) R n` decomposes block-diagonally as `R|_M ⊕ S_n`, where
`S_n` is the restriction of the `n`-th iterate to `Mᗮ`. -/
theorem conj_maxReducingOrthogonal_weightedResidualIter {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (n : ℕ) :
    ((maxReducingOrthogonal R u).orthogonalDecomposition :
        H →L[ℂ] WithLp 2 (↥(maxReducingOrthogonal R u) × ↥(maxReducingOrthogonal R u)ᗮ)) ∘L
        weightedResidualIter (rankOne ℂ u u) R n ∘L
        ((maxReducingOrthogonal R u).orthogonalDecomposition.symm :
          WithLp 2 (↥(maxReducingOrthogonal R u) × ↥(maxReducingOrthogonal R u)ᗮ) →L[ℂ] H) =
      blockOp
        (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_maxReducingOrthogonal R u).mem_invtSubmodule))
        0 0
        ((weightedResidualIter (rankOne ℂ u u) R n).restrict
          ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
            (isReducing_maxReducingOrthogonal_weightedResidualIter hu hR
              n).orthogonal_mem_invtSubmodule)) := by
  have hred := isReducing_maxReducingOrthogonal_weightedResidualIter hu hR n
  rw [conj_orthogonalDecomposition_of_isReducing (weightedResidualIter (rankOne ℂ u u) R n)
    (maxReducingOrthogonal R u) hred, blockOp_eq_iff]
  refine ⟨?_, rfl, rfl, rfl⟩
  have hW1 : (1 : ℝ) • rankOne ℂ u u ≤ 1 := by rw [one_smul]; exact rankOne_self_le_one hu.le
  have hrest := restrict_weightedResidualIter_of_le_orthogonal
    (isReducing_maxReducingOrthogonal R u) (maxReducingOrthogonal_le_orthogonal R u) hW1 hR n
  ext x
  simpa only [coe_restrict_apply, one_smul] using congrArg Subtype.val (congr($hrest x))

/-- With respect to `H = M ⊕ Mᗮ` for `M = maxReducingOrthogonal R u`, the limit
`weightedResidualLimit (rankOne ℂ u u) R` decomposes block-diagonally as `R|_M ⊕ S_∞`, where
`S_∞` is the restriction of the limit to `Mᗮ`. -/
theorem conj_maxReducingOrthogonal_weightedResidualLimit {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    ((maxReducingOrthogonal R u).orthogonalDecomposition :
        H →L[ℂ] WithLp 2 (↥(maxReducingOrthogonal R u) × ↥(maxReducingOrthogonal R u)ᗮ)) ∘L
        weightedResidualLimit (rankOne ℂ u u) R ∘L
        ((maxReducingOrthogonal R u).orthogonalDecomposition.symm :
          WithLp 2 (↥(maxReducingOrthogonal R u) × ↥(maxReducingOrthogonal R u)ᗮ) →L[ℂ] H) =
      blockOp
        (R.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_maxReducingOrthogonal R u).mem_invtSubmodule))
        0 0
        ((weightedResidualLimit (rankOne ℂ u u) R).restrict
          ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
            (isReducing_maxReducingOrthogonal_weightedResidualLimit hu
              hR).orthogonal_mem_invtSubmodule)) := by
  have hred := isReducing_maxReducingOrthogonal_weightedResidualLimit hu hR
  rw [conj_orthogonalDecomposition_of_isReducing (weightedResidualLimit (rankOne ℂ u u) R)
    (maxReducingOrthogonal R u) hred, blockOp_eq_iff]
  refine ⟨?_, rfl, rfl, rfl⟩
  have hW1 : (1 : ℝ) • rankOne ℂ u u ≤ 1 := by rw [one_smul]; exact rankOne_self_le_one hu.le
  have hrest := restrict_weightedResidualLimit_of_le_orthogonal
    (isReducing_maxReducingOrthogonal R u) (maxReducingOrthogonal_le_orthogonal R u)
    zero_le_one hW1 hR
  ext x
  simpa only [coe_restrict_apply, one_smul] using congrArg Subtype.val (congr($hrest x))

/-- On `(maxReducingOrthogonal R u)ᗮ`, the restricted iterates `S_n = R_n|_{Mᗮ}` converge strongly
to `S_∞ = R_∞|_{Mᗮ}`. -/
theorem tendsto_restrict_orthogonal_maxReducingOrthogonal_pointwise {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (y : (maxReducingOrthogonal R u)ᗮ) :
    Tendsto
      (fun n ↦ (weightedResidualIter (rankOne ℂ u u) R n).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_maxReducingOrthogonal_weightedResidualIter hu hR
            n).orthogonal_mem_invtSubmodule) y)
      atTop
      (𝓝 ((weightedResidualLimit (rankOne ℂ u u) R).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          (isReducing_maxReducingOrthogonal_weightedResidualLimit hu
            hR).orthogonal_mem_invtSubmodule) y)) :=
  tendsto_subtype_rng.mpr <|
    tendsto_weightedResidualIter_pointwise (rankOne_self_nonneg u)
      (rankOne_self_le_one hu.le) hR (y : H)

end MaxReducingDynamics

end MaxReducingOrthogonal

/-! ### Section 5: Two-Dimensional Rank-One Projection Dichotomy -/

section DimTwoDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a star projection `P` commutes with `R ≥ 0`, then every iterate
`weightedResidualIter P R n` for `n ≥ 1` equals the compression `(1 - P) ∘L R ∘L (1 - P)`. -/
theorem weightedResidualIter_of_commute_isStarProjection {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hR : 0 ≤ R) (hcomm : P ∘L R = R ∘L P) {n : ℕ} (hn : 1 ≤ n) :
    weightedResidualIter P R n = (1 - P) ∘L R ∘L (1 - P) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_comm 1 k]
  induction k with
  | zero => exact weightedResidual_eq_compression_of_commute hP hR hcomm
  | succ k ih =>
    rw [weightedResidualIter_succ, ih]
    have hQ : IsStarProjection (1 - P) := hP.one_sub
    have hR1 : 0 ≤ (1 - P) ∘L R ∘L (1 - P) := by
      rw [nonneg_iff_isPositive]
      have h := (nonneg_iff_isPositive.mp hR).conj_adjoint (1 - P)
      rwa [hQ.isSelfAdjoint.adjoint_eq] at h
    have hPR1 : Commute P ((1 - P) ∘L R ∘L (1 - P)) := by
      change P * ((1 - P) * R * (1 - P)) = ((1 - P) * R * (1 - P)) * P
      rw [← mul_assoc P, ← mul_assoc P, hP.mul_one_sub_self, zero_mul, zero_mul,
        mul_assoc ((1 - P) * R), hP.one_sub_mul_self, mul_zero]
    rw [weightedResidual_eq_compression_of_commute hP hR1 hPR1]
    have hidem : (1 - P) ∘L (1 - P) = 1 - P := hQ.isIdempotentElem.eq
    calc (1 - P) ∘L ((1 - P) ∘L R ∘L (1 - P)) ∘L (1 - P)
        = ((1 - P) ∘L (1 - P)) ∘L R ∘L ((1 - P) ∘L (1 - P)) := by simp only [comp_assoc]
      _ = (1 - P) ∘L R ∘L (1 - P) := by rw [hidem]

/-- If a star projection `P` commutes with `R ≥ 0`, then `weightedResidualLimit P R` equals both
`weightedResidual P R` and `(1 - P) ∘L R ∘L (1 - P)`. -/
theorem weightedResidualLimit_of_commute_isStarProjection {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hR : 0 ≤ R) (hcomm : P ∘L R = R ∘L P) :
    weightedResidualLimit P R = weightedResidual P R ∧
      weightedResidual P R = (1 - P) ∘L R ∘L (1 - P) := by
  have hcomp : weightedResidual P R = (1 - P) ∘L R ∘L (1 - P) :=
    weightedResidual_eq_compression_of_commute hP hR hcomm
  refine ⟨(eq_weightedResidualLimit_of_tendsto_norm ?_).symm, hcomp⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have heq : (fun k ↦ weightedResidualIter P R (k + 1)) = fun _ ↦ weightedResidual P R := by
    ext k; rw [weightedResidualIter_of_commute_isStarProjection hP hR hcomm (by omega), hcomp]
  rw [heq]; exact tendsto_const_nhds

private lemma cfcSqrt_smul_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P)
    {c : ℝ} (hc : 0 ≤ c) : CFC.sqrt (c • P) = Real.sqrt c • P := by
  have hcP : 0 ≤ c • P := smul_nonneg hc hP.nonneg
  have hrcP : 0 ≤ Real.sqrt c • P := smul_nonneg (Real.sqrt_nonneg c) hP.nonneg
  rw [CFC.sqrt_eq_iff (c • P) (Real.sqrt c • P) hcP hrcP]
  ext x
  have hPP : P (P x) = P x := congr($(hP.isIdempotentElem.eq) x)
  simp only [mul_apply_eq_comp, smul_apply, map_smul_of_tower, hPP, smul_smul,
    Real.mul_self_sqrt hc]

private lemma exists_unit_rankOne_eq_one_sub {P : H →L[ℂ] H}
    (hdim : Module.finrank ℂ H = 2) (hP : IsStarProjection P)
    (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1) :
    ∃ w : H, ‖w‖ = 1 ∧ 1 - P = rankOne ℂ w w := by
  have : FiniteDimensional ℂ H := FiniteDimensional.of_finrank_pos (by omega)
  have hrange_eq_ker : LinearMap.range (1 - P).toLinearMap = LinearMap.ker P.toLinearMap := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    refine ⟨?_, fun hx ↦ ⟨x, by simp [hx]⟩⟩
    rintro ⟨y, rfl⟩; have hPP : P (P y) = P y := congr($(hP.isIdempotentElem.eq) y); simp [hPP]
  have hker_dim : Module.finrank ℂ (LinearMap.range (1 - P).toLinearMap) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
    rw [hrange_eq_ker]; omega
  obtain ⟨w₀, hw₀_ne, hw₀_span⟩ := finrank_eq_one_iff'.mp hker_dim
  have hw₀H_ne : (w₀ : H) ≠ 0 := fun h ↦ hw₀_ne (Subtype.ext h)
  let w : H := (‖(w₀ : H)‖⁻¹ : ℝ) • (w₀ : H)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀H_ne)]
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  refine ⟨w, hw_norm, ?_⟩
  refine (ContinuousLinearMap.IsStarProjection.ext_iff hP.one_sub
    (InnerProductSpace.isStarProjection_rankOne_self hw_norm)).mpr ?_
  change LinearMap.range (1 - P).toLinearMap = LinearMap.range (rankOne ℂ w w).toLinearMap
  rw [range_rankOne_self hw_ne]
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨c, hc⟩ := hw₀_span ⟨x, hx⟩
    have hcH : c • (w₀ : H) = x := congrArg Subtype.val hc
    have hw₀_eq : (w₀ : H) = (‖(w₀ : H)‖ : ℂ) • w := by
      dsimp only [w]
      rw [← Complex.coe_smul, smul_smul]; push_cast
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀H_ne)), one_smul]
    rw [← hcH, hw₀_eq, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c * ‖(w₀ : H)‖, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (LinearMap.range (1 - P).toLinearMap).smul_mem (‖(w₀ : H)‖⁻¹ : ℝ) w₀.2

private lemma commute_of_apply_mem_span {P R : H →L[ℂ] H} {w : H}
    (hw_eq : 1 - P = rankOne ℂ w w) (hR : 0 ≤ R) (hRw : R w ∈ ℂ ∙ w) :
    P ∘L R = R ∘L P := by
  by_cases hw0 : w = 0
  · have hP1 : P = 1 := by
      rw [hw0, rankOne_eq_zero.mpr (Or.inl rfl), sub_eq_zero] at hw_eq; exact hw_eq.symm
    rw [hP1, one_def, id_comp, comp_id]
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hRw
  have hμ' : R w = μ • w := hμ.symm
  have hRsa : R† = R := (nonneg_iff_isPositive.mp hR).isSelfAdjoint.adjoint_eq
  have hμ_real : starRingEnd ℂ μ = μ := by
    have h1 : ⟪w, R w⟫_ℂ = μ * ⟪w, w⟫_ℂ := by rw [hμ', inner_smul_right]
    have h2 : ⟪R w, w⟫_ℂ = starRingEnd ℂ μ * ⟪w, w⟫_ℂ := by rw [hμ', inner_smul_left]
    have hsym : ⟪R w, w⟫_ℂ = ⟪w, R w⟫_ℂ :=
      (nonneg_iff_isPositive.mp hR).inner_left_eq_inner_right w w
    rw [h1, h2] at hsym
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hw0) hsym
  have hR1 : R ∘L (1 - P) = μ • rankOne ℂ w w := by
    rw [hw_eq, comp_rankOne, hμ']; ext z; simp [rankOne_apply, smul_smul]
  have h1R : (1 - P) ∘L R = μ • rankOne ℂ w w := by
    have hadj : ((1 - P) ∘L R)† = R ∘L (1 - P) := by
      have hQsa : (1 - P)† = 1 - P := by rw [hw_eq, InnerProductSpace.adjoint_rankOne]
      rw [adjoint_comp, hRsa, hQsa]
    calc (1 - P) ∘L R = ((1 - P) ∘L R)†† := (adjoint_adjoint _).symm
      _ = (μ • rankOne ℂ w w)† := by rw [hadj, hR1]
      _ = starRingEnd ℂ μ • rankOne ℂ w w := by rw [map_smulₛₗ, InnerProductSpace.adjoint_rankOne]
      _ = μ • rankOne ℂ w w := by rw [hμ_real]
  have hcomm1 : (1 - P) ∘L R = R ∘L (1 - P) := h1R.trans hR1.symm
  simp only [sub_comp, comp_sub, one_def, id_comp, comp_id] at hcomm1
  exact sub_right_inj.mp hcomm1

/-- In complex Hilbert dimension `2`, for any star projection `P` and positive operator `R`, the
weighted residual sequence `weightedResidualIter P R` converges in operator norm to
`weightedResidualLimit P R`. -/
theorem tendsto_weightedResidualIter_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hR : 0 ≤ R) :
    Tendsto (weightedResidualIter P R) atTop (𝓝 (weightedResidualLimit P R)) := by
  have : FiniteDimensional ℂ H := FiniteDimensional.of_finrank_pos (by omega)
  exact tendsto_weightedResidualIter_norm hP.nonneg hP.le_one hR

/-- **Non-commuting collapse in dimension `2`.** If `Module.finrank ℂ H = 2`, `P` is a rank-one
star projection, `0 ≤ R`, and `P ∘L R ≠ R ∘L P`, then `weightedResidualIter P R` converges in
operator norm to `0`. -/
theorem tendsto_weightedResidualIter_zero_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hR : 0 ≤ R) (hnc : P ∘L R ≠ R ∘L P) :
    Tendsto (weightedResidualIter P R) atTop (𝓝 0) := by
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_unit_rankOne_eq_one_sub hdim hP hrank
  let z : H := CFC.sqrt R w
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hRw : R w = 0 := by
      have hsq : CFC.sqrt R z = R w := congr($(CFC.sqrt_mul_sqrt_self R hR) w)
      rw [← hsq, hz0, map_zero]
    exact hnc (commute_of_apply_mem_span hw_eq hR (hRw ▸ (ℂ ∙ w).zero_mem))
  have hR1 : weightedResidual P R = rankOne ℂ z z := by
    have hsa : (CFC.sqrt R)† = CFC.sqrt R :=
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg R)).isSelfAdjoint.adjoint_eq
    rw [weightedResidual_def, hw_eq]; ext x
    simp only [comp_apply, rankOne_apply, map_smul]
    rw [← adjoint_inner_left (CFC.sqrt R), hsa]
  let v : H := (‖z‖⁻¹ : ℝ) • z
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  let α : ℝ := ‖⟪w, v⟫_ℂ‖ ^ 2
  have hα_nonneg : 0 ≤ α := sq_nonneg _
  have hpyth : ‖v - ⟪w, v⟫_ℂ • w‖ ^ 2 = 1 - α := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    have hww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw_norm]; norm_num
    have hvw : ⟪v, w⟫_ℂ = starRingEnd ℂ ⟪w, v⟫_ℂ := (inner_conj_symm v w).symm
    have hmod : starRingEnd ℂ ⟪w, v⟫_ℂ * ⟪w, v⟫_ℂ = (α : ℂ) := by
      rw [mul_comm, RCLike.mul_conj]; simp [α, ← Complex.ofReal_pow]
    rw [hvv, hww, hvw, mul_one, sub_self, mul_zero, sub_zero, hmod]
    simp
  have hα_lt_one : α < 1 := by
    have hle : α ≤ 1 := by linarith [sq_nonneg ‖v - ⟪w, v⟫_ℂ • w‖]
    refine lt_of_le_of_ne hle fun hα1 ↦ ?_
    have hnorm0 : ‖v - ⟪w, v⟫_ℂ • w‖ ^ 2 = 0 := by linarith
    have hv_eq : v = ⟪w, v⟫_ℂ • w :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hz_eq : z = ((‖z‖ : ℂ) * ⟪w, v⟫_ℂ) • w := by
      have hzv : z = (‖z‖ : ℝ) • v := by
        dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz_ne), one_smul]
      calc z = (‖z‖ : ℝ) • v := hzv
        _ = (‖z‖ : ℝ) • (⟪w, v⟫_ℂ • w) := congrArg ((‖z‖ : ℝ) • ·) hv_eq
        _ = ((‖z‖ : ℂ) * ⟪w, v⟫_ℂ) • w := by rw [← Complex.coe_smul, smul_smul]
    have hRw : R w ∈ ℂ ∙ w := by
      have hsq : CFC.sqrt R z = R w := congr($(CFC.sqrt_mul_sqrt_self R hR) w)
      rw [← hsq, hz_eq, map_smul]
      change ((‖z‖ : ℂ) * ⟪w, v⟫_ℂ) • z ∈ ℂ ∙ w
      rw [hz_eq, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    exact hnc (commute_of_apply_mem_span hw_eq hR hRw)
  have hstep : ∀ c : ℝ, 0 ≤ c →
      weightedResidual P (c • rankOne ℂ v v) = (c * α) • rankOne ℂ v v := fun c hc ↦ by
    have hPv : IsStarProjection (rankOne ℂ v v) :=
      InnerProductSpace.isStarProjection_rankOne_self hv_norm
    rw [weightedResidual_def, cfcSqrt_smul_isStarProjection hPv hc, hw_eq]
    ext x
    simp only [comp_apply, smul_apply, rankOne_apply, map_smul, ← Complex.coe_smul, smul_smul]
    refine congrArg (· • v) ?_
    have hmod : ⟪v, w⟫_ℂ * ⟪w, v⟫_ℂ = (α : ℂ) := by
      rw [← inner_conj_symm v w, mul_comm, RCLike.mul_conj]
      simp [α, ← Complex.ofReal_pow]
    calc (Real.sqrt c : ℂ) * ⟪v, x⟫_ℂ * ⟪w, v⟫_ℂ * ((Real.sqrt c : ℂ) * ⟪v, w⟫_ℂ)
        = ((Real.sqrt c * Real.sqrt c : ℝ) : ℂ) * (⟪v, w⟫_ℂ * ⟪w, v⟫_ℂ) * ⟪v, x⟫_ℂ := by
          push_cast; ring
      _ = ((c * α : ℝ) : ℂ) * ⟪v, x⟫_ℂ := by rw [Real.mul_self_sqrt hc, hmod]; push_cast; ring
  have hiter : ∀ k : ℕ,
      weightedResidualIter P R (k + 1) = (‖z‖ ^ 2 * α ^ k : ℝ) • rankOne ℂ v v := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_add, weightedResidualIter_succ, weightedResidualIter_zero, hR1, pow_zero,
        mul_one]
      exact (smul_rankOne_normalize hz_ne).symm
    | succ k ih =>
      rw [weightedResidualIter_succ, ih,
        hstep _ (mul_nonneg (sq_nonneg _) (pow_nonneg hα_nonneg k)), pow_succ α k, mul_assoc]
  rw [← Filter.tendsto_add_atTop_iff_nat 1, funext hiter]
  have hpow : Tendsto (fun k : ℕ ↦ ‖z‖ ^ 2 * α ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα_nonneg hα_lt_one)
  simpa only [zero_smul] using hpow.smul_const (rankOne ℂ v v)

/-- In dimension `2`, for a rank-one star projection `P` and `R ≥ 0` not commuting with `P`,
`weightedResidualLimit P R = 0`. -/
theorem weightedResidualLimit_eq_zero_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hR : 0 ≤ R) (hnc : P ∘L R ≠ R ∘L P) :
    weightedResidualLimit P R = 0 :=
  (eq_weightedResidualLimit_of_tendsto_norm
    (tendsto_weightedResidualIter_zero_of_finrank_eq_two hdim hP hrank hR hnc)).symm

/-- **Complete two-dimensional dichotomy for `weightedResidualLimit`.** On a complex Hilbert space
of dimension `2`, for any rank-one star projection `P` and positive operator `R`,
`weightedResidualLimit P R` vanishes if `P ∘L R ≠ R ∘L P` and equals `(1 - P) ∘L R ∘L (1 - P)`
(which also equals `weightedResidual P R`) if `P ∘L R = R ∘L P`. -/
theorem weightedResidualLimit_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hR : 0 ≤ R) :
    weightedResidualLimit P R =
      @ite _ (P ∘L R ≠ R ∘L P) (Classical.propDecidable _) 0 ((1 - P) ∘L R ∘L (1 - P)) := by
  classical
  split_ifs with hnc
  · exact weightedResidualLimit_eq_zero_of_finrank_eq_two hdim hP hrank hR hnc
  · push Not at hnc
    have h := weightedResidualLimit_of_commute_isStarProjection hP hR hnc
    exact h.1.trans h.2

/-- **Complete two-dimensional norm convergence to the piecewise limit.** On a complex Hilbert
space of dimension `2`, for any rank-one star projection `P` and positive operator `R`,
`weightedResidualIter P R` converges in operator norm to `0` when `P ∘L R ≠ R ∘L P` and to
`(1 - P) ∘L R ∘L (1 - P)` when `P ∘L R = R ∘L P`. -/
theorem tendsto_weightedResidualIter_if_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {P R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hR : 0 ≤ R) :
    Tendsto (weightedResidualIter P R) atTop
      (𝓝 (@ite _ (P ∘L R ≠ R ∘L P) (Classical.propDecidable _) 0
        ((1 - P) ∘L R ∘L (1 - P)))) := by
  rw [← weightedResidualLimit_of_finrank_eq_two hdim hP hrank hR]
  exact tendsto_weightedResidualIter_of_finrank_eq_two hdim hP hR

/-- Rank-one vector specialization: in dimension `2`, if `‖u‖ = 1`, `0 ≤ R`, and
`rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u`, then `weightedResidualLimit (rankOne ℂ u u) R = 0`. -/
theorem weightedResidualLimit_rankOne_eq_zero_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    (hnc : rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u) :
    weightedResidualLimit (rankOne ℂ u u) R = 0 := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  exact weightedResidualLimit_eq_zero_of_finrank_eq_two hdim
    (InnerProductSpace.isStarProjection_rankOne_self hu) (finrank_range_rankOne_self hu_ne) hR hnc

/-- Rank-one vector specialization: in dimension `2`, if `‖u‖ = 1`, `0 ≤ R`, and
`rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u`, then `weightedResidualIter (rankOne ℂ u u) R` converges
in operator norm to `0`. -/
theorem tendsto_weightedResidualIter_rankOne_zero_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    (hnc : rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u) :
    Tendsto (weightedResidualIter (rankOne ℂ u u) R) atTop (𝓝 0) := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  exact tendsto_weightedResidualIter_zero_of_finrank_eq_two hdim
    (InnerProductSpace.isStarProjection_rankOne_self hu) (finrank_range_rankOne_self hu_ne) hR hnc

/-- Rank-one vector specialization of the two-dimensional limit formula for `P = rankOne ℂ u u`
with `‖u‖ = 1`. -/
theorem weightedResidualLimit_rankOne_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    weightedResidualLimit (rankOne ℂ u u) R =
      @ite _ (rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u) (Classical.propDecidable _) 0
        ((1 - rankOne ℂ u u) ∘L R ∘L (1 - rankOne ℂ u u)) := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  exact weightedResidualLimit_of_finrank_eq_two hdim
    (InnerProductSpace.isStarProjection_rankOne_self hu) (finrank_range_rankOne_self hu_ne) hR

/-- Rank-one vector specialization of two-dimensional norm convergence to the piecewise limit for
`P = rankOne ℂ u u` with `‖u‖ = 1`. -/
theorem tendsto_weightedResidualIter_rankOne_if_of_finrank_eq_two
    (hdim : Module.finrank ℂ H = 2) {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    Tendsto (weightedResidualIter (rankOne ℂ u u) R) atTop
      (𝓝 (@ite _ (rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u) (Classical.propDecidable _) 0
        ((1 - rankOne ℂ u u) ∘L R ∘L (1 - rankOne ℂ u u)))) := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  exact tendsto_weightedResidualIter_if_of_finrank_eq_two hdim
    (InnerProductSpace.isStarProjection_rankOne_self hu) (finrank_range_rankOne_self hu_ne) hR

/-! ### Section 6: Concrete Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for the commuting branch: for `R = 1` and
`u = e₀`, `rankOne ℂ u u` commutes with `R` and `weightedResidualLimit (rankOne ℂ u u) 1` is the
nonzero projection `1 - rankOne ℂ u u`. -/
theorem exists_commuting_weightedResidualLimit_ne_zero_finTwo :
    ∃ (u : EuclideanSpace ℂ (Fin 2))
      (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 ∧ 0 ≤ R ∧ rankOne ℂ u u ∘L R = R ∘L rankOne ℂ u u ∧
        weightedResidualLimit (rankOne ℂ u u) R ≠ 0 := by
  classical
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hcomm : rankOne ℂ e0 e0 ∘L (1 : _ →L[ℂ] _) = (1 : _ →L[ℂ] _) ∘L rankOne ℂ e0 e0 := by
    ext x; simp
  refine ⟨e0, 1, he0, nonneg_iff_isPositive.mpr isPositive_one, hcomm, ?_⟩
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  rw [weightedResidualLimit_rankOne_of_finrank_eq_two hdim he0
    (nonneg_iff_isPositive.mpr isPositive_one)]
  split_ifs with hnc
  · exact absurd hcomm hnc
  · intro h0
    have heval := congr($h0 e1)
    have horth : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
    simp only [comp_apply, sub_apply, one_apply_eq_self, rankOne_apply, horth, zero_smul, sub_zero,
      zero_apply] at heval
    have hnorm : ‖e1‖ = 0 := by rw [heval, norm_zero]
    have hnorm1 : ‖e1‖ = 1 := by simp [e1]
    linarith

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for the non-commuting collapse branch: there
exist a unit vector `u` and a nonzero positive operator `R` not commuting with `rankOne ℂ u u`
such that `weightedResidualLimit (rankOne ℂ u u) R = 0`. -/
theorem exists_noncommuting_weightedResidualLimit_eq_zero_finTwo :
    ∃ (u : EuclideanSpace ℂ (Fin 2))
      (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 ∧ 0 ≤ R ∧ R ≠ 0 ∧ rankOne ℂ u u ∘L R ≠ R ∘L rankOne ℂ u u ∧
        weightedResidualLimit (rankOne ℂ u u) R = 0 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e0 + e1
  let R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ v v
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have hve0 : ⟪v, e0⟫_ℂ = 1 := by rw [inner_add_left, he00, he10, add_zero]
  have he0v : ⟪e0, v⟫_ℂ = 1 := by rw [inner_add_right, he00, he01, add_zero]
  have hR_ne : R ≠ 0 := by
    intro h0
    have h1 := congr($h0 e0)
    simp only [R, rankOne_apply, hve0, one_smul, zero_apply] at h1
    have h2 : ⟪e0, v⟫_ℂ = 0 := by rw [h1, inner_zero_right]
    rw [he0v] at h2; exact one_ne_zero h2
  have hnc : rankOne ℂ e0 e0 ∘L R ≠ R ∘L rankOne ℂ e0 e0 := by
    intro hcomm
    have h1 := congr($hcomm e0)
    simp only [R, comp_apply, rankOne_apply, hve0, he0v, he00, one_smul] at h1
    have h2 : e1 = 0 := by simpa using eq_sub_of_add_eq' h1.symm
    have hnorm : ‖e1‖ = 0 := by rw [h2, norm_zero]
    have hnorm1 : ‖e1‖ = 1 := by simp [e1]
    linarith
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  exact ⟨e0, R, he0, rankOne_self_nonneg v, hR_ne, hnc,
    weightedResidualLimit_rankOne_eq_zero_of_finrank_eq_two hdim he0 (rankOne_self_nonneg v) hnc⟩

end DimTwoDichotomy

end Papers.arxiv_2603_15291
