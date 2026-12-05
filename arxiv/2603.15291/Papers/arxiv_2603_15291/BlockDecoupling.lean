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

public import Papers.arxiv_2603_15291.Defs

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Asymptotic Block Decoupling, Reducing Transverse Dynamics, and Stationary Cone

This module formalizes the block-decoupling dynamics relative to the distinguished defect direction,
the explicit block-diagonal evolution when the transverse complement reduces the initial operator,
and the stationary-point characterization for weighted residual dynamics on complex Hilbert spaces
from Sections 3 and 4 of James Tian, *Classification in Active Dimension 2 for Weighted Residual
Dynamics*, `arXiv:2603.15291v1`.

Given a complex Hilbert space `E`, a unit vector `e : E`, and a weight `τ ∈ (0, 1)`, decomposing
`E = (ℂ ∙ e) ⊕ (ℂ ∙ e)ᗮ` splits each weighted residual iterate
`T_n = weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T_0 n` into its defect diagonal entry
`a_n = defectDiagEntry e T_n`, defect-transverse coupling vector `b_n = defectCouplingVec e T_n`,
and transverse block `B_n = defectTransverseBlock e T_n`. Along the recursion, `a_{n+1}` obeys a
damped linear recurrence driven by `‖defectSqrtVec e T_n‖ ^ 2`, while `B_n` evolves by a monotone
rank-one decrement. On finite-dimensional `E`, trace telescoping forces `∑_n ‖y_n‖ ^ 2 < ∞`,
hence `y_n → 0`, `a_n → 0`, `b_n → 0`, and complete asymptotic decoupling of the defect direction
from `T_∞`. Conversely, whenever `(ℂ ∙ e)ᗮ` reduces `T_0` (on an arbitrary complex Hilbert space),
`T_n` damps the `ℂ ∙ e` summand by `(1 - τ) ^ n` while leaving `B_0` fixed. Finally, the fixed
points of `weightedResidual ((τ : ℝ) • rankOne ℂ e e)` on positive operators are precisely the
positive operators with range contained in `(ℂ ∙ e)ᗮ`, which always includes `T_∞`.

## Main declarations

* `Papers.arxiv_2603_15291.defectDiagEntry`, `Papers.arxiv_2603_15291.transverseProj`,
  `Papers.arxiv_2603_15291.defectCouplingVec`, `Papers.arxiv_2603_15291.defectTransverseBlock`,
  `Papers.arxiv_2603_15291.defectSqrtVec`,
  `Papers.arxiv_2603_15291.transverseProj_eq_starProjection`,
  `Papers.arxiv_2603_15291.trace_defectTransverseBlock_eq_trace_compression`: block decomposition
  quantities relative to `E = (ℂ ∙ e) ⊕ (ℂ ∙ e)ᗮ` and ambient-to-subspace compression bridges.
* `Papers.arxiv_2603_15291.weightedResidual_rankOne_eq_normalize`,
  `Papers.arxiv_2603_15291.weightedResidualIter_rankOne_eq_normalize`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_rankOne_eq_normalize`: normalization bridges from
  a
  nonzero contraction vector `u_E` (`‖u_E‖ < 1`) to unit direction `e = ‖u_E‖⁻¹ • u_E` and weight
  `τ = ‖u_E‖ ^ 2 ∈ (0, 1)`.
* `Papers.arxiv_2603_15291.defectDiagEntry_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.defectDiagEntry_weightedResidualIter_eq_add_sum`,
  `Papers.arxiv_2603_15291.transverseProj_comp_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.defectTransverseBlock_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.norm_defectCouplingVec_sq_le`: one-step and iterative diagonal
  recurrence,
  transverse rank-one decrement, and positive Cauchy–Schwarz coupling bound on general Hilbert
  spaces.
* `Papers.arxiv_2603_15291.hasSum_mul_norm_defectSqrtVec_sq`,
  `Papers.arxiv_2603_15291.summable_norm_defectSqrtVec_sq`,
  `Papers.arxiv_2603_15291.mul_tsum_norm_defectSqrtVec_sq`,
  `Papers.arxiv_2603_15291.tendsto_defectSqrtVec_zero`,
  `Papers.arxiv_2603_15291.tendsto_defectDiagEntry_zero`,
  `Papers.arxiv_2603_15291.tendsto_defectCouplingVec_zero`,
  `Papers.arxiv_2603_15291.conj_orthogonalDecomposition_weightedResidualLimit`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_apply_defect_eq_zero`,
  `Papers.arxiv_2603_15291.range_weightedResidualLimit_le_orthogonal`: asymptotic block decoupling
  of
  the defect direction in finite dimension.
* `Papers.arxiv_2603_15291.isReducing_orthogonal_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_orthogonalDecomposition_weightedResidualIter_of_isReducing`,
  `Papers.arxiv_2603_15291.weightedResidualIter_eq_of_isReducing`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_norm_of_isReducing`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_eq_compression_of_isReducing`,
  `Papers.arxiv_2603_15291.conj_orthogonalDecomposition_weightedResidualLimit_of_isReducing`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_ne_zero_of_isReducing`: exact geometric damping
  of the
  defect direction and persistence of the transverse block when `(ℂ ∙ e)ᗮ` reduces `T_0`.
* `Papers.arxiv_2603_15291.weightedResidual_eq_self_tfae`,
  `Papers.arxiv_2603_15291.weightedResidual_eq_self_of_range_le_orthogonal`,
  `Papers.arxiv_2603_15291.weightedResidualIter_eq_self_of_range_le_orthogonal`,
  `Papers.arxiv_2603_15291.weightedResidual_weightedResidualLimit_eq_self`: four-way fixed-point
  characterization of stationary positive operators and stationarity of `T_∞`.

## Source correspondence

Corresponds to `arXiv:2603.15291v1` (`wr-limit.tex`):
* `\label{sec:3}`, `\label{eq:3-1}`–`\label{eq:3-3}` (lines 639–651):
  `Papers.arxiv_2603_15291.norm_inv_smul_eq_one`, `Papers.arxiv_2603_15291.norm_sq_mem_Ioo`,
  `Papers.arxiv_2603_15291.weightedResidual_rankOne_eq_normalize`,
  `Papers.arxiv_2603_15291.weightedResidualIter_rankOne_eq_normalize`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_rankOne_eq_normalize`,
  `Papers.arxiv_2603_15291.transverseProj`,
  `Papers.arxiv_2603_15291.transverseProj_eq_starProjection`.
* `\label{prop:3-1}` (lines 652–754): `Papers.arxiv_2603_15291.defectDiagEntry`,
  `Papers.arxiv_2603_15291.defectCouplingVec`, `Papers.arxiv_2603_15291.defectTransverseBlock`,
  `Papers.arxiv_2603_15291.defectSqrtVec`,
  `Papers.arxiv_2603_15291.defectDiagEntry_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.transverseProj_comp_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.defectTransverseBlock_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.trace_defectTransverseBlock_eq_trace_compression`,
  `Papers.arxiv_2603_15291.hasSum_mul_norm_defectSqrtVec_sq`,
  `Papers.arxiv_2603_15291.summable_norm_defectSqrtVec_sq`,
  `Papers.arxiv_2603_15291.mul_tsum_norm_defectSqrtVec_sq`,
  `Papers.arxiv_2603_15291.tendsto_defectSqrtVec_zero`,
  `Papers.arxiv_2603_15291.defectDiagEntry_weightedResidualIter_eq_add_sum`,
  `Papers.arxiv_2603_15291.tendsto_defectDiagEntry_zero`,
  `Papers.arxiv_2603_15291.tendsto_inner_weightedResidualIter_self_zero`,
  `Papers.arxiv_2603_15291.norm_defectCouplingVec_sq_le`,
  `Papers.arxiv_2603_15291.tendsto_defectCouplingVec_zero`,
  `Papers.arxiv_2603_15291.conj_orthogonalDecomposition_weightedResidualLimit`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_apply_defect_eq_zero`,
  `Papers.arxiv_2603_15291.range_weightedResidualLimit_le_orthogonal`.
* `\label{prop:3-2}` (lines 762–814):
  `Papers.arxiv_2603_15291.isReducing_orthogonal_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_orthogonalDecomposition_weightedResidualIter_of_isReducing`,
  `Papers.arxiv_2603_15291.weightedResidualIter_eq_of_isReducing`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_norm_of_isReducing`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_eq_compression_of_isReducing`,
  `Papers.arxiv_2603_15291.conj_orthogonalDecomposition_weightedResidualLimit_of_isReducing`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_ne_zero_of_isReducing`.
* `\label{prop:4-3}` (lines 1121–1183):
  `Papers.arxiv_2603_15291.weightedResidual_eq_self_tfae`,
  `Papers.arxiv_2603_15291.weightedResidual_eq_self_iff_range_le_orthogonal`,
  `Papers.arxiv_2603_15291.weightedResidual_eq_self_of_range_le_orthogonal`,
  `Papers.arxiv_2603_15291.weightedResidualIter_eq_self_of_range_le_orthogonal`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_eq_self_of_range_le_orthogonal`,
  `Papers.arxiv_2603_15291.weightedResidual_weightedResidualLimit_eq_self`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15291

open Filter InnerProductSpace Topology
open ContinuousLinearMap Submodule
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Normalization Bridges and Block Decomposition Quantities -/

section NormHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- For a nonzero strict contraction vector `u` (`u ≠ 0` and `‖u‖ < 1`), the squared norm
`‖u‖ ^ 2` lies in the open unit interval `(0, 1)`. -/
theorem norm_sq_mem_Ioo {u : E} (hu₀ : u ≠ 0) (hu₁ : ‖u‖ < 1) :
    ‖u‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sq_pos_of_pos (norm_pos_iff.mpr hu₀), by nlinarith [norm_nonneg u]⟩

/-- Rescaling any nonzero vector `u` by `‖u‖⁻¹` yields a unit vector. -/
theorem norm_inv_smul_eq_one [NormedSpace ℝ E] {u : E} (hu : u ≠ 0) :
    ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

end NormHelpers

section BlockQuantities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For `0 ≤ τ`, the weighted rank-one operator `(τ : ℝ) • rankOne ℂ e e` is nonnegative in the
Loewner order. -/
theorem smul_rankOne_self_nonneg (e : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ (τ : ℝ) • rankOne ℂ e e := by
  rw [nonneg_iff_isPositive, ← Complex.coe_smul, isPositive_def]
  refine ⟨(isSymmetric_rankOne_self e).smul (Complex.conj_ofReal τ), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, smul_apply, rankOne_apply, inner_smul_left, inner_smul_left]
  have hterm :
      RCLike.re (starRingEnd ℂ (τ : ℂ) * (starRingEnd ℂ ⟪e, x⟫_ℂ * ⟪e, x⟫_ℂ)) =
        τ * ‖⟪e, x⟫_ℂ‖ ^ 2 := by
    rw [Complex.conj_ofReal, mul_comm (starRingEnd ℂ ⟪e, x⟫_ℂ), RCLike.mul_conj]
    simp [← Complex.ofReal_pow]
  rw [hterm]
  exact mul_nonneg hτ (sq_nonneg _)

/-- Whenever `‖e‖ ≤ 1` and `τ ≤ 1`, the weighted rank-one operator `(τ : ℝ) • rankOne ℂ e e` is
bounded above by `1` in the Loewner order. -/
theorem smul_rankOne_self_le_one {e : E} (he : ‖e‖ ≤ 1) {τ : ℝ} (hτ : τ ≤ 1) :
    (τ : ℝ) • rankOne ℂ e e ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ← Complex.coe_smul, isPositive_def]
  refine ⟨LinearMap.IsSymmetric.id.sub
    ((isSymmetric_rankOne_self e).smul (Complex.conj_ofReal τ)), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, smul_apply, rankOne_apply,
    inner_sub_left, inner_smul_left, inner_smul_left, map_sub, inner_self_eq_norm_sq]
  have hterm :
      RCLike.re (starRingEnd ℂ (τ : ℂ) * (starRingEnd ℂ ⟪e, x⟫_ℂ * ⟪e, x⟫_ℂ)) =
        τ * ‖⟪e, x⟫_ℂ‖ ^ 2 := by
    rw [Complex.conj_ofReal, mul_comm (starRingEnd ℂ ⟪e, x⟫_ℂ), RCLike.mul_conj]
    simp [← Complex.ofReal_pow]
  rw [hterm, sub_nonneg]
  have hcs : ‖⟪e, x⟫_ℂ‖ ≤ ‖x‖ :=
    (norm_inner_le_norm e x).trans
      ((mul_le_mul_of_nonneg_right he (norm_nonneg x)).trans_eq (one_mul ‖x‖))
  have hsq : ‖⟪e, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  exact (mul_le_of_le_one_left (sq_nonneg _) hτ).trans hsq

/-- The **defect diagonal entry** `a = re ⟪e, T e⟫_ℂ` of `T : E →L[ℂ] E` along a vector `e : E`.
When `0 ≤ T`, `⟪e, T e⟫_ℂ` is real and nonnegative, so `(defectDiagEntry e T : ℂ) = ⟪e, T e⟫_ℂ`. -/
noncomputable def defectDiagEntry (e : E) (T : E →L[ℂ] E) : ℝ := RCLike.re ⟪e, T e⟫_ℂ

/-- Unfolds `Papers.arxiv_2603_15291.defectDiagEntry`. -/
theorem defectDiagEntry_def (e : E) (T : E →L[ℂ] E) :
    defectDiagEntry e T = RCLike.re ⟪e, T e⟫_ℂ := rfl

@[simp, grind =]
theorem defectDiagEntry_zero_left (T : E →L[ℂ] E) : defectDiagEntry 0 T = 0 := by
  simp [defectDiagEntry]

@[simp, grind =]
theorem defectDiagEntry_zero_right (e : E) : defectDiagEntry e 0 = 0 := by
  simp [defectDiagEntry]

/-- Additivity of `defectDiagEntry` in the operator argument. -/
theorem defectDiagEntry_add (e : E) (S T : E →L[ℂ] E) :
    defectDiagEntry e (S + T) = defectDiagEntry e S + defectDiagEntry e T := by
  simp [defectDiagEntry, inner_add_right]

/-- Subtractivity of `defectDiagEntry` in the operator argument. -/
theorem defectDiagEntry_sub (e : E) (S T : E →L[ℂ] E) :
    defectDiagEntry e (S - T) = defectDiagEntry e S - defectDiagEntry e T := by
  simp [defectDiagEntry, inner_sub_right]

@[simp, grind =]
theorem defectDiagEntry_smul_real (e : E) (c : ℝ) (T : E →L[ℂ] E) :
    defectDiagEntry e (c • T) = c * defectDiagEntry e T := by
  rw [defectDiagEntry_def, smul_apply, ← Complex.coe_smul, inner_smul_right]
  exact Complex.re_ofReal_mul c _

@[simp, grind =]
theorem defectDiagEntry_one {e : E} (he : ‖e‖ = 1) : defectDiagEntry e 1 = 1 := by
  rw [defectDiagEntry_def, one_apply_eq_self, inner_self_eq_norm_sq, he, one_pow]

/-- For a positive operator `T`, `defectDiagEntry e T` is nonnegative. -/
theorem defectDiagEntry_nonneg (e : E) {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    0 ≤ defectDiagEntry e T :=
  (nonneg_iff_isPositive.mp hT).re_inner_nonneg_right e

/-- For a positive operator `T`, the complex Rayleigh quotient `⟪e, T e⟫_ℂ` equals the real cast
of `defectDiagEntry e T`. -/
theorem ofReal_defectDiagEntry (e : E) {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    ((defectDiagEntry e T : ℝ) : ℂ) = ⟪e, T e⟫_ℂ := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [inner_conj_symm, (nonneg_iff_isPositive.mp hT).inner_left_eq_inner_right e e]

/-- The **transverse orthogonal projection** `Q = 1 - rankOne ℂ e e : E →L[ℂ] E` complementary to
a unit defect direction `e`. -/
noncomputable def transverseProj (e : E) : E →L[ℂ] E := 1 - rankOne ℂ e e

/-- Unfolds `Papers.arxiv_2603_15291.transverseProj`. -/
theorem transverseProj_def (e : E) : transverseProj e = 1 - rankOne ℂ e e := rfl

@[simp, grind =]
theorem transverseProj_apply (e x : E) : transverseProj e x = x - ⟪e, x⟫_ℂ • e := by
  simp [transverseProj]

@[simp, grind =]
theorem transverseProj_zero : transverseProj (0 : E) = 1 := by ext x; simp

/-- A unit vector `e` is annihilated by `transverseProj e`. -/
theorem transverseProj_self {e : E} (he : ‖e‖ = 1) : transverseProj e e = 0 := by
  rw [transverseProj_apply, inner_self_eq_norm_sq_to_K, he]; simp

/-- For a unit vector `e`, `transverseProj e x` lies in `(ℂ ∙ e)ᗮ` for every `x : E`. -/
theorem transverseProj_mem_orthogonal {e : E} (he : ‖e‖ = 1) (x : E) :
    transverseProj e x ∈ (ℂ ∙ e)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  rw [transverseProj_apply, inner_smul_left, inner_sub_right, inner_smul_right, hee, mul_one,
    sub_self, mul_zero]

/-- Vectors already in `(ℂ ∙ e)ᗮ` are fixed by `transverseProj e`. -/
theorem transverseProj_eq_self_of_mem_orthogonal {e x : E} (hx : x ∈ (ℂ ∙ e)ᗮ) :
    transverseProj e x = x := by
  have h0 : ⟪e, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (ℂ ∙ e) x).mp hx e (Submodule.mem_span_singleton_self e)
  simp [h0]

/-- For a unit vector `e`, `transverseProj e` is idempotent under operator composition. -/
theorem transverseProj_comp_self {e : E} (he : ‖e‖ = 1) :
    transverseProj e ∘L transverseProj e = transverseProj e := by
  ext x
  exact transverseProj_eq_self_of_mem_orthogonal (transverseProj_mem_orthogonal he x)

/-- Pythagorean norm identity decomposing `x : E` along a unit vector `e` and `transverseProj e`. -/
theorem norm_sq_eq_add_norm_transverseProj_sq {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖⟪e, x⟫_ℂ‖ ^ 2 + ‖transverseProj e x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsplit : ⟪e, x⟫_ℂ • e + transverseProj e x = x := by simp
  have horth : ⟪⟪e, x⟫_ℂ • e, transverseProj e x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (ℂ ∙ e) _).mp (transverseProj_mem_orthogonal he x)
      (⟪e, x⟫_ℂ • e) (Submodule.mem_span_singleton.mpr ⟨⟪e, x⟫_ℂ, rfl⟩)
  have hnorm_e : ‖⟪e, x⟫_ℂ • e‖ = ‖⟪e, x⟫_ℂ‖ := by rw [norm_smul, he, mul_one]
  have hadd := norm_add_sq (𝕜 := ℂ) (⟪e, x⟫_ℂ • e) (transverseProj e x)
  rw [hsplit, horth, map_zero, mul_zero, add_zero, hnorm_e] at hadd
  linarith

/-- For a unit vector `e`, `transverseProj e` is norm-nonexpansive. -/
theorem norm_transverseProj_le {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖transverseProj e x‖ ≤ ‖x‖ := by
  have h := norm_sq_eq_add_norm_transverseProj_sq he x
  have hle : ‖transverseProj e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖⟪e, x⟫_ℂ‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- The **defect coupling vector** `b = Q T e = transverseProj e (T e)` measuring the off-diagonal
action of `T` from the defect direction `e` into `(ℂ ∙ e)ᗮ`. -/
noncomputable def defectCouplingVec (e : E) (T : E →L[ℂ] E) : E :=
  transverseProj e (T e)

/-- Unfolds `Papers.arxiv_2603_15291.defectCouplingVec`. -/
theorem defectCouplingVec_def (e : E) (T : E →L[ℂ] E) :
    defectCouplingVec e T = transverseProj e (T e) := rfl

@[simp, grind =]
theorem defectCouplingVec_zero_right (e : E) : defectCouplingVec e 0 = 0 := by
  simp [defectCouplingVec]

/-- For a unit vector `e`, `defectCouplingVec e T` belongs to `(ℂ ∙ e)ᗮ`. -/
theorem defectCouplingVec_mem_orthogonal {e : E} (he : ‖e‖ = 1) (T : E →L[ℂ] E) :
    defectCouplingVec e T ∈ (ℂ ∙ e)ᗮ :=
  transverseProj_mem_orthogonal he (T e)

/-- For a unit vector `e`, `transverseProj e` coincides with the orthogonal projection
`(ℂ ∙ e)ᗮ.starProjection` onto `(ℂ ∙ e)ᗮ`. -/
theorem transverseProj_eq_starProjection {e : E} (he : ‖e‖ = 1) :
    transverseProj e = (ℂ ∙ e)ᗮ.starProjection := by
  ext x
  have hx : x = ⟪e, x⟫_ℂ • e + transverseProj e x := by simp
  have h1 : (ℂ ∙ e)ᗮ.starProjection (⟪e, x⟫_ℂ • e) = 0 :=
    (ℂ ∙ e).starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  have h2 : (ℂ ∙ e)ᗮ.starProjection (transverseProj e x) = transverseProj e x :=
    Submodule.starProjection_eq_self_iff.mpr (transverseProj_mem_orthogonal he x)
  conv_rhs => rw [hx]
  rw [map_add, h1, h2, zero_add]

/-- For a unit vector `e`, `defectCouplingVec e T` equals the ambient coercion of
`(ℂ ∙ e)ᗮ.orthogonalProjectionOnto (T e)`. -/
theorem defectCouplingVec_eq_coe_orthogonalProjectionOnto {e : E} (he : ‖e‖ = 1)
    (T : E →L[ℂ] E) :
    defectCouplingVec e T = ((ℂ ∙ e)ᗮ.orthogonalProjectionOnto (T e) : E) := by
  rw [defectCouplingVec_def, transverseProj_eq_starProjection he,
    Submodule.coe_orthogonalProjectionOnto_apply]

section CompleteBlockQuantities

variable [CompleteSpace E]

/-- Normalizing a nonzero vector `u` rewrites `weightedResidual (rankOne ℂ u u) T` in terms of the
unit vector `(‖u‖⁻¹ : ℝ) • u` and scalar weight `‖u‖ ^ 2`. -/
theorem weightedResidual_rankOne_eq_normalize {u : E} (hu : u ≠ 0) (T : E →L[ℂ] E) :
    weightedResidual (rankOne ℂ u u) T =
      weightedResidual ((‖u‖ ^ 2 : ℝ) • rankOne ℂ ((‖u‖⁻¹ : ℝ) • u) ((‖u‖⁻¹ : ℝ) • u)) T := by
  rw [smul_rankOne_normalize hu]

/-- Normalizing a nonzero vector `u` rewrites `weightedResidualIter (rankOne ℂ u u) T₀ n` in terms
of the unit vector `(‖u‖⁻¹ : ℝ) • u` and scalar weight `‖u‖ ^ 2`. -/
theorem weightedResidualIter_rankOne_eq_normalize {u : E} (hu : u ≠ 0) (T₀ : E →L[ℂ] E) (n : ℕ) :
    weightedResidualIter (rankOne ℂ u u) T₀ n =
      weightedResidualIter
        ((‖u‖ ^ 2 : ℝ) • rankOne ℂ ((‖u‖⁻¹ : ℝ) • u) ((‖u‖⁻¹ : ℝ) • u)) T₀ n := by
  rw [smul_rankOne_normalize hu]

/-- Normalizing a nonzero vector `u` rewrites `weightedResidualLimit (rankOne ℂ u u) T₀` in terms
of the unit vector `(‖u‖⁻¹ : ℝ) • u` and scalar weight `‖u‖ ^ 2`. -/
theorem weightedResidualLimit_rankOne_eq_normalize {u : E} (hu : u ≠ 0) (T₀ : E →L[ℂ] E) :
    weightedResidualLimit (rankOne ℂ u u) T₀ =
      weightedResidualLimit
        ((‖u‖ ^ 2 : ℝ) • rankOne ℂ ((‖u‖⁻¹ : ℝ) • u) ((‖u‖⁻¹ : ℝ) • u)) T₀ := by
  rw [smul_rankOne_normalize hu]

/-- For a positive operator `T` on a complete Hilbert space, `defectDiagEntry e T` equals
`‖CFC.sqrt T e‖ ^ 2`. -/
theorem defectDiagEntry_eq_norm_cfcSqrt_sq (e : E) {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    defectDiagEntry e T = ‖CFC.sqrt T e‖ ^ 2 := by
  rw [← posSqrt_eq_sqrt hT, norm_posSqrt_apply_sq hT e, inner_re_symm, defectDiagEntry_def]

@[simp, grind =]
theorem adjoint_transverseProj (e : E) : (transverseProj e)† = transverseProj e := by
  rw [transverseProj_def, map_sub, isPositive_one.isSelfAdjoint.adjoint_eq,
    InnerProductSpace.adjoint_rankOne]

/-- For a unit vector `e` in a complete Hilbert space, `transverseProj e` is a star projection. -/
theorem isStarProjection_transverseProj {e : E} (he : ‖e‖ = 1) :
    IsStarProjection (transverseProj e) :=
  (InnerProductSpace.isStarProjection_rankOne_self he).one_sub

/-- Evaluating the `(2, 1)` subspace block `T.subspaceBlock21 (ℂ ∙ e)` on the unit generator `e`
yields `defectCouplingVec e T`. -/
theorem subspaceBlock21_span_apply_eq_defectCouplingVec {e : E} (he : ‖e‖ = 1)
    (T : E →L[ℂ] E) :
    (T.subspaceBlock21 (ℂ ∙ e) ⟨e, Submodule.mem_span_singleton_self e⟩ : E) =
      defectCouplingVec e T := by
  rw [subspaceBlock21_apply, defectCouplingVec_eq_coe_orthogonalProjectionOnto he]

/-- The **defect transverse block** `B = T.subspaceBlock22 (ℂ ∙ e) : ↥(ℂ ∙ e)ᗮ →L[ℂ] ↥(ℂ ∙ e)ᗮ`,
representing the compression of `T` to `(ℂ ∙ e)ᗮ`. -/
noncomputable def defectTransverseBlock (e : E) (T : E →L[ℂ] E) :
    ↥(ℂ ∙ e)ᗮ →L[ℂ] ↥(ℂ ∙ e)ᗮ :=
  T.subspaceBlock22 (ℂ ∙ e)

/-- Unfolds `Papers.arxiv_2603_15291.defectTransverseBlock`. -/
theorem defectTransverseBlock_def (e : E) (T : E →L[ℂ] E) :
    defectTransverseBlock e T = T.subspaceBlock22 (ℂ ∙ e) := rfl

@[simp, grind =]
theorem defectTransverseBlock_apply (e : E) (T : E →L[ℂ] E) (v : ↥(ℂ ∙ e)ᗮ) :
    defectTransverseBlock e T v = (ℂ ∙ e)ᗮ.orthogonalProjectionOnto (T v) :=
  T.subspaceBlock22_apply (ℂ ∙ e) v

@[simp, grind =]
theorem defectTransverseBlock_zero (e : E) : defectTransverseBlock e (0 : E →L[ℂ] E) = 0 := by
  ext v; simp

/-- Additivity of `defectTransverseBlock` in the operator argument. -/
theorem defectTransverseBlock_add (e : E) (S T : E →L[ℂ] E) :
    defectTransverseBlock e (S + T) = defectTransverseBlock e S + defectTransverseBlock e T := by
  ext v; simp [map_add]

/-- Subtractivity of `defectTransverseBlock` in the operator argument. -/
theorem defectTransverseBlock_sub (e : E) (S T : E →L[ℂ] E) :
    defectTransverseBlock e (S - T) = defectTransverseBlock e S - defectTransverseBlock e T := by
  ext v; simp [map_sub]

/-- Positivity is preserved by compression to `defectTransverseBlock e T`. -/
theorem defectTransverseBlock_nonneg (e : E) {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    0 ≤ defectTransverseBlock e T := by
  rw [defectTransverseBlock_def, subspaceBlock22_def, nonneg_iff_isPositive]
  exact (nonneg_iff_isPositive.mp hT).adjoint_conj (ℂ ∙ e)ᗮ.subtypeL

/-- Embedding `defectTransverseBlock e T` back into `E` via `(ℂ ∙ e)ᗮ.subtypeL` recovers the
two-sided ambient compression `transverseProj e ∘L T ∘L transverseProj e`. -/
theorem subtypeL_comp_defectTransverseBlock_comp_adjoint {e : E} (he : ‖e‖ = 1) (T : E →L[ℂ] E) :
    (ℂ ∙ e)ᗮ.subtypeL ∘L defectTransverseBlock e T ∘L (ℂ ∙ e)ᗮ.subtypeL.adjoint =
      transverseProj e ∘L T ∘L transverseProj e := by
  ext x; simp only [comp_apply, defectTransverseBlock_apply, Submodule.adjoint_subtypeL,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    ← transverseProj_eq_starProjection he]

/-- The **transverse square-root defect vector** `y = Q T^{1/2} e = transverseProj e (CFC.sqrt T e)`
driving the diagonal recurrence and transverse rank-one decrement. -/
noncomputable def defectSqrtVec (e : E) (T : E →L[ℂ] E) : E := transverseProj e (CFC.sqrt T e)

/-- Unfolds `Papers.arxiv_2603_15291.defectSqrtVec`. -/
theorem defectSqrtVec_def (e : E) (T : E →L[ℂ] E) :
    defectSqrtVec e T = transverseProj e (CFC.sqrt T e) := rfl

@[simp, grind =]
theorem defectSqrtVec_zero_right (e : E) : defectSqrtVec e 0 = 0 := by
  simp [defectSqrtVec, CFC.sqrt_zero]

/-- For a unit vector `e`, `defectSqrtVec e T` belongs to `(ℂ ∙ e)ᗮ`. -/
theorem defectSqrtVec_mem_orthogonal {e : E} (he : ‖e‖ = 1) (T : E →L[ℂ] E) :
    defectSqrtVec e T ∈ (ℂ ∙ e)ᗮ :=
  transverseProj_mem_orthogonal he (CFC.sqrt T e)

/-- For a unit vector `e`, `defectSqrtVec e T` equals the ambient coercion of
`(ℂ ∙ e)ᗮ.orthogonalProjectionOnto (CFC.sqrt T e)`. -/
theorem defectSqrtVec_eq_coe_orthogonalProjectionOnto {e : E} (he : ‖e‖ = 1) (T : E →L[ℂ] E) :
    defectSqrtVec e T = ((ℂ ∙ e)ᗮ.orthogonalProjectionOnto (CFC.sqrt T e) : E) := by
  rw [defectSqrtVec_def, transverseProj_eq_starProjection he,
    Submodule.coe_orthogonalProjectionOnto_apply]

end CompleteBlockQuantities

end BlockQuantities

/-! ### Section 2: General Hilbert-Space Block Recurrences and Coupling Bounds -/

section GeneralBlockRecurrences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma comp_smul_comp {F₁ F₂ F₃ F₄ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    [NormedAddCommGroup F₃] [InnerProductSpace ℂ F₃]
    [NormedAddCommGroup F₄] [InnerProductSpace ℂ F₄]
    (A : F₃ →L[ℂ] F₄) (c : ℝ) (B : F₂ →L[ℂ] F₃) (C : F₁ →L[ℂ] F₂) :
    A ∘L (c • B) ∘L C = c • (A ∘L B ∘L C) := by
  ext x; simp

/-- Conjugating `rankOne ℂ e e` on both sides by `CFC.sqrt S` produces the rank-one operator
`rankOne ℂ (CFC.sqrt S e) (CFC.sqrt S e)`. -/
theorem cfcSqrt_comp_rankOne_comp_cfcSqrt (e : E) (S : E →L[ℂ] E) :
    CFC.sqrt S ∘L rankOne ℂ e e ∘L CFC.sqrt S = rankOne ℂ (CFC.sqrt S e) (CFC.sqrt S e) := by
  have hsa := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  ext x; simp only [comp_apply, rankOne_apply, map_smul]
  rw [← adjoint_inner_left (CFC.sqrt S), hsa]

/-- One-step rank-one expansion: for `0 ≤ S`, `weightedResidual ((τ : ℝ) • rankOne ℂ e e) S` equals
`S - (τ : ℝ) • rankOne ℂ (CFC.sqrt S e) (CFC.sqrt S e)`. -/
theorem weightedResidual_smul_rankOne_eq_sub {S : E →L[ℂ] E} (hS : 0 ≤ S) (τ : ℝ) (e : E) :
    weightedResidual ((τ : ℝ) • rankOne ℂ e e) S =
      S - (τ : ℝ) • rankOne ℂ (CFC.sqrt S e) (CFC.sqrt S e) := by
  rw [weightedResidual_eq_sub hS, comp_smul_comp, cfcSqrt_comp_rankOne_comp_cfcSqrt]

/-- One-step defect diagonal recurrence: for a unit vector `e` and `0 ≤ S`,
`defectDiagEntry e (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S)` equals
`(1 - τ) * defectDiagEntry e S + τ * ‖defectSqrtVec e S‖ ^ 2`. -/
theorem defectDiagEntry_weightedResidual {e : E} (he : ‖e‖ = 1) (τ : ℝ)
    {S : E →L[ℂ] E} (hS : 0 ≤ S) :
    defectDiagEntry e (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) =
      (1 - τ) * defectDiagEntry e S + τ * ‖defectSqrtVec e S‖ ^ 2 := by
  rw [weightedResidual_smul_rankOne_eq_sub hS, defectDiagEntry_sub, defectDiagEntry_smul_real]
  have hinner : defectDiagEntry e (rankOne ℂ (CFC.sqrt S e) (CFC.sqrt S e)) =
      ‖⟪e, CFC.sqrt S e⟫_ℂ‖ ^ 2 := by
    rw [defectDiagEntry_def, rankOne_apply, inner_smul_right,
      ← inner_conj_symm (CFC.sqrt S e) e, RCLike.conj_mul]
    simp [← Complex.ofReal_pow]
  have hpyth : ‖⟪e, CFC.sqrt S e⟫_ℂ‖ ^ 2 = defectDiagEntry e S - ‖defectSqrtVec e S‖ ^ 2 := by
    have h := norm_sq_eq_add_norm_transverseProj_sq he (CFC.sqrt S e)
    rw [← defectSqrtVec_def, ← defectDiagEntry_eq_norm_cfcSqrt_sq e hS] at h; linarith
  rw [hinner, hpyth]; ring

/-- Iterative defect diagonal recurrence along `weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀`:
for `‖e‖ = 1`, `τ ≤ 1`, and `0 ≤ T₀`, `a_{n+1} = (1 - τ) * a_n + τ * ‖y_n‖ ^ 2`. -/
theorem defectDiagEntry_weightedResidualIter_succ {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀) (n : ℕ) :
    defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (n + 1)) =
      (1 - τ) * defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) +
        τ * ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2 :=
  defectDiagEntry_weightedResidual he τ
    (weightedResidualIter_nonneg (smul_rankOne_self_le_one he.le hτ) hT₀ n)

/-- Closed-form discrete convolution formula for `defectDiagEntry` along the weighted residual
iteration: `a_n = (1 - τ) ^ n * a_0 + τ * ∑_{k=0}^{n-1} (1 - τ) ^ (n - 1 - k) * ‖y_k‖ ^ 2`. -/
theorem defectDiagEntry_weightedResidualIter_eq_add_sum {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀) (n : ℕ) :
    defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) =
      (1 - τ) ^ n * defectDiagEntry e T₀ +
        τ * ∑ k ∈ Finset.range n,
          (1 - τ) ^ (n - 1 - k) *
            ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [defectDiagEntry_weightedResidualIter_succ he hτ hT₀ n, ih, Finset.sum_range_succ]
    have hsum : (1 - τ) * ∑ k ∈ Finset.range n,
          (1 - τ) ^ (n - 1 - k) *
            ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2 =
        ∑ k ∈ Finset.range n,
          (1 - τ) ^ (n - k) *
            ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < n := Finset.mem_range.mp hk
      rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ']; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    calc (1 - τ) * ((1 - τ) ^ n * defectDiagEntry e T₀ +
            τ * ∑ k ∈ Finset.range n, (1 - τ) ^ (n - 1 - k) *
              ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2) +
          τ * ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2
        = (1 - τ) ^ (n + 1) * defectDiagEntry e T₀ +
            τ * ((1 - τ) * ∑ k ∈ Finset.range n, (1 - τ) ^ (n - 1 - k) *
              ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2 +
              ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2) := by
          rw [pow_succ']; ring
      _ = _ := by rw [hsum]

/-- One-step ambient transverse compression identity: compressing
`weightedResidual ((τ : ℝ) • rankOne ℂ e e) S` on both sides by `transverseProj e` subtracts
`(τ : ℝ) • rankOne ℂ (defectSqrtVec e S) (defectSqrtVec e S)`. -/
theorem transverseProj_comp_weightedResidual (e : E) (τ : ℝ) {S : E →L[ℂ] E} (hS : 0 ≤ S) :
    transverseProj e ∘L weightedResidual ((τ : ℝ) • rankOne ℂ e e) S ∘L transverseProj e =
      transverseProj e ∘L S ∘L transverseProj e -
        (τ : ℝ) • rankOne ℂ (defectSqrtVec e S) (defectSqrtVec e S) := by
  have hQ : ∀ z : E, transverseProj e ∘L rankOne ℂ z z ∘L transverseProj e =
      rankOne ℂ (transverseProj e z) (transverseProj e z) := fun z ↦ by
    ext x; simp only [comp_apply, rankOne_apply, map_smul]
    rw [← adjoint_inner_left (transverseProj e), adjoint_transverseProj]
  rw [weightedResidual_smul_rankOne_eq_sub hS, sub_comp, comp_sub, comp_smul_comp, hQ,
    defectSqrtVec_def]

/-- Iterative ambient transverse rank-one decrement along `weightedResidualIter`:
`Q T_{n+1} Q = Q T_n Q - τ • rankOne ℂ y_n y_n` for `‖e‖ = 1`, `τ ≤ 1`, and `0 ≤ T₀`. -/
theorem transverseProj_comp_weightedResidualIter_succ {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀) (n : ℕ) :
    transverseProj e ∘L
        weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (n + 1) ∘L transverseProj e =
      transverseProj e ∘L
          weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n ∘L transverseProj e -
        (τ : ℝ) • rankOne ℂ
          (defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n))
          (defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)) :=
  transverseProj_comp_weightedResidual e τ
    (weightedResidualIter_nonneg (smul_rankOne_self_le_one he.le hτ) hT₀ n)

/-- One-step subspace transverse block decrement on `↥(ℂ ∙ e)ᗮ`: for `0 ≤ S`,
`defectTransverseBlock e (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S)` subtracts `τ` times the
rank-one operator along `(ℂ ∙ e)ᗮ.orthogonalProjectionOnto (CFC.sqrt S e)`. -/
theorem defectTransverseBlock_weightedResidual (e : E) (τ : ℝ) {S : E →L[ℂ] E} (hS : 0 ≤ S) :
    defectTransverseBlock e (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) =
      defectTransverseBlock e S -
        (τ : ℝ) • rankOne ℂ
          ((ℂ ∙ e)ᗮ.orthogonalProjectionOnto (CFC.sqrt S e))
          ((ℂ ∙ e)ᗮ.orthogonalProjectionOnto (CFC.sqrt S e)) := by
  have : CompleteSpace ↥(ℂ ∙ e)ᗮ := (Submodule.isClosed_orthogonal (ℂ ∙ e)).completeSpace_coe
  rw [weightedResidual_smul_rankOne_eq_sub hS, defectTransverseBlock_sub,
    defectTransverseBlock_def (e := e) (_ • _), subspaceBlock22_def, comp_smul_comp,
    subtypeL_adjoint_comp_rankOne_comp_subtypeL (ℂ ∙ e)ᗮ (CFC.sqrt S e)]

/-- Iterative subspace transverse block decrement on `↥(ℂ ∙ e)ᗮ`: for `‖e‖ = 1`, `τ ≤ 1`, and
`0 ≤ T₀`, `B_{n+1} = B_n - τ • rankOne ℂ y_n y_n` where `y_n` is the orthogonal projection of
`CFC.sqrt (T_n) e` onto `↥(ℂ ∙ e)ᗮ`. -/
theorem defectTransverseBlock_weightedResidualIter_succ {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀) (n : ℕ) :
    defectTransverseBlock e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (n + 1)) =
      defectTransverseBlock e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) -
        (τ : ℝ) • rankOne ℂ
          ((ℂ ∙ e)ᗮ.orthogonalProjectionOnto
            (CFC.sqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) e))
          ((ℂ ∙ e)ᗮ.orthogonalProjectionOnto
            (CFC.sqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) e)) :=
  defectTransverseBlock_weightedResidual e τ
    (weightedResidualIter_nonneg (smul_rankOne_self_le_one he.le hτ) hT₀ n)

/-- Positive-operator Cauchy–Schwarz bound along the weighted residual iteration: whenever
`‖e‖ = 1`, `0 ≤ τ`, `τ ≤ 1`, and `0 ≤ T₀`, the off-diagonal coupling vector satisfies
`‖defectCouplingVec e (T_n)‖ ^ 2 ≤ ‖T₀‖ * defectDiagEntry e (T_n)` for every `n : ℕ`. -/
theorem norm_defectCouplingVec_sq_le {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hT₀ : 0 ≤ T₀) (n : ℕ) :
    ‖defectCouplingVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2 ≤
      ‖T₀‖ * defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) := by
  set W : E →L[ℂ] E := (τ : ℝ) • rankOne ℂ e e
  set Tn : E →L[ℂ] E := weightedResidualIter W T₀ n
  have hW0 : 0 ≤ W := smul_rankOne_self_nonneg e hτ₀
  have hW1 : W ≤ 1 := smul_rankOne_self_le_one he.le hτ₁
  have hTn_pos : Tn.IsPositive := nonneg_iff_isPositive.mp (weightedResidualIter_nonneg hW1 hT₀ n)
  have hTn_le : Tn ≤ T₀ := weightedResidualIter_le_initial hW0 hW1 hT₀ n
  have hC : ∀ y : E, RCLike.re ⟪Tn y, y⟫_ℂ ≤ ‖T₀‖ * ‖y‖ ^ 2 := fun y ↦ by
    have hdiff : 0 ≤ RCLike.re ⟪(T₀ - Tn) y, y⟫_ℂ := (le_def.mp hTn_le).re_inner_nonneg_left y
    simp only [sub_apply, inner_sub_left, map_sub] at hdiff
    have hnorm : RCLike.re ⟪T₀ y, y⟫_ℂ ≤ ‖T₀‖ * ‖y‖ ^ 2 := by
      calc RCLike.re ⟪T₀ y, y⟫_ℂ ≤ ‖T₀ y‖ * ‖y‖ := re_inner_le_norm (T₀ y) y
        _ ≤ (‖T₀‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (T₀.le_opNorm y) (norm_nonneg y)
        _ = ‖T₀‖ * ‖y‖ ^ 2 := by ring
    linarith
  have hnorm_Tne : ‖Tn e‖ ^ 2 ≤ ‖T₀‖ * defectDiagEntry e Tn := by
    simpa only [defectDiagEntry_def, inner_re_symm] using
      hTn_pos.norm_apply_sq_le_mul_re_inner hC e
  have hproj : ‖defectCouplingVec e Tn‖ ^ 2 ≤ ‖Tn e‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProj_le he (Tn e)) 2
  exact hproj.trans hnorm_Tne

end GeneralBlockRecurrences

/-! ### Section 3: Finite-Dimensional Asymptotic Block Decoupling -/

section FiniteDimensionalDecoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- On a finite-dimensional complex Hilbert space, for any unit vector `e` and operator `S`, the
trace of `defectTransverseBlock e S` on `↥(ℂ ∙ e)ᗮ` equals the ambient trace of
`transverseProj e ∘L S ∘L transverseProj e` on `E`. -/
theorem trace_defectTransverseBlock_eq_trace_compression {e : E} (he : ‖e‖ = 1)
    (S : E →L[ℂ] E) :
    LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ (defectTransverseBlock e S).toLinearMap =
      LinearMap.trace ℂ E (transverseProj e ∘L S ∘L transverseProj e).toLinearMap := by
  have hlhs : (defectTransverseBlock e S).toLinearMap =
      (ℂ ∙ e)ᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ S.toLinearMap ∘ₗ (ℂ ∙ e)ᗮ.subtype := by
    ext v; simp
  have hrhs : (transverseProj e ∘L S ∘L transverseProj e).toLinearMap =
      (ℂ ∙ e)ᗮ.starProjection.toLinearMap ∘ₗ S.toLinearMap ∘ₗ
        (ℂ ∙ e)ᗮ.starProjection.toLinearMap := by
    rw [transverseProj_eq_starProjection he]; rfl
  rw [hlhs, hrhs]
  exact LinearMap.trace_orthogonalProjectionOnto_comp_subtype S.toLinearMap (ℂ ∙ e)ᗮ

private lemma continuous_re_trace_defectTransverseBlock (e : E) :
    Continuous (fun S : E →L[ℂ] E ↦
      RCLike.re (LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ (defectTransverseBlock e S).toLinearMap)) := by
  let trLin : (↥(ℂ ∙ e)ᗮ →L[ℂ] ↥(ℂ ∙ e)ᗮ) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ).comp (ContinuousLinearMap.coeLM ℂ)
  have htr_cont : Continuous trLin := trLin.continuous_of_finiteDimensional
  have hblk_cont : Continuous (defectTransverseBlock e : (E →L[ℂ] E) → _) := by
    have heq : (defectTransverseBlock e : (E →L[ℂ] E) → _) =
        fun S ↦ (ℂ ∙ e)ᗮ.subtypeL.adjoint ∘L S ∘L (ℂ ∙ e)ᗮ.subtypeL := by
      ext S v; simp [Submodule.adjoint_subtypeL]
    rw [heq]
    fun_prop
  exact RCLike.reCLM.continuous.comp (htr_cont.comp hblk_cont)

/-- **Trace summability identity for `defectSqrtVec` (subspace trace form).** On a
finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`, the
series `∑_{n=0}^∞ τ * ‖defectSqrtVec e (T_n)‖ ^ 2` converges to
`re (trace (defectTransverseBlock e T₀ - defectTransverseBlock e T_∞))`. -/
theorem hasSum_mul_norm_defectSqrtVec_sq {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    HasSum
      (fun n ↦ τ * ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2)
      (RCLike.re (LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ
        (defectTransverseBlock e T₀ -
          defectTransverseBlock e
            (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀)).toLinearMap)) := by
  set W : E →L[ℂ] E := (τ : ℝ) • rankOne ℂ e e
  set T : ℕ → E →L[ℂ] E := weightedResidualIter W T₀
  set T_inf : E →L[ℂ] E := weightedResidualLimit W T₀
  let trB : (E →L[ℂ] E) → ℝ := fun S ↦
    RCLike.re (LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ (defectTransverseBlock e S).toLinearMap)
  have hstep : ∀ n : ℕ, trB (T n) - trB (T (n + 1)) = τ * ‖defectSqrtVec e (T n)‖ ^ 2 := fun n ↦ by
    have hdec := transverseProj_comp_weightedResidualIter_succ he hτ₁.le hT₀ n
    have hdiff : transverseProj e ∘L T n ∘L transverseProj e -
        transverseProj e ∘L T (n + 1) ∘L transverseProj e =
        (τ : ℝ) • rankOne ℂ (defectSqrtVec e (T n)) (defectSqrtVec e (T n)) := by
      rw [hdec, sub_sub_cancel]
    have htr1 : trB (T n) - trB (T (n + 1)) =
        RCLike.re (LinearMap.trace ℂ E
          (transverseProj e ∘L T n ∘L transverseProj e -
            transverseProj e ∘L T (n + 1) ∘L transverseProj e).toLinearMap) := by
      simp only [trB, trace_defectTransverseBlock_eq_trace_compression he, toLinearMap_sub,
        map_sub]
    rw [htr1, hdiff, toLinearMap_smul, LinearMap.map_smul_of_tower, RCLike.smul_re,
      InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq]
  have htel : ∀ m : ℕ, ∑ n ∈ Finset.range m, (τ * ‖defectSqrtVec e (T n)‖ ^ 2) =
      trB T₀ - trB (T m) := fun m ↦ by
    calc ∑ n ∈ Finset.range m, (τ * ‖defectSqrtVec e (T n)‖ ^ 2)
        = ∑ n ∈ Finset.range m, (trB (T n) - trB (T (n + 1))) :=
          Finset.sum_congr rfl fun n _ ↦ (hstep n).symm
      _ = trB (T 0) - trB (T m) := Finset.sum_range_sub' (fun k ↦ trB (T k)) m
      _ = trB T₀ - trB (T m) := rfl
  have hW0 : 0 ≤ W := smul_rankOne_self_nonneg e hτ₀.le
  have hW1 : W ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  have hT_lim : Tendsto T atTop (𝓝 T_inf) := tendsto_weightedResidualIter_norm hW0 hW1 hT₀
  have htr_lim : Tendsto (fun m ↦ trB (T m)) atTop (𝓝 (trB T_inf)) :=
    ((continuous_re_trace_defectTransverseBlock e).tendsto T_inf).comp hT_lim
  have hgoal_eq : RCLike.re (LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ
      (defectTransverseBlock e T₀ - defectTransverseBlock e T_inf).toLinearMap) =
      trB T₀ - trB T_inf := by
    simp only [trB, toLinearMap_sub, map_sub]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg hτ₀.le (sq_nonneg _)),
    funext htel, hgoal_eq]
  exact tendsto_const_nhds.sub htr_lim

/-- **Trace summability identity for `defectSqrtVec` (ambient compression trace form).** -/
theorem hasSum_mul_norm_defectSqrtVec_sq_compression {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    HasSum
      (fun n ↦ τ * ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2)
      (RCLike.re (LinearMap.trace ℂ E
        (transverseProj e ∘L
          (T₀ - weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀) ∘L
          transverseProj e).toLinearMap)) := by
  have h := hasSum_mul_norm_defectSqrtVec_sq he hτ₀ hτ₁ hT₀
  rwa [← defectTransverseBlock_sub, trace_defectTransverseBlock_eq_trace_compression he] at h

/-- On a finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`,
the squared norms `‖defectSqrtVec e (T_n)‖ ^ 2` are summable. -/
theorem summable_norm_defectSqrtVec_sq {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    Summable (fun n ↦
      ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2) := by
  have h := (hasSum_mul_norm_defectSqrtVec_sq he hτ₀ hτ₁ hT₀).summable.mul_left τ⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ hτ₀.ne', one_mul] using h

/-- **Total transverse trace decrement formula.** On a finite-dimensional complex Hilbert space,
for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`,
`τ * ∑' n, ‖y_n‖ ^ 2 = re (trace (B_0 - B_∞))`. -/
theorem mul_tsum_norm_defectSqrtVec_sq {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    τ * (∑' n, ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2) =
      RCLike.re (LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ
        (defectTransverseBlock e T₀ -
          defectTransverseBlock e
            (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀)).toLinearMap) := by
  rw [← tsum_mul_left]
  exact (hasSum_mul_norm_defectSqrtVec_sq he hτ₀ hτ₁ hT₀).tsum_eq

/-- Complex-valued trace identity `((τ * ∑' n, ‖y_n‖ ^ 2 : ℝ) : ℂ) = trace (B_0 - B_∞)`. -/
theorem ofReal_mul_tsum_norm_defectSqrtVec_sq {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    ((τ * ∑' n,
        ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2 : ℝ) : ℂ) =
      LinearMap.trace ℂ ↥(ℂ ∙ e)ᗮ
        (defectTransverseBlock e T₀ -
          defectTransverseBlock e
            (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀)).toLinearMap := by
  rw [mul_tsum_norm_defectSqrtVec_sq he hτ₀ hτ₁ hT₀]
  set D := defectTransverseBlock e T₀ -
    defectTransverseBlock e (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀)
  have hW0 : 0 ≤ (τ : ℝ) • rankOne ℂ e e := smul_rankOne_self_nonneg e hτ₀.le
  have hW1 : (τ : ℝ) • rankOne ℂ e e ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  have hT_le : weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ≤ T₀ := by
    simpa using weightedResidualLimit_le_iter hW0 hW1 hT₀ 0
  have hD_pos : D.IsPositive := by
    have h0 : 0 ≤ D := by
      dsimp only [D]
      rw [← defectTransverseBlock_sub]
      exact defectTransverseBlock_nonneg e (sub_nonneg.mpr hT_le)
    exact nonneg_iff_isPositive.mp h0
  let b := stdOrthonormalBasis ℂ ↥(ℂ ∙ e)ᗮ
  rw [LinearMap.trace_eq_sum_inner D.toLinearMap b, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : ⟪D (b i), b i⟫_ℂ = ⟪b i, D (b i)⟫_ℂ := hD_pos.inner_left_eq_inner_right (b i) (b i)
  have hconj : starRingEnd ℂ ⟪b i, D (b i)⟫_ℂ = ⟪b i, D (b i)⟫_ℂ := by
    rw [inner_conj_symm, hsym]
  exact Complex.conj_eq_iff_re.mp hconj

/-- Along a finite-dimensional weighted residual iteration with `‖e‖ = 1`, `0 < τ`, `τ < 1`, and
`0 ≤ T₀`, the transverse square-root defect vectors `y_n = defectSqrtVec e (T_n)` converge to
`0`. -/
theorem tendsto_defectSqrtVec_zero {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    Tendsto
      (fun n ↦ defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n))
      atTop (𝓝 0) := by
  have hsq : Tendsto
      (fun n ↦ ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2)
      atTop (𝓝 0) :=
    (summable_norm_defectSqrtVec_sq he hτ₀ hτ₁ hT₀).tendsto_atTop_zero
  have hnorm : Tendsto
      (fun n ↦ ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_damped_conv_zero {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {u : ℕ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu_lim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ τ * ∑ k ∈ Finset.range n, (1 - τ) ^ (n - 1 - k) * u k) atTop (𝓝 0) := by
  set ρ : ℝ := 1 - τ
  have hρ₀ : 0 < ρ := by linarith
  have hρ₁ : ρ < 1 := by linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 2) hε2
  let M : ℝ := ∑ k ∈ Finset.range K, u k
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hu_nn k
  have hpow_lim : Tendsto (fun m : ℕ ↦ τ * M * ρ ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) hε2
  refine ⟨K + N₀, fun n hn ↦ ?_⟩
  set s := τ * ∑ k ∈ Finset.range n, ρ ^ (n - 1 - k) * u k
  have hs_nn : 0 ≤ s :=
    mul_nonneg hτ₀.le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hρ₀.le _) (hu_nn k))
  have hterm_le : ∀ k ∈ Finset.range n, ρ ^ (n - 1 - k) * u k ≤
      (if k < K then ρ ^ (n - K) * u k else 0) + ρ ^ (n - 1 - k) * (ε / 2) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    split_ifs with hkK
    · have h1 : ρ ^ (n - 1 - k) * u k ≤ ρ ^ (n - K) * u k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ₀.le hρ₁.le (by omega)) (hu_nn k)
      linarith [mul_nonneg (pow_nonneg hρ₀.le (n - 1 - k)) hε2.le]
    · push Not at hkK
      have hd := hK k hkK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn k)] at hd
      rw [zero_add]; exact mul_le_mul_of_nonneg_left hd.le (pow_nonneg hρ₀.le _)
  have hsum1 : ∑ k ∈ Finset.range n, (if k < K then ρ ^ (n - K) * u k else 0) =
      ρ ^ (n - K) * M := by
    rw [← Finset.sum_filter, show (Finset.range n).filter (· < K) = Finset.range K by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, ← Finset.mul_sum]
  have hgeom : τ * ∑ k ∈ Finset.range n, ρ ^ (n - 1 - k) ≤ 1 := by
    rw [Finset.sum_range_reflect, show τ = 1 - ρ by dsimp only [ρ]; ring, mul_comm,
      geom_sum_mul_neg ρ n]
    linarith [pow_nonneg hρ₀.le n]
  have hs_le : s ≤ τ * M * ρ ^ (n - K) + ε / 2 := by
    calc s ≤ τ * ∑ k ∈ Finset.range n,
            ((if k < K then ρ ^ (n - K) * u k else 0) + ρ ^ (n - 1 - k) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hτ₀.le
      _ = τ * (ρ ^ (n - K) * M) + (τ * ∑ k ∈ Finset.range n, ρ ^ (n - 1 - k)) * (ε / 2) := by
          rw [Finset.sum_add_distrib, hsum1, ← Finset.sum_mul, mul_add, mul_assoc]
      _ ≤ τ * M * ρ ^ (n - K) + 1 * (ε / 2) := by
          linarith [mul_le_mul_of_nonneg_right hgeom hε2.le]
      _ = τ * M * ρ ^ (n - K) + ε / 2 := by ring
  have hd := hN₀ (n - K) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (mul_nonneg hτ₀.le hM_nn) (pow_nonneg hρ₀.le _))] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]; linarith

/-- **Asymptotic vanishing of the defect diagonal entry.** On a finite-dimensional complex Hilbert
space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`, `defectDiagEntry e (T_n) → 0`. -/
theorem tendsto_defectDiagEntry_zero {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    Tendsto
      (fun n ↦ defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n))
      atTop (𝓝 0) := by
  have heq : (fun n ↦ defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)) =
      fun n ↦ (1 - τ) ^ n * defectDiagEntry e T₀ +
        τ * ∑ k ∈ Finset.range n,
          (1 - τ) ^ (n - 1 - k) *
            ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2 :=
    funext (defectDiagEntry_weightedResidualIter_eq_add_sum he hτ₁.le hT₀)
  rw [heq]
  have h1 : Tendsto (fun n : ℕ ↦ (1 - τ) ^ n * defectDiagEntry e T₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - τ) (by linarith) (by linarith)).mul
        tendsto_const_nhds
  have hy_sq : Tendsto
      (fun k ↦ ‖defectSqrtVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k)‖ ^ 2)
      atTop (𝓝 0) :=
    (summable_norm_defectSqrtVec_sq he hτ₀ hτ₁ hT₀).tendsto_atTop_zero
  have h2 := tendsto_damped_conv_zero hτ₀ hτ₁ (fun _ ↦ sq_nonneg _) hy_sq
  simpa only [add_zero] using h1.add h2

/-- Complex Rayleigh quotient form of diagonal vanishing: `⟪e, T_n e⟫_ℂ → 0`. -/
theorem tendsto_inner_weightedResidualIter_self_zero {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    Tendsto
      (fun n ↦ ⟪e, weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n e⟫_ℂ)
      atTop (𝓝 0) := by
  have hW1 : (τ : ℝ) • rankOne ℂ e e ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  have heq : (fun n ↦ ⟪e, weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n e⟫_ℂ) =
      fun n ↦ ((defectDiagEntry e
        (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) : ℝ) : ℂ) :=
    funext fun n ↦ (ofReal_defectDiagEntry e (weightedResidualIter_nonneg hW1 hT₀ n)).symm
  rw [heq]
  simpa only [Complex.ofReal_zero, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_defectDiagEntry_zero he hτ₀ hτ₁ hT₀)

/-- **Asymptotic vanishing of the defect coupling vector.** On a finite-dimensional complex Hilbert
space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`, `defectCouplingVec e (T_n) → 0`. -/
theorem tendsto_defectCouplingVec_zero {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    Tendsto
      (fun n ↦ defectCouplingVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n))
      atTop (𝓝 0) := by
  have hsq : Tendsto
      (fun n ↦ ‖defectCouplingVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (norm_defectCouplingVec_sq_le he hτ₀.le hτ₁.le hT₀)
      (by simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_defectDiagEntry_zero he hτ₀ hτ₁ hT₀))
  have hnorm : Tendsto
      (fun n ↦ ‖defectCouplingVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- On a finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`,
the limit operator `T_∞ = weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` annihilates the
defect vector `e`. -/
theorem weightedResidualLimit_apply_defect_eq_zero {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ e = 0 := by
  set W : E →L[ℂ] E := (τ : ℝ) • rankOne ℂ e e
  set T : ℕ → E →L[ℂ] E := weightedResidualIter W T₀
  have hW0 : 0 ≤ W := smul_rankOne_self_nonneg e hτ₀.le
  have hW1 : W ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  have hlim1 : Tendsto (fun n ↦ T n e) atTop (𝓝 (weightedResidualLimit W T₀ e)) :=
    tendsto_weightedResidualIter_pointwise hW0 hW1 hT₀ e
  have hsplit : (fun n ↦ T n e) = fun n ↦ ⟪e, T n e⟫_ℂ • e + defectCouplingVec e (T n) := by
    ext n; simp [defectCouplingVec_def]
  have hlim2 : Tendsto (fun n ↦ T n e) atTop (𝓝 0) := by
    rw [hsplit]
    simpa only [zero_smul, add_zero] using
      ((tendsto_inner_weightedResidualIter_self_zero he hτ₀ hτ₁ hT₀).smul_const e).add
        (tendsto_defectCouplingVec_zero he hτ₀ hτ₁ hT₀)
  exact tendsto_nhds_unique hlim1 hlim2

/-- On a finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`,
the range of `T_∞ = weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` is contained in
`(ℂ ∙ e)ᗮ`. -/
theorem range_weightedResidualLimit_le_orthogonal {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    LinearMap.range (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀).toLinearMap ≤
      (ℂ ∙ e)ᗮ := by
  set T_inf := weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀
  have hW0 : 0 ≤ (τ : ℝ) • rankOne ℂ e e := smul_rankOne_self_nonneg e hτ₀.le
  have hW1 : (τ : ℝ) • rankOne ℂ e e ≤ 1 := smul_rankOne_self_le_one he.le hτ₁.le
  have hpos : T_inf.IsPositive :=
    nonneg_iff_isPositive.mp (weightedResidualLimit_nonneg hW0 hW1 hT₀)
  have he0 : T_inf e = 0 := weightedResidualLimit_apply_defect_eq_zero he hτ₀ hτ₁ hT₀
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  change ⟪c • e, T_inf x⟫_ℂ = 0
  rw [inner_smul_left, ← hpos.inner_left_eq_inner_right e x, he0, inner_zero_left, mul_zero]

/-- **Asymptotic `2 × 2` block-matrix form of `T_∞`.** On a finite-dimensional complex Hilbert
space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`, conjugating
`T_∞ = weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀` by `(ℂ ∙ e).orthogonalDecomposition`
yields `blockOp 0 0 0 (defectTransverseBlock e T_∞)`. -/
theorem conj_orthogonalDecomposition_weightedResidualLimit {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp 0 0 0
        (defectTransverseBlock e (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀)) := by
  set T_inf := weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀
  have he0 : T_inf e = 0 := weightedResidualLimit_apply_defect_eq_zero he hτ₀ hτ₁ hT₀
  have hran := range_weightedResidualLimit_le_orthogonal he hτ₀ hτ₁ hT₀
  have hspan0 : ∀ u : ↥(ℂ ∙ e), T_inf u = 0 := by
    rintro ⟨u, hu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [he0]
  rw [conj_orthogonalDecomposition_eq_blockOp T_inf (ℂ ∙ e), blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, (defectTransverseBlock_def e T_inf).symm⟩
  · ext u; simp [hspan0 u]
  · rw [subspaceBlock12_eq_zero_iff]
    intro x _; exact hran ⟨x, rfl⟩
  · ext u; simp [hspan0 u]

end FiniteDimensionalDecoupling

/-! ### Section 4: Reducing Transverse Subspace Dynamics on General Hilbert Spaces -/

section ReducingTransverseDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma isReducing_span_of_isReducing_orthogonal (e : E) (S : E →L[ℂ] E)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (S : Module.End ℂ E)) :
    (ℂ ∙ e).IsReducing (S : Module.End ℂ E) := by
  rw [Submodule.isReducing_iff] at hRed ⊢
  have horth : (ℂ ∙ e)ᗮᗮ = ℂ ∙ e := Submodule.orthogonal_orthogonal (ℂ ∙ e)
  exact ⟨horth ▸ hRed.2, hRed.1⟩

section CompleteReducingTransverse

variable [CompleteSpace E]

private lemma conj_smul_rankOne_span {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
        ((c : ℝ) • rankOne ℂ e e) ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp ((c : ℝ) • (1 : ↥(ℂ ∙ e) →L[ℂ] ↥(ℂ ∙ e))) 0 0 0 := by
  rw [conj_orthogonalDecomposition_eq_blockOp ((c : ℝ) • rankOne ℂ e e) (ℂ ∙ e), blockOp_eq_iff]
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨u, hu⟩
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp only [subspaceBlock11_apply, smul_apply, rankOne_apply, one_apply_eq_self,
      Submodule.coe_smul_of_tower, Submodule.coe_orthogonalProjectionOnto_apply, inner_smul_right,
      hee, mul_one]
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.smul_of_tower_mem (ℂ ∙ e) c (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩))
  · ext v
    have h0 : ⟪e, (v : E)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e) v.1).mp v.2 e (Submodule.mem_span_singleton_self e)
    simp [h0]
  · ext ⟨u, hu⟩ : 1
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [subspaceBlock21_apply, zero_apply, smul_apply, rankOne_apply]
    exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (Submodule.smul_of_tower_mem (ℂ ∙ e) c (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
  · ext v
    have h0 : ⟪e, (v : E)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e) v.1).mp v.2 e (Submodule.mem_span_singleton_self e)
    simp [h0]

private lemma conj_compression_transverseProj {e : E} (he : ‖e‖ = 1) (S : E →L[ℂ] E) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
        (transverseProj e ∘L S ∘L transverseProj e) ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp 0 0 0 (defectTransverseBlock e S) := by
  rw [conj_orthogonalDecomposition_eq_blockOp (transverseProj e ∘L S ∘L transverseProj e) (ℂ ∙ e),
    blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨u, hu⟩; obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [transverseProj_self he]
  · ext v : 1
    rw [subspaceBlock12_apply, zero_apply, comp_apply, comp_apply]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (transverseProj_mem_orthogonal he _)
  · ext ⟨u, hu⟩; obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [transverseProj_self he]
  · ext v
    simp only [subspaceBlock22_apply, defectTransverseBlock_apply, comp_apply,
      Submodule.coe_orthogonalProjectionOnto_apply,
      transverseProj_eq_self_of_mem_orthogonal v.2, ← transverseProj_eq_starProjection he]
    exact transverseProj_eq_self_of_mem_orthogonal (transverseProj_mem_orthogonal he (S v))

private lemma conj_of_isReducing_orthogonal {e : E} {T₀ : E →L[ℂ] E} (he : ‖e‖ = 1)
    (hT₀ : 0 ≤ T₀) (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L T₀ ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp ((defectDiagEntry e T₀ : ℝ) • 1) 0 0 (defectTransverseBlock e T₀) := by
  have hRedSpan := isReducing_span_of_isReducing_orthogonal e T₀ hRed
  obtain ⟨h12, h21⟩ := (isReducing_iff_subspaceBlock_eq_zero T₀ (ℂ ∙ e)).mp hRedSpan
  have hinv : ∀ x ∈ ℂ ∙ e, T₀ x ∈ ℂ ∙ e :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hRedSpan.mem_invtSubmodule
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hinv e (Submodule.mem_span_singleton_self e))
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  have hμ_eq : μ = (defectDiagEntry e T₀ : ℂ) := by
    rw [← show ⟪e, T₀ e⟫_ℂ = μ by rw [← hμ, inner_smul_right, hee, mul_one],
      ofReal_defectDiagEntry e hT₀]
  have hT₀e : T₀ e = (defectDiagEntry e T₀ : ℝ) • e := by rw [← hμ, hμ_eq, Complex.coe_smul]
  rw [conj_orthogonalDecomposition_eq_blockOp T₀ (ℂ ∙ e), blockOp_eq_iff]
  refine ⟨?_, h12, h21, (defectTransverseBlock_def e T₀).symm⟩
  ext ⟨u, hu⟩
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  simp only [subspaceBlock11_apply, smul_apply, one_apply_eq_self, Submodule.coe_smul_of_tower,
    Submodule.coe_orthogonalProjectionOnto_apply]
  change (ℂ ∙ e).starProjection (T₀ (α • e)) = (defectDiagEntry e T₀ : ℝ) • (α • e)
  rw [map_smul, hT₀e, smul_comm α (defectDiagEntry e T₀ : ℝ) e]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.smul_of_tower_mem (ℂ ∙ e) _ (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩))

private lemma weightedResidualIter_smul_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {τ a : ℝ} (hτ : τ ≤ 1) (ha : 0 ≤ a) (n : ℕ) :
    weightedResidualIter ((τ : ℝ) • (1 : F →L[ℂ] F)) ((a : ℝ) • (1 : F →L[ℂ] F)) n =
      ((1 - τ) ^ n * a : ℝ) • (1 : F →L[ℂ] F) := by
  have hstep : ∀ {c : ℝ}, 0 ≤ c →
      weightedResidual ((τ : ℝ) • (1 : F →L[ℂ] F)) ((c : ℝ) • (1 : F →L[ℂ] F)) =
        ((1 - τ) * c : ℝ) • (1 : F →L[ℂ] F) := fun {c} hc ↦ by
    have h1 : (0 : F →L[ℂ] F) ≤ 1 := nonneg_iff_isPositive.mpr isPositive_one
    have hsqrt : CFC.sqrt ((c : ℝ) • (1 : F →L[ℂ] F)) = (Real.sqrt c : ℝ) • (1 : F →L[ℂ] F) := by
      rw [CFC.sqrt_eq_iff _ _ (smul_nonneg hc h1) (smul_nonneg (Real.sqrt_nonneg c) h1)]
      ext x; simp [smul_smul, Real.mul_self_sqrt hc]
    rw [weightedResidual_def, hsqrt]; ext x
    simp only [comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub]
    have hmul : Real.sqrt c * τ * Real.sqrt c = τ * c := by
      calc Real.sqrt c * τ * Real.sqrt c = τ * (Real.sqrt c * Real.sqrt c) := by ring
        _ = τ * c := by rw [Real.mul_self_sqrt hc]
    rw [smul_smul, smul_smul, smul_smul, Real.mul_self_sqrt hc, hmul, ← sub_smul]
    exact congrArg (· • x) (by ring)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weightedResidualIter_succ, ih,
      hstep (mul_nonneg (pow_nonneg (by linarith) n) ha), pow_succ', mul_assoc]

/-- **Block-diagonal form along the weighted residual iteration when `(ℂ ∙ e)ᗮ` reduces `T₀`.**
On any complete complex Hilbert space, if `‖e‖ = 1`, `τ ≤ 1`, `0 ≤ T₀`, and `(ℂ ∙ e)ᗮ` reduces
`T₀`, then `(ℂ ∙ e).orthogonalDecomposition` conjugates `T_n` to
`blockOp (((1 - τ) ^ n * defectDiagEntry e T₀ : ℝ) • 1) 0 0 (defectTransverseBlock e T₀)`. -/
theorem conj_orthogonalDecomposition_weightedResidualIter_of_isReducing
    {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E} (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) (n : ℕ) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
        weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp (((1 - τ) ^ n * defectDiagEntry e T₀ : ℝ) • 1) 0 0
        (defectTransverseBlock e T₀) := by
  have hW1 : (τ : ℝ) • rankOne ℂ e e ≤ 1 := smul_rankOne_self_le_one he.le hτ
  have hW₁_le : (τ : ℝ) • (1 : ↥(ℂ ∙ e) →L[ℂ] ↥(ℂ ∙ e)) ≤ 1 := by
    rw [ContinuousLinearMap.le_def,
      show (1 : ↥(ℂ ∙ e) →L[ℂ] ↥(ℂ ∙ e)) - (τ : ℝ) • 1 = (1 - τ : ℝ) • 1 by
        ext u; simp [sub_smul], ← nonneg_iff_isPositive]
    exact smul_nonneg (by linarith) (nonneg_iff_isPositive.mpr isPositive_one)
  have hW₂_le : (0 : ↥(ℂ ∙ e)ᗮ →L[ℂ] ↥(ℂ ∙ e)ᗮ) ≤ 1 := nonneg_iff_isPositive.mpr isPositive_one
  have ha₀ : 0 ≤ defectDiagEntry e T₀ := defectDiagEntry_nonneg e hT₀
  have hA₀ : 0 ≤ (defectDiagEntry e T₀ : ℝ) • (1 : ↥(ℂ ∙ e) →L[ℂ] ↥(ℂ ∙ e)) :=
    smul_nonneg ha₀ (nonneg_iff_isPositive.mpr isPositive_one)
  have hB₀ : 0 ≤ defectTransverseBlock e T₀ := defectTransverseBlock_nonneg e hT₀
  rw [← weightedResidualIter_conj (ℂ ∙ e).orthogonalDecomposition hW1 hT₀ n,
    conj_smul_rankOne_span he τ, conj_of_isReducing_orthogonal he hT₀ hRed,
    weightedResidualIter_blockOp_diag hW₁_le hW₂_le hA₀ hB₀ n,
    weightedResidualIter_smul_one hτ ha₀ n, weightedResidualIter_zero_left hB₀ n]

/-- If `(ℂ ∙ e)ᗮ` reduces `T₀`, `‖e‖ = 1`, `τ ≤ 1`, and `0 ≤ T₀`, then `(ℂ ∙ e)ᗮ` reduces every
iterate `weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n`. -/
theorem isReducing_orthogonal_weightedResidualIter {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) (n : ℕ) :
    (ℂ ∙ e)ᗮ.IsReducing
      (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n : Module.End ℂ E) := by
  have hspan : (ℂ ∙ e).IsReducing
      (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n : Module.End ℂ E) := by
    rw [isReducing_iff_subspaceBlock_eq_zero]
    have h := conj_orthogonalDecomposition_eq_blockOp
      (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) (ℂ ∙ e)
    rw [conj_orthogonalDecomposition_weightedResidualIter_of_isReducing he hτ hT₀ hRed n, eq_comm,
      blockOp_eq_iff] at h
    exact ⟨h.2.1, h.2.2.1⟩
  rw [Submodule.isReducing_iff] at hspan ⊢
  exact ⟨hspan.2, (Submodule.orthogonal_orthogonal (ℂ ∙ e)).symm ▸ hspan.1⟩

/-- **Explicit ambient operator formula when `(ℂ ∙ e)ᗮ` reduces `T₀`.** For `‖e‖ = 1`, `τ ≤ 1`,
`0 ≤ T₀`, and `(ℂ ∙ e)ᗮ` reducing `T₀`,
`T_n = ((1 - τ) ^ n * defectDiagEntry e T₀ : ℝ) • rankOne ℂ e e + Q T₀ Q` for every `n : ℕ`. -/
theorem weightedResidualIter_eq_of_isReducing {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ ≤ 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) (n : ℕ) :
    weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n =
      ((1 - τ) ^ n * defectDiagEntry e T₀ : ℝ) • rankOne ℂ e e +
        transverseProj e ∘L T₀ ∘L transverseProj e := by
  set U := (ℂ ∙ e).orthogonalDecomposition
  set c : ℝ := (1 - τ) ^ n * defectDiagEntry e T₀
  set RHS : E →L[ℂ] E := c • rankOne ℂ e e + transverseProj e ∘L T₀ ∘L transverseProj e
  have hconj_eq :
      (U : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
          weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n ∘L
          (U.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
        (U : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L RHS ∘L
          (U.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) := by
    rw [conj_orthogonalDecomposition_weightedResidualIter_of_isReducing he hτ hT₀ hRed n]
    dsimp only [RHS, c]
    rw [add_comp, comp_add, conj_smul_rankOne_span he _, conj_compression_transverseProj he T₀,
      ← blockOp_add]
    simp only [add_zero, zero_add]
  ext x; apply U.injective; simpa using congr($hconj_eq (U x))

/-- **Operator-norm convergence when `(ℂ ∙ e)ᗮ` reduces `T₀`.** On any complete complex Hilbert
space, if `‖e‖ = 1`, `0 < τ`, `τ < 1`, `0 ≤ T₀`, and `(ℂ ∙ e)ᗮ` reduces `T₀`, then `T_n` converges
in operator norm to `transverseProj e ∘L T₀ ∘L transverseProj e`. -/
theorem tendsto_weightedResidualIter_norm_of_isReducing {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) :
    Tendsto (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀) atTop
      (𝓝 (transverseProj e ∘L T₀ ∘L transverseProj e)) := by
  have heq : weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ =
      fun n ↦ ((1 - τ) ^ n * defectDiagEntry e T₀ : ℝ) • rankOne ℂ e e +
        transverseProj e ∘L T₀ ∘L transverseProj e :=
    funext (weightedResidualIter_eq_of_isReducing he hτ₁.le hT₀ hRed)
  rw [heq]
  have hcoef : Tendsto (fun n : ℕ ↦ (1 - τ) ^ n * defectDiagEntry e T₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - τ) (by linarith) (by linarith)).mul
        tendsto_const_nhds
  have hsmul : Tendsto
      (fun n : ℕ ↦ ((1 - τ) ^ n * defectDiagEntry e T₀ : ℝ) • rankOne ℂ e e) atTop (𝓝 0) := by
    simpa only [zero_smul] using hcoef.smul_const (rankOne ℂ e e)
  simpa only [zero_add] using hsmul.add tendsto_const_nhds

/-- When `(ℂ ∙ e)ᗮ` reduces `T₀`, `‖e‖ = 1`, `0 < τ`, `τ < 1`, and `0 ≤ T₀`, the limit operator
`T_∞` equals the transverse compression `transverseProj e ∘L T₀ ∘L transverseProj e`. -/
theorem weightedResidualLimit_eq_compression_of_isReducing {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ =
      transverseProj e ∘L T₀ ∘L transverseProj e :=
  (eq_weightedResidualLimit_of_tendsto_norm
    (tendsto_weightedResidualIter_norm_of_isReducing he hτ₀ hτ₁ hT₀ hRed)).symm

/-- **Block-diagonal form of `T_∞` when `(ℂ ∙ e)ᗮ` reduces `T₀`.** Conjugating `T_∞` by
`(ℂ ∙ e).orthogonalDecomposition` yields `blockOp 0 0 0 (defectTransverseBlock e T₀)`. -/
theorem conj_orthogonalDecomposition_weightedResidualLimit_of_isReducing
    {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E} (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E)) :
    ((ℂ ∙ e).orthogonalDecomposition : E →L[ℂ] WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ)) ∘L
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ∘L
        ((ℂ ∙ e).orthogonalDecomposition.symm : WithLp 2 (↥(ℂ ∙ e) × ↥(ℂ ∙ e)ᗮ) →L[ℂ] E) =
      blockOp 0 0 0 (defectTransverseBlock e T₀) := by
  rw [weightedResidualLimit_eq_compression_of_isReducing he hτ₀ hτ₁ hT₀ hRed,
    conj_compression_transverseProj he T₀]

/-- **Non-collapse criterion under reducing transverse block.** If `(ℂ ∙ e)ᗮ` reduces `T₀` and
`defectTransverseBlock e T₀ ≠ 0` (with `‖e‖ = 1`, `0 < τ`, `τ < 1`, `0 ≤ T₀`), then
`weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ≠ 0`. -/
theorem weightedResidualLimit_ne_zero_of_isReducing {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hT₀ : 0 ≤ T₀)
    (hRed : (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ E))
    (hB₀ : defectTransverseBlock e T₀ ≠ 0) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ≠ 0 := by
  intro h0
  have hconj := conj_orthogonalDecomposition_weightedResidualLimit_of_isReducing
    he hτ₀ hτ₁ hT₀ hRed
  simp only [h0, comp_zero, zero_comp, ← blockOp_zero, blockOp_eq_iff] at hconj
  exact hB₀ hconj.2.2.2.symm

end CompleteReducingTransverse

end ReducingTransverseDynamics

/-! ### Section 5: Stationary Points of the Weighted Recursion -/

section StationaryPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Four-way characterization of stationary positive operators.** On any complete complex Hilbert
space, for `0 < τ` and a positive operator `S` (`0 ≤ S`), the following are equivalent:
1. `weightedResidual ((τ : ℝ) • rankOne ℂ e e) S = S`;
2. `CFC.sqrt S e = 0`;
3. `S e = 0`;
4. `LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ`. -/
theorem weightedResidual_eq_self_tfae {e : E} {τ : ℝ} {S : E →L[ℂ] E}
    (hτ₀ : 0 < τ) (hS : 0 ≤ S) :
    [weightedResidual ((τ : ℝ) • rankOne ℂ e e) S = S,
     CFC.sqrt S e = 0,
     S e = 0,
     LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ].TFAE := by
  tfae_have 1 → 2 := fun hfix ↦ by
    have hsub := weightedResidual_smul_rankOne_eq_sub hS τ e
    rw [hfix, eq_comm, sub_eq_self, smul_eq_zero, rankOne_eq_zero] at hsub
    rcases hsub with h0 | ⟨hz | hz⟩
    · exact absurd h0 hτ₀.ne'
    · exact hz
    · exact hz
  tfae_have 2 → 3 := fun hsqrt ↦ by
    have hsq : CFC.sqrt S (CFC.sqrt S e) = S e := congr($(CFC.sqrt_mul_sqrt_self S hS) e)
    rw [← hsq, hsqrt, map_zero]
  tfae_have 3 → 4 := fun hSe ↦ by
    have hpos := nonneg_iff_isPositive.mp hS
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    change ⟪c • e, S x⟫_ℂ = 0
    rw [inner_smul_left, ← hpos.inner_left_eq_inner_right e x, hSe, inner_zero_left, mul_zero]
  tfae_have 4 → 2 := fun hran ↦ by
    have hSe_orth : S e ∈ (ℂ ∙ e)ᗮ := hran ⟨e, rfl⟩
    have h0 : ⟪e, S e⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ℂ ∙ e) (S e)).mp hSe_orth e (Submodule.mem_span_singleton_self e)
    have hsq : ‖CFC.sqrt S e‖ ^ 2 = 0 := by
      rw [← defectDiagEntry_eq_norm_cfcSqrt_sq e hS, defectDiagEntry_def, h0, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  tfae_have 2 → 1 := fun hsqrt ↦ by
    rw [weightedResidual_smul_rankOne_eq_sub hS, hsqrt, rankOne_eq_zero.mpr (Or.inl rfl),
      smul_zero, sub_zero]
  tfae_finish

/-- For `0 < τ` and `0 ≤ S`, `S` is a fixed point of `weightedResidual ((τ : ℝ) • rankOne ℂ e e)`
if and only if `LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ`. -/
theorem weightedResidual_eq_self_iff_range_le_orthogonal {e : E} {τ : ℝ} {S : E →L[ℂ] E}
    (hτ₀ : 0 < τ) (hS : 0 ≤ S) :
    weightedResidual ((τ : ℝ) • rankOne ℂ e e) S = S ↔
      LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ :=
  (weightedResidual_eq_self_tfae (e := e) hτ₀ hS).out 1 4

/-- Every positive operator `S` (`0 ≤ S`) whose range is contained in `(ℂ ∙ e)ᗮ` is a fixed point
of `weightedResidual ((τ : ℝ) • rankOne ℂ e e)` for every real weight `τ`. -/
theorem weightedResidual_eq_self_of_range_le_orthogonal {e : E} (τ : ℝ) {S : E →L[ℂ] E}
    (hS : 0 ≤ S) (hran : LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ) :
    weightedResidual ((τ : ℝ) • rankOne ℂ e e) S = S := by
  have h0 : ⟪e, S e⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (ℂ ∙ e) (S e)).mp (hran ⟨e, rfl⟩) e
      (Submodule.mem_span_singleton_self e)
  have hsq : ‖CFC.sqrt S e‖ ^ 2 = 0 := by
    rw [← defectDiagEntry_eq_norm_cfcSqrt_sq e hS, defectDiagEntry_def, h0, map_zero]
  have hsqrt : CFC.sqrt S e = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [weightedResidual_smul_rankOne_eq_sub hS, hsqrt, rankOne_eq_zero.mpr (Or.inl rfl),
    smul_zero, sub_zero]

/-- Every positive operator `S` (`0 ≤ S`) supported on `(ℂ ∙ e)ᗮ` remains stationary at every step
of `weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) S`. -/
theorem weightedResidualIter_eq_self_of_range_le_orthogonal {e : E} (τ : ℝ) {S : E →L[ℂ] E}
    (hS : 0 ≤ S) (hran : LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ) (n : ℕ) :
    weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) S n = S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedResidualIter_succ, ih, weightedResidual_eq_self_of_range_le_orthogonal τ hS hran]

/-- Every positive operator `S` (`0 ≤ S`) supported on `(ℂ ∙ e)ᗮ` has `weightedResidualLimit` equal
to `S` itself. -/
theorem weightedResidualLimit_eq_self_of_range_le_orthogonal {e : E} (τ : ℝ) {S : E →L[ℂ] E}
    (hS : 0 ≤ S) (hran : LinearMap.range S.toLinearMap ≤ (ℂ ∙ e)ᗮ) :
    weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) S = S := by
  refine (eq_weightedResidualLimit_of_tendsto_norm ?_).symm
  have heq : weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) S = fun _ ↦ S :=
    funext (weightedResidualIter_eq_self_of_range_le_orthogonal τ hS hran)
  rw [heq]
  exact tendsto_const_nhds

end StationaryPoints

section FiniteDimensionalStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- **Stationarity of the weighted residual limit `T_∞`.** On a finite-dimensional complex Hilbert
space, for `‖e‖ = 1`, `0 ≤ τ`, `τ ≤ 1`, and `0 ≤ T₀`, operator-norm convergence `T_n → T_∞` and
continuity of `CFC.sqrt` on the positive cone imply
`weightedResidual ((τ : ℝ) • rankOne ℂ e e) T_∞ = T_∞`. -/
theorem weightedResidual_weightedResidualLimit_eq_self {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hT₀ : 0 ≤ T₀) :
    weightedResidual ((τ : ℝ) • rankOne ℂ e e)
        (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀) =
      weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ := by
  set W : E →L[ℂ] E := (τ : ℝ) • rankOne ℂ e e
  set T : ℕ → E →L[ℂ] E := weightedResidualIter W T₀
  set T_inf : E →L[ℂ] E := weightedResidualLimit W T₀
  have hW0 : 0 ≤ W := smul_rankOne_self_nonneg e hτ₀
  have hW1 : W ≤ 1 := smul_rankOne_self_le_one he.le hτ₁
  have hT_lim : Tendsto T atTop (𝓝 T_inf) := tendsto_weightedResidualIter_norm hW0 hW1 hT₀
  have hT_nn : ∀ n, T n ∈ {S : E →L[ℂ] E | 0 ≤ S} := weightedResidualIter_nonneg hW1 hT₀
  have hT_inf_nn : T_inf ∈ {S : E →L[ℂ] E | 0 ≤ S} := weightedResidualLimit_nonneg hW0 hW1 hT₀
  have hsqrt_lim : Tendsto (fun n ↦ CFC.sqrt (T n)) atTop (𝓝 (CFC.sqrt T_inf)) :=
    (CFC.continuousOn_sqrt.continuousWithinAt hT_inf_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT_lim
        (Eventually.of_forall hT_nn))
  have hphi_cont : Continuous (fun A : E →L[ℂ] E ↦ A ∘L (1 - W) ∘L A) := by fun_prop
  have hlim_rhs : Tendsto (fun n ↦ weightedResidual W (T n)) atTop
      (𝓝 (weightedResidual W T_inf)) := by
    have heq : (fun n ↦ weightedResidual W (T n)) =
        (fun A : E →L[ℂ] E ↦ A ∘L (1 - W) ∘L A) ∘ (fun n ↦ CFC.sqrt (T n)) :=
      funext fun n ↦ weightedResidual_def W (T n)
    rw [heq]
    exact (hphi_cont.tendsto (CFC.sqrt T_inf)).comp hsqrt_lim
  have hlim_lhs : Tendsto (fun n ↦ weightedResidual W (T n)) atTop (𝓝 T_inf) := by
    have heq : (fun n ↦ weightedResidual W (T n)) = fun n ↦ T (n + 1) := rfl
    rw [heq]
    exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hT_lim
  exact tendsto_nhds_unique hlim_rhs hlim_lhs

end FiniteDimensionalStationarity

/-! ### Section 6: Concrete Non-Vacuity Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 3)` for the reducing non-collapsing regime and
higher-dimensional stationary cone: for `e = e₀`, `τ = 1 / 2`, and `T₀ = 1`, `(ℂ ∙ e)ᗮ` reduces
`T₀`, `defectTransverseBlock e T₀ ≠ 0`, `T_∞ ≠ 0`, and `T_∞` is a nonzero stationary point
supported on `(ℂ ∙ e)ᗮ`. -/
theorem exists_reducing_weightedResidualLimit_ne_zero_finThree :
    ∃ (e : EuclideanSpace ℂ (Fin 3)) (τ : ℝ)
      (T₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      ‖e‖ = 1 ∧ 0 < τ ∧ τ < 1 ∧ 0 ≤ T₀ ∧
        (ℂ ∙ e)ᗮ.IsReducing (T₀ : Module.End ℂ (EuclideanSpace ℂ (Fin 3))) ∧
        defectTransverseBlock e T₀ ≠ 0 ∧
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ≠ 0 ∧
        weightedResidual ((τ : ℝ) • rankOne ℂ e e)
            (weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀) =
          weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ := by
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h1_nn : (0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ≤ 1 :=
    nonneg_iff_isPositive.mpr isPositive_one
  have hRed : (ℂ ∙ e0)ᗮ.IsReducing
      ((1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
        Module.End ℂ (EuclideanSpace ℂ (Fin 3))) := by
    rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
      Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    exact ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  have he1_orth : e1 ∈ (ℂ ∙ e0)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [e0, e1, inner_smul_left, EuclideanSpace.inner_single_left]
  have hB0 : defectTransverseBlock e0
      (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ≠ 0 := fun h0 ↦ by
    have heval := congrArg Subtype.val (congr($h0 ⟨e1, he1_orth⟩))
    simp only [defectTransverseBlock_apply, one_apply_eq_self, zero_apply, Submodule.coe_zero,
      Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr he1_orth] at heval
    have hnorm0 : ‖e1‖ = 0 := by rw [heval, norm_zero]
    have hnorm1 : ‖e1‖ = 1 := by simp [e1]
    linarith
  refine ⟨e0, 1 / 2, 1, he0, by norm_num, by norm_num, h1_nn, hRed, hB0,
    weightedResidualLimit_ne_zero_of_isReducing he0 (by norm_num) (by norm_num) h1_nn hRed hB0,
    weightedResidual_weightedResidualLimit_eq_self he0 (by norm_num) (by norm_num) h1_nn⟩

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for coupled non-reducing asymptotic block
decoupling: there exist `‖e‖ = 1`, `τ = 1 / 2`, and `0 ≤ T₀` with `defectCouplingVec e T₀ ≠ 0`
such that both `defectDiagEntry e (T_n)` and `defectCouplingVec e (T_n)` converge to `0` while
`T_∞ e = 0`. -/
theorem exists_coupled_blockDecoupling_finTwo :
    ∃ (e : EuclideanSpace ℂ (Fin 2)) (τ : ℝ)
      (T₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖e‖ = 1 ∧ 0 < τ ∧ τ < 1 ∧ 0 ≤ T₀ ∧
        defectCouplingVec e T₀ ≠ 0 ∧
        Tendsto (fun n ↦ defectDiagEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n))
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ defectCouplingVec e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n))
          atTop (𝓝 0) ∧
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ e = 0 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e0 + e1
  let T₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ v v
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have hve0 : ⟪v, e0⟫_ℂ = 1 := by rw [inner_add_left, he00, he10, add_zero]
  have he0v : ⟪e0, v⟫_ℂ = 1 := by rw [inner_add_right, he00, he01, add_zero]
  have hT₀_nn : 0 ≤ T₀ := rankOne_self_nonneg v
  have hcoupl_ne : defectCouplingVec e0 T₀ ≠ 0 := by
    have hcalc : defectCouplingVec e0 T₀ = e1 := by
      rw [defectCouplingVec_def, transverseProj_apply]
      simp only [T₀, rankOne_apply, hve0, one_smul, he0v]; simp [v]
    rw [hcalc]; intro h0
    have hnorm0 : ‖e1‖ = 0 := by rw [h0, norm_zero]
    have hnorm1 : ‖e1‖ = 1 := by simp [e1]
    linarith
  exact ⟨e0, 1 / 2, T₀, he0, by norm_num, by norm_num, hT₀_nn, hcoupl_ne,
    tendsto_defectDiagEntry_zero he0 (by norm_num) (by norm_num) hT₀_nn,
    tendsto_defectCouplingVec_zero he0 (by norm_num) (by norm_num) hT₀_nn,
    weightedResidualLimit_apply_defect_eq_zero he0 (by norm_num) (by norm_num) hT₀_nn⟩

end BenchmarkWitnesses

end Papers.arxiv_2603_15291
