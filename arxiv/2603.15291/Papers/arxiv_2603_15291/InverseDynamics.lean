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

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Papers.arxiv_2603_15291.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Additive Inverse Dynamics, Quadratic Trace Blow-Up, and Eigenvalue Decay

This module formalizes the dual additive inverse recursion for strictly positive initial operators,
operator antitonicity of the inverse square root on strictly positive Hilbert-space operators,
linear and quadratic blow-up lower bounds for the inverse matrix entry and inverse trace, and the
resulting quantitative `O(n⁻²)` decay bound on the smallest eigenvalue along weighted residual
dynamics from Section 3 of James Tian, *Classification in Active Dimension 2 for Weighted Residual
Dynamics*, `arXiv:2603.15291v1`.

When `T₀ : E →L[ℂ] E` is strictly positive, `‖e‖ = 1`, and `τ ∈ (0, 1)` (with `ρ = 1 - τ`), every
weighted residual iterate `T_n = weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n` remains
strictly positive and its operator inverse evolves by an exact rank-one increment:
`Ring.inverse (T_{n+1}) = Ring.inverse (T_n) + (τ / ρ) • rankOne ℂ (invSqrt T_n e) (invSqrt T_n e)`.
Evaluating the diagonal coefficient `β_n = invQuadEntry e (T_n)` and, in finite dimension, the
inverse trace `s_n = invTrace (T_n)` yields linear growth of `β_n`, quadratic growth of `s_n`, and
quantitative singularity `minEigenvalue (T_n) ≤ dim E / s_n ≤ C / n²` for `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2603_15291.minEigenvalue`, `Papers.arxiv_2603_15291.minEigenvalue_def`,
  `Papers.arxiv_2603_15291.minEigenvalue_mem_spectrum`,
  `Papers.arxiv_2603_15291.smul_one_le_iff_le_minEigenvalue`,
  `Papers.arxiv_2603_15291.minEigenvalue_smul_one_le`,
  `Papers.arxiv_2603_15291.minEigenvalue_eq_inf'_eigenvalues`,
  `Papers.arxiv_2603_15291.minEigenvalue_mul_norm_sq_le`,
  `Papers.arxiv_2603_15291.minEigenvalue_pos_of_isStrictlyPositive`,
  `Papers.arxiv_2603_15291.opNorm_pos_of_isStrictlyPositive`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_ringInverse`,
  `Papers.arxiv_2603_15291.opNorm_ringInverse_eq_inv_minEigenvalue`,
  `Papers.arxiv_2603_15291.re_trace_le_finrank_mul_opNorm`: smallest spectral value
  `sInf (spectrum ℝ T)` and its finite-dimensional eigenvalue, quadratic-form, inverse-norm, and
  trace inequalities.
* `Papers.arxiv_2603_15291.cfcSqrt_ringInverse_eq_invSqrt`,
  `Papers.arxiv_2603_15291.ringInverse_le_ringInverse_of_le`,
  `Papers.arxiv_2603_15291.invSqrt_le_invSqrt_of_le`,
  `Papers.arxiv_2603_15291.inv_sqrt_opNorm_smul_one_le_invSqrt`,
  `Papers.arxiv_2603_15291.rpow_neg_half_opNorm_smul_one_le_invSqrt`: operator antitonicity of
  `Ring.inverse` and `invSqrt` on strictly positive operators and norm-based scalar lower bounds.
* `Papers.arxiv_2603_15291.invQuadEntry`,
  `Papers.arxiv_2603_15291.invQuadEntry_eq_norm_invSqrt_sq`,
  `Papers.arxiv_2603_15291.ofReal_invQuadEntry`, `Papers.arxiv_2603_15291.invTrace`,
  `Papers.arxiv_2603_15291.ofReal_invTrace`, `Papers.arxiv_2603_15291.invTrace_pos`,
  `Papers.arxiv_2603_15291.finrank_div_opNorm_le_invTrace`,
  `Papers.arxiv_2603_15291.minEigenvalue_le_finrank_div_invTrace`: the inverse quadratic entry
  `β(S) = re ⟪e, S⁻¹ e⟫` and inverse trace `s(S) = re (tr (S⁻¹))`.
* `Papers.arxiv_2603_15291.isStrictlyPositive_weightedResidual_smul_rankOne`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_weightedResidualIter`,
  `Papers.arxiv_2603_15291.ringInverse_weightedResidual_smul_rankOne`,
  `Papers.arxiv_2603_15291.ringInverse_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.invQuadEntry_weightedResidualIter_succ_sub`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_succ_sub`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_eq_add_sum`,
  `Papers.arxiv_2603_15291.invQuadEntry_weightedResidualIter_ge`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_ge`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_pos`,
  `Papers.arxiv_2603_15291.minEigenvalue_weightedResidualIter_le_finrank_div_invTrace`,
  `Papers.arxiv_2603_15291.minEigenvalueDecayConst`,
  `Papers.arxiv_2603_15291.minEigenvalue_weightedResidualIter_le_decayConst_div_sq`,
  `Papers.arxiv_2603_15291.exists_const_minEigenvalue_weightedResidualIter_le`: strict positivity,
  additive rank-one inverse recursion, linear/quadratic blow-up, and `O(n⁻²)` smallest-eigenvalue
  decay along `weightedResidualIter` (plus `rankOne ℂ u_E u_E` normalization wrappers and concrete
  two-dimensional witnesses `Papers.arxiv_2603_15291.witness_inverseDynamics_step_finTwo` and
  `Papers.arxiv_2603_15291.exists_coupled_inverseDynamics_finTwo`).

## Source correspondence

Corresponds to `arXiv:2603.15291v1` (`wr-limit.tex`):
* `\label{prop:3-4}` (lines 831–928), referencing `\label{eq:3-1}`–`\label{eq:3-3}` (lines 639–651):
  `Papers.arxiv_2603_15291.minEigenvalue`,
  `Papers.arxiv_2603_15291.minEigenvalue_eq_inf'_eigenvalues`,
  `Papers.arxiv_2603_15291.opNorm_ringInverse_eq_inv_minEigenvalue`,
  `Papers.arxiv_2603_15291.re_trace_le_finrank_mul_opNorm`,
  `Papers.arxiv_2603_15291.invSqrt_le_invSqrt_of_le`,
  `Papers.arxiv_2603_15291.rpow_neg_half_opNorm_smul_one_le_invSqrt`,
  `Papers.arxiv_2603_15291.invQuadEntry`,
  `Papers.arxiv_2603_15291.invTrace`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_weightedResidualIter`,
  `Papers.arxiv_2603_15291.ringInverse_weightedResidual_smul_rankOne`,
  `Papers.arxiv_2603_15291.ringInverse_weightedResidualIter_succ`,
  `Papers.arxiv_2603_15291.invQuadEntry_weightedResidualIter_succ_sub`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_succ_sub`,
  `Papers.arxiv_2603_15291.invQuadEntry_weightedResidualIter_ge`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_ge`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_pos`,
  `Papers.arxiv_2603_15291.minEigenvalue_weightedResidualIter_le_finrank_div_invTrace`,
  `Papers.arxiv_2603_15291.minEigenvalueDecayConst`,
  `Papers.arxiv_2603_15291.minEigenvalue_weightedResidualIter_le_decayConst_div_sq`,
  `Papers.arxiv_2603_15291.exists_const_minEigenvalue_weightedResidualIter_le`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_weightedResidualIter_rankOne`,
  `Papers.arxiv_2603_15291.ringInverse_weightedResidualIter_rankOne_succ`,
  `Papers.arxiv_2603_15291.invTrace_weightedResidualIter_rankOne_ge`,
  `Papers.arxiv_2603_15291.exists_const_minEigenvalue_weightedResidualIter_rankOne_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15291

open InnerProductSpace Module
open ContinuousLinearMap Submodule
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Smallest Spectral Value `minEigenvalue`, Inverse Norm, and Trace Bounds -/

section MinEigenvalueDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The smallest spectral value `λ_min(T) = sInf (spectrum ℝ T)` of a bounded operator
`T : E →L[ℂ] E` on a complex inner product space. When `E` is nontrivial and complete and `T` is
self-adjoint, `minEigenvalue T` belongs to `spectrum ℝ T` and coincides with the minimum eigenvalue
of `T` in finite dimension. -/
noncomputable def minEigenvalue (T : E →L[ℂ] E) : ℝ :=
  sInf (spectrum ℝ T)

/-- Unfolds `Papers.arxiv_2603_15291.minEigenvalue`. -/
theorem minEigenvalue_def (T : E →L[ℂ] E) :
    minEigenvalue T = sInf (spectrum ℝ T) := rfl

end MinEigenvalueDefs

section MinEigenvalueHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On a nontrivial complex Hilbert space, `minEigenvalue T` belongs to the real spectrum of any
self-adjoint bounded operator `T`. -/
theorem minEigenvalue_mem_spectrum [Nontrivial E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    minEigenvalue T ∈ spectrum ℝ T :=
  (ContinuousFunctionalCalculus.isCompact_spectrum T).sInf_mem
    (ContinuousFunctionalCalculus.spectrum_nonempty T hT)

/-- On a nontrivial complex Hilbert space, a self-adjoint operator `T` satisfies `a • 1 ≤ T` in the
Loewner order if and only if `a ≤ minEigenvalue T`. -/
theorem smul_one_le_iff_le_minEigenvalue [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) {a : ℝ} :
    a • (1 : E →L[ℂ] E) ≤ T ↔ a ≤ minEigenvalue T := by
  rw [smul_one_le_iff_spectrum_subset_Ici hT]
  refine ⟨fun h ↦ h (minEigenvalue_mem_spectrum hT), fun h t ht ↦ ?_⟩
  exact h.trans (csInf_le (ContinuousFunctionalCalculus.isCompact_spectrum T).bddBelow ht)

/-- Every self-adjoint operator `T` on a nontrivial complex Hilbert space satisfies the tight
scalar lower Loewner bound `(minEigenvalue T) • 1 ≤ T`. -/
theorem minEigenvalue_smul_one_le [Nontrivial E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    (minEigenvalue T) • (1 : E →L[ℂ] E) ≤ T :=
  (smul_one_le_iff_le_minEigenvalue hT).mpr le_rfl

/-- Lower Rayleigh--Ritz quadratic-form inequality `minEigenvalue T * ‖x‖ ^ 2 ≤ re ⟪x, T x⟫_ℂ` for
a self-adjoint bounded operator `T` on a nontrivial complex Hilbert space. -/
theorem minEigenvalue_mul_norm_sq_le [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) (x : E) :
    minEigenvalue T * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  rw [inner_re_symm]
  exact (lowerFormBoundOn_iff T ⊤ (minEigenvalue T)).mp
    ((smul_one_le_iff_lowerFormBoundOn hT).mp (minEigenvalue_smul_one_le hT)) x Submodule.mem_top

/-- On a nontrivial complex Hilbert space, `minEigenvalue T` is strictly positive whenever `T` is
strictly positive. -/
theorem minEigenvalue_pos_of_isStrictlyPositive [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsStrictlyPositive T) :
    0 < minEigenvalue T :=
  (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos T hT.nonneg.isSelfAdjoint).mp hT
    (minEigenvalue T) (minEigenvalue_mem_spectrum hT.nonneg.isSelfAdjoint)

/-- Every strictly positive operator on a nontrivial complex Hilbert space has strictly positive
operator norm. -/
theorem opNorm_pos_of_isStrictlyPositive [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsStrictlyPositive T) :
    0 < ‖T‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hpos := minEigenvalue_pos_of_isStrictlyPositive hT
  have hm0 : minEigenvalue T = 0 := by
    rw [h0, minEigenvalue_def, spectrum.zero_eq (𝕜 := ℝ), csInf_singleton]
  linarith

/-- The operator inverse `Ring.inverse T` of a strictly positive bounded operator `T` on a complex
Hilbert space is strictly positive. -/
theorem isStrictlyPositive_ringInverse {T : E →L[ℂ] E} (hT : IsStrictlyPositive T) :
    IsStrictlyPositive (Ring.inverse T) := by
  have hsa : IsSelfAdjoint T := hT.nonneg.isSelfAdjoint
  have hcfc : cfc (fun x : ℝ ↦ x⁻¹) T = Ring.inverse T :=
    cfc_ringInverse_id T hT.isUnit hsa
  have hnn : 0 ≤ Ring.inverse T := by
    rw [← hcfc]
    exact cfc_nonneg fun x hx ↦ inv_nonneg.mpr
      ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos T hsa).mp hT x hx).le
  have hunit : IsUnit (Ring.inverse T) := by
    rw [Ring.inverse_of_isUnit hT.isUnit]
    exact Units.isUnit _
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnn, hunit⟩

/-- On a nontrivial complex Hilbert space, the operator norm of `Ring.inverse T` for a strictly
positive operator `T` equals `(minEigenvalue T)⁻¹`. -/
theorem opNorm_ringInverse_eq_inv_minEigenvalue [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsStrictlyPositive T) :
    ‖Ring.inverse T‖ = (minEigenvalue T)⁻¹ := by
  have hsa : IsSelfAdjoint T := hT.nonneg.isSelfAdjoint
  have hm_pos : 0 < minEigenvalue T := minEigenvalue_pos_of_isStrictlyPositive hT
  have hsp_pos : ∀ x ∈ spectrum ℝ T, 0 < x :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos T hsa).mp hT
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ T) :=
    continuousOn_id.inv₀ fun x hx ↦ (hsp_pos x hx).ne'
  have hcfc : cfc (fun x : ℝ ↦ x⁻¹) T = Ring.inverse T :=
    cfc_ringInverse_id T hT.isUnit hsa
  have hinv_sp : IsStrictlyPositive (Ring.inverse T) := isStrictlyPositive_ringInverse hT
  refine le_antisymm ?_ ?_
  · rw [opNorm_le_iff_le_smul_one_of_nonneg hinv_sp.nonneg (inv_nonneg.mpr hm_pos.le), ← hcfc,
      ← Algebra.algebraMap_eq_smul_one, ← cfc_const (R := ℝ) (minEigenvalue T)⁻¹ T hsa,
      cfc_le_iff (f := fun x : ℝ ↦ x⁻¹) (g := fun _ ↦ (minEigenvalue T)⁻¹) (a := T)
        hcont continuousOn_const hsa]
    intro x hx
    exact inv_anti₀ hm_pos
      (csInf_le (ContinuousFunctionalCalculus.isCompact_spectrum T).bddBelow hx)
  · have hle_norm : Ring.inverse T ≤ ‖Ring.inverse T‖ • (1 : E →L[ℂ] E) :=
      (opNorm_le_iff_le_smul_one_of_nonneg hinv_sp.nonneg (norm_nonneg _)).mp le_rfl
    have hmem : (minEigenvalue T)⁻¹ ∈ spectrum ℝ (Ring.inverse T) := by
      rw [← hcfc, cfc_map_spectrum (fun x : ℝ ↦ x⁻¹) T hsa hcont]
      exact ⟨minEigenvalue T, minEigenvalue_mem_spectrum hsa, rfl⟩
    exact (le_smul_one_iff_spectrum_subset_Iic hinv_sp.nonneg.isSelfAdjoint).mp hle_norm hmem

end MinEigenvalueHilbert

section MinEigenvalueFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- On a finite-dimensional complex Hilbert space of positive dimension `d`, `minEigenvalue T`
equals the minimum eigenvalue `Finset.univ.inf'` of a self-adjoint operator `T`. -/
theorem minEigenvalue_eq_inf'_eigenvalues {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {d : ℕ} (hn : finrank ℂ E = d) (hd : 0 < d) :
    minEigenvalue T =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (hT.isSymmetric.eigenvalues hn) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (hn ▸ hd)
  refine le_antisymm ?_ ?_
  · rw [← smul_one_le_iff_le_inf'_eigenvalues hT hn hd]
    exact minEigenvalue_smul_one_le hT
  · rw [← smul_one_le_iff_le_minEigenvalue hT, smul_one_le_iff_le_inf'_eigenvalues hT hn hd]

/-- On a finite-dimensional complex Hilbert space, the real part of the trace of any positive
operator `A` is bounded above by `(finrank ℂ E : ℝ) * ‖A‖`. -/
theorem re_trace_le_finrank_mul_opNorm {A : E →L[ℂ] E} (hA : 0 ≤ A) :
    RCLike.re (LinearMap.trace ℂ E A.toLinearMap) ≤ (finrank ℂ E : ℝ) * ‖A‖ := by
  have hsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hle : A ≤ ‖A‖ • (1 : E →L[ℂ] E) :=
    (opNorm_le_iff_le_smul_one_of_nonneg hA (norm_nonneg A)).mp le_rfl
  have heig : ∀ i : Fin (finrank ℂ E), hsa.isSymmetric.eigenvalues rfl i ≤ ‖A‖ :=
    (le_smul_one_iff_forall_eigenvalues_le hsa rfl).mp hle
  rw [trace_toLinearMap_eq_sum_eigenvalues hsa rfl, map_sum]
  simp only [RCLike.ofReal_re]
  calc ∑ i : Fin (finrank ℂ E), hsa.isSymmetric.eigenvalues rfl i
      ≤ ∑ _i : Fin (finrank ℂ E), ‖A‖ := Finset.sum_le_sum fun i _ ↦ heig i
    _ = (finrank ℂ E : ℝ) * ‖A‖ := by simp

end MinEigenvalueFiniteDimensional

/-! ### Section 2: Operator Antitonicity of `invSqrt` on Strictly Positive Operators -/

section InvSqrtAntitone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For any strictly positive bounded operator `S` on a complex Hilbert space, the positive square
root of `Ring.inverse S` coincides with `invSqrt S`. -/
theorem cfcSqrt_ringInverse_eq_invSqrt {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    CFC.sqrt (Ring.inverse S) = invSqrt S :=
  ((eq_cfcSqrt_iff (isStrictlyPositive_ringInverse hS).nonneg).mpr
    ⟨invSqrt_nonneg S, invSqrt_comp_invSqrt_eq_inv hS⟩).symm

/-- Operator antitonicity of `Ring.inverse` on strictly positive operators: if `A` is strictly
positive and `A ≤ B` in the Loewner order, then `Ring.inverse B ≤ Ring.inverse A`. -/
theorem ringInverse_le_ringInverse_of_le {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hAB : A ≤ B) :
    Ring.inverse B ≤ Ring.inverse A :=
  CStarAlgebra.ringInverse_le_ringInverse hAB hA

/-- **Operator antitonicity of `invSqrt` on strictly positive operators.** On a complex Hilbert
space, if `A` is strictly positive and `A ≤ B` in the Loewner order, then
`invSqrt B ≤ invSqrt A`. -/
theorem invSqrt_le_invSqrt_of_le {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hAB : A ≤ B) :
    invSqrt B ≤ invSqrt A := by
  have hB : IsStrictlyPositive B := IsStrictlyPositive.of_le hA hAB
  rw [← cfcSqrt_ringInverse_eq_invSqrt hB, ← cfcSqrt_ringInverse_eq_invSqrt hA]
  exact CFC.sqrt_le_sqrt _ _ (ringInverse_le_ringInverse_of_le hA hAB)

/-- Every strictly positive operator `T₀` satisfies `(Real.sqrt ‖T₀‖)⁻¹ • 1 ≤ invSqrt T₀`. -/
theorem inv_sqrt_opNorm_smul_one_le_invSqrt {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀) :
    (Real.sqrt ‖T₀‖)⁻¹ • (1 : E →L[ℂ] E) ≤ invSqrt T₀ :=
  inv_sqrt_smul_one_le_invSqrt hT₀
    ((opNorm_le_iff_le_smul_one_of_nonneg hT₀.nonneg (norm_nonneg T₀)).mp le_rfl)

/-- Every strictly positive operator `T₀` satisfies `(‖T₀‖ ^ (-(1 / 2 : ℝ))) • 1 ≤ invSqrt T₀`. -/
theorem rpow_neg_half_opNorm_smul_one_le_invSqrt {T₀ : E →L[ℂ] E} (hT₀ : IsStrictlyPositive T₀) :
    (‖T₀‖ ^ (-(1 / 2 : ℝ)) : ℝ) • (1 : E →L[ℂ] E) ≤ invSqrt T₀ := by
  rw [Real.rpow_neg (norm_nonneg T₀), ← Real.sqrt_eq_rpow]
  exact inv_sqrt_opNorm_smul_one_le_invSqrt hT₀

end InvSqrtAntitone

/-! ### Section 3: Inverse Quadratic Entry `invQuadEntry` and Inverse Trace `invTrace` -/

section InvQuantitiesDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The **inverse quadratic-form entry** `β(S) = re ⟪e, S⁻¹ e⟫_ℂ` of `S : E →L[ℂ] E` along a
vector `e : E`, defined via `Ring.inverse S`. When `S` is strictly positive on a complete Hilbert
space, `⟪e, Ring.inverse S e⟫_ℂ` is real and nonnegative, with
`invQuadEntry e S = ‖invSqrt S e‖ ^ 2`. -/
noncomputable def invQuadEntry (e : E) (S : E →L[ℂ] E) : ℝ :=
  RCLike.re ⟪e, Ring.inverse S e⟫_ℂ

/-- Unfolds `Papers.arxiv_2603_15291.invQuadEntry`. -/
theorem invQuadEntry_def (e : E) (S : E →L[ℂ] E) :
    invQuadEntry e S = RCLike.re ⟪e, Ring.inverse S e⟫_ℂ := rfl

@[simp, grind =]
theorem invQuadEntry_zero_left (S : E →L[ℂ] E) : invQuadEntry (0 : E) S = 0 := by
  simp [invQuadEntry]

@[simp, grind =]
theorem invQuadEntry_zero_right (e : E) : invQuadEntry e (0 : E →L[ℂ] E) = 0 := by
  simp [invQuadEntry]

/-- Along a unit vector `e`, `invQuadEntry e 1 = 1`. -/
theorem invQuadEntry_one {e : E} (he : ‖e‖ = 1) : invQuadEntry e (1 : E →L[ℂ] E) = 1 := by
  simp [invQuadEntry, inner_self_eq_norm_sq_to_K, he]

/-- The **inverse trace** `s(S) = re (tr (S⁻¹))` of a bounded operator `S : E →L[ℂ] E`, defined as
the real part of `LinearMap.trace ℂ E (Ring.inverse S).toLinearMap`. -/
noncomputable def invTrace (S : E →L[ℂ] E) : ℝ :=
  RCLike.re (LinearMap.trace ℂ E (Ring.inverse S).toLinearMap)

/-- Unfolds `Papers.arxiv_2603_15291.invTrace`. -/
theorem invTrace_def (S : E →L[ℂ] E) :
    invTrace S = RCLike.re (LinearMap.trace ℂ E (Ring.inverse S).toLinearMap) := rfl

@[simp, grind =]
theorem invTrace_zero : invTrace (0 : E →L[ℂ] E) = 0 := by
  simp [invTrace]

@[simp, grind =]
theorem invTrace_one [FiniteDimensional ℂ E] :
    invTrace (1 : E →L[ℂ] E) = (finrank ℂ E : ℝ) := by
  simp [invTrace]

/-- Explicit positive constant `C(T₀, τ) = max ‖T₀‖ (4 * (1 - τ) ^ 2 * ‖T₀‖ * dim E / τ ^ 2)`
depending only on `T₀` and `τ` governing the `O(n⁻²)` decay of `minEigenvalue (T_n)`. -/
noncomputable def minEigenvalueDecayConst (T₀ : E →L[ℂ] E) (τ : ℝ) : ℝ :=
  max ‖T₀‖ (4 * (1 - τ) ^ 2 * ‖T₀‖ * (finrank ℂ E : ℝ) / τ ^ 2)

/-- Unfolds `Papers.arxiv_2603_15291.minEigenvalueDecayConst`. -/
theorem minEigenvalueDecayConst_def (T₀ : E →L[ℂ] E) (τ : ℝ) :
    minEigenvalueDecayConst T₀ τ =
      max ‖T₀‖ (4 * (1 - τ) ^ 2 * ‖T₀‖ * (finrank ℂ E : ℝ) / τ ^ 2) := rfl

end InvQuantitiesDefs

section InvQuantitiesHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On a nontrivial complex Hilbert space, `minEigenvalueDecayConst T₀ τ > 0` for any strictly
positive `T₀` and real `τ`. -/
theorem minEigenvalueDecayConst_pos [Nontrivial E] {T₀ : E →L[ℂ] E}
    (hT₀ : IsStrictlyPositive T₀) (τ : ℝ) :
    0 < minEigenvalueDecayConst T₀ τ :=
  lt_max_of_lt_left (opNorm_pos_of_isStrictlyPositive hT₀)

private lemma inner_ringInverse_self_eq_norm_invSqrt_sq (x : E) {S : E →L[ℂ] E}
    (hS : IsStrictlyPositive S) :
    ⟪x, Ring.inverse S x⟫_ℂ = ((‖invSqrt S x‖ ^ 2 : ℝ) : ℂ) := by
  have hadj : ⟪x, invSqrt S (invSqrt S x)⟫_ℂ = ⟪(invSqrt S).adjoint x, invSqrt S x⟫_ℂ :=
    (adjoint_inner_left (invSqrt S) (invSqrt S x) x).symm
  rw [← invSqrt_comp_invSqrt_eq_inv hS, comp_apply, hadj, adjoint_invSqrt,
    inner_self_eq_norm_sq_to_K]
  simp

/-- For strictly positive `S`, `invQuadEntry e S = ‖invSqrt S e‖ ^ 2`. -/
theorem invQuadEntry_eq_norm_invSqrt_sq (e : E) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    invQuadEntry e S = ‖invSqrt S e‖ ^ 2 := by
  rw [invQuadEntry_def, inner_ringInverse_self_eq_norm_invSqrt_sq e hS, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- For strictly positive `S`, `⟪e, Ring.inverse S e⟫_ℂ` is real and equals
`((invQuadEntry e S : ℝ) : ℂ)`. -/
theorem ofReal_invQuadEntry (e : E) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    ((invQuadEntry e S : ℝ) : ℂ) = ⟪e, Ring.inverse S e⟫_ℂ := by
  rw [invQuadEntry_eq_norm_invSqrt_sq e hS, inner_ringInverse_self_eq_norm_invSqrt_sq e hS]

/-- For strictly positive `S`, `invQuadEntry e S` is nonnegative. -/
theorem invQuadEntry_nonneg (e : E) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    0 ≤ invQuadEntry e S := by
  rw [invQuadEntry_eq_norm_invSqrt_sq e hS]
  exact sq_nonneg _

/-- For strictly positive `S` and a nonzero vector `e`, `invQuadEntry e S` is strictly positive. -/
theorem invQuadEntry_pos {e : E} (he : e ≠ 0) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    0 < invQuadEntry e S := by
  rw [invQuadEntry_eq_norm_invSqrt_sq e hS]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ he ?_)
  have := cfcSqrt_apply_invSqrt hS e
  rwa [h0, map_zero, eq_comm] at this

private lemma inv_opNorm_le_norm_invSqrt_sq {x : E} (hx : ‖x‖ = 1) {S : E →L[ℂ] E}
    (hS : IsStrictlyPositive S) :
    ‖S‖⁻¹ ≤ ‖invSqrt S x‖ ^ 2 := by
  have hlo : (Real.sqrt ‖S‖)⁻¹ • (1 : E →L[ℂ] E) ≤ invSqrt S :=
    inv_sqrt_opNorm_smul_one_le_invSqrt hS
  have hform := (lowerFormBoundOn_iff (invSqrt S) ⊤ (Real.sqrt ‖S‖)⁻¹).mp
    ((smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_invSqrt S)).mp hlo) x Submodule.mem_top
  rw [hx, one_pow, mul_one] at hform
  have hcs : RCLike.re ⟪invSqrt S x, x⟫_ℂ ≤ ‖invSqrt S x‖ := by
    calc RCLike.re ⟪invSqrt S x, x⟫_ℂ
        ≤ ‖⟪invSqrt S x, x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖invSqrt S x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = ‖invSqrt S x‖ := by rw [hx, mul_one]
  have h1 : (Real.sqrt ‖S‖)⁻¹ ≤ ‖invSqrt S x‖ := hform.trans hcs
  have hsq : ((Real.sqrt ‖S‖)⁻¹) ^ 2 ≤ ‖invSqrt S x‖ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) h1 2
  rwa [inv_pow, Real.sq_sqrt (norm_nonneg S)] at hsq

/-- On a complex Hilbert space, for any finite orthonormal basis `b` and strictly positive `S`,
`invTrace S` equals `∑ i, ‖invSqrt S (b i)‖ ^ 2`. -/
theorem invTrace_eq_sum_norm_invSqrt_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    invTrace S = ∑ i, ‖invSqrt S (b i)‖ ^ 2 := by
  rw [invTrace_def, trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_ringInverse_self_eq_norm_invSqrt_sq (b i) hS, RCLike.re_to_complex, Complex.ofReal_re]

end InvQuantitiesHilbert

section InvQuantitiesFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- On a finite-dimensional complex Hilbert space, for strictly positive `S`, the trace of
`Ring.inverse S` is real and equals `((invTrace S : ℝ) : ℂ)`. -/
theorem ofReal_invTrace {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    ((invTrace S : ℝ) : ℂ) = LinearMap.trace ℂ E (Ring.inverse S).toLinearMap := by
  let b := stdOrthonormalBasis ℂ E
  rw [invTrace_eq_sum_norm_invSqrt_sq b hS, trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (inner_ringInverse_self_eq_norm_invSqrt_sq (b i) hS).symm

/-- On a nontrivial finite-dimensional complex Hilbert space, `invTrace S` is strictly positive for
every strictly positive operator `S`. -/
theorem invTrace_pos [Nontrivial E] {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    0 < invTrace S := by
  let b := stdOrthonormalBasis ℂ E
  have hne : (Finset.univ : Finset (Fin (finrank ℂ E))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩
  rw [invTrace_eq_sum_norm_invSqrt_sq b hS]
  refine Finset.sum_pos (fun i _ ↦ ?_) hne
  rw [← invQuadEntry_eq_norm_invSqrt_sq (b i) hS]
  exact invQuadEntry_pos (b.orthonormal.ne_zero i) hS

/-- On a finite-dimensional complex Hilbert space, for strictly positive `S`, the inverse trace
satisfies `(finrank ℂ E : ℝ) / ‖S‖ ≤ invTrace S`. -/
theorem finrank_div_opNorm_le_invTrace {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    (finrank ℂ E : ℝ) / ‖S‖ ≤ invTrace S := by
  let b := stdOrthonormalBasis ℂ E
  rw [invTrace_eq_sum_norm_invSqrt_sq b hS, div_eq_mul_inv]
  calc (finrank ℂ E : ℝ) * ‖S‖⁻¹
      = ∑ _i : Fin (finrank ℂ E), ‖S‖⁻¹ := by simp
    _ ≤ ∑ i : Fin (finrank ℂ E), ‖invSqrt S (b i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ inv_opNorm_le_norm_invSqrt_sq (b.orthonormal.norm_eq_one i) hS

/-- On a nontrivial finite-dimensional complex Hilbert space, every strictly positive operator `S`
satisfies `minEigenvalue S ≤ (finrank ℂ E : ℝ) / invTrace S`. -/
theorem minEigenvalue_le_finrank_div_invTrace [Nontrivial E] {S : E →L[ℂ] E}
    (hS : IsStrictlyPositive S) :
    minEigenvalue S ≤ (finrank ℂ E : ℝ) / invTrace S := by
  have hm_pos : 0 < minEigenvalue S := minEigenvalue_pos_of_isStrictlyPositive hS
  have hs_pos : 0 < invTrace S := invTrace_pos hS
  have htr : invTrace S ≤ (finrank ℂ E : ℝ) * (minEigenvalue S)⁻¹ := by
    rw [← opNorm_ringInverse_eq_inv_minEigenvalue hS, invTrace_def]
    exact re_trace_le_finrank_mul_opNorm (isStrictlyPositive_ringInverse hS).nonneg
  rw [le_div_iff₀ hs_pos]
  calc minEigenvalue S * invTrace S
      ≤ minEigenvalue S * ((finrank ℂ E : ℝ) * (minEigenvalue S)⁻¹) :=
        mul_le_mul_of_nonneg_left htr hm_pos.le
    _ = (finrank ℂ E : ℝ) * (minEigenvalue S * (minEigenvalue S)⁻¹) := by ring
    _ = (finrank ℂ E : ℝ) := by rw [mul_inv_cancel₀ hm_pos.ne', mul_one]

end InvQuantitiesFiniteDimensional

/-! ### Section 4: Additive Inverse Dynamics, Blow-Up Bounds, and `O(n⁻²)` Eigenvalue Decay -/

section NormAndRankOneAux

private lemma nontrivial_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {e : E}
    (he : ‖e‖ = 1) : Nontrivial E :=
  ⟨⟨e, 0, fun h ↦ by simp [h] at he⟩⟩

private lemma norm_sq_lt_one_aux {E : Type*} [NormedAddCommGroup E] {u : E}
    (hu : ‖u‖ < 1) : ‖u‖ ^ 2 < 1 := by
  nlinarith [norm_nonneg u]

private lemma norm_inv_smul_eq_one_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : u ≠ 0) : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private lemma smul_rankOne_nonneg_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E) {τ : ℝ} (hτ : 0 ≤ τ) :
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

private lemma smul_rankOne_le_one_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : E} (he : ‖e‖ ≤ 1) {τ : ℝ} (hτ : τ ≤ 1) :
    (τ : ℝ) • rankOne ℂ e e ≤ 1 := by
  rw [le_def, ← Complex.coe_smul, isPositive_def]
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
  exact (mul_le_of_le_one_left (sq_nonneg _) hτ).trans (pow_le_pow_left₀ (norm_nonneg _) hcs 2)

private lemma one_add_smul_rankOne_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : E} (he : ‖e‖ = 1) (a b : ℝ) :
    (1 + a • rankOne ℂ e e) * (1 + b • rankOne ℂ e e) =
      1 + (a + b + a * b) • rankOne ℂ e e := by
  have hee : ⟪e, e⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he]
  ext x
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul,
    ContinuousLinearMap.mul_def, comp_apply, add_apply, one_apply_eq_self, smul_apply,
    add_apply, one_apply_eq_self, smul_apply, rankOne_apply,
    map_add, map_smul, map_smul, rankOne_apply, rankOne_apply, hee, one_smul,
    add_apply, one_apply_eq_self, smul_apply, rankOne_apply]
  push_cast
  module

private lemma one_sub_smul_rankOne_mul_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ : τ < 1) :
    (1 - (τ : ℝ) • rankOne ℂ e e) * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) = 1 := by
  have hρ : 1 - τ ≠ 0 := (sub_pos.mpr hτ).ne'
  have hsc : -τ + τ / (1 - τ) + -τ * (τ / (1 - τ)) = 0 := by field_simp [hρ]; ring
  rw [sub_eq_add_neg (1 : E →L[ℂ] E), ← neg_smul, one_add_smul_rankOne_mul he, hsc, zero_smul,
    add_zero]

private lemma inv_mul_one_sub_smul_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ : τ < 1) :
    (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * (1 - (τ : ℝ) • rankOne ℂ e e) = 1 := by
  have hρ : 1 - τ ≠ 0 := (sub_pos.mpr hτ).ne'
  have hsc : τ / (1 - τ) + -τ + τ / (1 - τ) * -τ = 0 := by field_simp [hρ]; ring
  rw [sub_eq_add_neg (1 : E →L[ℂ] E), ← neg_smul, one_add_smul_rankOne_mul he, hsc, zero_smul,
    add_zero]

end NormAndRankOneAux

section InverseRecursionHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma invSqrt_comp_rankOne_comp_invSqrt (e : E) (S : E →L[ℂ] E) :
    invSqrt S ∘L rankOne ℂ e e ∘L invSqrt S = rankOne ℂ (invSqrt S e) (invSqrt S e) := by
  ext x
  simp only [comp_apply, rankOne_apply, map_smul]
  rw [← adjoint_inner_left (invSqrt S), adjoint_invSqrt]

private noncomputable def weightedResidualRankOneUnit {e : E} (he : ‖e‖ = 1) {τ : ℝ} (hτ : τ < 1)
    {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) : (E →L[ℂ] E)ˣ where
  val := weightedResidual ((τ : ℝ) • rankOne ℂ e e) S
  inv := Ring.inverse S + (τ / (1 - τ) : ℝ) • rankOne ℂ (invSqrt S e) (invSqrt S e)
  val_inv := by
    have hinv_eq : Ring.inverse S + (τ / (1 - τ) : ℝ) • rankOne ℂ (invSqrt S e) (invSqrt S e) =
        invSqrt S * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * invSqrt S := by
      rw [← invSqrt_comp_invSqrt_eq_inv hS, ← invSqrt_comp_rankOne_comp_invSqrt]
      simp only [ContinuousLinearMap.mul_def, comp_add, add_comp, one_def, id_comp, comp_assoc,
        smul_comp, comp_smul]
    rw [hinv_eq, weightedResidual_def]
    change (CFC.sqrt S * ((1 - (τ : ℝ) • rankOne ℂ e e) * CFC.sqrt S)) *
        (invSqrt S * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * invSqrt S) = 1
    calc (CFC.sqrt S * ((1 - (τ : ℝ) • rankOne ℂ e e) * CFC.sqrt S)) *
            (invSqrt S * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * invSqrt S)
        = CFC.sqrt S * ((1 - (τ : ℝ) • rankOne ℂ e e) *
            ((CFC.sqrt S * invSqrt S) * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e))) *
            invSqrt S := by simp only [mul_assoc]
      _ = CFC.sqrt S * ((1 - (τ : ℝ) • rankOne ℂ e e) *
            (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e)) * invSqrt S := by
          rw [show CFC.sqrt S * invSqrt S = 1 from cfcSqrt_comp_invSqrt hS, one_mul]
      _ = CFC.sqrt S * invSqrt S := by rw [one_sub_smul_rankOne_mul_inv he hτ, mul_one]
      _ = 1 := cfcSqrt_comp_invSqrt hS
  inv_val := by
    have hinv_eq : Ring.inverse S + (τ / (1 - τ) : ℝ) • rankOne ℂ (invSqrt S e) (invSqrt S e) =
        invSqrt S * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * invSqrt S := by
      rw [← invSqrt_comp_invSqrt_eq_inv hS, ← invSqrt_comp_rankOne_comp_invSqrt]
      simp only [ContinuousLinearMap.mul_def, comp_add, add_comp, one_def, id_comp, comp_assoc,
        smul_comp, comp_smul]
    rw [hinv_eq, weightedResidual_def]
    change (invSqrt S * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * invSqrt S) *
        (CFC.sqrt S * ((1 - (τ : ℝ) • rankOne ℂ e e) * CFC.sqrt S)) = 1
    calc (invSqrt S * (1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) * invSqrt S) *
            (CFC.sqrt S * ((1 - (τ : ℝ) • rankOne ℂ e e) * CFC.sqrt S))
        = invSqrt S * ((1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) *
            ((invSqrt S * CFC.sqrt S) * (1 - (τ : ℝ) • rankOne ℂ e e))) *
            CFC.sqrt S := by simp only [mul_assoc]
      _ = invSqrt S * ((1 + (τ / (1 - τ) : ℝ) • rankOne ℂ e e) *
            (1 - (τ : ℝ) • rankOne ℂ e e)) * CFC.sqrt S := by
          rw [show invSqrt S * CFC.sqrt S = 1 from invSqrt_comp_cfcSqrt hS, one_mul]
      _ = invSqrt S * CFC.sqrt S := by rw [inv_mul_one_sub_smul_rankOne he hτ, mul_one]
      _ = 1 := invSqrt_comp_cfcSqrt hS

/-- One-step strict positivity preservation: if `‖e‖ = 1`, `τ < 1`, and `S` is strictly positive,
then `weightedResidual ((τ : ℝ) • rankOne ℂ e e) S` is strictly positive. -/
theorem isStrictlyPositive_weightedResidual_smul_rankOne {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ : τ < 1) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    IsStrictlyPositive (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) :=
  IsStrictlyPositive.iff_of_unital.mpr
    ⟨weightedResidual_nonneg (smul_rankOne_le_one_aux he.le hτ.le),
      ⟨weightedResidualRankOneUnit he hτ hS, rfl⟩⟩

/-- **Strict positivity of weighted residual iterates.** For a unit vector `e`, weight `τ < 1`,
and strictly positive initial operator `T₀`, every iterate
`weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n` is strictly positive. -/
theorem isStrictlyPositive_weightedResidualIter {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    IsStrictlyPositive (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) := by
  induction n with
  | zero => exact hT₀
  | succ n ih => exact isStrictlyPositive_weightedResidual_smul_rankOne he hτ ih

/-- **One-step additive rank-one inverse identity.** For `‖e‖ = 1`, `τ < 1`, and strictly positive
`S`, the operator inverse of `weightedResidual ((τ : ℝ) • rankOne ℂ e e) S` equals
`Ring.inverse S + (τ / (1 - τ)) • rankOne ℂ (invSqrt S e) (invSqrt S e)`. -/
theorem ringInverse_weightedResidual_smul_rankOne {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ : τ < 1) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    Ring.inverse (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) =
      Ring.inverse S + (τ / (1 - τ) : ℝ) • rankOne ℂ (invSqrt S e) (invSqrt S e) :=
  Ring.inverse_unit (weightedResidualRankOneUnit he hτ hS)

/-- **Iterative rank-one additive inverse recursion.** Along
`T_n = weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n` with `‖e‖ = 1`, `τ < 1`, and strictly
positive `T₀`, `Ring.inverse (T_{n+1})` equals
`Ring.inverse (T_n) + (τ / (1 - τ)) • rankOne ℂ (invSqrt T_n e) (invSqrt T_n e)`. -/
theorem ringInverse_weightedResidualIter_succ {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    Ring.inverse (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (n + 1)) =
      Ring.inverse (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) +
        (τ / (1 - τ) : ℝ) •
          rankOne ℂ (invSqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) e)
            (invSqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) e) :=
  ringInverse_weightedResidual_smul_rankOne he hτ
    (isStrictlyPositive_weightedResidualIter he hτ hT₀ n)

/-- One-step increment identity for `invQuadEntry`: for `‖e‖ = 1`, `τ < 1`, and strictly positive
`S`, `invQuadEntry e (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) - invQuadEntry e S` equals
`(τ / (1 - τ)) * ‖⟪e, invSqrt S e⟫_ℂ‖ ^ 2`. -/
theorem invQuadEntry_weightedResidual_smul_rankOne_sub {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ : τ < 1) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    invQuadEntry e (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) - invQuadEntry e S =
      (τ / (1 - τ)) * ‖⟪e, invSqrt S e⟫_ℂ‖ ^ 2 := by
  have hre : ∀ (r : ℝ) (z : ℂ), RCLike.re ((r : ℂ) * z) = r * RCLike.re z := fun _ _ ↦ by simp
  rw [invQuadEntry_def, invQuadEntry_def, ringInverse_weightedResidual_smul_rankOne he hτ hS,
    add_apply, inner_add_right, map_add, add_sub_cancel_left, ← Complex.coe_smul, smul_apply,
    rankOne_apply, inner_smul_right, inner_smul_right, hre,
    ← inner_conj_symm (invSqrt S e) e, RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

/-- **Matrix-coefficient step identity along the weighted residual iteration.** For `‖e‖ = 1`,
`τ < 1`, and strictly positive `T₀`,
`β_{n+1} - β_n = (τ / (1 - τ)) * ‖⟪e, invSqrt T_n e⟫_ℂ‖ ^ 2`. -/
theorem invQuadEntry_weightedResidualIter_succ_sub {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (n + 1)) -
        invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) =
      (τ / (1 - τ)) *
        ‖⟪e, invSqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) e⟫_ℂ‖ ^ 2 :=
  invQuadEntry_weightedResidual_smul_rankOne_sub he hτ
    (isStrictlyPositive_weightedResidualIter he hτ hT₀ n)

/-- Along the weighted residual iteration with `‖e‖ = 1`, `0 ≤ τ`, `τ < 1`, and strictly positive
`T₀`, the inverse square roots satisfy `invSqrt T₀ ≤ invSqrt (T_n)`. -/
theorem invSqrt_initial_le_invSqrt_weightedResidualIter {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invSqrt T₀ ≤ invSqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) :=
  invSqrt_le_invSqrt_of_le (isStrictlyPositive_weightedResidualIter he hτ1 hT₀ n)
    (weightedResidualIter_le_initial (smul_rankOne_nonneg_aux e hτ0)
      (smul_rankOne_le_one_aux he.le hτ1.le) hT₀.nonneg n)

/-- **Linear blow-up lower bound on `invQuadEntry`.** For `‖e‖ = 1`, `0 ≤ τ`, `τ < 1`, and strictly
positive `T₀`, `invQuadEntry e T₀ + n * (τ / ((1 - τ) * ‖T₀‖)) ≤ invQuadEntry e (T_n)` for every
`n : ℕ`. -/
theorem invQuadEntry_weightedResidualIter_ge {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invQuadEntry e T₀ + (n : ℝ) * (τ / ((1 - τ) * ‖T₀‖)) ≤
      invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  have hnorm_pos : 0 < ‖T₀‖ := opNorm_pos_of_isStrictlyPositive hT₀
  have hstep : ∀ k : ℕ,
      τ / ((1 - τ) * ‖T₀‖) ≤
        invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (k + 1)) -
          invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k) := by
    intro k
    set Tk := weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k
    have hlo : (Real.sqrt ‖T₀‖)⁻¹ • (1 : E →L[ℂ] E) ≤ invSqrt Tk :=
      (inv_sqrt_opNorm_smul_one_le_invSqrt hT₀).trans
        (invSqrt_initial_le_invSqrt_weightedResidualIter he hτ0 hτ1 hT₀ k)
    have hform := (lowerFormBoundOn_iff (invSqrt Tk) ⊤ (Real.sqrt ‖T₀‖)⁻¹).mp
      ((smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_invSqrt Tk)).mp hlo) e Submodule.mem_top
    rw [he, one_pow, mul_one, inner_re_symm] at hform
    have hre : (Real.sqrt ‖T₀‖)⁻¹ ≤ ‖⟪e, invSqrt Tk e⟫_ℂ‖ :=
      hform.trans (RCLike.re_le_norm _)
    have hsq : ‖T₀‖⁻¹ ≤ ‖⟪e, invSqrt Tk e⟫_ℂ‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hre 2
      rwa [inv_pow, Real.sq_sqrt hnorm_pos.le] at hp
    rw [invQuadEntry_weightedResidualIter_succ_sub he hτ1 hT₀ k, div_mul_eq_div_div,
      div_eq_mul_inv (τ / (1 - τ))]
    exact mul_le_mul_of_nonneg_left hsq (div_nonneg hτ0 (sub_pos.mpr hτ1).le)
  induction n with
  | zero => simp
  | succ n ih =>
    have hkn := hstep n
    push_cast
    linarith

end InverseRecursionHilbert

section RankOneTraceAux

private lemma re_trace_rankOne_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : E) :
    RCLike.re (LinearMap.trace ℂ E (rankOne ℂ u u).toLinearMap) = ‖u‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ E
  rw [trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b, map_sum, ← b.sum_sq_norm_inner_right u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm u (b i), RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

end RankOneTraceAux

section InverseRecursionFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- One-step inverse trace identity: on a finite-dimensional complex Hilbert space, for `‖e‖ = 1`,
`τ < 1`, and strictly positive `S`,
`invTrace (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) - invTrace S` equals
`(τ / (1 - τ)) * invQuadEntry e S`. -/
theorem invTrace_weightedResidual_smul_rankOne_sub {e : E} (he : ‖e‖ = 1)
    {τ : ℝ} (hτ : τ < 1) {S : E →L[ℂ] E} (hS : IsStrictlyPositive S) :
    invTrace (weightedResidual ((τ : ℝ) • rankOne ℂ e e) S) - invTrace S =
      (τ / (1 - τ)) * invQuadEntry e S := by
  have hre : ∀ (r : ℝ) (z : ℂ), RCLike.re ((r : ℂ) * z) = r * RCLike.re z := fun _ _ ↦ by simp
  rw [invTrace_def, invTrace_def, ringInverse_weightedResidual_smul_rankOne he hτ hS,
    ← Complex.coe_smul, ContinuousLinearMap.toLinearMap_add, map_add, map_add,
    add_sub_cancel_left, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    hre, re_trace_rankOne_self, invQuadEntry_eq_norm_invSqrt_sq e hS]

/-- **Trace step identity along the weighted residual iteration.** On a finite-dimensional complex
Hilbert space, for `‖e‖ = 1`, `τ < 1`, and strictly positive `T₀`,
`s_{n+1} - s_n = (τ / (1 - τ)) * β_n`. -/
theorem invTrace_weightedResidualIter_succ_sub {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ (n + 1)) -
        invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) =
      (τ / (1 - τ)) * invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) :=
  invTrace_weightedResidual_smul_rankOne_sub he hτ
    (isStrictlyPositive_weightedResidualIter he hτ hT₀ n)

/-- Telescoping summation formula for `invTrace` along the weighted residual iteration:
`s_n = s_0 + (τ / (1 - τ)) * ∑_{k=0}^{n-1} β_k`. -/
theorem invTrace_weightedResidualIter_eq_add_sum {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) =
      invTrace T₀ + (τ / (1 - τ)) * ∑ k ∈ Finset.range n,
        invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := invTrace_weightedResidualIter_succ_sub he hτ hT₀ n
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- **Quadratic blow-up lower bound on `invTrace`.** On a finite-dimensional complex Hilbert space,
for `‖e‖ = 1`, `0 ≤ τ`, `τ < 1`, and strictly positive `T₀`,
`s_0 + (τ / (1 - τ)) * n * β_0 + (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * n * (n - 1) ≤ s_n` for all
`n : ℕ`. -/
theorem invTrace_weightedResidualIter_ge {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invTrace T₀ + (τ / (1 - τ)) * (n : ℝ) * invQuadEntry e T₀ +
        (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) * ((n : ℝ) - 1) ≤
      invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  have hnorm_pos : 0 < ‖T₀‖ := opNorm_pos_of_isStrictlyPositive hT₀
  have hρ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := invTrace_weightedResidualIter_succ_sub he hτ1 hT₀ n
    have hβ := invQuadEntry_weightedResidualIter_ge he hτ0 hτ1 hT₀ n
    have hmul : (τ / (1 - τ)) * (invQuadEntry e T₀ + (n : ℝ) * (τ / ((1 - τ) * ‖T₀‖))) ≤
        (τ / (1 - τ)) * invQuadEntry e (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) :=
      mul_le_mul_of_nonneg_left hβ (div_nonneg hτ0 hρ_pos.le)
    have halg : invTrace T₀ + (τ / (1 - τ)) * ((n : ℝ) + 1) * invQuadEntry e T₀ +
          (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * ((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) =
        (invTrace T₀ + (τ / (1 - τ)) * (n : ℝ) * invQuadEntry e T₀ +
          (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) * ((n : ℝ) - 1)) +
        (τ / (1 - τ)) * (invQuadEntry e T₀ + (n : ℝ) * (τ / ((1 - τ) * ‖T₀‖))) := by
      field_simp [hρ_pos.ne', hnorm_pos.ne']
      ring
    push_cast
    linarith

/-- On a finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `τ < 1`, and strictly positive
`T₀`, `invTrace (T_n)` is strictly positive for every `n : ℕ`. -/
theorem invTrace_weightedResidualIter_pos {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    0 < invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  exact invTrace_pos (isStrictlyPositive_weightedResidualIter he hτ hT₀ n)

/-- On a finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `τ < 1`, and strictly positive
`T₀`, `minEigenvalue (T_n) ≤ (finrank ℂ E : ℝ) / invTrace (T_n)` for every `n : ℕ`. -/
theorem minEigenvalue_weightedResidualIter_le_finrank_div_invTrace
    {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ : τ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    minEigenvalue (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ≤
      (finrank ℂ E : ℝ) / invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  exact minEigenvalue_le_finrank_div_invTrace
    (isStrictlyPositive_weightedResidualIter he hτ hT₀ n)

/-- **Quantitative `O(n⁻²)` decay of `minEigenvalue` with explicit constant.** On a
finite-dimensional complex Hilbert space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and strictly positive
`T₀`, every `n ≥ 1` satisfies
`minEigenvalue (T_n) ≤ (finrank ℂ E : ℝ) / invTrace (T_n) ≤ minEigenvalueDecayConst T₀ τ / n ^ 2`,
where `minEigenvalueDecayConst T₀ τ` depends only on `T₀` and `τ`. -/
theorem minEigenvalue_weightedResidualIter_le_decayConst_div_sq
    {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hT₀ : IsStrictlyPositive T₀)
    {n : ℕ} (hn : 1 ≤ n) :
    minEigenvalue (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ≤
        (finrank ℂ E : ℝ) / invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ∧
      (finrank ℂ E : ℝ) / invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ≤
        minEigenvalueDecayConst T₀ τ / (n : ℝ) ^ 2 := by
  have hnt : Nontrivial E := nontrivial_of_norm_eq_one he
  refine ⟨minEigenvalue_weightedResidualIter_le_finrank_div_invTrace he hτ1 hT₀ n, ?_⟩
  set sn := invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n)
  have hsn_pos : 0 < sn := invTrace_weightedResidualIter_pos he hτ1 hT₀ n
  have hnorm_pos : 0 < ‖T₀‖ := opNorm_pos_of_isStrictlyPositive hT₀
  have hd_pos : 0 < (finrank ℂ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hquad := invTrace_weightedResidualIter_ge he hτ0.le hτ1 hT₀ n
  have hlin_nn : 0 ≤ (τ / (1 - τ)) * (n : ℝ) * invQuadEntry e T₀ :=
    mul_nonneg (mul_nonneg (div_nonneg hτ0.le (sub_pos.mpr hτ1).le) (Nat.cast_nonneg n))
      (invQuadEntry_nonneg e hT₀)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hs0_le : invTrace T₀ ≤ sn := by
      have h1 : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
      rw [h1, mul_zero, add_zero] at hquad
      linarith
    have hd_div_le : (finrank ℂ E : ℝ) / ‖T₀‖ ≤ sn :=
      (finrank_div_opNorm_le_invTrace hT₀).trans hs0_le
    have hle_norm : (finrank ℂ E : ℝ) / sn ≤ ‖T₀‖ := by
      rw [div_le_iff₀ hsn_pos]
      calc (finrank ℂ E : ℝ)
          = ((finrank ℂ E : ℝ) / ‖T₀‖) * ‖T₀‖ := (div_mul_cancel₀ _ hnorm_pos.ne').symm
        _ ≤ sn * ‖T₀‖ := mul_le_mul_of_nonneg_right hd_div_le hnorm_pos.le
        _ = ‖T₀‖ * sn := mul_comm _ _
    simpa [minEigenvalueDecayConst_def] using le_max_of_le_left hle_norm
  · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn2)
    have hnsq_pos : 0 < (n : ℝ) ^ 2 := by positivity
    have hρ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
    have hs0_pos : 0 < invTrace T₀ := invTrace_pos hT₀
    have hc_pos : 0 < τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖) := by positivity
    have hhalf_sq : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hsn_lo : (τ ^ 2 / (4 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) ^ 2 ≤ sn := by
      have hmul : (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * ((n : ℝ) ^ 2 / 2) ≤
          (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * ((n : ℝ) * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hhalf_sq hc_pos.le
      have halg1 : (τ ^ 2 / (4 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) ^ 2 =
          (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * ((n : ℝ) ^ 2 / 2) := by
        field_simp [hρ_pos.ne', hnorm_pos.ne']; ring
      have halg2 : (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * ((n : ℝ) * ((n : ℝ) - 1)) =
          (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) * ((n : ℝ) - 1) := by ring
      linarith
    have hlo_pos : 0 < (τ ^ 2 / (4 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) ^ 2 := by positivity
    have hdiv_le : (finrank ℂ E : ℝ) / sn ≤
        (4 * (1 - τ) ^ 2 * ‖T₀‖ * (finrank ℂ E : ℝ) / τ ^ 2) / (n : ℝ) ^ 2 := by
      calc (finrank ℂ E : ℝ) / sn
          ≤ (finrank ℂ E : ℝ) / ((τ ^ 2 / (4 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hd_pos.le hlo_pos hsn_lo
        _ = (4 * (1 - τ) ^ 2 * ‖T₀‖ * (finrank ℂ E : ℝ) / τ ^ 2) / (n : ℝ) ^ 2 := by
            field_simp [hτ0.ne', hρ_pos.ne', hnorm_pos.ne', hnsq_pos.ne']
    exact hdiv_le.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hnsq_pos.le)

/-- **Quantitative `O(n⁻²)` decay of the smallest eigenvalue.** On a finite-dimensional complex
Hilbert space, for `‖e‖ = 1`, `0 < τ`, `τ < 1`, and strictly positive `T₀`, there exists a constant
`C > 0` (depending only on `T₀` and `τ`, given explicitly by `minEigenvalueDecayConst T₀ τ`) such
that `minEigenvalue (T_n) ≤ (finrank ℂ E : ℝ) / invTrace (T_n) ≤ C / n ^ 2` for all `n ≥ 1`. -/
theorem exists_const_minEigenvalue_weightedResidualIter_le
    {e : E} {τ : ℝ} {T₀ : E →L[ℂ] E}
    (he : ‖e‖ = 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hT₀ : IsStrictlyPositive T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      minEigenvalue (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ≤
          (finrank ℂ E : ℝ) / invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ∧
        (finrank ℂ E : ℝ) / invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e e) T₀ n) ≤
          C / (n : ℝ) ^ 2 := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  exact ⟨minEigenvalueDecayConst T₀ τ, minEigenvalueDecayConst_pos hT₀ τ,
    fun _ hn ↦ minEigenvalue_weightedResidualIter_le_decayConst_div_sq he hτ0 hτ1 hT₀ hn⟩

end InverseRecursionFiniteDimensional

/-! ### Section 5: Normalization Wrappers for Nonzero Defect Contractions `u_E` -/

section UnnormalizedDefectWrappers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For a nonzero strict contraction vector `u_E` (`u_E ≠ 0`, `‖u_E‖ < 1`) and strictly positive
`T₀`, every iterate `weightedResidualIter (rankOne ℂ u_E u_E) T₀ n` is strictly positive. -/
theorem isStrictlyPositive_weightedResidualIter_rankOne {u_E : E} {T₀ : E →L[ℂ] E}
    (hu₀ : u_E ≠ 0) (hu₁ : ‖u_E‖ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    IsStrictlyPositive (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) := by
  rw [← smul_rankOne_normalize hu₀]
  exact isStrictlyPositive_weightedResidualIter (norm_inv_smul_eq_one_aux hu₀)
    (norm_sq_lt_one_aux hu₁) hT₀ n

/-- Additive rank-one inverse recursion in unnormalized defect coordinates `u_E ≠ 0`, `‖u_E‖ < 1`:
`Ring.inverse (T_{n+1})` equals
`Ring.inverse (T_n) + (1 - ‖u_E‖ ^ 2)⁻¹ • rankOne ℂ (invSqrt T_n u_E) (invSqrt T_n u_E)`. -/
theorem ringInverse_weightedResidualIter_rankOne_succ {u_E : E} {T₀ : E →L[ℂ] E}
    (hu₀ : u_E ≠ 0) (hu₁ : ‖u_E‖ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    Ring.inverse (weightedResidualIter (rankOne ℂ u_E u_E) T₀ (n + 1)) =
      Ring.inverse (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) +
        ((1 - ‖u_E‖ ^ 2)⁻¹ : ℝ) •
          rankOne ℂ (invSqrt (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) u_E)
            (invSqrt (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) u_E) := by
  set Tn := weightedResidualIter (rankOne ℂ u_E u_E) T₀ n
  have hstep : Ring.inverse (weightedResidualIter (rankOne ℂ u_E u_E) T₀ (n + 1)) =
      Ring.inverse Tn +
        (‖u_E‖ ^ 2 / (1 - ‖u_E‖ ^ 2) : ℝ) •
          rankOne ℂ (invSqrt Tn ((‖u_E‖⁻¹ : ℝ) • u_E)) (invSqrt Tn ((‖u_E‖⁻¹ : ℝ) • u_E)) := by
    simpa only [smul_rankOne_normalize hu₀] using
      ringInverse_weightedResidualIter_succ (norm_inv_smul_eq_one_aux hu₀)
        (norm_sq_lt_one_aux hu₁) hT₀ n
  rw [hstep]
  congr 1
  have hnorm : (‖u_E‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu₀)
  ext z
  simp only [← Complex.coe_smul, map_smul, smul_apply, rankOne_apply, inner_smul_left,
    Complex.conj_ofReal, smul_smul]
  refine congrArg (· • invSqrt Tn u_E) ?_
  push_cast
  field_simp [hnorm]

/-- Quadratic blow-up lower bound on `invTrace` along `weightedResidualIter (rankOne ℂ u_E u_E) T₀`
for `u_E ≠ 0`, `‖u_E‖ < 1`, and strictly positive `T₀`. -/
theorem invTrace_weightedResidualIter_rankOne_ge [FiniteDimensional ℂ E]
    {u_E : E} {T₀ : E →L[ℂ] E}
    (hu₀ : u_E ≠ 0) (hu₁ : ‖u_E‖ < 1) (hT₀ : IsStrictlyPositive T₀) (n : ℕ) :
    invTrace T₀ +
        (‖u_E‖ ^ 2 / (1 - ‖u_E‖ ^ 2)) * (n : ℝ) * invQuadEntry ((‖u_E‖⁻¹ : ℝ) • u_E) T₀ +
        ((‖u_E‖ ^ 2) ^ 2 / (2 * (1 - ‖u_E‖ ^ 2) ^ 2 * ‖T₀‖)) * (n : ℝ) * ((n : ℝ) - 1) ≤
      invTrace (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) := by
  simpa only [smul_rankOne_normalize hu₀] using
    invTrace_weightedResidualIter_ge (norm_inv_smul_eq_one_aux hu₀) (sq_nonneg ‖u_E‖)
      (norm_sq_lt_one_aux hu₁) hT₀ n

/-- Quantitative `O(n⁻²)` smallest-eigenvalue decay along
`weightedResidualIter (rankOne ℂ u_E u_E) T₀` for `u_E ≠ 0`, `‖u_E‖ < 1`, and strictly positive
`T₀`. -/
theorem exists_const_minEigenvalue_weightedResidualIter_rankOne_le [FiniteDimensional ℂ E]
    {u_E : E} {T₀ : E →L[ℂ] E}
    (hu₀ : u_E ≠ 0) (hu₁ : ‖u_E‖ < 1) (hT₀ : IsStrictlyPositive T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      minEigenvalue (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) ≤
          (finrank ℂ E : ℝ) / invTrace (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) ∧
        (finrank ℂ E : ℝ) / invTrace (weightedResidualIter (rankOne ℂ u_E u_E) T₀ n) ≤
          C / (n : ℝ) ^ 2 := by
  simpa only [smul_rankOne_normalize hu₀] using
    exists_const_minEigenvalue_weightedResidualIter_le (norm_inv_smul_eq_one_aux hu₀)
      (sq_pos_of_pos (norm_pos_iff.mpr hu₀)) (norm_sq_lt_one_aux hu₁) hT₀

end UnnormalizedDefectWrappers

/-! ### Section 6: Concrete Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section BenchmarkWitnesses

/-- Closed-form one-step benchmark on `EuclideanSpace ℂ (Fin 2)`: for `e = e₀`, `τ = 1 / 2`, and
`T₀ = 1`, `T_1 = weightedResidualIter ((1 / 2 : ℝ) • rankOne ℂ e₀ e₀) 1 1` is strictly positive with
`Ring.inverse T_1 = 1 + rankOne ℂ e₀ e₀`, `invTrace T₀ = 2`, and `invTrace T_1 = 3`. -/
theorem witness_inverseDynamics_step_finTwo :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let T₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let T₁ := weightedResidualIter (((1 / 2 : ℝ) : ℝ) • rankOne ℂ e₀ e₀) T₀ 1
    ‖e₀‖ = 1 ∧ IsStrictlyPositive T₀ ∧ IsStrictlyPositive T₁ ∧
      Ring.inverse T₁ = 1 + rankOne ℂ e₀ e₀ ∧
      invTrace T₀ = 2 ∧ invTrace T₁ = 3 := by
  intro e₀ T₀ T₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hT₀ : IsStrictlyPositive T₀ :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr isPositive_one, isUnit_one⟩
  have hT₁ : IsStrictlyPositive T₁ :=
    isStrictlyPositive_weightedResidualIter he₀ (by norm_num) hT₀ 1
  have hcoeff : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hinv : Ring.inverse T₁ = 1 + rankOne ℂ e₀ e₀ := by
    have hstep := ringInverse_weightedResidualIter_succ he₀ (τ := 1 / 2) (by norm_num) hT₀ 0
    rw [weightedResidualIter_zero, hcoeff, one_smul] at hstep
    simpa only [T₀, T₁, Ring.inverse_one, invSqrt_one, one_apply_eq_self] using hstep
  have htr₀ : invTrace T₀ = 2 := by simp [T₀]
  have htr₁ : invTrace T₁ = 3 := by
    have hsub := invTrace_weightedResidualIter_succ_sub he₀ (τ := 1 / 2) (by norm_num) hT₀ 0
    have hβ₀ : invQuadEntry e₀ T₀ = 1 := invQuadEntry_one he₀
    rw [weightedResidualIter_zero, hcoeff, hβ₀, mul_one, htr₀] at hsub
    change invTrace T₁ - 2 = 1 at hsub
    linarith
  exact ⟨he₀, hT₀, hT₁, hinv, htr₀, htr₁⟩

/-- Non-degenerate coupled witness on `EuclideanSpace ℂ (Fin 2)`: there exist a unit vector `e₀`,
weight `τ = 1 / 2`, and a coupled strictly positive operator `T₀` (`¬ Commute (rankOne ℂ e₀ e₀) T₀`)
such that every iterate `T_n` is strictly positive, `Ring.inverse (T_{n+1})` obeys the exact
rank-one additive recursion, `invTrace (T_n)` grows at least quadratically, and
`minEigenvalue (T_n)` satisfies the quantitative `O(n⁻²)` bound for all `n ≥ 1`. -/
theorem exists_coupled_inverseDynamics_finTwo :
    ∃ (e₀ : EuclideanSpace ℂ (Fin 2)) (τ : ℝ)
      (T₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖e₀‖ = 1 ∧ 0 < τ ∧ τ < 1 ∧ IsStrictlyPositive T₀ ∧
        ¬ Commute (rankOne ℂ e₀ e₀) T₀ ∧
        (∀ n : ℕ, IsStrictlyPositive (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ n)) ∧
        (∀ n : ℕ,
          Ring.inverse (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ (n + 1)) =
            Ring.inverse (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ n) +
              (τ / (1 - τ) : ℝ) •
                rankOne ℂ
                  (invSqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ n) e₀)
                  (invSqrt (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ n) e₀)) ∧
        (∀ n : ℕ,
          invTrace T₀ + (τ / (1 - τ)) * (n : ℝ) * invQuadEntry e₀ T₀ +
              (τ ^ 2 / (2 * (1 - τ) ^ 2 * ‖T₀‖)) * (n : ℝ) * ((n : ℝ) - 1) ≤
            invTrace (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ n)) ∧
        (∀ n : ℕ, 1 ≤ n →
          minEigenvalue (weightedResidualIter ((τ : ℝ) • rankOne ℂ e₀ e₀) T₀ n) ≤
            minEigenvalueDecayConst T₀ τ / (n : ℝ) ^ 2) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let T₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 + rankOne ℂ v v
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h1_sp : IsStrictlyPositive
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr isPositive_one, isUnit_one⟩
  have hT₀ : IsStrictlyPositive T₀ := h1_sp.add_nonneg (rankOne_self_nonneg v)
  have hnot_comm : ¬ Commute (rankOne ℂ e₀ e₀) T₀ := by
    intro hcomm
    have heval := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1)
      (DFunLike.congr_fun hcomm.eq e₀)
    simp [T₀, v, e₀, e₁, EuclideanSpace.inner_single_left] at heval
  refine ⟨e₀, 1 / 2, T₀, he₀, by norm_num, by norm_num, hT₀, hnot_comm,
    isStrictlyPositive_weightedResidualIter he₀ (by norm_num) hT₀,
    ringInverse_weightedResidualIter_succ he₀ (by norm_num) hT₀,
    invTrace_weightedResidualIter_ge he₀ (by norm_num) (by norm_num) hT₀,
    fun n hn ↦ ?_⟩
  have hdec := minEigenvalue_weightedResidualIter_le_decayConst_div_sq
    he₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hT₀ hn
  exact hdec.1.trans hdec.2

end BenchmarkWitnesses

end Papers.arxiv_2603_15291
