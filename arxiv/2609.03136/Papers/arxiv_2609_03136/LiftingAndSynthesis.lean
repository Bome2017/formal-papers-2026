/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2609_03136.Compatibility
public import Papers.arxiv_2609_03136.StabilityCertificate

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Structural Finite-to-Infinite Lifting and Constructive Output Feedback Synthesis

Structural decay of the critical–residual spillover operators, asymptotic verification of the
uniform stability certificate, finite-to-infinite lifting for the regularized closed-loop system,
compatibility feedback construction, endpoint LMI design on the critical subsystem, and the
end-to-end constructive static output feedback synthesis from Sections 7–8 of Amadou Cissé,
*Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems*
(`arXiv:2609.03136v1`).

## Main declarations

* `Papers.arxiv_2609_03136.structural_spillover_decay_of_isCompactOperator`,
  `Papers.arxiv_2609_03136.structural_spillover_decay`,
  `Papers.arxiv_2609_03136.structural_spillover_decay_compact_Ar`:
  finite-rank / compact-operator spillover norm convergence to `0`.
* `Papers.arxiv_2609_03136.automatic_certification`,
  `Papers.arxiv_2609_03136.automatic_certification_of_sqrt_bounds`,
  `Papers.arxiv_2609_03136.automatic_certification_iInf_iSup`,
  `Papers.arxiv_2609_03136.automatic_certification_feedback`,
  `Papers.arxiv_2609_03136.automatic_certification_compact_Ar`:
  asymptotic small-gain certification.
* `Papers.arxiv_2609_03136.finite_to_infinite_lifting_of_isCompactOperator`,
  `Papers.arxiv_2609_03136.finite_to_infinite_lifting`,
  `Papers.arxiv_2609_03136.finite_to_infinite_lifting_compact_Ar`:
  structural finite-to-infinite lifting.
* `Papers.arxiv_2609_03136.compatibility_feedback_construction`:
  compatibility feedback gain `K₀` eliminating the singular reaction term.
* `Papers.arxiv_2609_03136.satisfiesCriticalLMI_of_endpoints`,
  `Papers.arxiv_2609_03136.critical_sof_design`:
  convexity-of-LMI critical static output feedback synthesis.
* `Papers.arxiv_2609_03136.constructive_sof_synthesis`,
  `Papers.arxiv_2609_03136.constructive_sof_synthesis_asymptotic`:
  end-to-end static output feedback synthesis (Subsection 8.3).

## Source correspondence

Corresponds to Sections 7–8 of
`sn-article.tex` (`arXiv:2609.03136v1`):
, , ,
, ,
, ,
, and Subsection 8.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter MeasureTheory Module Submodule Topology
open scoped InnerProductSpace LinearPMap

/-! ### Section 7.1: Structural decay of the spillover operators -/

section StructuralSpillover

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pointwise convergence of the critical spectral projections `P_N x → x`. -/
theorem tendsto_criticalProj_apply [CompleteSpace X] (b : HilbertBasis ℕ ℝ X) (x : X) :
    Tendsto (fun N ↦ criticalProj b N x) atTop (𝓝 x) := by
  have hsub : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨n + 1, fun m hm ↦ by omega⟩
  have hfin : Tendsto (fun N : ℕ ↦ b.finiteProjection (N - 1) x) atTop (𝓝 x) :=
    (b.tendsto_finiteProjection x).comp hsub
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [criticalProj_eq_finiteProjection b hN]

/-- Pointwise convergence of the residual spectral projections `Q_N x → 0`. -/
theorem tendsto_residualProj_apply [CompleteSpace X] (b : HilbertBasis ℕ ℝ X) (x : X) :
    Tendsto (fun N ↦ residualProj b N x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := x)).sub (tendsto_criticalProj_apply b x)
  rw [sub_self] at h
  refine h.congr fun N ↦ ?_
  rw [residualProj_eq_id_sub, sub_apply, ContinuousLinearMap.id_apply]

/-- For any compact operator `L`, `Q_N ∘ L → 0` in operator norm as `N → ∞`. -/
theorem tendsto_residualProj_comp_of_isCompactOperator [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {L : X →L[ℝ] X} (hL : IsCompactOperator L) :
    Tendsto (fun N ↦ (residualProj b N).comp L) atTop (𝓝 0) :=
  ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator
    (fun N ↦ by rw [residualProj_def]; exact Submodule.starProjection_norm_le _)
    (tendsto_residualProj_apply b) L hL

private lemma tendsto_residualProj_comp_criticalProj_of_isCompactOperator [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {L : X →L[ℝ] X} (hL : IsCompactOperator L) :
    Tendsto (fun N ↦ ‖(residualProj b N).comp (L.comp (criticalProj b N))‖) atTop (𝓝 0) := by
  have hQL : Tendsto (fun N ↦ ‖(residualProj b N).comp L‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_residualProj_comp_of_isCompactOperator b hL)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hQL
  have hP : ‖criticalProj b N‖ ≤ 1 := by
    rw [criticalProj_def]
    exact Submodule.starProjection_norm_le _
  calc ‖(residualProj b N).comp (L.comp (criticalProj b N))‖
      = ‖((residualProj b N).comp L).comp (criticalProj b N)‖ := by
        rw [ContinuousLinearMap.comp_assoc]
    _ ≤ ‖(residualProj b N).comp L‖ * ‖criticalProj b N‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(residualProj b N).comp L‖ * 1 :=
        mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = ‖(residualProj b N).comp L‖ := mul_one _

private lemma tendsto_residualProj_comp_residualProj_of_isCompactOperator [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {L : X →L[ℝ] X} (hL : IsCompactOperator L) :
    Tendsto (fun N ↦ ‖(residualProj b N).comp (L.comp (residualProj b N))‖) atTop (𝓝 0) := by
  have hQL : Tendsto (fun N ↦ ‖(residualProj b N).comp L‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_residualProj_comp_of_isCompactOperator b hL)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hQL
  have hQ : ‖residualProj b N‖ ≤ 1 := by
    rw [residualProj_def]
    exact Submodule.starProjection_norm_le _
  calc ‖(residualProj b N).comp (L.comp (residualProj b N))‖
      = ‖((residualProj b N).comp L).comp (residualProj b N)‖ := by
        rw [ContinuousLinearMap.comp_assoc]
    _ ≤ ‖(residualProj b N).comp L‖ * ‖residualProj b N‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(residualProj b N).comp L‖ * 1 :=
        mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
    _ = ‖(residualProj b N).comp L‖ := mul_one _

private lemma tendsto_criticalProj_comp_residualProj_of_isCompactOperator [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {L : X →L[ℝ] X} (hL : IsCompactOperator L) :
    Tendsto (fun N ↦ ‖(criticalProj b N).comp (L.comp (residualProj b N))‖) atTop (𝓝 0) := by
  have h_adj : Tendsto (fun N ↦ ‖(residualProj b N).comp (L.adjoint.comp (criticalProj b N))‖)
      atTop (𝓝 0) :=
    tendsto_residualProj_comp_criticalProj_of_isCompactOperator b hL.adjoint
  refine h_adj.congr fun N ↦ ?_
  have hP_sa : (criticalProj b N).adjoint = criticalProj b N := by
    rw [criticalProj_def]
    exact (isSelfAdjoint_starProjection _).adjoint_eq
  have hQ_sa : (residualProj b N).adjoint = residualProj b N := by
    rw [residualProj_def]
    exact (isSelfAdjoint_starProjection _).adjoint_eq
  calc ‖(residualProj b N).comp (L.adjoint.comp (criticalProj b N))‖
      = ‖((criticalProj b N).comp (L.comp (residualProj b N))).adjoint‖ := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP_sa, hQ_sa,
          ContinuousLinearMap.comp_assoc]
    _ = ‖(criticalProj b N).comp (L.comp (residualProj b N))‖ :=
        ContinuousLinearMap.adjoint.norm_map _

/-- **Spillover Decay for General Compact Operators**: for any compact operator `L : X →L[ℝ] X`,
the three spillover blocks `Q_N L P_N`, `P_N L Q_N`, and `Q_N L Q_N` vanish in operator norm as
`N → ∞`. -/
theorem structural_spillover_decay_of_isCompactOperator [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {L : X →L[ℝ] X} (hL : IsCompactOperator L) :
    Tendsto (fun N ↦ ‖(residualProj b N).comp (L.comp (criticalProj b N))‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖(criticalProj b N).comp (L.comp (residualProj b N))‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖(residualProj b N).comp (L.comp (residualProj b N))‖) atTop (𝓝 0) :=
  ⟨tendsto_residualProj_comp_criticalProj_of_isCompactOperator b hL,
    tendsto_criticalProj_comp_residualProj_of_isCompactOperator b hL,
    tendsto_residualProj_comp_residualProj_of_isCompactOperator b hL⟩

/-- The finite-rank feedback perturbation `-B K₁ C` has finite range. -/
theorem hasFiniteRange_neg_feedback {m p : ℕ}
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ((-(B.comp (K₁.comp C)) : X →L[ℝ] X) : X →ₗ[ℝ] X).HasFiniteRange := by
  have hle : LinearMap.range ((B.comp (K₁.comp C) : X →L[ℝ] X) : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) :=
    LinearMap.range_comp_le_range (K₁.comp C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
  have _ : FiniteDimensional ℝ (LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :=
    LinearMap.finiteDimensional_range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
  have hfg : ((B.comp (K₁.comp C) : X →L[ℝ] X) : X →ₗ[ℝ] X).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
    exact Submodule.finiteDimensional_of_le hle
  exact hfg.neg

/-- The finite-rank feedback perturbation `-B K₁ C` is a compact operator. -/
theorem isCompactOperator_neg_feedback {m p : ℕ}
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsCompactOperator (-(B.comp (K₁.comp C))) :=
  (hasFiniteRange_neg_feedback B C K₁).isCompactOperator

/-- When `Aᵣ` is compact, the regular closed-loop perturbation `L_K = Aᵣ - B K₁ C` is compact. -/
theorem isCompactOperator_regularFeedbackOp {m p : ℕ} {Aᵣ : X →L[ℝ] X}
    (hAr : IsCompactOperator Aᵣ) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsCompactOperator (regularFeedbackOp Aᵣ B C K₁) := by
  rw [regularFeedbackOp_def, sub_eq_add_neg]
  exact hAr.add (isCompactOperator_neg_feedback B C K₁)

/-- **Proposition (Structural Decay of the Spillover Operators)**: for `L_K = -B K₁ C`, `L_K`
has finite rank and
`‖Q_N L_K P_N‖ → 0`, `‖P_N L_K Q_N‖ → 0`, `‖Q_N L_K Q_N‖ → 0` as `N → ∞`. -/
theorem structural_spillover_decay [CompleteSpace X] (b : HilbertBasis ℕ ℝ X) {m p : ℕ}
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let L_K : X →L[ℝ] X := -(B.comp (K₁.comp C))
    (L_K : X →ₗ[ℝ] X).HasFiniteRange ∧
      Tendsto (fun N ↦ ‖(residualProj b N).comp (L_K.comp (criticalProj b N))‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖(criticalProj b N).comp (L_K.comp (residualProj b N))‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖(residualProj b N).comp (L_K.comp (residualProj b N))‖) atTop (𝓝 0) :=
  ⟨hasFiniteRange_neg_feedback B C K₁,
    structural_spillover_decay_of_isCompactOperator b (isCompactOperator_neg_feedback B C K₁)⟩

/-- Spillover decay for `L_K = Aᵣ - B K₁ C` when the lower-order perturbation `Aᵣ` is
compact. -/
theorem structural_spillover_decay_compact_Ar [CompleteSpace X] (b : HilbertBasis ℕ ℝ X)
    {m p : ℕ} {Aᵣ : X →L[ℝ] X} (hAr : IsCompactOperator Aᵣ)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let L_K : X →L[ℝ] X := regularFeedbackOp Aᵣ B C K₁
    IsCompactOperator L_K ∧
      Tendsto (fun N ↦ ‖(residualProj b N).comp (L_K.comp (criticalProj b N))‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖(criticalProj b N).comp (L_K.comp (residualProj b N))‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖(residualProj b N).comp (L_K.comp (residualProj b N))‖) atTop (𝓝 0) :=
  have hL : IsCompactOperator (regularFeedbackOp Aᵣ B C K₁) :=
    isCompactOperator_regularFeedbackOp hAr B C K₁
  ⟨hL, structural_spillover_decay_of_isCompactOperator b hL⟩

end StructuralSpillover

/-! ### Section 7.2: Asymptotic verification of the stability certificate -/

section AutomaticCertification

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Operator-norm identity `‖Π^{1/2}‖² = ‖Π‖` for a critical Lyapunov weight `Π`. -/
theorem opNorm_criticalWeightSqrt_sq {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    ‖criticalWeightSqrt hP‖ ^ 2 = ‖P‖ := by
  let S := criticalWeightSqrt hP
  have h1 : ‖S.adjoint.comp S‖ = ‖S‖ * ‖S‖ := ContinuousLinearMap.norm_adjoint_comp_self S
  have h2 : S.adjoint.comp S = P := by
    rw [(criticalWeightSqrt_isSelfAdjoint hP).adjoint_eq, criticalWeightSqrt_sq hP]
  rw [h2] at h1
  rw [sq, h1]

/-- Self-adjointness of `Π^{-1/2}`. -/
theorem criticalWeightInvSqrt_isSelfAdjoint {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    IsSelfAdjoint (criticalWeightInvSqrt hP) := by
  let S := criticalWeightSqrt hP
  let T := criticalWeightInvSqrt hP
  have hST : S.comp T = ContinuousLinearMap.id ℝ (criticalSubspace b N) :=
    criticalWeightSqrt_comp_invSqrt hP
  have hST_adj : T.adjoint.comp S = ContinuousLinearMap.id ℝ (criticalSubspace b N) := by
    have hadj := congrArg ContinuousLinearMap.adjoint hST
    rw [ContinuousLinearMap.adjoint_comp, (criticalWeightSqrt_isSelfAdjoint hP).adjoint_eq,
      ContinuousLinearMap.adjoint_id] at hadj
    exact hadj
  have hT_adj : T.adjoint = T := by
    calc T.adjoint
        = T.adjoint.comp (ContinuousLinearMap.id ℝ (criticalSubspace b N)) := by
          rw [ContinuousLinearMap.comp_id]
      _ = T.adjoint.comp (S.comp T) := by rw [hST]
      _ = (T.adjoint.comp S).comp T := by rw [ContinuousLinearMap.comp_assoc]
      _ = (ContinuousLinearMap.id ℝ (criticalSubspace b N)).comp T := by rw [hST_adj]
      _ = T := by rw [ContinuousLinearMap.id_comp]
  exact ContinuousLinearMap.isSelfAdjoint_iff'.mpr hT_adj

/-- Operator-norm identity `‖Π^{-1/2}‖² = ‖Π⁻¹‖` for a critical Lyapunov weight `Π`. -/
theorem opNorm_criticalWeightInvSqrt_sq {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    ‖criticalWeightInvSqrt hP‖ ^ 2 = ‖criticalWeightInv hP‖ := by
  let T := criticalWeightInvSqrt hP
  have h1 : ‖T.adjoint.comp T‖ = ‖T‖ * ‖T‖ := ContinuousLinearMap.norm_adjoint_comp_self T
  have h2 : T.adjoint.comp T = criticalWeightInv hP := by
    rw [(criticalWeightInvSqrt_isSelfAdjoint hP).adjoint_eq, criticalWeightInvSqrt_sq hP]
  rw [h2] at h1
  rw [sq, h1]

/-- For compact `L` and `d_- > 0`, the residual dissipation margin satisfies
`μ_{s,N} = d_- λ_{N+1} - ℓ_{s,N} → +∞` as `N → ∞`. -/
theorem tendsto_residualMargin_atTop_of_isCompactOperator [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    {L : X →L[ℝ] X} (hL : IsCompactOperator L) {dMinus : ℝ} (hdMinus : 0 < dMinus) :
    Tendsto (fun N ↦ residualMargin b lam L dMinus N) atTop atTop := by
  have hlam : Tendsto (fun N ↦ dMinus * lam N) atTop atTop := htend.const_mul_atTop hdMinus
  have hQQ : Tendsto (fun N ↦ ‖(residualProj b N).comp (L.comp (residualProj b N))‖) atTop
      (𝓝 0) :=
    (structural_spillover_decay_of_isCompactOperator b hL).2.2
  rw [tendsto_atTop_atTop] at hlam ⊢
  intro M
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hQQ.eventually_le_const (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N₂, hN₂⟩ := hlam (M + 1)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 : residualAntidissip b L N ≤ 1 :=
    (residualAntidissip_le_norm b L N).trans (hN₁ N ((le_max_left N₁ N₂).trans hN))
  have h2 : M + 1 ≤ dMinus * lam N := hN₂ N ((le_max_right N₁ N₂).trans hN)
  rw [residualMargin_def]
  linarith

/-- **Theorem (Asymptotic Verification of the Stability Certificate, square-root-bound form)**:
under uniform lower bound `μ_{c,N} ≥ μ_{c,low} > 0` and uniform upper bounds on `‖Π_N^{1/2}‖` and
`‖Π_N^{-1/2}‖`, the small-gain condition holds for all sufficiently large `N`. -/
theorem automatic_certification_of_sqrt_bounds [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    {L : X →L[ℝ] X} (hL : IsCompactOperator L) {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N → SatisfiesCriticalLMI b lam L dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_sqrt : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖criticalWeightSqrt (hLMI N hN).isCriticalWeight‖ ≤ C₁ ∧
      ‖criticalWeightInvSqrt (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    ∃ N₁, N₀ ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam L dMinus N ∧
      weightedGammaCS L (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC L (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam L dMinus N ∧
      ∃ η > 0, (weightedGammaCS L (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC L (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam L dMinus N := by
  obtain ⟨μcLow, hμcLow_pos, hμc_low⟩ := hμc
  obtain ⟨C₁, C₂, hC₁₂⟩ := hP_sqrt
  have hC₁_nonneg : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁₂ N₀ le_rfl).1
  have hC₂_nonneg : 0 ≤ C₂ := (norm_nonneg _).trans (hC₁₂ N₀ le_rfl).2
  obtain ⟨hQP, hPQ, _⟩ := structural_spillover_decay_of_isCompactOperator b hL
  have h_prod_tend : Tendsto (fun N ↦
      (C₁ * ‖(criticalProj b N).comp (L.comp (residualProj b N))‖) *
        (‖(residualProj b N).comp (L.comp (criticalProj b N))‖ * C₂)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := C₁)).mul hPQ
    have h2 := hQP.mul (tendsto_const_nhds (x := C₂))
    simpa only [mul_zero, zero_mul] using h1.mul h2
  have hμs_tend := tendsto_residualMargin_atTop_of_isCompactOperator b htend hL hdMinus
  obtain ⟨N_prod, hN_prod⟩ := eventually_atTop.mp (h_prod_tend.eventually_lt_const hμcLow_pos)
  obtain ⟨N_μs, hN_μs⟩ := eventually_atTop.mp (hμs_tend.eventually_ge_atTop (1 : ℝ))
  refine ⟨max N₀ (max N_prod N_μs), le_max_left _ _, fun N hN₀ hN ↦ ?_⟩
  have hN_prod_le : N_prod ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_μs_le : N_μs ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hμs_ge_one : 1 ≤ residualMargin b lam L dMinus N := hN_μs N hN_μs_le
  have hμs_pos : 0 < residualMargin b lam L dMinus N := zero_lt_one.trans_le hμs_ge_one
  have hP_N := (hLMI N hN₀).isCriticalWeight
  have hC := hC₁₂ N hN₀
  have hcs_le : weightedGammaCS L hP_N ≤
      C₁ * ‖(criticalProj b N).comp (L.comp (residualProj b N))‖ :=
    (weightedGammaCS_le L hP_N).trans (mul_le_mul_of_nonneg_right hC.1 (norm_nonneg _))
  have hsc_le : weightedGammaSC L hP_N ≤
      ‖(residualProj b N).comp (L.comp (criticalProj b N))‖ * C₂ :=
    (weightedGammaSC_le L hP_N).trans (mul_le_mul_of_nonneg_left hC.2 (norm_nonneg _))
  have hprod_le : weightedGammaCS L hP_N * weightedGammaSC L hP_N ≤
      (C₁ * ‖(criticalProj b N).comp (L.comp (residualProj b N))‖) *
        (‖(residualProj b N).comp (L.comp (criticalProj b N))‖ * C₂) :=
    mul_le_mul hcs_le hsc_le (weightedGammaSC_nonneg L hP_N)
      (mul_nonneg hC₁_nonneg (norm_nonneg _))
  have hprod_lt_low : weightedGammaCS L hP_N * weightedGammaSC L hP_N < μcLow :=
    hprod_le.trans_lt (hN_prod N hN_prod_le)
  have hlow_le_rhs : μcLow ≤ μc N * residualMargin b lam L dMinus N := by
    calc μcLow = μcLow * 1 := (mul_one _).symm
      _ ≤ μc N * residualMargin b lam L dMinus N :=
        mul_le_mul (hμc_low N hN₀) hμs_ge_one zero_le_one (hμcLow_pos.le.trans (hμc_low N hN₀))
  have hsg : weightedGammaCS L hP_N * weightedGammaSC L hP_N <
      μc N * residualMargin b lam L dMinus N :=
    hprod_lt_low.trans_le hlow_le_rhs
  refine ⟨hμs_pos, hsg, ?_⟩
  exact (smallGain_iff_exists_eta (hLMI N hN₀).mu_pos hμs_pos
    (weightedGammaCS_nonneg L hP_N) (weightedGammaSC_nonneg L hP_N)).mp hsg

/-- **Theorem (Asymptotic Verification of the Stability Certificate)**: if `L` is compact, `λ_N
→ +∞`, `d_- > 0`,
`inf_{N ≥ N₀} μ_{c,N} > 0`, and `sup_{N ≥ N₀} ‖Π_N‖ < ∞`, `sup_{N ≥ N₀} ‖Π_N⁻¹‖ < ∞`, then for
all sufficiently large `N`, `μ_{s,N} > 0`, `γ_{cs,N} γ_{sc,N} < μ_{c,N} μ_{s,N}`, and the
small-gain condition of `critical_residual_stability_certificate` holds. -/
theorem automatic_certification [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    {L : X →L[ℝ] X} (hL : IsCompactOperator L) {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N → SatisfiesCriticalLMI b lam L dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    ∃ N₁, N₀ ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam L dMinus N ∧
      weightedGammaCS L (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC L (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam L dMinus N ∧
      ∃ η > 0, (weightedGammaCS L (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC L (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam L dMinus N := by
  obtain ⟨C₁, C₂, hC⟩ := hP_bdd
  refine automatic_certification_of_sqrt_bounds b htend hL hdMinus P_N μc hLMI hμc
    ⟨Real.sqrt C₁, Real.sqrt C₂, fun N hN ↦ ⟨?_, ?_⟩⟩
  · have hsq : ‖criticalWeightSqrt (hLMI N hN).isCriticalWeight‖ ^ 2 ≤ C₁ := by
      rw [opNorm_criticalWeightSqrt_sq]
      exact (hC N hN).1
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · have hsq : ‖criticalWeightInvSqrt (hLMI N hN).isCriticalWeight‖ ^ 2 ≤ C₂ := by
      rw [opNorm_criticalWeightInvSqrt_sq]
      exact (hC N hN).2
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Explicit `iInf`/`iSup` wrapper for `automatic_certification` matching the literal
`\inf_{N ≥ N₀} μ_{c,N} > 0` and `\sup_{N ≥ N₀} ‖Π_N‖ < ∞`, `\sup_{N ≥ N₀} ‖Π_N⁻¹‖ < ∞`
notation. -/
theorem automatic_certification_iInf_iSup [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    {L : X →L[ℝ] X} (hL : IsCompactOperator L) {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N → SatisfiesCriticalLMI b lam L dMinus dPlus N (P_N N) (μc N))
    (hμc_inf : 0 < ⨅ N : {N : ℕ // N₀ ≤ N}, μc N.1)
    (hP_bdd : BddAbove (Set.range fun N : {N : ℕ // N₀ ≤ N} ↦ ‖P_N N.1‖))
    (hPinv_bdd : BddAbove (Set.range fun N : {N : ℕ // N₀ ≤ N} ↦
      ‖criticalWeightInv (hLMI N.1 N.2).isCriticalWeight‖)) :
    ∃ N₁, N₀ ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam L dMinus N ∧
      weightedGammaCS L (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC L (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam L dMinus N ∧
      ∃ η > 0, (weightedGammaCS L (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC L (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam L dMinus N := by
  have hbelow : BddBelow (Set.range fun N : {N : ℕ // N₀ ≤ N} ↦ μc N.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨N, hN⟩, rfl⟩
    exact (hLMI N hN).mu_pos.le
  refine automatic_certification b htend hL hdMinus P_N μc hLMI
    ⟨⨅ N : {N : ℕ // N₀ ≤ N}, μc N.1, hμc_inf, fun N hN ↦
      ciInf_le hbelow ⟨N, hN⟩⟩
    ⟨⨆ N : {N : ℕ // N₀ ≤ N}, ‖P_N N.1‖,
      ⨆ N : {N : ℕ // N₀ ≤ N}, ‖criticalWeightInv (hLMI N.1 N.2).isCriticalWeight‖,
      fun N hN ↦ ⟨le_ciSup hP_bdd ⟨N, hN⟩, le_ciSup hPinv_bdd ⟨N, hN⟩⟩⟩

/-- Specialization of `automatic_certification` to `L_K = -B K₁ C`. -/
theorem automatic_certification_feedback [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    {m p : ℕ} (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N →
      SatisfiesCriticalLMI b lam (-(B.comp (K₁.comp C))) dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    ∃ N₁, N₀ ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam (-(B.comp (K₁.comp C))) dMinus N ∧
      weightedGammaCS (-(B.comp (K₁.comp C))) (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC (-(B.comp (K₁.comp C))) (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam (-(B.comp (K₁.comp C))) dMinus N ∧
      ∃ η > 0, (weightedGammaCS (-(B.comp (K₁.comp C))) (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC (-(B.comp (K₁.comp C))) (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam (-(B.comp (K₁.comp C))) dMinus N :=
  automatic_certification b htend (isCompactOperator_neg_feedback B C K₁) hdMinus P_N μc
    hLMI hμc hP_bdd

/-- Specialization of `automatic_certification` to `L_K = Aᵣ - B K₁ C` for compact `Aᵣ`. -/
theorem automatic_certification_compact_Ar [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    {m p : ℕ} {Aᵣ : X →L[ℝ] X} (hAr : IsCompactOperator Aᵣ)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N →
      SatisfiesCriticalLMI b lam (regularFeedbackOp Aᵣ B C K₁) dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    ∃ N₁, N₀ ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam (regularFeedbackOp Aᵣ B C K₁) dMinus N ∧
      weightedGammaCS (regularFeedbackOp Aᵣ B C K₁) (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC (regularFeedbackOp Aᵣ B C K₁) (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam (regularFeedbackOp Aᵣ B C K₁) dMinus N ∧
      ∃ η > 0, (weightedGammaCS (regularFeedbackOp Aᵣ B C K₁) (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC (regularFeedbackOp Aᵣ B C K₁)
            (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam (regularFeedbackOp Aᵣ B C K₁) dMinus N :=
  automatic_certification b htend (isCompactOperator_regularFeedbackOp hAr B C K₁) hdMinus P_N
    μc hLMI hμc hP_bdd

end AutomaticCertification

/-! ### Section 7.3: Structural finite-to-infinite lifting -/

section FiniteToInfiniteLifting

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Structural finite-to-infinite lifting for an arbitrary compact lower-order operator `L`. -/
theorem finite_to_infinite_lifting_of_isCompactOperator [CompleteSpace X]
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {L : X →L[ℝ] X} (hL : IsCompactOperator L) {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N → SatisfiesCriticalLMI b lam L dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    (∃ N₁, max N₀ 1 ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam L dMinus N ∧
      weightedGammaCS L (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC L (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam L dMinus N ∧
      ∃ η > 0, (weightedGammaCS L (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC L (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam L dMinus N) ∧
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
      ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
        IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  obtain ⟨N₁, hN₁_ge, hcert⟩ :=
    automatic_certification b htend hL hdMinus P_N μc hLMI hμc hP_bdd
  let Nstar : ℕ := max N₁ 1
  have hNstar_ge : max N₀ 1 ≤ Nstar := max_le_max hN₁_ge le_rfl
  have hN₀_le : N₀ ≤ Nstar := (le_max_left N₀ 1).trans hNstar_ge
  have hN₁_le : N₁ ≤ Nstar := le_max_left N₁ 1
  obtain ⟨hμs, hsg, _⟩ := hcert Nstar hN₀_le hN₁_le
  refine ⟨⟨Nstar, hNstar_ge, fun N hN₀ hN ↦ hcert N hN₀ (hN₁_le.trans hN)⟩, ?_⟩
  exact explicit_small_gain_criterion hA₀ hmono hb hdMinus (hLMI Nstar hN₀_le) hμs hsg

/-- **Theorem (Structural Finite-to-Infinite Lifting)**:
under the compatibility condition `A₁ = B K₀ C` and the asymptotic certification hypotheses for
`L_K = -B K₁ C`, the singular reaction term vanishes, singular evolution solutions coincide with
strong regular solutions, all hypotheses of `critical_residual_stability_certificate` hold for
every `N ≥ N★ ≥ 1`, and every regular evolution family is uniformly exponentially stable. -/
theorem finite_to_infinite_lifting [CompleteSpace X]
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {m p : ℕ} {A₁ : X →L[ℝ] X}
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    {K₀ K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hcompat : A₁ = B.comp (K₀.comp C))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N →
      SatisfiesCriticalLMI b lam (-(B.comp (K₁.comp C))) dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    let L_K : X →L[ℝ] X := -(B.comp (K₁.comp C))
    compatibilityDefect A₁ B C K₀ = 0 ∧
    (∀ {T : ℝ} {α β : ℝ → ℝ},
      IsAdmissibleTemporal T α β dMinus dPlus →
      ∀ {z₀ : X} {z z' : ℝ → X},
        IsSingularEvolutionSolution T α (temporalRatio α β) A₀
          (compatibilityDefect A₁ B C K₀) L_K z₀ z z' ↔
          IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀ L_K z z' ∧ z 0 = z₀) ∧
    (∃ N₁, max N₀ 1 ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam L_K dMinus N ∧
      weightedGammaCS L_K (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC L_K (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam L_K dMinus N ∧
      ∃ η > 0, (weightedGammaCS L_K (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC L_K (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam L_K dMinus N) ∧
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
      ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
        IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L_K 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  have hdef : compatibilityDefect A₁ B C K₀ = 0 :=
    (compatibilityDefect_eq_zero_iff A₁ B C K₀).mpr hcompat
  have heq : ∀ {T : ℝ} {α β : ℝ → ℝ}, IsAdmissibleTemporal T α β dMinus dPlus →
      ∀ {z₀ : X} {z z' : ℝ → X},
        IsSingularEvolutionSolution T α (temporalRatio α β) A₀
          (compatibilityDefect A₁ B C K₀) (-(B.comp (K₁.comp C))) z₀ z z' ↔
          IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀
            (-(B.comp (K₁.comp C))) z z' ∧ z 0 = z₀ := by
    intro T α β h_adm z₀ z z'
    have hiff := isSingularEvolutionSolution_iff_isStrongRegularSolutionOn h_adm
      (A₀ := A₀) (Aᵣ := (0 : X →L[ℝ] X)) (K₁ := K₁) hcompat (z₀ := z₀) (z := z) (z' := z')
    simpa only [regularFeedbackOp_def, zero_sub] using hiff
  obtain ⟨hcert, hstab⟩ := finite_to_infinite_lifting_of_isCompactOperator hA₀ b hmono htend hb
    (isCompactOperator_neg_feedback B C K₁) hdMinus P_N μc hLMI hμc hP_bdd
  exact ⟨hdef, heq, hcert, hstab⟩

/-- Structural finite-to-infinite lifting for `L_K = Aᵣ - B K₁ C` with compact `Aᵣ`. -/
theorem finite_to_infinite_lifting_compact_Ar [CompleteSpace X]
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {m p : ℕ} {A₁ Aᵣ : X →L[ℝ] X} (hAr : IsCompactOperator Aᵣ)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    {K₀ K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hcompat : A₁ = B.comp (K₀.comp C))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hLMI : ∀ N, N₀ ≤ N →
      SatisfiesCriticalLMI b lam (regularFeedbackOp Aᵣ B C K₁) dMinus dPlus N (P_N N) (μc N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hLMI N hN).isCriticalWeight‖ ≤ C₂) :
    let L_K : X →L[ℝ] X := regularFeedbackOp Aᵣ B C K₁
    compatibilityDefect A₁ B C K₀ = 0 ∧
    (∀ {T : ℝ} {α β : ℝ → ℝ},
      IsAdmissibleTemporal T α β dMinus dPlus →
      ∀ {z₀ : X} {z z' : ℝ → X},
        IsSingularEvolutionSolution T α (temporalRatio α β) A₀
          (compatibilityDefect A₁ B C K₀) L_K z₀ z z' ↔
          IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀ L_K z z' ∧ z 0 = z₀) ∧
    (∃ N₁, max N₀ 1 ≤ N₁ ∧ ∀ N (hN₀ : N₀ ≤ N), N₁ ≤ N →
      0 < residualMargin b lam L_K dMinus N ∧
      weightedGammaCS L_K (hLMI N hN₀).isCriticalWeight *
        weightedGammaSC L_K (hLMI N hN₀).isCriticalWeight <
        μc N * residualMargin b lam L_K dMinus N ∧
      ∃ η > 0, (weightedGammaCS L_K (hLMI N hN₀).isCriticalWeight +
          η * weightedGammaSC L_K (hLMI N hN₀).isCriticalWeight) ^ 2 <
        4 * η * μc N * residualMargin b lam L_K dMinus N) ∧
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
      ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
        IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L_K 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  have hdef : compatibilityDefect A₁ B C K₀ = 0 :=
    (compatibilityDefect_eq_zero_iff A₁ B C K₀).mpr hcompat
  have heq : ∀ {T : ℝ} {α β : ℝ → ℝ}, IsAdmissibleTemporal T α β dMinus dPlus →
      ∀ {z₀ : X} {z z' : ℝ → X},
        IsSingularEvolutionSolution T α (temporalRatio α β) A₀
          (compatibilityDefect A₁ B C K₀) (regularFeedbackOp Aᵣ B C K₁) z₀ z z' ↔
          IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀
            (regularFeedbackOp Aᵣ B C K₁) z z' ∧ z 0 = z₀ :=
    fun h_adm ↦ isSingularEvolutionSolution_iff_isStrongRegularSolutionOn h_adm hcompat
  obtain ⟨hcert, hstab⟩ := finite_to_infinite_lifting_of_isCompactOperator hA₀ b hmono htend hb
    (isCompactOperator_regularFeedbackOp hAr B C K₁) hdMinus P_N μc hLMI hμc hP_bdd
  exact ⟨hdef, heq, hcert, hstab⟩

end FiniteToInfiniteLifting

/-! ### Section 8: Constructive static output feedback synthesis -/

section ConstructiveSynthesis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Proposition (Construction of the Compatibility Feedback)**: under `ker C ≤ ker A₁` and
`range A₁ ≤ range B`, the
constructive gain `K₀ = compatibilityGain A₁ B C hker hrange` satisfies `A₁ = B K₀ C`, so the
compatibility defect vanishes and singular closed-loop solutions reduce to strong regular
solutions. -/
theorem compatibility_feedback_construction {m p : ℕ} (A₁ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :
    let K₀ := compatibilityGain A₁ B C hker hrange
    A₁ = B.comp (K₀.comp C) ∧
      compatibilityDefect A₁ B C K₀ = 0 ∧
      ∀ {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ},
        IsAdmissibleTemporal T α β dMinus dPlus →
        ∀ {A₀ : X →ₗ.[ℝ] X} {Aᵣ : X →L[ℝ] X}
          {K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
          {z₀ : X} {z z' : ℝ → X},
          IsSingularEvolutionSolution T α (temporalRatio α β) A₀
            (compatibilityDefect A₁ B C K₀) (regularFeedbackOp Aᵣ B C K₁) z₀ z z' ↔
            IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀
              (regularFeedbackOp Aᵣ B C K₁) z z' ∧ z 0 = z₀ := by
  have hcompat : A₁ = B.comp ((compatibilityGain A₁ B C hker hrange).comp C) :=
    compatibilityGain_spec A₁ B C hker hrange
  refine ⟨hcompat, (compatibilityDefect_eq_zero_iff A₁ B C _).mpr hcompat, ?_⟩
  intro T α β dMinus dPlus h_adm A₀ Aᵣ K₁ z₀ z z'
  exact isSingularEvolutionSolution_iff_isStrongRegularSolutionOn h_adm hcompat

private lemma blockGcc_convex_comb (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X)
    (N : ℕ) (dMinus dPlus θ : ℝ) (x_c : criticalSubspace b N) :
    blockGcc b lam L N ((1 - θ) * dMinus + θ * dPlus) x_c =
      (1 - θ) • blockGcc b lam L N dMinus x_c + θ • blockGcc b lam L N dPlus x_c := by
  ext1
  simp only [Submodule.coe_add, Submodule.coe_smul, coe_blockGcc_apply]
  have h1 : (-((1 - θ) * dMinus + θ * dPlus)) • (criticalPrincipalOp b lam N x_c : X) =
      (1 - θ) • ((-dMinus) • (criticalPrincipalOp b lam N x_c : X)) +
      θ • ((-dPlus) • (criticalPrincipalOp b lam N x_c : X)) := by
    rw [neg_smul, neg_smul, neg_smul, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_add,
      ← add_smul]
  have h2 : criticalProj b N (L (x_c : X)) =
      (1 - θ) • criticalProj b N (L (x_c : X)) + θ • criticalProj b N (L (x_c : X)) := by
    rw [← add_smul, show (1 - θ) + θ = 1 by ring, one_smul]
  rw [smul_sub, smul_sub, h1]
  conv_lhs => rw [h2]
  abel

/-- Endpoint LMI convexity lemma: if `Π` is a critical weight with `μ_c > 0` satisfying the
critical LMI at the two endpoints `d_-` and `d_+`, then `SatisfiesCriticalLMI` holds uniformly
for all `d ∈ [d_-, d_+]`. -/
theorem satisfiesCriticalLMI_of_endpoints (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X)
    {dMinus dPlus : ℝ} {N : ℕ} {P : criticalSubspace b N →L[ℝ] criticalSubspace b N}
    {μc : ℝ} (hP : IsCriticalWeight b N P) (hμc : 0 < μc)
    (hLMI_minus : P.comp (blockGcc b lam L N dMinus) +
      (blockGcc b lam L N dMinus).adjoint.comp P ≤ -((2 * μc) • P))
    (hLMI_plus : P.comp (blockGcc b lam L N dPlus) +
      (blockGcc b lam L N dPlus).adjoint.comp P ≤ -((2 * μc) • P)) :
    SatisfiesCriticalLMI b lam L dMinus dPlus N P μc := by
  rw [satisfiesCriticalLMI_iff_inner]
  refine ⟨hP, hμc, fun d hd x_c ↦ ?_⟩
  have hinner_endpoint (d₀ : ℝ)
      (h : P.comp (blockGcc b lam L N d₀) + (blockGcc b lam L N d₀).adjoint.comp P ≤
        -((2 * μc) • P)) :
      2 * ⟪P (blockGcc b lam L N d₀ x_c), x_c⟫_ℝ ≤ -2 * μc * ⟪P x_c, x_c⟫_ℝ := by
    have hpos := (ContinuousLinearMap.le_def.mp h).inner_nonneg_left x_c
    have hadj : ⟪(blockGcc b lam L N d₀).adjoint (P x_c), x_c⟫_ℝ =
        ⟪P (blockGcc b lam L N d₀ x_c), x_c⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
        ← ContinuousLinearMap.adjoint_inner_right P, hP.isSelfAdjoint.adjoint_eq]
    simp only [sub_apply, neg_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, inner_neg_left, inner_smul_left,
      inner_add_left, starRingEnd_apply, star_trivial, hadj] at hpos
    linarith
  have hminus := hinner_endpoint dMinus hLMI_minus
  have hplus := hinner_endpoint dPlus hLMI_plus
  rcases eq_or_lt_of_le (hd.1.trans hd.2) with heq | hlt
  · have hd_eq : d = dMinus := le_antisymm (hd.2.trans_eq heq.symm) hd.1
    rwa [hd_eq]
  · have hdiff : 0 < dPlus - dMinus := sub_pos.mpr hlt
    let θ : ℝ := (d - dMinus) / (dPlus - dMinus)
    have hθ_nonneg : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hd.1) hdiff.le
    have hθ_le_one : θ ≤ 1 := (div_le_one hdiff).mpr (sub_le_sub_right hd.2 dMinus)
    have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le_one
    have hd_comb : (1 - θ) * dMinus + θ * dPlus = d := by
      dsimp only [θ]
      field_simp [hdiff.ne']
      ring
    have hG_comb : blockGcc b lam L N d x_c =
        (1 - θ) • blockGcc b lam L N dMinus x_c + θ • blockGcc b lam L N dPlus x_c := by
      conv_lhs => rw [← hd_comb]
      exact blockGcc_convex_comb b lam L N dMinus dPlus θ x_c
    simp only [hG_comb, map_add, map_smul, inner_add_left, inner_smul_left,
      starRingEnd_apply, star_trivial]
    nlinarith

/-- **Proposition (Critical Static Output Feedback Design)**:
if `(P, μ_c)` satisfies the critical LMI for `L_K = Aᵣ - B K₁ C` at the two endpoints `d_-` and
`d_+`, then `SatisfiesCriticalLMI` holds uniformly on `[d_-, d_+]` and the finite-dimensional
critical subsystem is uniformly exponentially stable. -/
theorem critical_sof_design (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ)
    {m p : ℕ} (Aᵣ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (hP : IsCriticalWeight b N P) (hμc : 0 < μc)
    (hLMI_minus : P.comp (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dMinus) +
      (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dMinus).adjoint.comp P ≤ -((2 * μc) • P))
    (hLMI_plus : P.comp (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dPlus) +
      (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dPlus).adjoint.comp P ≤ -((2 * μc) • P)) :
    let L_K : X →L[ℝ] X := regularFeedbackOp Aᵣ B C K₁
    SatisfiesCriticalLMI b lam L_K dMinus dPlus N P μc ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        (∀ x_c : criticalSubspace b N,
          c₁ * ‖x_c‖ ^ 2 ≤ ⟪P x_c, x_c⟫_ℝ ∧ ⟪P x_c, x_c⟫_ℝ ≤ c₂ * ‖x_c‖ ^ 2) ∧
        ∀ {s T : ℝ} {d : ℝ → ℝ} {z_c z_c' : ℝ → criticalSubspace b N},
          0 ≤ s → s ≤ T → IsAdmissibleTrajectory dMinus dPlus d →
          ContinuousOn z_c (Set.Icc s T) → IntegrableOn z_c' (Set.Ioo s T) volume →
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z_c z_c' 1 →
          (∀ᵐ t ∂(volume.restrict (Set.Ioo s T)), z_c' t = blockGcc b lam L_K N (d t) (z_c t)) →
          ∀ t ∈ Set.Icc s T,
            ‖z_c t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-μc * (t - s)) * ‖z_c s‖ ∧
              ⟪P (z_c t), z_c t⟫_ℝ ≤ Real.exp (-2 * μc * (t - s)) * ⟪P (z_c s), z_c s⟫_ℝ := by
  have hLMI := satisfiesCriticalLMI_of_endpoints b lam (regularFeedbackOp Aᵣ B C K₁) hP hμc
    hLMI_minus hLMI_plus
  exact ⟨hLMI, critical_quadratic_certificate hLMI⟩

/-- **Constructive Static Output Feedback Synthesis** (Subsection 8.3,
): under geometric factorization compatibility
(`ker C ≤ ker A₁`, `range A₁ ≤ range B`), endpoint critical LMIs at `d_-` and `d_+`, positive
residual margin `μ_s > 0`, and the explicit small-gain condition `γ_{cs} γ_{sc} < μ_c μ_s`,
the constructive gain `K₀ = compatibilityGain A₁ B C hker hrange` removes the singular term and
the regularized closed-loop system is uniformly exponentially stable. -/
theorem constructive_sof_synthesis [CompleteSpace X]
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {m p : ℕ} (A₁ Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} {μc : ℝ}
    (hP : IsCriticalWeight b N P) (hμc : 0 < μc)
    (hLMI_minus : P.comp (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dMinus) +
      (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dMinus).adjoint.comp P ≤ -((2 * μc) • P))
    (hLMI_plus : P.comp (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dPlus) +
      (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dPlus).adjoint.comp P ≤ -((2 * μc) • P))
    (hμs : 0 < residualMargin b lam (regularFeedbackOp Aᵣ B C K₁) dMinus N)
    (hsg : weightedGammaCS (regularFeedbackOp Aᵣ B C K₁) hP *
      weightedGammaSC (regularFeedbackOp Aᵣ B C K₁) hP <
      μc * residualMargin b lam (regularFeedbackOp Aᵣ B C K₁) dMinus N) :
    let K₀ := compatibilityGain A₁ B C hker hrange
    let L_K := regularFeedbackOp Aᵣ B C K₁
    A₁ = B.comp (K₀.comp C) ∧
      compatibilityDefect A₁ B C K₀ = 0 ∧
      (∀ {T : ℝ} {α β : ℝ → ℝ}, IsAdmissibleTemporal T α β dMinus dPlus →
        ∀ {z₀ : X} {z z' : ℝ → X},
          IsSingularEvolutionSolution T α (temporalRatio α β) A₀
            (compatibilityDefect A₁ B C K₀) L_K z₀ z z' ↔
            IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀ L_K z z' ∧ z 0 = z₀) ∧
      SatisfiesCriticalLMI b lam L_K dMinus dPlus N P μc ∧
      ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
        ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
          IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L_K 𝒰 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  obtain ⟨hcompat, hdef, heq⟩ := compatibility_feedback_construction A₁ B C hker hrange
  obtain ⟨hLMI, _⟩ := critical_sof_design b lam Aᵣ B C K₁ hP hμc hLMI_minus hLMI_plus
  have hstab := explicit_small_gain_criterion hA₀ hmono hb hdMinus hLMI hμs hsg
  exact ⟨hcompat, hdef, fun h_adm ↦ heq h_adm, hLMI, hstab⟩

/-- Asymptotic constructive synthesis procedure (Subsection 8.3): combining
`compatibility_feedback_construction`, endpoint critical LMIs for `N ≥ N₀`, and
`finite_to_infinite_lifting_compact_Ar` produces `K₀` and uniform exponential stability constants
`M ≥ 1`, `ω > 0` without checking the residual small-gain inequality at a fixed `N`. -/
theorem constructive_sof_synthesis_asymptotic [CompleteSpace X]
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop)
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n)
    {m p : ℕ} (A₁ Aᵣ : X →L[ℝ] X) (hAr : IsCompactOperator Aᵣ)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {N₀ : ℕ} (P_N : ∀ N : ℕ, criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℕ → ℝ)
    (hP : ∀ N, N₀ ≤ N → IsCriticalWeight b N (P_N N))
    (hμc : ∃ μcLow > 0, ∀ N, N₀ ≤ N → μcLow ≤ μc N)
    (hLMI_minus : ∀ N, N₀ ≤ N →
      (P_N N).comp (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dMinus) +
        (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dMinus).adjoint.comp (P_N N) ≤
        -((2 * μc N) • P_N N))
    (hLMI_plus : ∀ N, N₀ ≤ N →
      (P_N N).comp (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dPlus) +
        (blockGcc b lam (regularFeedbackOp Aᵣ B C K₁) N dPlus).adjoint.comp (P_N N) ≤
        -((2 * μc N) • P_N N))
    (hP_bdd : ∃ C₁ C₂ : ℝ, ∀ N (hN : N₀ ≤ N),
      ‖P_N N‖ ≤ C₁ ∧ ‖criticalWeightInv (hP N hN)‖ ≤ C₂) :
    let K₀ := compatibilityGain A₁ B C hker hrange
    let L_K := regularFeedbackOp Aᵣ B C K₁
    A₁ = B.comp (K₀.comp C) ∧
      compatibilityDefect A₁ B C K₀ = 0 ∧
      (∀ {T : ℝ} {α β : ℝ → ℝ}, IsAdmissibleTemporal T α β dMinus dPlus →
        ∀ {z₀ : X} {z z' : ℝ → X},
          IsSingularEvolutionSolution T α (temporalRatio α β) A₀
            (compatibilityDefect A₁ B C K₀) L_K z₀ z z' ↔
            IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀ L_K z z' ∧ z 0 = z₀) ∧
      ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
        ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → X →L[ℝ] X},
          IsAdmissibleTrajectory dMinus dPlus d → IsRegularEvolutionFamily d A₀ L_K 𝒰 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  obtain ⟨hcompat, _, _⟩ := compatibility_feedback_construction A₁ B C hker hrange
  obtain ⟨μcLow, hμcLow_pos, hμc_low⟩ := hμc
  have hLMI : ∀ N, N₀ ≤ N →
      SatisfiesCriticalLMI b lam (regularFeedbackOp Aᵣ B C K₁) dMinus dPlus N (P_N N) (μc N) :=
    fun N hN ↦ satisfiesCriticalLMI_of_endpoints b lam (regularFeedbackOp Aᵣ B C K₁) (hP N hN)
      (hμcLow_pos.trans_le (hμc_low N hN)) (hLMI_minus N hN) (hLMI_plus N hN)
  obtain ⟨hdef, heq, _, hstab⟩ := finite_to_infinite_lifting_compact_Ar hA₀ b hmono htend hb hAr
    B C hcompat hdMinus P_N μc hLMI ⟨μcLow, hμcLow_pos, hμc_low⟩ hP_bdd
  exact ⟨hcompat, hdef, heq, hstab⟩

end ConstructiveSynthesis

end Papers.arxiv_2609_03136

end
