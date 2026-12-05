module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_17908.LimitingKernel
public import Papers.arxiv_2608_17908.LimitingPenalty

import PaperLib.NumericalAnalysis.Approximation.Kernel
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Penalty Equivalence for $Q_\infty$, Representer Corollary, and Fixed-Effects Recovery

Formalization of Section 2.4 (part 2) and Section 3 of `arXiv:2608.17908v3` under standard Lean
axioms:

1. **Constrained dual minimization and conjugate of $Q_\infty$**: `limitingPenaltyDualObjective`,
   `limitingPenaltyDualMin`, `isMinOn_limitingPenaltyDualMin`,
   `fenchelConjugate_limitingTotalPenalty_eq_iInf`, and `fenchelConjugate_limitingTotalPenalty`.
2. **Fenchel–Moreau biconjugate and RKHS penalty equivalence**: `biconjugate_limitingTotalPenalty`,
   `limitingTotalPenalty_eq_half_rkhsNormSqExt`, `limitingTotalPenalty_rkhsToLpCLM_eq`,
   `mem_range_rkhsToLpCLM_limitingKernelCont_iff_ne_top`, and
   `exists_coe_eq_limitingKernelCont_iff`.
3. **Representer expansion and fixed-effects recovery**: `permanentalLogLikelihood` (maximized
   over `{u : H_Rinf | ∀ i, u (s i) ≠ 0}` where the logarithm is finite),
   `mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood`,
   `exists_representer_of_isMaxOn_permanentalLogLikelihood`, `resolvedSampleWeight`,
   `recoveredFixedEffectsCoeff`, `recoveredRandomEffect`, `representer_decomposition_eq`,
   `isMaxOn_permanentalLogLikelihood_decomposition`, and the joint non-vacuity witness
   `exists_nondegenerate_maximizer_permanentalLogLikelihood`.

## Main declarations

* `Papers.arxiv_2608_17908.limitingPenaltyDualObjective`,
  `Papers.arxiv_2608_17908.limitingPenaltyDualMin`,
  `Papers.arxiv_2608_17908.isMinOn_limitingPenaltyDualMin`,
  `Papers.arxiv_2608_17908.fenchelConjugate_limitingTotalPenalty_eq_iInf`,
  `Papers.arxiv_2608_17908.fenchelConjugate_limitingTotalPenalty`.
* `Papers.arxiv_2608_17908.biconjugate_limitingTotalPenalty`,
  `Papers.arxiv_2608_17908.limitingTotalPenalty_eq_half_rkhsNormSqExt`,
  `Papers.arxiv_2608_17908.limitingTotalPenalty_rkhsToLpCLM_eq`,
  `Papers.arxiv_2608_17908.mem_range_rkhsToLpCLM_limitingKernelCont_iff_ne_top`,
  `Papers.arxiv_2608_17908.limitingTotalPenalty_eq_top_of_notMem_range`,
  `Papers.arxiv_2608_17908.exists_coe_eq_limitingKernelCont_iff`.
* `Papers.arxiv_2608_17908.permanentalLogLikelihood`,
  `Papers.arxiv_2608_17908.mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood`,
  `Papers.arxiv_2608_17908.exists_representer_of_isMaxOn_permanentalLogLikelihood`.
* `Papers.arxiv_2608_17908.resolvedSampleWeight`,
  `Papers.arxiv_2608_17908.recoveredFixedEffectsCoeff`,
  `Papers.arxiv_2608_17908.recoveredRandomEffect`,
  `Papers.arxiv_2608_17908.representer_decomposition_eq`,
  `Papers.arxiv_2608_17908.isMaxOn_permanentalLogLikelihood_decomposition`,
  `Papers.arxiv_2608_17908.exists_nondegenerate_maximizer_permanentalLogLikelihood`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Proposition 2.2 (Eq. (2.19)–(2.26)): `limitingPenaltyDualObjective`, `limitingPenaltyDualMin`,
    `isMinOn_limitingPenaltyDualMin`, `fenchelConjugate_limitingTotalPenalty_eq_iInf`,
    `fenchelConjugate_limitingTotalPenalty`, `biconjugate_limitingTotalPenalty`,
    `limitingTotalPenalty_eq_half_rkhsNormSqExt`, `limitingTotalPenalty_rkhsToLpCLM_eq`,
    `mem_range_rkhsToLpCLM_limitingKernelCont_iff_ne_top`, `exists_coe_eq_limitingKernelCont_iff`.
  - Corollary 2.1 (Eq. (2.27)–(2.28)): `permanentalLogLikelihood`,
    `mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood`,
    `exists_representer_of_isMaxOn_permanentalLogLikelihood`.
  - Proposition 3.1 (Eq. (3.1)–(3.4)):
    `resolvedSampleWeight`, `recoveredFixedEffectsCoeff`, `recoveredRandomEffect`,
    `representer_decomposition_eq`, `isMaxOn_permanentalLogLikelihood_decomposition`.
-/
namespace Papers.arxiv_2608_17908
public section
open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
section DualObjectiveBasic
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}

/-- Dual quadratic objective `(1 / (2 * c)) * ‖h - v‖ ^ 2 + (1 / (2 * γ)) * ⟪v, K v⟫_ℝ`. -/
def limitingPenaltyDualObjective (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (h v : Lp ℝ 2 μ) : ℝ :=
  (1 / (2 * c)) * ‖h - v‖ ^ 2 + (1 / (2 * γ)) * ⟪v, kernelLpCLM k μ v⟫_ℝ
theorem limitingPenaltyDualObjective_def (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (h : Lp ℝ 2 μ) : limitingPenaltyDualObjective c γ k μ h = fun v ↦
      (1 / (2 * c)) * ‖h - v‖ ^ 2 + (1 / (2 * γ)) * ⟪v, kernelLpCLM k μ v⟫_ℝ := by rfl
@[simp, grind =] theorem limitingPenaltyDualObjective_apply (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (μ : Measure Ω) [IsFiniteMeasure μ] (h v : Lp ℝ 2 μ) :
    limitingPenaltyDualObjective c γ k μ h v =
      (1 / (2 * c)) * ‖h - v‖ ^ 2 + (1 / (2 * γ)) * ⟪v, kernelLpCLM k μ v⟫_ℝ := by rfl
/-- Expansion of `limitingPenaltyDualObjective` via `shiftedKernelEquiv`. -/
theorem limitingPenaltyDualObjective_eq_inner_shiftedKernelEquiv (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (h v : Lp ℝ 2 μ) :
    limitingPenaltyDualObjective c γ k μ h v = (1 / (2 * c)) * ‖h‖ ^ 2 - (1 / c) * ⟪h, v⟫_ℝ +
      (1 / (2 * c * γ)) * ⟪v, shiftedKernelEquiv c γ k hk μ hc hγ v⟫_ℝ := by
  rw [limitingPenaltyDualObjective_apply, norm_sub_sq_real, shiftedKernelEquiv_apply,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hc0 := hc.ne'; have hγ0 := hγ.ne'; field_simp; ring
/-- Weak duality bound on `ker (fixedEffectsLpCLM X μ).adjoint`. -/
theorem fenchelConjugate_limitingTotalPenalty_le_dualObjective
    {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (h : Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (hv : (fixedEffectsLpCLM X μ).adjoint v = 0) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) h ≤
      ((limitingPenaltyDualObjective c γ k μ h v : ℝ) : EReal) := by
  set ι_K := rkhsToLpCLM (H_K := H_K) μ hk_eq; set Fv := limitingPenaltyDualObjective c γ k μ h v
  refine TauCeti.fenchelConjugate_le (innerₗ (Lp ℝ 2 μ)) fun f ↦ ?_
  rw [innerₗ_apply_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub]
  have hsemi : (((⟪f, h⟫_ℝ - Fv - (c / 2) * ‖f‖ ^ 2) / (γ / 2) : ℝ) : EReal) ≤
      limitingSeminormPenalty (H_K := H_K) μ hk_eq X f := by
    rw [limitingSeminormPenalty_eq_iInf]
    refine le_iInf fun g₀ ↦ le_iInf fun β ↦ le_iInf fun hdec ↦ EReal.coe_le_coe_iff.2 ?_
    rw [div_le_iff₀ (half_pos hγ)]
    have hfv : ⟪f, v⟫_ℝ = ⟪g₀, ι_K.adjoint v⟫_ℝ := by
      rw [← hdec, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.adjoint_inner_right, hv, inner_zero_right, add_zero]
    have hsplit : ⟪f, h⟫_ℝ = ⟪f, h - v⟫_ℝ + ⟪g₀, ι_K.adjoint v⟫_ℝ := by
      rw [← hfv, ← inner_add_right, sub_add_cancel]
    have hsq1 : 0 ≤ ‖c • f - (h - v)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      real_inner_smul_left] at hsq1
    have hb1 : ⟪f, h - v⟫_ℝ - (c / 2) * ‖f‖ ^ 2 ≤ (1 / (2 * c)) * ‖h - v‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * c)]; nlinarith
    have hsq2 : 0 ≤ ‖γ • g₀ - ι_K.adjoint v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hγ,
      real_inner_smul_left] at hsq2
    have hb2 : ⟪g₀, ι_K.adjoint v⟫_ℝ - (γ / 2) * ‖g₀‖ ^ 2 ≤
        (1 / (2 * γ)) * ⟪v, kernelLpCLM k μ v⟫_ℝ := by
      rw [← norm_sq_adjoint_rkhsToLpCLM μ hk_eq v, one_div_mul_eq_div,
        le_div_iff₀ (by positivity : 0 < 2 * γ)]; nlinarith
    dsimp only [Fv, limitingPenaltyDualObjective]; linarith [hsplit, hb1, hb2]
  have hmul := mul_le_mul_of_nonneg_left hsemi (EReal.coe_nonneg.2 (by positivity : 0 ≤ γ / 2))
  rw [← EReal.coe_mul, mul_div_cancel₀ _ (half_pos hγ).ne'] at hmul
  have hadd := add_le_add_right hmul (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal)
  rwa [← EReal.coe_add, show (c / 2) * ‖f‖ ^ 2 + (⟪f, h⟫_ℝ - Fv - (c / 2) * ‖f‖ ^ 2) =
      ⟪f, h⟫_ℝ - Fv by ring, ← limitingTotalPenalty_apply] at hadd
end DualObjectiveBasic

section DualMinimizationAndConjugate
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}
variable (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
  [μ.IsOpenPosMeasure] (hc : 0 < c) (hγ : 0 < γ) (hX : Function.Injective X)

/-- Constrained dual minimizer `v*(h) = γ • (A⁻¹ h - A⁻¹ X_L S⁻¹ X_L* A⁻¹ h)` in `Lp ℝ 2 μ`. -/
def limitingPenaltyDualMin (h : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h -
    (shiftedKernelEquiv c γ k hk μ hc hγ).symm (fixedEffectsLpCLM X μ
      ((gramEquiv c γ k hk X μ hc hγ hX).symm
        ((fixedEffectsLpCLM X μ).adjoint ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h)))))
theorem limitingPenaltyDualMin_def : limitingPenaltyDualMin c γ k hk X μ hc hγ hX = fun h ↦
    γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h -
      (shiftedKernelEquiv c γ k hk μ hc hγ).symm (fixedEffectsLpCLM X μ
        ((gramEquiv c γ k hk X μ hc hγ hX).symm ((fixedEffectsLpCLM X μ).adjoint
          ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h))))) := by rfl
@[simp, grind =] theorem limitingPenaltyDualMin_apply (h : Lp ℝ 2 μ) :
    limitingPenaltyDualMin c γ k hk X μ hc hγ hX h =
      γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h -
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm (fixedEffectsLpCLM X μ
          ((gramEquiv c γ k hk X μ hc hγ hX).symm ((fixedEffectsLpCLM X μ).adjoint
            ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h))))) := by rfl
/-- Relation `R_∞ h = c⁻¹ • (h - v*(h))` for `limitingKernelCLM` and `limitingPenaltyDualMin`. -/
theorem limitingKernelCLM_eq_sub_limitingPenaltyDualMin (h : Lp ℝ 2 μ) :
    limitingKernelCLM c γ k hk X μ hc hγ hX h =
      c⁻¹ • (h - limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) := by
  rw [limitingKernelCLM_apply, limitingPenaltyDualMin_apply, fixedEffectsLpCLM_apply]
/-- Resolvent action `A (v*(h)) = γ • (h - X_L (S⁻¹ (X_L* (A⁻¹ h))))`. -/
theorem shiftedKernelEquiv_limitingPenaltyDualMin (h : Lp ℝ 2 μ) :
    shiftedKernelEquiv c γ k hk μ hc hγ (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) =
      γ • (h - fixedEffectsLpCLM X μ ((gramEquiv c γ k hk X μ hc hγ hX).symm
        ((fixedEffectsLpCLM X μ).adjoint ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h)))) := by
  set A := shiftedKernelEquiv c γ k hk μ hc hγ
  rw [limitingPenaltyDualMin_apply, map_smul, map_sub, A.apply_symm_apply, A.apply_symm_apply]
/-- Orthogonality `(fixedEffectsLpCLM X μ).adjoint (limitingPenaltyDualMin ... h) = 0`. -/
theorem adjoint_fixedEffectsLpCLM_limitingPenaltyDualMin (h : Lp ℝ 2 μ) :
    (fixedEffectsLpCLM X μ).adjoint (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) = 0 := by
  set A := shiftedKernelEquiv c γ k hk μ hc hγ; set S := gramEquiv c γ k hk X μ hc hγ hX
  set w := (fixedEffectsLpCLM X μ).adjoint (A.symm h)
  rw [limitingPenaltyDualMin_apply, map_smul, map_sub, fixedEffectsLpCLM_apply,
    ← gramEquiv_apply c γ k hk X μ hc hγ hX (S.symm w), S.apply_symm_apply, sub_self, smul_zero]
/-- Evaluation `F_h(v*(h)) = (1 / 2) * ⟪h, R_∞ h⟫_ℝ` at `limitingPenaltyDualMin`. -/
theorem limitingPenaltyDualObjective_limitingPenaltyDualMin (h : Lp ℝ 2 μ) :
    limitingPenaltyDualObjective c γ k μ h (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) =
      (1 / 2 : ℝ) * ⟪h, limitingKernelCLM c γ k hk X μ hc hγ hX h⟫_ℝ := by
  set v₀ := limitingPenaltyDualMin c γ k hk X μ hc hγ hX h
  set ψ₀ := (gramEquiv c γ k hk X μ hc hγ hX).symm
    ((fixedEffectsLpCLM X μ).adjoint ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h))
  have horth : ⟪v₀, fixedEffectsLpCLM X μ ψ₀⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      adjoint_fixedEffectsLpCLM_limitingPenaltyDualMin, inner_zero_left]
  have hAv : ⟪v₀, shiftedKernelEquiv c γ k hk μ hc hγ v₀⟫_ℝ = γ * ⟪h, v₀⟫_ℝ := by
    rw [shiftedKernelEquiv_limitingPenaltyDualMin, real_inner_smul_right, inner_sub_right, horth,
      sub_zero, real_inner_comm]
  rw [limitingPenaltyDualObjective_eq_inner_shiftedKernelEquiv c γ k hk μ hc hγ h v₀, hAv,
    limitingKernelCLM_eq_sub_limitingPenaltyDualMin, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  have hc0 := hc.ne'; have hγ0 := hγ.ne'; field_simp; ring
private lemma limitingPenaltyDualObjective_eq_add_quad (h : Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (hv : (fixedEffectsLpCLM X μ).adjoint v = 0) :
    limitingPenaltyDualObjective c γ k μ h v =
      limitingPenaltyDualObjective c γ k μ h (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) +
        (1 / (2 * c * γ)) * ⟪v - limitingPenaltyDualMin c γ k hk X μ hc hγ hX h,
          shiftedKernelEquiv c γ k hk μ hc hγ
            (v - limitingPenaltyDualMin c γ k hk X μ hc hγ hX h)⟫_ℝ := by
  set A := shiftedKernelEquiv c γ k hk μ hc hγ
  set v₀ := limitingPenaltyDualMin c γ k hk X μ hc hγ hX h; set δ := v - v₀
  set ψ₀ := (gramEquiv c γ k hk X μ hc hγ hX).symm ((fixedEffectsLpCLM X μ).adjoint (A.symm h))
  have hδ_orth : ⟪δ, fixedEffectsLpCLM X μ ψ₀⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, hv,
      adjoint_fixedEffectsLpCLM_limitingPenaltyDualMin, sub_zero, inner_zero_left]
  have hsymA := (isPositive_shiftedKernelEquiv c γ k hk μ hc hγ).isSymmetric
  have hv_eq : v = v₀ + δ := (add_sub_cancel v₀ v).symm
  have hcross : ⟪δ, A v₀⟫_ℝ = γ * ⟪h, δ⟫_ℝ := by
    rw [shiftedKernelEquiv_limitingPenaltyDualMin, real_inner_smul_right, inner_sub_right,
      hδ_orth, sub_zero, real_inner_comm]
  have hA_expand : ⟪v, A v⟫_ℝ = ⟪v₀, A v₀⟫_ℝ + 2 * γ * ⟪h, δ⟫_ℝ + ⟪δ, A δ⟫_ℝ := by
    have h1 : ⟪v₀, A δ⟫_ℝ = ⟪δ, A v₀⟫_ℝ := (hsymA v₀ δ).symm.trans (real_inner_comm _ _)
    conv_lhs => rw [hv_eq]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, hcross]; ring
  have hlin : ⟪h, v⟫_ℝ = ⟪h, v₀⟫_ℝ + ⟪h, δ⟫_ℝ := by
    conv_lhs => rw [hv_eq]; exact inner_add_right h v₀ δ
  rw [limitingPenaltyDualObjective_eq_inner_shiftedKernelEquiv c γ k hk μ hc hγ h v,
    limitingPenaltyDualObjective_eq_inner_shiftedKernelEquiv c γ k hk μ hc hγ h v₀,
    hA_expand, hlin]
  have hc0 := hc.ne'; have hγ0 := hγ.ne'; field_simp; ring
/-- `limitingPenaltyDualMin` minimizes `limitingPenaltyDualObjective` over `ker X_L*`. -/
theorem isMinOn_limitingPenaltyDualMin (h : Lp ℝ 2 μ) :
    IsMinOn (limitingPenaltyDualObjective c γ k μ h)
      {v : Lp ℝ 2 μ | (fixedEffectsLpCLM X μ).adjoint v = 0}
      (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) := by
  intro v hv; rw [Set.mem_ofPred_eq] at hv
  change limitingPenaltyDualObjective c γ k μ h (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h) ≤
    limitingPenaltyDualObjective c γ k μ h v
  rw [limitingPenaltyDualObjective_eq_add_quad c γ k hk X μ hc hγ hX h hv]
  set δ := v - limitingPenaltyDualMin c γ k hk X μ hc hγ hX h
  have hA_nonneg : 0 ≤ ⟪δ, shiftedKernelEquiv c γ k hk μ hc hγ δ⟫_ℝ := by
    rw [real_inner_comm]; exact (mul_nonneg hγ.le (sq_nonneg ‖δ‖)).trans
      (mul_norm_sq_le_inner_shiftedKernelEquiv c γ k hk μ hc hγ δ)
  linarith [mul_nonneg (show 0 ≤ 1 / (2 * c * γ) by positivity) hA_nonneg]
/-- Uniqueness of the constrained dual minimizer on `ker (fixedEffectsLpCLM X μ).adjoint`. -/
theorem eq_limitingPenaltyDualMin_of_le {h v : Lp ℝ 2 μ}
    (hv : (fixedEffectsLpCLM X μ).adjoint v = 0)
    (hle : limitingPenaltyDualObjective c γ k μ h v ≤
      limitingPenaltyDualObjective c γ k μ h (limitingPenaltyDualMin c γ k hk X μ hc hγ hX h)) :
    v = limitingPenaltyDualMin c γ k hk X μ hc hγ hX h := by
  rw [limitingPenaltyDualObjective_eq_add_quad c γ k hk X μ hc hγ hX h hv] at hle
  set δ := v - limitingPenaltyDualMin c γ k hk X μ hc hγ hX h
  have hcoer : γ * ‖δ‖ ^ 2 ≤ ⟪δ, shiftedKernelEquiv c γ k hk μ hc hγ δ⟫_ℝ := by
    rw [real_inner_comm]; exact mul_norm_sq_le_inner_shiftedKernelEquiv c γ k hk μ hc hγ δ
  have hle0 : (1 / (2 * c * γ)) * (γ * ‖δ‖ ^ 2) ≤ 0 :=
    (mul_le_mul_of_nonneg_left hcoer (by positivity)).trans (by linarith)
  rw [← mul_assoc] at hle0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle0 (by positivity)) (sq_nonneg _))))
/-- Closed-form Fenchel conjugate `(Q_∞)*(h) = (1 / 2) * ⟪h, R_∞ h⟫_ℝ`. -/
theorem fenchelConjugate_limitingTotalPenalty
    {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (h : Lp ℝ 2 μ) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) h =
      (((1 / 2 : ℝ) * ⟪h, limitingKernelCLM c γ k hk X μ hc hγ hX h⟫_ℝ : ℝ) : EReal) := by
  set v₀ := limitingPenaltyDualMin c γ k hk X μ hc hγ hX h
  rw [← limitingPenaltyDualObjective_limitingPenaltyDualMin c γ k hk X μ hc hγ hX h]
  refine le_antisymm (fenchelConjugate_limitingTotalPenalty_le_dualObjective hc hγ μ hk_eq X h
    (adjoint_fixedEffectsLpCLM_limitingPenaltyDualMin c γ k hk X μ hc hγ hX h)) ?_
  set ι_K := rkhsToLpCLM (H_K := H_K) μ hk_eq
  set ψ₀ := (gramEquiv c γ k hk X μ hc hγ hX).symm
    ((fixedEffectsLpCLM X μ).adjoint ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h))
  set f₀ : Lp ℝ 2 μ := c⁻¹ • (h - v₀); set g₀ : H_K := γ⁻¹ • ι_K.adjoint v₀; set β₀ := c⁻¹ • ψ₀
  have hdec : ι_K g₀ + fixedEffectsLpCLM X μ β₀ = f₀ := by
    have hAv : c • kernelLpCLM k μ v₀ + γ • v₀ = γ • (h - fixedEffectsLpCLM X μ ψ₀) := by
      rw [← shiftedKernelEquiv_apply, shiftedKernelEquiv_limitingPenaltyDualMin]
    have hKv : c • kernelLpCLM k μ v₀ + γ • fixedEffectsLpCLM X μ ψ₀ = γ • (h - v₀) := by
      rw [smul_sub] at hAv ⊢; rw [← sub_eq_zero] at hAv ⊢; convert hAv using 1; abel
    have hιg : ι_K g₀ = γ⁻¹ • kernelLpCLM k μ v₀ := by
      dsimp only [g₀]; rw [map_smul, ← ContinuousLinearMap.comp_apply, rkhsToLpCLM_comp_adjoint]
    rw [hιg, show fixedEffectsLpCLM X μ β₀ = c⁻¹ • fixedEffectsLpCLM X μ ψ₀ from map_smul _ _ _]
    have hscale := congrArg ((c⁻¹ * γ⁻¹) • ·) hKv; simp only [smul_add, smul_smul] at hscale
    rwa [show c⁻¹ * γ⁻¹ * c = γ⁻¹ by field_simp [hc.ne'],
      show c⁻¹ * γ⁻¹ * γ = c⁻¹ by field_simp [hγ.ne']] at hscale
  have hpen_le : limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f₀ ≤
      (((c / 2) * ‖f₀‖ ^ 2 + (γ / 2) * ‖g₀‖ ^ 2 : ℝ) : EReal) := by
    rw [limitingTotalPenalty_apply, EReal.coe_add, EReal.coe_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (limitingSeminormPenalty_le_of_eq μ hk_eq X hdec) (EReal.coe_nonneg.2 (by positivity)))
  have horth : ⟪fixedEffectsLpCLM X μ β₀, v₀⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      adjoint_fixedEffectsLpCLM_limitingPenaltyDualMin, inner_zero_right]
  have hfv₀ : ⟪f₀, v₀⟫_ℝ = γ⁻¹ * ⟪v₀, kernelLpCLM k μ v₀⟫_ℝ := by
    rw [← hdec, inner_add_left, horth, add_zero, ← ContinuousLinearMap.adjoint_inner_right]
    dsimp only [g₀]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sq_adjoint_rkhsToLpCLM μ hk_eq v₀]
  have hfhv : ⟪f₀, h - v₀⟫_ℝ = c⁻¹ * ‖h - v₀‖ ^ 2 := by
    dsimp only [f₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnf₀ : ‖f₀‖ ^ 2 = c⁻¹ ^ 2 * ‖h - v₀‖ ^ 2 := by
    dsimp only [f₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_pow]
  have hng₀ : ‖g₀‖ ^ 2 = γ⁻¹ ^ 2 * ⟪v₀, kernelLpCLM k μ v₀⟫_ℝ := by
    dsimp only [g₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ), mul_pow,
      norm_sq_adjoint_rkhsToLpCLM μ hk_eq v₀]
  have hval : ⟪f₀, h⟫_ℝ - ((c / 2) * ‖f₀‖ ^ 2 + (γ / 2) * ‖g₀‖ ^ 2) =
      limitingPenaltyDualObjective c γ k μ h v₀ := by
    rw [show ⟪f₀, h⟫_ℝ = ⟪f₀, h - v₀⟫_ℝ + ⟪f₀, v₀⟫_ℝ by rw [← inner_add_right, sub_add_cancel],
      hfhv, hfv₀, hnf₀, hng₀, limitingPenaltyDualObjective_apply]
    have hc0 := hc.ne'; have hγ0 := hγ.ne'; field_simp; ring
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Lp ℝ 2 μ))
    (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) f₀ h
  rw [← hval, EReal.coe_sub, ← innerₗ_apply_apply]
  exact (EReal.sub_le_sub le_rfl hpen_le).trans hsub
include hc hγ hX in
/-- Infimal-convolution representation of the Fenchel conjugate of `limitingTotalPenalty`. -/
theorem fenchelConjugate_limitingTotalPenalty_eq_iInf
    {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (h : Lp ℝ 2 μ) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) h =
      ⨅ (v : Lp ℝ 2 μ) (_ : (fixedEffectsLpCLM X μ).adjoint v = 0),
        ((limitingPenaltyDualObjective c γ k μ h v : ℝ) : EReal) := by
  have hk_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk_eq).1
  refine le_antisymm (le_iInf₂ fun v hv ↦
    fenchelConjugate_limitingTotalPenalty_le_dualObjective hc hγ μ hk_eq X h hv) ?_
  rw [fenchelConjugate_limitingTotalPenalty c γ k hk_psd X μ hc hγ hX hk_eq h,
    ← limitingPenaltyDualObjective_limitingPenaltyDualMin c γ k hk_psd X μ hc hγ hX h]
  exact iInf₂_le (limitingPenaltyDualMin c γ k hk_psd X μ hc hγ hX h)
    (adjoint_fixedEffectsLpCLM_limitingPenaltyDualMin c γ k hk_psd X μ hc hγ hX h)
end DualMinimizationAndConjugate

section RKHSNormConjugate
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
/-- Membership of `rkhsNormSqExt (rkhsToLpCLM μ hk_eq)` in `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_rkhsNormSqExt {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    VariationalAnalysis.InGamma0 (rkhsNormSqExt (rkhsToLpCLM (H_K := H_K) μ hk_eq)) := by
  let X₀ : EuclideanSpace ℝ (Fin 0) →L[ℝ] C(Ω, ℝ) := 0
  have hrange : Set.range (fixedEffectsLpCLM X₀ μ) = ({0} : Set (Lp ℝ 2 μ)) := by
    ext f; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨β, rfl⟩; simp [X₀, fixedEffectsLpCLM_apply], fun hf ↦ ⟨0, by simp [hf]⟩⟩
  have heq : limitingSeminormPenalty (H_K := H_K) μ hk_eq X₀ =
      rkhsNormSqExt (rkhsToLpCLM (H_K := H_K) μ hk_eq) := by
    rw [limitingSeminormPenalty_def, fixedEffectsIndicator_def, hrange,
      VariationalAnalysis.infConv_charIndicator_zero (rkhsNormSqExt_ne_bot _)]
  exact heq ▸ inGamma0_limitingSeminormPenalty μ hk_eq (Function.injective_of_subsingleton X₀)
private lemma fenchelConjugate_half_rkhsNormSqExt [SecondCountableTopology Ω]
    {H_R : Type*} [NormedAddCommGroup H_R] [InnerProductSpace ℝ H_R] [CompleteSpace H_R]
    [RKHS ℝ H_R Ω ℝ] (μ : Measure Ω) [IsFiniteMeasure μ] {r : C(Ω × Ω, ℝ)}
    (hr_eq : ∀ s t, RKHS.kernel H_R s t 1 = r (s, t)) (h : Lp ℝ 2 μ) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (fun f ↦ ((1 / 2 : ℝ) : EReal) * rkhsNormSqExt (rkhsToLpCLM (H_K := H_R) μ hr_eq) f) h =
      (((1 / 2 : ℝ) * ⟪h, kernelLpCLM r μ h⟫_ℝ : ℝ) : EReal) := by
  set ι := rkhsToLpCLM (H_K := H_R) μ hr_eq; set u : H_R := ι.adjoint h
  rw [← norm_sq_adjoint_rkhsToLpCLM μ hr_eq h]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ (Lp ℝ 2 μ)) fun g ↦ ?_) ?_
  · rw [innerₗ_apply_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub]
    have hle2 : ((2 * (⟪g, h⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2) : ℝ) : EReal) ≤ rkhsNormSqExt ι g := by
      rw [rkhsNormSqExt_apply]; refine le_iInf₂ fun u₀ hu₀ ↦ EReal.coe_le_coe_iff.2 ?_
      rw [← hu₀, ← ContinuousLinearMap.adjoint_inner_right]
      have hsq : 0 ≤ ‖u₀ - u‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at hsq; linarith
    have hmul := mul_le_mul_of_nonneg_left hle2
      (EReal.coe_nonneg.2 (by positivity : 0 ≤ (1 / 2 : ℝ)))
    rwa [← EReal.coe_mul, show (1 / 2 : ℝ) * (2 * (⟪g, h⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2)) =
      ⟪g, h⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2 by ring] at hmul
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Lp ℝ 2 μ))
      (fun f ↦ ((1 / 2 : ℝ) : EReal) * rkhsNormSqExt ι f) (ι u) h
    have hpen : ((1 / 2 : ℝ) : EReal) * rkhsNormSqExt ι (ι u) ≤
        (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) := EReal.coe_mul (1 / 2) _ ▸
      mul_le_mul_of_nonneg_left (rkhsNormSqExt_le_of_eq rfl) (EReal.coe_nonneg.2 (by positivity))
    rw [show (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) = ((innerₗ (Lp ℝ 2 μ) (ι u) h : ℝ) : EReal) -
        (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) by
      rw [innerₗ_apply_apply, ← ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring]
    exact (EReal.sub_le_sub le_rfl hpen).trans hsub
/-- Fenchel–Moreau biconjugate identity `(Q_∞)** = Q_∞` for `limitingTotalPenalty`. -/
theorem biconjugate_limitingTotalPenalty {p : ℕ}
    {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)} (hX : Function.Injective X) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
          (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X)) =
      limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_limitingTotalPenalty hc hγ μ hk_eq X)
    (lowerSemicontinuous_limitingTotalPenalty hc hγ μ hk_eq hX)
    (limitingTotalPenalty_ne_bot c hγ μ hk_eq X)
end RKHSNormConjugate

section BiconjugateAndPenaltyEquivalence
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}
variable {H_K H_Rinf : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K]
  [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ] [NormedAddCommGroup H_Rinf]
  [InnerProductSpace ℝ H_Rinf] [CompleteSpace H_Rinf] [RKHS ℝ H_Rinf Ω ℝ]
variable (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
  [μ.IsOpenPosMeasure] (hc : 0 < c) (hγ : 0 < γ) (hX : Function.Injective X)
/-- Extended-real penalty equivalence `limitingTotalPenalty = (1 / 2) * rkhsNormSqExt ι_{R_∞}`. -/
theorem limitingTotalPenalty_eq_half_rkhsNormSqExt
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 = limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    (f : Lp ℝ 2 μ) : limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f =
      ((1 / 2 : ℝ) : EReal) * rkhsNormSqExt (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq) f := by
  set ψ := fun g ↦ ((1 / 2 : ℝ) : EReal) * rkhsNormSqExt (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq) g
  have hψ_gamma : VariationalAnalysis.InGamma0 ψ :=
    (inGamma0_rkhsNormSqExt (H_K := H_Rinf) μ hr_eq).smul_pos (by positivity)
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
      (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) =
      TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ)) ψ := by
    ext h; rw [fenchelConjugate_limitingTotalPenalty c γ k hk X μ hc hγ hX hk_eq h,
      fenchelConjugate_half_rkhsNormSqExt μ hr_eq h, kernelLpCLM_limitingKernelCont]
  exact congrFun ((biconjugate_limitingTotalPenalty hc.le hγ.le μ hk_eq hX).symm.trans
    (hconj_eq ▸ hψ_gamma.biconjugate_eq)) f
/-- Evaluation `limitingTotalPenalty ... (ι_{R_∞} u) = (1 / 2) * ‖u‖ ^ 2` on `H_Rinf`. -/
theorem limitingTotalPenalty_rkhsToLpCLM_eq (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 = limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    (u : H_Rinf) :
    limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq u) =
      (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  rw [limitingTotalPenalty_eq_half_rkhsNormSqExt c γ k hk X μ hc hγ hX hk_eq hr_eq,
    rkhsNormSqExt_apply_of_injective (injective_rkhsToLpCLM (H_K := H_Rinf) μ hr_eq) u,
    ← EReal.coe_mul]
/-- `f : Lp ℝ 2 μ` lies in `range (rkhsToLpCLM μ hr_eq)` iff `limitingTotalPenalty ... f ≠ ⊤`. -/
theorem mem_range_rkhsToLpCLM_limitingKernelCont_iff_ne_top
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 = limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    (f : Lp ℝ 2 μ) : (∃ u : H_Rinf, rkhsToLpCLM (H_K := H_Rinf) μ hr_eq u = f) ↔
      limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f ≠ ⊤ := by
  rw [limitingTotalPenalty_eq_half_rkhsNormSqExt c γ k hk X μ hc hγ hX hk_eq hr_eq f]
  change f ∈ Set.range (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq) ↔ _
  rw [← rkhsNormSqExt_ne_top_iff (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq) f]
  refine ⟨fun hnt ↦ ?_, fun hnt htop ↦ hnt (by
    rw [htop, EReal.coe_mul_top_of_pos (by positivity)])⟩
  have hnb := rkhsNormSqExt_ne_bot (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq) f
  rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_mul]; exact EReal.coe_ne_top _
/-- Outside `range (rkhsToLpCLM μ hr_eq)`, `limitingTotalPenalty` evaluates to `⊤`. -/
theorem limitingTotalPenalty_eq_top_of_notMem_range
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 = limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    {f : Lp ℝ 2 μ} (hf : f ∉ Set.range (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq)) :
    limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f = ⊤ := by
  rw [limitingTotalPenalty_eq_half_rkhsNormSqExt c γ k hk X μ hc hγ hX hk_eq hr_eq f,
    rkhsNormSqExt_eq_top_of_notMem hf, EReal.coe_mul_top_of_pos (by positivity)]
/-- Function-space equality between `H_Rinf` and the sum space `H_K + range X`. -/
theorem exists_coe_eq_limitingKernelCont_iff (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 = limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    (f : Ω → ℝ) : (∃ u : H_Rinf, ⇑u = f) ↔
      ∃ (g : H_K) (β : EuclideanSpace ℝ (Fin p)), ∀ s, f s = g s + X β s := by
  have hinj_toLp := ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) μ
  constructor
  · rintro ⟨u, rfl⟩
    have hnt := (mem_range_rkhsToLpCLM_limitingKernelCont_iff_ne_top
      c γ k hk X μ hc hγ hX hk_eq hr_eq _).mp ⟨u, rfl⟩
    obtain ⟨g, β, hdec⟩ := (limitingTotalPenalty_ne_top_iff c hγ μ hk_eq X _).mp hnt
    rw [rkhsToLpCLM_apply, fixedEffectsLpCLM_apply, rkhsToLpCLM_apply, ← map_add] at hdec
    exact ⟨g, β, fun s ↦ by
      simpa [rkhsToContCLM_apply] using congrArg (fun φ : C(Ω, ℝ) ↦ φ s) (hinj_toLp hdec).symm⟩
  · rintro ⟨g, β, hfg⟩
    let F_cont : C(Ω, ℝ) := rkhsToContCLM hk_eq g + X β
    have hdec : rkhsToLpCLM (H_K := H_K) μ hk_eq g + fixedEffectsLpCLM X μ β =
        F_cont.toLp 2 μ ℝ := by rw [rkhsToLpCLM_apply, fixedEffectsLpCLM_apply, ← map_add]
    have hnt := (limitingTotalPenalty_ne_top_iff c hγ μ hk_eq X _).mpr ⟨g, β, hdec⟩
    obtain ⟨u, hu⟩ := (mem_range_rkhsToLpCLM_limitingKernelCont_iff_ne_top
      c γ k hk X μ hc hγ hX hk_eq hr_eq _).mpr hnt
    rw [rkhsToLpCLM_apply] at hu; refine ⟨u, funext fun s ↦ ?_⟩
    have hs := congrArg (fun φ : C(Ω, ℝ) ↦ φ s) (hinj_toLp hu); rw [rkhsToContCLM_apply] at hs
    exact hs.trans (by simpa [F_cont, rkhsToContCLM_apply] using (hfg s).symm)
end BiconjugateAndPenaltyEquivalence
section PermanentalRepresenter
variable {Ω : Type*}
/-- Limiting equivalent-kernel permanental log-likelihood functional on an RKHS `H_Rinf`. -/
def permanentalLogLikelihood {H_Rinf : Type*} [NormedAddCommGroup H_Rinf]
    [InnerProductSpace ℝ H_Rinf] [RKHS ℝ H_Rinf Ω ℝ] (c : ℝ) {d : ℕ} (s : Fin d → Ω)
    (u : H_Rinf) : ℝ := (∑ i : Fin d, Real.log ((c / 2) * (u (s i)) ^ 2)) - (1 / 2 : ℝ) * ‖u‖ ^ 2
theorem permanentalLogLikelihood_def {H_Rinf : Type*} [NormedAddCommGroup H_Rinf]
    [InnerProductSpace ℝ H_Rinf] [RKHS ℝ H_Rinf Ω ℝ] (c : ℝ) {d : ℕ} (s : Fin d → Ω) :
    permanentalLogLikelihood (H_Rinf := H_Rinf) c s = fun u ↦
      (∑ i : Fin d, Real.log ((c / 2) * (u (s i)) ^ 2)) - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl
@[simp, grind =] theorem permanentalLogLikelihood_apply {H_Rinf : Type*}
    [NormedAddCommGroup H_Rinf] [InnerProductSpace ℝ H_Rinf] [RKHS ℝ H_Rinf Ω ℝ] (c : ℝ) {d : ℕ}
    (s : Fin d → Ω) (u : H_Rinf) : permanentalLogLikelihood c s u =
      (∑ i : Fin d, Real.log ((c / 2) * (u (s i)) ^ 2)) - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl
/-- Projection onto `RKHS.sampleSubspace H_Rinf s` never decreases `permanentalLogLikelihood`. -/
theorem permanentalLogLikelihood_le_sampleProj {H_Rinf : Type*} [NormedAddCommGroup H_Rinf]
    [InnerProductSpace ℝ H_Rinf] [CompleteSpace H_Rinf] [RKHS ℝ H_Rinf Ω ℝ]
    (c : ℝ) {d : ℕ} (s : Fin d → Ω) (u : H_Rinf) : permanentalLogLikelihood c s u ≤
      permanentalLogLikelihood c s (RKHS.sampleProj H_Rinf s u) := by
  simp only [permanentalLogLikelihood_apply, RKHS.sampleProj_apply_sample]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_sampleProj_le s u) 2]
/-- Any maximizer of `permanentalLogLikelihood` on `{u | ∀ i, u (s i) ≠ 0}` lies in
`RKHS.sampleSubspace H_Rinf s`. -/
theorem mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood
    {H_Rinf : Type*} [NormedAddCommGroup H_Rinf] [InnerProductSpace ℝ H_Rinf]
    [CompleteSpace H_Rinf] [RKHS ℝ H_Rinf Ω ℝ] {c : ℝ} {d : ℕ} {s : Fin d → Ω} {f : H_Rinf}
    (hf_nz : ∀ i : Fin d, f (s i) ≠ 0)
    (hmax : IsMaxOn (permanentalLogLikelihood c s) {u : H_Rinf | ∀ i : Fin d, u (s i) ≠ 0} f) :
    f ∈ RKHS.sampleSubspace H_Rinf s := by
  by_contra hf_notMem; set p := RKHS.sampleProj H_Rinf s f
  have hp_mem : p ∈ {u : H_Rinf | ∀ i : Fin d, u (s i) ≠ 0} := fun i ↦ by
    simpa [p, RKHS.sampleProj_apply_sample] using hf_nz i
  have hlt_sq := pow_lt_pow_left₀ (RKHS.norm_sampleProj_lt_of_notMem hf_notMem)
    (norm_nonneg p) (by decide : 2 ≠ 0)
  have hgt : permanentalLogLikelihood c s f < permanentalLogLikelihood c s p := by
    simp only [permanentalLogLikelihood_apply, p, RKHS.sampleProj_apply_sample]; linarith
  exact hgt.not_ge (hmax hp_mem)
/-- Representer expansion for maximizers of `permanentalLogLikelihood` on `H_Rinf`. -/
theorem exists_representer_of_isMaxOn_permanentalLogLikelihood
    [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ} {H_Rinf : Type*} [NormedAddCommGroup H_Rinf]
    [InnerProductSpace ℝ H_Rinf] [CompleteSpace H_Rinf] [RKHS ℝ H_Rinf Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hc : 0 < c) (hγ : 0 < γ) (hX : Function.Injective X)
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 = limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    {d : ℕ} {s : Fin d → Ω} {f : H_Rinf} (hf_nz : ∀ i : Fin d, f (s i) ≠ 0)
    (hmax : IsMaxOn (permanentalLogLikelihood c s) {u : H_Rinf | ∀ i : Fin d, u (s i) ≠ 0} f) :
    ∃ α : Fin d → ℝ, f = ∑ i : Fin d, α i • RKHS.kerFun H_Rinf (s i) 1 ∧
      ∀ t : Ω, f t = ∑ i : Fin d, α i * limitingKernelCont c γ k hk X μ hc hγ hX (t, s i) := by
  have hmem := mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood hf_nz hmax
  rw [RKHS.sampleSubspace_def, Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  obtain ⟨α, hα⟩ := hmem; refine ⟨α, hα.symm, fun t ↦ ?_⟩; rw [← hα]
  have hcoe : (∑ i : Fin d, α i • RKHS.kerFun H_Rinf (s i) 1) t =
      ∑ i : Fin d, α i * (RKHS.kerFun H_Rinf (s i) 1 t) := by
    change RKHS.coeCLM ℝ (∑ i : Fin d, α i • RKHS.kerFun H_Rinf (s i) 1) t = _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
  rw [hcoe]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RKHS.kerFun_apply, hr_eq, limitingKernelCont_symm]
end PermanentalRepresenter

section FixedEffectsRecovery
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}
variable (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
  [μ.IsOpenPosMeasure] (hc : 0 < c) (hγ : 0 < γ) (hX : Function.Injective X)
/-- Auxiliary resolved sample weight `w_j = ∑ i, ∑ l, α_i * S⁻¹_{j,l} * a_l(s_i)`. -/
def resolvedSampleWeight {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ) (j : Fin p) : ℝ :=
  ∑ i : Fin d, ∑ l : Fin p,
    α i * gramInvMatrix c γ k hk X μ hc hγ hX j l * resolvedFixedEffect c γ k hk X μ hc hγ l (s i)
theorem resolvedSampleWeight_def {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ) :
    resolvedSampleWeight c γ k hk X μ hc hγ hX s α = fun j ↦ ∑ i : Fin d, ∑ l : Fin p,
      α i * gramInvMatrix c γ k hk X μ hc hγ hX j l *
        resolvedFixedEffect c γ k hk X μ hc hγ l (s i) := by rfl
@[simp, grind =] theorem resolvedSampleWeight_apply {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ)
    (j : Fin p) : resolvedSampleWeight c γ k hk X μ hc hγ hX s α j = ∑ i : Fin d, ∑ l : Fin p,
      α i * gramInvMatrix c γ k hk X μ hc hγ hX j l *
        resolvedFixedEffect c γ k hk X μ hc hγ l (s i) := by rfl
/-- Recovered fixed-effects coefficient vector `β ∈ EuclideanSpace ℝ (Fin p)`. -/
def recoveredFixedEffectsCoeff {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ j : Fin p, (c⁻¹ * resolvedSampleWeight c γ k hk X μ hc hγ hX s α j) •
    EuclideanSpace.basisFun (Fin p) ℝ j
theorem recoveredFixedEffectsCoeff_def {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ) :
    recoveredFixedEffectsCoeff c γ k hk X μ hc hγ hX s α =
      ∑ j : Fin p, (c⁻¹ * resolvedSampleWeight c γ k hk X μ hc hγ hX s α j) •
        EuclideanSpace.basisFun (Fin p) ℝ j := by rfl
@[simp, grind =] theorem recoveredFixedEffectsCoeff_apply {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ)
    (j : Fin p) : recoveredFixedEffectsCoeff c γ k hk X μ hc hγ hX s α j =
      c⁻¹ * resolvedSampleWeight c γ k hk X μ hc hγ hX s α j := by
  rw [recoveredFixedEffectsCoeff_def]; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
/-- Explicit recovered random-effect component `g ∈ H_K` from representer weights `α`. -/
def recoveredRandomEffect {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K]
    [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ] (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ) : H_K :=
  (∑ i : Fin d, α i • (ContinuousLinearMap.posAddSmulEquiv
      (c • ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint.comp (rkhsToLpCLM (H_K := H_K) μ hk_eq)))
      (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ).symm (RKHS.kerFun H_K (s i) 1)) -
  ∑ j : Fin p, resolvedSampleWeight c γ k hk X μ hc hγ hX s α j •
    (rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint ((shiftedKernelEquiv c γ k hk μ hc hγ).symm
      (fixedEffectsLpCLM X μ (EuclideanSpace.basisFun (Fin p) ℝ j)))
theorem recoveredRandomEffect_def {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ) :
    recoveredRandomEffect c γ k hk X μ hc hγ hX hk_eq s α =
      (∑ i : Fin d, α i • (ContinuousLinearMap.posAddSmulEquiv
        (c • ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint.comp (rkhsToLpCLM (H_K := H_K) μ hk_eq)))
        (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ).symm
        (RKHS.kerFun H_K (s i) 1)) -
      ∑ j : Fin p, resolvedSampleWeight c γ k hk X μ hc hγ hX s α j •
        (rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint ((shiftedKernelEquiv c γ k hk μ hc hγ).symm
          (fixedEffectsLpCLM X μ (EuclideanSpace.basisFun (Fin p) ℝ j))) := by rfl
@[simp, grind =] theorem recoveredRandomEffect_apply {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ)
    (t : Ω) : recoveredRandomEffect c γ k hk X μ hc hγ hX hk_eq s α t =
      (∑ i : Fin d, α i * equivKernelZeroCont c γ k hk μ hc hγ (t, s i)) -
      ∑ j : Fin p, resolvedSampleWeight c γ k hk X μ hc hγ hX s α j *
        kernelContCLM (equivKernelZeroCont c γ k hk μ hc hγ) μ
          (fixedEffectsLpCLM X μ (EuclideanSpace.basisFun (Fin p) ℝ j)) t := by
  change RKHS.coeCLM ℝ (recoveredRandomEffect c γ k hk X μ hc hγ hX hk_eq s α) t = _
  rw [recoveredRandomEffect_def, map_sub, Pi.sub_apply]; congr 1
  · simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [equivKernelZeroCont_symm c γ k hk μ hc hγ t (s i),
      equivKernelZeroCont_eq_inner_rkhs c γ k hk μ hc hγ hk_eq (s i) t,
      RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]; rfl
  · simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    change ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint _) t = _
    rw [adjoint_rkhsToLpCLM_apply μ hk_eq, kernelContCLM_equivKernelZeroCont]
/-- Explicit additive decomposition `f t = recoveredRandomEffect ... t + X β t` for any finite
linear combination of `limitingKernelCont` sections. -/
theorem representer_decomposition_eq {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) {d : ℕ} (s : Fin d → Ω) (α : Fin d → ℝ)
    {f : Ω → ℝ}
    (hf : ∀ t : Ω, f t = ∑ i : Fin d, α i * limitingKernelCont c γ k hk X μ hc hγ hX (t, s i))
    (t : Ω) : f t = recoveredRandomEffect c γ k hk X μ hc hγ hX hk_eq s α t +
      X (recoveredFixedEffectsCoeff c γ k hk X μ hc hγ hX s α) t := by
  set w := resolvedSampleWeight c γ k hk X μ hc hγ hX s α
  set r₀ := equivKernelZeroCont c γ k hk μ hc hγ
  have hXβ : X (recoveredFixedEffectsCoeff c γ k hk X μ hc hγ hX s α) t =
      ∑ j : Fin p, (c⁻¹ * w j) * X (EuclideanSpace.basisFun (Fin p) ℝ j) t := by
    rw [recoveredFixedEffectsCoeff_def, map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  have haj (j : Fin p) : c⁻¹ * X (EuclideanSpace.basisFun (Fin p) ℝ j) t -
      kernelContCLM r₀ μ (fixedEffectsLpCLM X μ (EuclideanSpace.basisFun (Fin p) ℝ j)) t =
      (γ / c) * resolvedFixedEffect c γ k hk X μ hc hγ j t := by
    have hres := congrArg (fun φ : C(Ω, ℝ) ↦ φ t)
      (c_kernelContCLM_add_gamma_shiftedKernelContInvCLM c γ k hk μ hc hγ
        (X (EuclideanSpace.basisFun (Fin p) ℝ j)))
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hres
    rw [kernelContCLM_equivKernelZeroCont, fixedEffectsLpCLM_apply, resolvedFixedEffect_def]
    have hc0 := hc.ne'; field_simp; linarith
  have hjsum : (∑ j : Fin p, (c⁻¹ * w j) * X (EuclideanSpace.basisFun (Fin p) ℝ j) t) -
      (∑ j : Fin p, w j * kernelContCLM r₀ μ
        (fixedEffectsLpCLM X μ (EuclideanSpace.basisFun (Fin p) ℝ j)) t) =
      ∑ i : Fin d, α i * ((γ / c) * ∑ j : Fin p, ∑ l : Fin p,
        gramInvMatrix c γ k hk X μ hc hγ hX j l * resolvedFixedEffect c γ k hk X μ hc hγ j t *
          resolvedFixedEffect c γ k hk X μ hc hγ l (s i)) := by
    calc _ = ∑ j : Fin p, w j * ((γ / c) * resolvedFixedEffect c γ k hk X μ hc hγ j t) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← haj j]; ring
      _ = _ := by
          simp only [w, resolvedSampleWeight_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hf t, recoveredRandomEffect_apply, hXβ]
  have hexpand : (∑ i : Fin d, α i * limitingKernelCont c γ k hk X μ hc hγ hX (t, s i)) =
      (∑ i : Fin d, α i * r₀ (t, s i)) + ∑ i : Fin d, α i * ((γ / c) * ∑ j : Fin p, ∑ l : Fin p,
        gramInvMatrix c γ k hk X μ hc hγ hX j l * resolvedFixedEffect c γ k hk X μ hc hγ j t *
          resolvedFixedEffect c γ k hk X μ hc hγ l (s i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [limitingKernelCont_apply, mul_add]
  linarith [hexpand, hjsum]
/-- Decomposition `f t = g t + X β t` for any maximizer of `permanentalLogLikelihood` on
`{u : H_Rinf | ∀ i, u (s i) ≠ 0}`. -/
theorem isMaxOn_permanentalLogLikelihood_decomposition
    {H_K H_Rinf : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] [NormedAddCommGroup H_Rinf] [InnerProductSpace ℝ H_Rinf]
    [CompleteSpace H_Rinf] [RKHS ℝ H_Rinf Ω ℝ]
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr_eq : ∀ s t, RKHS.kernel H_Rinf s t 1 =
      limitingKernelCont c γ k hk X μ hc hγ hX (s, t))
    {d : ℕ} {s : Fin d → Ω} {f : H_Rinf} (hf_nz : ∀ i : Fin d, f (s i) ≠ 0)
    (hmax : IsMaxOn (permanentalLogLikelihood c s) {u : H_Rinf | ∀ i : Fin d, u (s i) ≠ 0} f) :
    ∃ α : Fin d → ℝ,
      (∀ t : Ω, f t = ∑ i : Fin d, α i * limitingKernelCont c γ k hk X μ hc hγ hX (t, s i)) ∧
      ∀ t : Ω, f t = recoveredRandomEffect c γ k hk X μ hc hγ hX hk_eq s α t +
        X (recoveredFixedEffectsCoeff c γ k hk X μ hc hγ hX s α) t := by
  obtain ⟨α, _, hrep⟩ := exists_representer_of_isMaxOn_permanentalLogLikelihood
    c γ k hk X μ hc hγ hX hr_eq hf_nz hmax
  exact ⟨α, hrep, representer_decomposition_eq c γ k hk X μ hc hγ hX hk_eq s α hrep⟩
end FixedEffectsRecovery

section NonVacuityWitness
/-- Joint non-vacuity and existence witness on `Fin 2` (`μ = Measure.count`, `c = 1`, `γ = 2`,
strictly positive definite `k = δ`, `p = 1` constant covariate `x₀ = 1`, `d = 1`, `s 0 = 0`)
exhibiting a global maximizer `f ≠ 0` of `permanentalLogLikelihood 1 s` with finite positive
penalty `1`, `recoveredRandomEffect ≠ 0`, and `recoveredFixedEffectsCoeff ≠ 0`. -/
theorem exists_nondegenerate_maximizer_permanentalLogLikelihood :
    let k : C(Fin 2 × Fin 2, ℝ) :=
      ⟨fun q ↦ if q.1 = q.2 then 1 else 0, continuous_of_discreteTopology⟩
    let X : EuclideanSpace ℝ (Fin 1) →L[ℝ] C(Fin 2, ℝ) :=
      fixedEffectsCLM (fun _ : Fin 1 ↦ (1 : C(Fin 2, ℝ)))
    let μ : Measure (Fin 2) := Measure.count; let s : Fin 1 → Fin 2 := fun _ ↦ 0
    ∃ (hk_pd : Matrix.PosDef (fun x y : Fin 2 ↦ k (x, y))) (hX : Function.Injective X)
      (H_K H_Rinf : Type) (_ : NormedAddCommGroup H_K) (_ : InnerProductSpace ℝ H_K)
      (_ : CompleteSpace H_K) (_ : RKHS ℝ H_K (Fin 2) ℝ) (_ : NormedAddCommGroup H_Rinf)
      (_ : InnerProductSpace ℝ H_Rinf) (_ : CompleteSpace H_Rinf) (_ : RKHS ℝ H_Rinf (Fin 2) ℝ)
      (hk_eq : ∀ x y, RKHS.kernel H_K x y 1 = k (x, y))
      (hr_eq : ∀ x y, RKHS.kernel H_Rinf x y 1 =
        limitingKernelCont 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX (x, y))
      (f : H_Rinf) (α : Fin 1 → ℝ), (∀ i : Fin 1, f (s i) ≠ 0) ∧
      IsMaxOn (permanentalLogLikelihood 1 s) {u : H_Rinf | ∀ i : Fin 1, u (s i) ≠ 0} f ∧
      f ∈ RKHS.sampleSubspace H_Rinf s ∧
      limitingTotalPenalty (H_K := H_K) 1 2 μ hk_eq X (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq f) =
        (1 : EReal) ∧
      (∀ t : Fin 2, f t = recoveredRandomEffect 1 2 k hk_pd.posSemidef X μ one_pos two_pos
          hX hk_eq s α t +
        X (recoveredFixedEffectsCoeff 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX s α) t) ∧
      f ≠ 0 ∧ recoveredRandomEffect 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX hk_eq s α ≠ 0 ∧
      recoveredFixedEffectsCoeff 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX s α ≠ 0 := by
  intro k X μ s; let instStarOrd : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hk_pd : Matrix.PosDef (fun x y : Fin 2 ↦ k (x, y)) :=
    (show (fun x y : Fin 2 ↦ k (x, y)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext x y; simp [k, Matrix.one_apply]) ▸ Matrix.PosDef.one
  have hX : Function.Injective X := by
    rw [injective_fixedEffectsCLM_iff, Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrArg (fun φ : C(Fin 2, ℝ) ↦ φ 0) hg
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_one, Pi.one_apply,
      mul_one, ContinuousMap.coe_zero, Pi.zero_apply] at h0; fin_cases i; exact h0
  let hk := hk_pd.posSemidef; let H_K : Type := hk.KolmogorovSpace
  let : RKHS ℝ H_K (Fin 2) ℝ := hk.rkhs
  have hk_eq : ∀ x y, RKHS.kernel H_K x y 1 = k (x, y) := hk.rkhs_kernel_one
  let rLim := limitingKernelCont 1 2 k hk X μ one_pos two_pos hX
  have hpsd_r := limitingKernelCont_posSemidef 1 2 k hk X μ one_pos two_pos hX
  let H_Rinf : Type := hpsd_r.KolmogorovSpace; let : RKHS ℝ H_Rinf (Fin 2) ℝ := hpsd_r.rkhs
  have hr_eq : ∀ x y, RKHS.kernel H_Rinf x y 1 = rLim (x, y) := hpsd_r.rkhs_kernel_one
  have hk_cont (g : C(Fin 2, ℝ)) : kernelContCLM k μ (g.toLp 2 μ ℝ) = g := by
    ext x; rw [kernelContCLM_apply, show (∫ y : Fin 2, k (x, y) * (g.toLp 2 μ ℝ) y ∂μ) =
      ∫ y : Fin 2, k (x, y) * g y ∂μ from integral_congr_ae (by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g] with y hy
        rw [hy]), MeasureTheory.integral_count]; simp [k]
  have hshift (g : C(Fin 2, ℝ)) : (shiftedKernelEquiv 1 2 k hk μ one_pos two_pos).symm
      (g.toLp 2 μ ℝ) = (3⁻¹ : ℝ) • g.toLp 2 μ ℝ := by
    rw [(shiftedKernelEquiv 1 2 k hk μ one_pos two_pos).symm_apply_eq, shiftedKernelEquiv_apply,
      map_smul, ← toLp_kernelContCLM, hk_cont, one_smul, smul_smul, ← add_smul]; norm_num
  have hr0_val (x y : Fin 2) :
      equivKernelZeroCont 1 2 k hk μ one_pos two_pos (x, y) = if x = y then 3⁻¹ else 0 := by
    rw [equivKernelZeroCont_apply, shiftedKernelContInvCLM_apply, hshift, map_smul,
      ContinuousMap.smul_apply, smul_eq_mul, hk_cont, ContinuousMap.curry_apply]
    by_cases hxy : x = y <;> simp [k, hxy]; norm_num
  have ha_val (t : Fin 2) : resolvedFixedEffect 1 2 k hk X μ one_pos two_pos 0 t = 3⁻¹ := by
    rw [resolvedFixedEffect_apply, hshift, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      hk_cont, show X (EuclideanSpace.basisFun (Fin 1) ℝ 0) t = 1 by
        simp [X, fixedEffectsCLM_apply]]; norm_num
  obtain ⟨m, hm, hcoer⟩ :=
    exists_pos_mul_norm_sq_le_inner_gramEquiv_symm 1 2 k hk X μ one_pos two_pos hX
  have hS_pos : 0 < gramInvMatrix 1 2 k hk X μ one_pos two_pos hX 0 0 := by
    rw [gramInvMatrix_def, real_inner_comm]
    have h1 := hcoer (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at h1; exact lt_of_lt_of_le hm h1
  set r₀₀ : ℝ := rLim (0, 0); have hr₀₀_pos : 0 < r₀₀ := by
    dsimp [r₀₀, rLim]; rw [limitingKernelCont_apply, hr0_val 0 0]
    simp only [↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ha_val]
    positivity
  set α₀ : ℝ := Real.sqrt (2 / r₀₀); have hα₀_pos := Real.sqrt_pos.mpr (div_pos two_pos hr₀₀_pos)
  set φ₀ : H_Rinf := RKHS.kerFun H_Rinf 0 1; set f : H_Rinf := α₀ • φ₀
  set α : Fin 1 → ℝ := fun _ ↦ α₀
  have hφ₀_eval (t : Fin 2) : φ₀ t = rLim (t, 0) := by
    rw [RKHS.kerFun_apply, hr_eq, limitingKernelCont_symm]
  have hφ₀_norm_sq : ‖φ₀‖ ^ 2 = r₀₀ := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial,
      mul_one, hφ₀_eval 0]
  have hf_eval (t : Fin 2) : f t = α₀ * rLim (t, 0) := by
    change RKHS.coeCLM ℝ (α₀ • φ₀) t = _; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (α₀ * ·) (hφ₀_eval t)
  have hf0_sq : (f 0) ^ 2 = 2 * r₀₀ := by
    rw [hf_eval 0, mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hr₀₀_pos.le)]
    change 2 / r₀₀ * r₀₀ ^ 2 = 2 * r₀₀; field_simp [hr₀₀_pos.ne']
  have hf_nz : ∀ i : Fin 1, f (s i) ≠ 0 := fun i ↦ by
    fin_cases i; dsimp [s]; intro h0; rw [h0] at hf0_sq; linarith
  have hf_norm_sq : ‖f‖ ^ 2 = 2 := by
    dsimp [f]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα₀_pos, mul_pow,
      Real.sq_sqrt (div_nonneg zero_le_two hr₀₀_pos.le), hφ₀_norm_sq,
      div_mul_cancel₀ 2 hr₀₀_pos.ne']
  have hmax : IsMaxOn (permanentalLogLikelihood 1 s)
      {u : H_Rinf | ∀ i : Fin 1, u (s i) ≠ 0} f := by
    intro u hu; have hu0 : u 0 ≠ 0 := hu 0
    change permanentalLogLikelihood 1 s u ≤ permanentalLogLikelihood 1 s f
    simp only [permanentalLogLikelihood_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, s]
    have hu_sq_le : (u 0) ^ 2 ≤ r₀₀ * ‖u‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm φ₀ u
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg (u 0)) h1 2
      rwa [sq_abs, mul_pow, hφ₀_norm_sq] at h2
    set z : ℝ := (u 0) ^ 2 / (2 * r₀₀)
    have hz_pos : 0 < z := div_pos (sq_pos_of_ne_zero hu0) (mul_pos two_pos hr₀₀_pos)
    have hz_le : z ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      dsimp [z]; rw [div_le_iff₀ (mul_pos two_pos hr₀₀_pos)]; linarith
    rw [show (1 / 2 : ℝ) * (u 0) ^ 2 = r₀₀ * z by dsimp [z]; field_simp [hr₀₀_pos.ne'],
      Real.log_mul hr₀₀_pos.ne' hz_pos.ne', hf0_sq, show (1 / 2 : ℝ) * (2 * r₀₀) = r₀₀ by ring,
      hf_norm_sq]; linarith [Real.log_le_sub_one_of_pos hz_pos, hz_le]
  have hrep : ∀ t : Fin 2, f t = ∑ i : Fin 1, α i * rLim (t, s i) := fun t ↦ by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, α, s, hf_eval]
  have hdecomp := representer_decomposition_eq 1 2 k hk X μ one_pos two_pos hX hk_eq s α hrep
  have hpen : limitingTotalPenalty (H_K := H_K) 1 2 μ hk_eq X
      (rkhsToLpCLM (H_K := H_Rinf) μ hr_eq f) = (1 : EReal) := by
    rw [limitingTotalPenalty_rkhsToLpCLM_eq 1 2 k hk X μ one_pos two_pos hX hk_eq hr_eq f,
      hf_norm_sq]; norm_num
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_nz 0 (by
    change RKHS.coeCLM ℝ f (s 0) = 0; rw [h0, map_zero, Pi.zero_apply])
  set g_rec := recoveredRandomEffect 1 2 k hk X μ one_pos two_pos hX hk_eq s α
  set β_rec := recoveredFixedEffectsCoeff 1 2 k hk X μ one_pos two_pos hX s α
  have hβ_ne : β_rec ≠ 0 := fun h0 ↦ by
    have hβ0 : β_rec 0 = 0 := by rw [h0]; simp
    rw [recoveredFixedEffectsCoeff_apply, resolvedSampleWeight_apply] at hβ0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, α, s, ha_val,
      inv_one, one_mul] at hβ0
    exact (mul_pos (mul_pos hα₀_pos hS_pos) (by norm_num : (0 : ℝ) < 3⁻¹)).ne' hβ0
  have hg_ne : g_rec ≠ 0 := fun hg0 ↦ by
    have hbasis : β_rec = β_rec 0 • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
      ext i; fin_cases i; simp [EuclideanSpace.basisFun_apply]
    have hX_const : X β_rec 0 = X β_rec 1 := by
      rw [hbasis, map_smul, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
      simp [X, fixedEffectsCLM_apply]
    have hg_zero (t : Fin 2) : g_rec t = 0 := by
      change RKHS.coeCLM ℝ g_rec t = 0; rw [hg0, map_zero, Pi.zero_apply]
    have hf01 : f 0 = f 1 := by
      rw [hdecomp 0, hdecomp 1, hg_zero 0, hg_zero 1, zero_add, zero_add, hX_const]
    have hr_diff : rLim (0, 0) - rLim (1, 0) = 3⁻¹ := by
      dsimp [rLim]; rw [limitingKernelCont_apply, limitingKernelCont_apply, hr0_val 0 0,
        hr0_val 1 0]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ha_val]; norm_num
    rw [hf_eval 0, hf_eval 1] at hf01
    have hsub0 : α₀ * (rLim (0, 0) - rLim (1, 0)) = 0 := by linarith
    rw [hr_diff] at hsub0; exact (mul_pos hα₀_pos (by norm_num : (0 : ℝ) < 3⁻¹)).ne' hsub0
  exact ⟨hk_pd, hX, H_K, H_Rinf, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hk_eq, hr_eq, f, α, hf_nz, hmax,
    mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood hf_nz hmax, hpen, hdecomp,
    hf_ne, hg_ne, hβ_ne⟩
end NonVacuityWitness
end
end
end Papers.arxiv_2608_17908
