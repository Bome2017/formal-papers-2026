module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2607_13382.ResidualOperator

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.StrongLaw

/-!
# Dimensionless Trace Ratio and Finite-Feature Operator Limit

Formalizes the dimensionless operator trace ratio, Hilbert–Schmidt variance identities and upper
bounds, finite-feature operator-norm and uniform spectral concentration bounds, and almost-sure
operator and spectral convergence from Section 4.2 and Appendix A of Linghu and Wang (2026) under
standard Lean axioms.

## Main declarations

- Trace ratio & sample-complexity identities: `operatorTraceRatio`, `operatorTraceRatio_def`,
  `singularValue_zero_eq_opNorm`, `sample_condition_trace_eq_traceRatio`,
  `sample_condition_opNorm_eq_traceRatio`.
- Hilbert–Schmidt variance & operator limit: `residualCovOp_variance_eq`,
  `residualCovOp_variance_le`, `operator_limit_prob_bound`,
  `operator_limit_prob_bound_of_support`,
  `bddAbove_range_abs_paddedEigenval0_div_sub_singularValue`, `operator_limit_ae_tendsto`.

## Source correspondence

Section 4.2 (`\label{sec:effdim}`, lines 707–741) and Appendix A (`\label{app:kernel}`,
lines 1241–1266) of Jiale Linghu and Yangshuai Wang, "Residual-Christoffel Sampling for Random
Feature Collocation of Linear PDEs", arXiv:2607.13382 (2026-07-15, CC0 1.0),
`body.tex`: `\widetilde{d} = \mathrm{tr}(\mathcal{T}) / \tau_1`
(line 709), `\eqref{eq:operator-limit-sample-condition}`,
`\eqref{eq:operator-limit-bound}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory Filter TauCeti
open scoped InnerProductSpace ENNReal NNReal Topology Matrix

/-! ### 1. Dimensionless Trace Ratio and Sample-Complexity Identities -/

section TraceRatio

/-- Dimensionless operator trace ratio `T.operatorTrace / (T.singularValue 0 : ℝ)`. -/
noncomputable def operatorTraceRatio {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) : ℝ :=
  T.operatorTrace / (T.singularValue 0 : ℝ)

theorem operatorTraceRatio_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) :
    operatorTraceRatio T = T.operatorTrace / (T.singularValue 0 : ℝ) := by rfl

/-- The leading singular value `(T.singularValue 0 : ℝ)` of a bounded linear operator equals its
induced operator norm `‖T‖`. -/
theorem singularValue_zero_eq_opNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →L[ℝ] H) : (T.singularValue 0 : ℝ) = ‖T‖ := by
  rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]

/-- Algebraic equivalence between the trace form and trace-ratio form of the operator-limit
sample-complexity threshold when `(T.singularValue 0 : ℝ) ≠ 0`. -/
theorem sample_condition_trace_eq_traceRatio {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : (T.singularValue 0 : ℝ) ≠ 0) (R_ζ δ ε_op : ℝ) :
    (R_ζ * T.operatorTrace) / (δ * ε_op ^ 2 * (T.singularValue 0 : ℝ) ^ 2) =
      (R_ζ * operatorTraceRatio T) / (δ * ε_op ^ 2 * (T.singularValue 0 : ℝ)) := by
  have htr : T.operatorTrace = operatorTraceRatio T * (T.singularValue 0 : ℝ) := by
    rw [operatorTraceRatio_def, div_mul_cancel₀ _ hT]
  rw [htr, show R_ζ * (operatorTraceRatio T * (T.singularValue 0 : ℝ)) =
      (R_ζ * operatorTraceRatio T) * (T.singularValue 0 : ℝ) by ring,
    show δ * ε_op ^ 2 * (T.singularValue 0 : ℝ) ^ 2 =
      (δ * ε_op ^ 2 * (T.singularValue 0 : ℝ)) * (T.singularValue 0 : ℝ) by ring,
    mul_div_mul_right _ _ hT]

/-- Algebraic equivalence rewriting the operator-norm sample-complexity threshold
`(R_ζ * T.operatorTrace) / (δ * ε_op ^ 2 * ‖T‖ ^ 2)` in terms of `operatorTraceRatio` and
`T.singularValue 0` when `T ≠ 0`. -/
theorem sample_condition_opNorm_eq_traceRatio {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : T ≠ 0) (R_ζ δ ε_op : ℝ) :
    (R_ζ * T.operatorTrace) / (δ * ε_op ^ 2 * ‖T‖ ^ 2) =
      (R_ζ * operatorTraceRatio T) / (δ * ε_op ^ 2 * (T.singularValue 0 : ℝ)) := by
  have hσ0 : (T.singularValue 0 : ℝ) ≠ 0 := by
    rw [singularValue_zero_eq_opNorm]; exact norm_ne_zero_iff.mpr hT
  rw [← singularValue_zero_eq_opNorm]
  exact sample_condition_trace_eq_traceRatio hσ0 R_ζ δ ε_op

end TraceRatio

/-! ### 2. Operator Limit and Uniform Spectral Convergence -/

section OperatorLimit

variable {Θ : Type*} [MeasurableSpace Θ] {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

private lemma pi_sum_sub_mean_sq_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : ℕ} (hM : 0 < M)
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {X : Θ → H}
    (hX_asm : AEStronglyMeasurable X ρ) {B : ℝ} (hB : ∀ᵐ θ ∂ρ, ‖X θ‖ ≤ B) :
    let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ ρ
    let T_H : H := ∫ θ, X θ ∂ρ
    ∫ θs, ‖(M : ℝ)⁻¹ • (∑ m : Fin M, X (θs m)) - T_H‖ ^ 2 ∂P =
      (∫ θ, ‖X θ‖ ^ 2 ∂ρ - ‖T_H‖ ^ 2) / M := by
  intro P T_H
  have hX_bd : ∀ᵐ θ ∂ρ, ‖X θ‖ ≤ max B 0 := hB.mono fun θ hθ ↦ hθ.trans (le_max_left _ _)
  have hX_int : Integrable X ρ := (integrable_const (max B 0)).mono' hX_asm hX_bd
  let Z : Fin M → (Fin M → Θ) → H := fun m θs ↦ X (θs m) - T_H
  have hZ_asm (m : Fin M) : AEStronglyMeasurable (Z m) P :=
    (hX_asm.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving).sub
      aestronglyMeasurable_const
  have hZ_bd (m : Fin M) : ∀ᵐ θs ∂P, ‖Z m θs‖ ≤ max B 0 + ‖T_H‖ :=
    ((measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving.tendsto_ae.eventually
      hX_bd).mono fun _ h ↦ (norm_sub_le _ _).trans (by gcongr)
  have hZ_inner_int (m₁ m₂ : Fin M) : Integrable (fun θs ↦ ⟪Z m₁ θs, Z m₂ θs⟫_ℝ) P :=
    (integrable_const ((max B 0 + ‖T_H‖) ^ 2)).mono' ((hZ_asm m₁).inner (hZ_asm m₂))
      ((hZ_bd m₁).mp ((hZ_bd m₂).mono fun _ h2 h1 ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (sq _).symm)))
  have hZ_off_diag (m₁ m₂ : Fin M) (hne : m₁ ≠ m₂) : ∫ θs, ⟪Z m₁ θs, Z m₂ θs⟫_ℝ ∂P = 0 := by
    obtain ⟨n, hMn⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'; subst hMn
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Θ) m₁
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ρ) m₁
    let P' : Measure (Fin n → Θ) := Measure.pi fun _ : Fin n ↦ ρ
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    have hswap : ∫ θs, ⟪Z m₁ θs, Z m₂ θs⟫_ℝ ∂P =
        ∫ p : Θ × (Fin n → Θ), ⟪X p.1 - T_H, X (p.2 j) - T_H⟫_ℝ ∂(ρ.prod P') := by
      rw [← he.symm.integral_comp']; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [Z]
      rw [show (e.symm p) m₁ = p.1 from by simp [e, Fin.insertNth_apply_same],
        show (e.symm p) m₂ = p.2 j from by rw [← hj]; simp [e, Fin.insertNth_apply_succAbove]]
    have hp_int : Integrable (fun p : Θ × (Fin n → Θ) ↦ ⟪X p.1 - T_H, X (p.2 j) - T_H⟫_ℝ)
        (ρ.prod P') := by
      have h1 : AEStronglyMeasurable (fun p : Θ × (Fin n → Θ) ↦ X p.1 - T_H) (ρ.prod P') :=
        ((hX_asm.sub aestronglyMeasurable_const :
          AEStronglyMeasurable (fun θ ↦ X θ - T_H) ρ)).comp_fst
      have h2 : AEStronglyMeasurable (fun p : Θ × (Fin n → Θ) ↦ X (p.2 j) - T_H) (ρ.prod P') :=
        ((hX_asm.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ρ)
          j).quasiMeasurePreserving).sub aestronglyMeasurable_const).comp_snd
      have hb1 : ∀ᵐ p : Θ × (Fin n → Θ) ∂(ρ.prod P'), ‖X p.1 - T_H‖ ≤ max B 0 + ‖T_H‖ := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hX_bd] with p hp
        exact (norm_sub_le _ _).trans (by gcongr)
      have hb2 : ∀ᵐ p : Θ × (Fin n → Θ) ∂(ρ.prod P'), ‖X (p.2 j) - T_H‖ ≤ max B 0 + ‖T_H‖ := by
        have hmp := (measurePreserving_eval (fun _ : Fin n ↦ ρ) j).quasiMeasurePreserving
        filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
          (hmp.tendsto_ae.eventually hX_bd)] with p hp
        exact (norm_sub_le _ _).trans (by gcongr)
      exact (integrable_const ((max B 0 + ‖T_H‖) ^ 2)).mono' (h1.inner h2)
        (hb1.mp (hb2.mono fun _ h2' h1' ↦ by
          rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul h1' h2' (norm_nonneg _) (by positivity)).trans_eq (sq _).symm)))
    rw [hswap, integral_prod_symm _ hp_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun rest ↦ ?_)
    have hmean0 : ∫ t, (X t - T_H) ∂ρ = 0 := by
      rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    exact (integral_inner_left (𝕜 := ℝ) (f := fun t ↦ X t - T_H)
      (hX_int.sub (integrable_const _)) (X (rest j) - T_H)).trans
      (by rw [hmean0, inner_zero_left]; rfl)
  have hZ_diag (m : Fin M) : ∫ θs, ‖Z m θs‖ ^ 2 ∂P = ∫ θ, ‖X θ - T_H‖ ^ 2 ∂ρ := by
    have heval := measurePreserving_eval (fun _ : Fin M ↦ ρ) m
    have hmeas : AEStronglyMeasurable (fun θ ↦ ‖X θ - T_H‖ ^ 2)
        (Measure.map (fun θs : Fin M → Θ ↦ θs m) P) := by
      rw [heval.map_eq]; exact (hX_asm.sub aestronglyMeasurable_const).norm.pow 2
    have hint := integral_map (μ := P) (φ := fun θs : Fin M → Θ ↦ θs m)
      (measurable_pi_apply m).aemeasurable hmeas
    rw [heval.map_eq] at hint; exact hint.symm
  have hsingle : ∫ θ, ‖X θ - T_H‖ ^ 2 ∂ρ = ∫ θ, ‖X θ‖ ^ 2 ∂ρ - ‖T_H‖ ^ 2 := by
    have hX2_int : Integrable (fun θ ↦ ‖X θ‖ ^ 2) ρ :=
      (integrable_const ((max B 0) ^ 2)).mono' (hX_asm.norm.pow 2)
        (hX_bd.mono fun _ hθ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
          (pow_le_pow_left₀ (norm_nonneg _) hθ 2))
    have hXT_int : Integrable (fun θ ↦ 2 * ⟪X θ, T_H⟫_ℝ) ρ :=
      (integrable_const (2 * (max B 0 * ‖T_H‖))).mono'
        ((hX_asm.inner aestronglyMeasurable_const).const_mul 2) (hX_bd.mono fun _ hθ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
          exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))) zero_le_two)
    have hpt : (fun θ ↦ ‖X θ - T_H‖ ^ 2) = fun θ ↦ (‖X θ‖ ^ 2 - 2 * ⟪X θ, T_H⟫_ℝ) + ‖T_H‖ ^ 2 := by
      ext θ; exact norm_sub_sq_real _ _
    have hadd := integral_add (f := fun θ ↦ ‖X θ‖ ^ 2 - 2 * ⟪X θ, T_H⟫_ℝ)
      (g := fun _ ↦ ‖T_H‖ ^ 2) (hX2_int.sub hXT_int) (integrable_const _)
    have hsub := integral_sub (f := fun θ ↦ ‖X θ‖ ^ 2) (g := fun θ ↦ 2 * ⟪X θ, T_H⟫_ℝ)
      hX2_int hXT_int
    rw [hpt, hadd, hsub, integral_const_mul, integral_inner_left (𝕜 := ℝ) hX_int T_H,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      show ∫ θ, X θ ∂ρ = T_H from rfl, real_inner_self_eq_norm_sq]; ring
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnorm_sum (θs : Fin M → Θ) :
      ‖(M : ℝ)⁻¹ • (∑ m : Fin M, X (θs m)) - T_H‖ ^ 2 =
        (M : ℝ)⁻¹ ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, ⟪Z m₁ θs, Z m₂ θs⟫_ℝ := by
    have hdiff : (M : ℝ)⁻¹ • (∑ m : Fin M, X (θs m)) - T_H = (M : ℝ)⁻¹ • ∑ m : Fin M, Z m θs := by
      rw [show ∑ m : Fin M, Z m θs = (∑ m : Fin M, X (θs m)) - (M : ℝ) • T_H from by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ], smul_sub, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  simp_rw [hnorm_sum]
  rw [integral_const_mul, integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
    hZ_inner_int m₁ m₂]
  have hsum_eq : (∑ m₁ : Fin M, ∫ θs, ∑ m₂ : Fin M, ⟪Z m₁ θs, Z m₂ θs⟫_ℝ ∂P) =
      (M : ℝ) * (∫ θ, ‖X θ‖ ^ 2 ∂ρ - ‖T_H‖ ^ 2) := by
    have hinner_m (m₁ : Fin M) :
        (∫ θs, ∑ m₂ : Fin M, ⟪Z m₁ θs, Z m₂ θs⟫_ℝ ∂P) = ∫ θ, ‖X θ‖ ^ 2 ∂ρ - ‖T_H‖ ^ 2 := by
      rw [integral_finsetSum _ fun m₂ _ ↦ hZ_inner_int m₁ m₂, Finset.sum_eq_single m₁
        (fun m₂ _ hm ↦ hZ_off_diag m₁ m₂ hm.symm) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simpa only [real_inner_self_eq_norm_sq, hZ_diag m₁] using hsingle
    simp_rw [hinner_m, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum_eq, sq, mul_assoc, inv_mul_cancel_left₀ hM_ne, div_eq_mul_inv, mul_comm]

/-- Exact Hilbert–Schmidt variance identity for the empirical residual covariance operator. -/
theorem residualCovOp_variance_eq {M : ℕ} (hM : 0 < M) {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] (hζ_meas : AEStronglyMeasurable ζL2 ρ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ R_ζ) :
    let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ ρ
    ∫ θs, ‖(M : ℝ)⁻¹ • sampleCovOpHS (ζL2 ∘ θs) - residualCovOpHS ζL2 ρ‖ ^ 2 ∂P =
      (∫ θ, ‖ζL2 θ‖ ^ 4 ∂ρ - ‖residualCovOpHS ζL2 ρ‖ ^ 2) / M := by
  let X : Θ → HilbertSchmidtOp ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ) :=
    fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)
  have hX_int := integrable_rankOne_residual hζ_meas (integrable_norm_sq_of_ae_le hζ_meas hRζ)
  have hX_bd : ∀ᵐ θ ∂ρ, ‖X θ‖ ≤ R_ζ := hRζ.mono fun θ hθ ↦ by
    dsimp only [X]; rw [HilbertSchmidtOp.norm_rankOne, ← sq]; exact hθ
  have hvar := pi_sum_sub_mean_sq_integral hM hX_int.aestronglyMeasurable hX_bd
  have hX4 : (fun θ ↦ ‖X θ‖ ^ 2) = fun θ ↦ ‖ζL2 θ‖ ^ 4 := by
    ext θ; dsimp only [X]; rw [HilbertSchmidtOp.norm_rankOne, ← sq]; ring
  simpa only [X, hX4, sampleCovOpHS_def, residualCovOpHS_def, Function.comp_apply] using hvar

/-- Hilbert–Schmidt variance bound `𝔼 ‖M⁻¹ S_M - T‖_HS² ≤ R_ζ * tr(T) / M`. -/
theorem residualCovOp_variance_le [SFinite μ] {M : ℕ} (hM : 0 < M) {ζL2 : Θ → Lp ℝ 2 μ}
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] (hζ_meas : AEStronglyMeasurable ζL2 ρ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ R_ζ) :
    let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ ρ
    ∫ θs, ‖(M : ℝ)⁻¹ • sampleCovOpHS (ζL2 ∘ θs) - residualCovOpHS ζL2 ρ‖ ^ 2 ∂P ≤
      R_ζ * (residualCovOp ζL2 ρ).operatorTrace / M := by
  have hζ_int := integrable_norm_sq_of_ae_le hζ_meas hRζ
  have hζ4_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 4) ρ :=
    (integrable_const ((max R_ζ 0) ^ 2)).mono' (hζ_meas.norm.pow 4) (hRζ.mono fun _ hθ ↦
      (Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)).trans_le (by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (hθ.trans (le_max_left _ _)) 2))
  have h4_le : ∫ θ, ‖ζL2 θ‖ ^ 4 ∂ρ ≤ R_ζ * ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ := by
    rw [← integral_const_mul]; refine integral_mono_ae hζ4_int (hζ_int.const_mul R_ζ)
      (hRζ.mono fun _ hθ ↦ by
        dsimp only; rw [show ‖ζL2 _‖ ^ 4 = ‖ζL2 _‖ ^ 2 * ‖ζL2 _‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hθ (sq_nonneg _))
  dsimp only
  rw [residualCovOp_variance_eq hM hζ_meas hRζ, operatorTrace_residualCovOp hζ_meas hζ_int]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖residualCovOpHS ζL2 ρ‖])
    (Nat.cast_nonneg M)

private lemma ae_norm_sq_pos_of_residualCovOp_ne_zero {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] (hζ_meas : AEStronglyMeasurable ζL2 ρ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ R_ζ) (hT0 : residualCovOp ζL2 ρ ≠ 0) :
    0 < R_ζ ∧ 0 < ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ := by
  have hζ_int := integrable_norm_sq_of_ae_le hζ_meas hRζ
  have hint_pos : 0 < ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ := by
    by_contra! hle
    have hae0 : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hζ_int).mp
        (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _))
    have hX0 : (fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)) =ᵐ[ρ] 0 :=
      hae0.mono fun θ hθ ↦ by
        rw [Pi.zero_apply, ← norm_eq_zero, HilbertSchmidtOp.norm_rankOne, ← sq, hθ]
    exact hT0 (by
      rw [residualCovOp_def, residualCovOpHS_def, integral_congr_ae hX0]
      simp [OperatorGauge.Carrier.toContinuousLinearMap_zero])
  have hR_pos : 0 < R_ζ := by
    by_contra! hRle
    have hle0 : ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ ≤ R_ζ :=
      (integral_mono_ae hζ_int (integrable_const R_ζ) hRζ).trans_eq (by simp)
    linarith
  exact ⟨hR_pos, hint_pos⟩

private lemma singularValue_smul_sampleCovOp {M : ℕ} (ζL2 : Fin M → Lp ℝ 2 μ) (j : ℕ) :
    (((M : ℝ)⁻¹ • sampleCovOp ζL2).singularValue j : ℝ) =
      paddedEigenval0 (l2FeatureGram ζL2) j / M := by
  rw [ContinuousLinearMap.singularValue_smul, NNReal.coe_mul,
    ← paddedEigenval0_l2FeatureGram_eq_singularValue_sampleCovOp, coe_nnNorm,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)), div_eq_mul_inv, mul_comm]

private lemma norm_smul_sampleCovOp_sub_le {M : ℕ} (ζL2_M : Fin M → Lp ℝ 2 μ)
    (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    ‖(M : ℝ)⁻¹ • sampleCovOp ζL2_M - residualCovOp ζL2 ρ‖ ≤
      ‖(M : ℝ)⁻¹ • sampleCovOpHS ζL2_M - residualCovOpHS ζL2 ρ‖ := by
  rw [residualCovOp_def, ← show ((M : ℝ)⁻¹ • sampleCovOpHS ζL2_M -
      residualCovOpHS ζL2 ρ).toContinuousLinearMap =
      (M : ℝ)⁻¹ • sampleCovOp ζL2_M - (residualCovOpHS ζL2 ρ).toContinuousLinearMap from by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_sub,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_sampleCovOpHS]]
  exact OperatorGauge.Carrier.norm_toContinuousLinearMap_le _

/-- **Operator limit and uniform spectral concentration**: if
`M ≥ R_ζ * tr(T) / (δ * ε_op² * ‖T‖²)`, then with probability at least `1 - δ`,
`‖M⁻¹ S_M - T‖ ≤ ε_op ‖T‖` and `|λ_j(G) / M - σ_j(T)| ≤ ε_op ‖T‖` for all `j : ℕ`. -/
theorem operator_limit_prob_bound [SFinite μ] {M : ℕ} {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] (hζ_meas : AEStronglyMeasurable ζL2 ρ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ R_ζ) (hT0 : residualCovOp ζL2 ρ ≠ 0)
    {ε_op δ : ℝ} (hε : 0 < ε_op) (hδ : 0 < δ)
    (hM : R_ζ * (residualCovOp ζL2 ρ).operatorTrace /
      (δ * ε_op ^ 2 * ‖residualCovOp ζL2 ρ‖ ^ 2) ≤ (M : ℝ)) :
    let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ ρ
    1 - δ ≤ P.real {θs |
      ‖(M : ℝ)⁻¹ • sampleCovOp (ζL2 ∘ θs) - residualCovOp ζL2 ρ‖ ≤
        ε_op * ‖residualCovOp ζL2 ρ‖ ∧
      ∀ j : ℕ, |paddedEigenval0 (l2FeatureGram (ζL2 ∘ θs)) j / M -
        ((residualCovOp ζL2 ρ).singularValue j : ℝ)| ≤ ε_op * ‖residualCovOp ζL2 ρ‖} := by
  intro P
  set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := residualCovOp ζL2 ρ
  set T_HS : HilbertSchmidtOp ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ) := residualCovOpHS ζL2 ρ
  have hTnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hζ_int := integrable_norm_sq_of_ae_le hζ_meas hRζ
  obtain ⟨hR_pos, hint_pos⟩ := ae_norm_sq_pos_of_residualCovOp_ne_zero hζ_meas hRζ hT0
  have htr_pos : 0 < T.operatorTrace := by
    rw [show T = residualCovOp ζL2 ρ from rfl, operatorTrace_residualCovOp hζ_meas hζ_int]
    exact hint_pos
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos (mul_pos hR_pos htr_pos)
    (mul_pos (mul_pos hδ (sq_pos_of_pos hε)) (sq_pos_of_pos hTnorm_pos))) hM
  let X : Θ → HilbertSchmidtOp ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ) :=
    fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)
  let f : (Fin M → Θ) → ℝ := fun θs ↦ ‖(M : ℝ)⁻¹ • sampleCovOpHS (ζL2 ∘ θs) - T_HS‖ ^ 2
  have hX_asm := (integrable_rankOne_residual hζ_meas hζ_int).aestronglyMeasurable
  have hS_asm : AEStronglyMeasurable
      (fun θs : Fin M → Θ ↦ (M : ℝ)⁻¹ • sampleCovOpHS (ζL2 ∘ θs) - T_HS) P := by
    simp_rw [sampleCovOpHS_def, Function.comp_apply]
    exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      hX_asm.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving).const_smul
      (M : ℝ)⁻¹).sub aestronglyMeasurable_const
  have hf_bd : ∀ᵐ θs ∂P, f θs ≤ ((max R_ζ 0 + ‖T_HS‖) ^ 2) := by
    refine (ae_all_iff.2 fun m ↦ (measurePreserving_eval (fun _ : Fin M ↦ ρ)
      m).quasiMeasurePreserving.tendsto_ae.eventually hRζ).mono fun θs hθs ↦ ?_
    have hS_le : ‖(M : ℝ)⁻¹ • sampleCovOpHS (ζL2 ∘ θs)‖ ≤ max R_ζ 0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hM_pos_real.le)]
      calc (M : ℝ)⁻¹ * ‖sampleCovOpHS (ζL2 ∘ θs)‖
          ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖X (θs m)‖ := by
            rw [sampleCovOpHS_def]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos_real.le)
        _ ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, max R_ζ 0 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ by
              dsimp only [X]; rw [HilbertSchmidtOp.norm_rankOne, ← sq]
              exact (hθs m).trans (le_max_left _ _)) (inv_nonneg.mpr hM_pos_real.le)
        _ = max R_ζ 0 := by simp [Finset.sum_const, nsmul_eq_mul, hM_pos_real.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by gcongr)) 2
  have hf_int : Integrable f P := (integrable_const ((max R_ζ 0 + ‖T_HS‖) ^ 2)).mono'
    (hS_asm.norm.pow 2) (hf_bd.mono fun _ hθs ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hθs)
  let c : ℝ := (ε_op * ‖T‖) ^ 2; have hc_pos : 0 < c := sq_pos_of_pos (mul_pos hε hTnorm_pos)
  have hbad_le : P.real {θs | c ≤ f θs} ≤ δ := by
    refine ((le_div_iff₀' hc_pos).mpr ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hf_int c).trans
      (residualCovOp_variance_le (Nat.cast_pos.mp hM_pos_real) hζ_meas hRζ))).trans ?_
    rw [div_div, div_le_iff₀ (mul_pos hM_pos_real hc_pos)]
    have hM' := (div_le_iff₀ (mul_pos (mul_pos hδ (sq_pos_of_pos hε))
      (sq_pos_of_pos hTnorm_pos))).mp hM
    calc R_ζ * T.operatorTrace ≤ (M : ℝ) * (δ * ε_op ^ 2 * ‖T‖ ^ 2) := hM'
      _ = δ * (M * c) := by dsimp only [c]; ring
  let E_good : Set (Fin M → Θ) :=
    {θs | ‖(M : ℝ)⁻¹ • sampleCovOpHS (ζL2 ∘ θs) - T_HS‖ ≤ ε_op * ‖T‖}
  have hE_null : NullMeasurableSet E_good P :=
    hS_asm.norm.aemeasurable.nullMeasurable measurableSet_Iic
  have hgood_prob : 1 - δ ≤ P.real E_good := by
    have hsum1 : P.real E_good + P.real E_goodᶜ = 1 := by
      rw [measureReal_compl₀ hE_null, probReal_univ, add_sub_cancel]
    have hcompl_sub : E_goodᶜ ⊆ {θs | c ≤ f θs} := fun θs hθs ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E_good] at hθs
      exact (pow_lt_pow_left₀ hθs (mul_nonneg hε.le (norm_nonneg _)) two_ne_zero).le
    linarith [(measureReal_mono hcompl_sub).trans hbad_le]
  refine hgood_prob.trans (measureReal_mono fun θs hθs ↦ ?_)
  have hop_le := (norm_smul_sampleCovOp_sub_le (ζL2 ∘ θs) ζL2 ρ).trans hθs
  exact ⟨hop_le, fun j ↦ by
    rw [← singularValue_smul_sampleCovOp (ζL2 ∘ θs) j]
    exact (ContinuousLinearMap.abs_singularValue_sub_singularValue_le _ T j).trans hop_le⟩

/-- Specialization of `operator_limit_prob_bound` to `R_ζ = featureNormSqSup ζL2 ρ`. -/
theorem operator_limit_prob_bound_of_support [TopologicalSpace Θ] [SecondCountableTopology Θ]
    [SFinite μ] {M : ℕ} {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hbdd : BddAbove ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support))
    (hT0 : residualCovOp ζL2 ρ ≠ 0) {ε_op δ : ℝ} (hε : 0 < ε_op) (hδ : 0 < δ)
    (hM : featureNormSqSup ζL2 ρ * (residualCovOp ζL2 ρ).operatorTrace /
      (δ * ε_op ^ 2 * ‖residualCovOp ζL2 ρ‖ ^ 2) ≤ (M : ℝ)) :
    let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ ρ
    1 - δ ≤ P.real {θs |
      ‖(M : ℝ)⁻¹ • sampleCovOp (ζL2 ∘ θs) - residualCovOp ζL2 ρ‖ ≤
        ε_op * ‖residualCovOp ζL2 ρ‖ ∧
      ∀ j : ℕ, |paddedEigenval0 (l2FeatureGram (ζL2 ∘ θs)) j / M -
        ((residualCovOp ζL2 ρ).singularValue j : ℝ)| ≤ ε_op * ‖residualCovOp ζL2 ρ‖} :=
  operator_limit_prob_bound hζ_meas
    ((ae_iff.mpr (Measure.measure_compl_support (μ := ρ))).mono fun _ hθ ↦
      le_featureNormSqSup hbdd hθ) hT0 hε hδ hM

/-- Pointwise Weyl bound implies boundedness of the normalized spectral-discrepancy range at every
feature count `M : ℕ`. -/
theorem bddAbove_range_abs_paddedEigenval0_div_sub_singularValue {M : ℕ}
    (ζL2_M : Fin M → Lp ℝ 2 μ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    BddAbove (Set.range fun j : ℕ ↦
      |paddedEigenval0 (l2FeatureGram ζL2_M) j / (M : ℝ) - (T.singularValue j : ℝ)|) :=
  ⟨‖(M : ℝ)⁻¹ • sampleCovOp ζL2_M - T‖, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [← singularValue_smul_sampleCovOp ζL2_M j]
    exact ContinuousLinearMap.abs_singularValue_sub_singularValue_le _ T j⟩

/-- **Almost-sure operator-norm and uniform spectral convergence** of the empirical residual
covariance operator and normalized feature-Gram eigenvalues, together with explicit boundedness of
the spectral-discrepancy range at every feature count `M`. -/
theorem operator_limit_ae_tendsto {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Tendsto (fun M : ℕ ↦
        ‖(M : ℝ)⁻¹ • sampleCovOp (fun m : Fin M ↦ ζL2 (ω m)) - residualCovOp ζL2 ρ‖)
        atTop (𝓝 0) ∧
      (∀ M : ℕ, BddAbove (Set.range fun j : ℕ ↦
        |paddedEigenval0 (l2FeatureGram (fun m : Fin M ↦ ζL2 (ω m))) j / (M : ℝ) -
          ((residualCovOp ζL2 ρ).singularValue j : ℝ)|)) ∧
      Tendsto (fun M : ℕ ↦ ⨆ j : ℕ,
        |paddedEigenval0 (l2FeatureGram (fun m : Fin M ↦ ζL2 (ω m))) j / (M : ℝ) -
          ((residualCovOp ζL2 ρ).singularValue j : ℝ)|) atTop (𝓝 0) := by
  let H_HS := HilbertSchmidtOp ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)
  let _ : MeasurableSpace H_HS := borel H_HS; let _ : BorelSpace H_HS := ⟨rfl⟩
  let X : Θ → H_HS := fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi ρ
    (integrable_rankOne_residual hζ_meas hζ_int)] with ω hω
  have hHS_tend : Tendsto (fun M : ℕ ↦
      ‖(M : ℝ)⁻¹ • sampleCovOpHS (fun m : Fin M ↦ ζL2 (ω m)) - residualCovOpHS ζL2 ρ‖)
      atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hω).congr' (Eventually.of_forall fun M ↦ ?_)
    dsimp only
    rw [show (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, X (ω i) =
        (M : ℝ)⁻¹ • sampleCovOpHS (fun m : Fin M ↦ ζL2 (ω m)) from by
      congr 1; rw [sampleCovOpHS_def, ← Fin.sum_univ_eq_sum_range (fun i ↦ X (ω i))],
      ← residualCovOpHS_def]
  have hop_tend := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun M ↦ norm_smul_sampleCovOp_sub_le _ ζL2 ρ) hHS_tend
  refine ⟨hop_tend, fun M ↦ bddAbove_range_abs_paddedEigenval0_div_sub_singularValue _ _,
    squeeze_zero' (Eventually.of_forall fun M ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) ?_ hop_tend⟩
  filter_upwards [eventually_ge_atTop 1] with M _; refine ciSup_le fun j ↦ ?_
  rw [← singularValue_smul_sampleCovOp (fun m : Fin M ↦ ζL2 (ω m)) j]
  exact ContinuousLinearMap.abs_singularValue_sub_singularValue_le _ (residualCovOp ζL2 ρ) j

end OperatorLimit

end Papers.arxiv_2607_13382
