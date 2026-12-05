module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_07404.BockNullAndIntegrals
public import Papers.arxiv_2602_07404.NeymanAlloc

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Derivative Ordering of Bock's Regularization Term Near Zero Signal (Lemma 5)

Formalizes Section 4.2.2 Lemma 5 (`lemma:bockRiskZero`, `eq:riskConditionBock`) and its
Appendix F proof (`sec:proofBockRisk`, `revision_v2.tex:410–432, 1349–1425`) for
`arXiv:2602.07404v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `bockRegTerm`, `bockRegTerm_zero`, `bockRegTerm_eq_integral_Ioi`
* `bockInvQuadIntegralDeriv`, `bockRatioIntegral1Deriv`, `hasDerivAt_bockInvQuadIntegral`,
  `hasDerivAt_bockRatioIntegral1`, `continuousAt_bockInvQuadIntegralDeriv`,
  `continuousAt_bockRatioIntegral1Deriv`
* `hasDerivAt_matrix_inv_of_posDef`, `trialCovMatrixDerivMat`, `snrTrialCovDeriv`,
  `hasDerivAt_snr_trialCovMatrix_update`, `continuousAt_snrTrialCovDeriv`
* `tildePNeymanDeriv`, `bockRegTermDeriv`, `hasDerivAt_bockRegTerm_neyman_zero`,
  `hasDerivAt_bockRegTerm_neyman_succ`, `continuousAt_bockRegTermDeriv_zero`,
  `bockRegTermDeriv_zero_eq`, `bockRegTerm_deriv_zero_ordering`
* `lemma_bockRiskZero`, `bockRiskZero_nonvacuity_witness`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory Real
open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ### 1. Regularization Term and Integral Representation -/

section RegTermAndIntegrals

/-- Regularization term `Δ = R(δ_B, τ) - Tr(S)` of Bock's shrinkage estimator
(`revision_v2.tex:398`). -/
def bockRegTerm {K : ℕ} (V : Fin (K + 1) → ℝ) (τ : EuclideanSpace ℝ (Fin K))
    (n : Fin (K + 1) → ℝ) : ℝ :=
  gaussianRisk (trialCovMatrix V n) (bockEstimator (trialCovMatrix V n)) τ -
    (trialCovMatrix V n).trace
theorem bockRegTerm_def {K : ℕ} (V : Fin (K + 1) → ℝ) (τ : EuclideanSpace ℝ (Fin K))
    (n : Fin (K + 1) → ℝ) :
    bockRegTerm V τ n =
      gaussianRisk (trialCovMatrix V n) (bockEstimator (trialCovMatrix V n)) τ -
        (trialCovMatrix V n).trace := by rfl
/-- At `τ = 0`, `bockRegTerm V 0 n = Tr(S) * (bockNullRiskFactor K (tildeP S) - 1)`. -/
theorem bockRegTerm_zero {K : ℕ} (hK : 2 < K) {V n : Fin (K + 1) → ℝ}
    (hS : (trialCovMatrix V n).PosDef) :
    bockRegTerm V 0 n =
      (trialCovMatrix V n).trace * (bockNullRiskFactor K (tildeP (trialCovMatrix V n)) - 1) := by
  rw [bockRegTerm_def, gaussianRisk_bockEstimator_zero hK hS]; ring
private lemma bockRatioIntegral1_eq_add {K : ℕ} (hK : 2 < K) (trS normTauSq : ℝ) {kappa : ℝ}
    (hkappa : 0 ≤ kappa) :
    bockRatioIntegral1 K trS normTauSq kappa =
      trS * bockRatioIntegral1 K 1 0 kappa + normTauSq * bockRatioIntegral1 K 0 1 kappa := by
  have hint1 := (integrableOn_bockRatioIntegrand hK 1 0 hkappa).const_mul trS
  have hint2 := (integrableOn_bockRatioIntegrand hK 0 1 hkappa).const_mul normTauSq
  have heq : Set.EqOn (bockRatioIntegrand K trS normTauSq kappa)
      (fun t ↦ trS * bockRatioIntegrand K 1 0 kappa t +
        normTauSq * bockRatioIntegrand K 0 1 kappa t) (Set.Ioi 0) := fun t _ ↦ by
    simp only [bockRatioIntegrand_def]; ring
  rw [bockRatioIntegral1_def, bockRatioIntegral1_def, bockRatioIntegral1_def,
    setIntegral_congr_fun measurableSet_Ioi heq, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul]
/-- Exact univariate Bao–Kan integral representation of `bockRegTerm V τ n`. -/
theorem bockRegTerm_eq_integral_Ioi {K : ℕ} (hK : 2 < K) {V : Fin (K + 1) → ℝ}
    (τ : EuclideanSpace ℝ (Fin K)) {n : Fin (K + 1) → ℝ}
    (hS : (trialCovMatrix V n).PosDef) :
    let S := trialCovMatrix V n
    bockRegTerm V τ n =
      (tildeP S ^ 2 - 4) *
          (S.trace * bockRatioIntegral1 K 1 0 (snr S τ) +
            ‖τ‖ ^ 2 * bockRatioIntegral1 K 0 1 (snr S τ)) -
        2 * (tildeP S - 2) * S.trace * bockInvQuadIntegral K (snr S τ) := by
  intro S
  rw [bockRegTerm_def, gaussianRisk_bockEstimator_eq_integral_Ioi hK hS τ,
    bockRatioIntegral1_eq_add hK S.trace (‖τ‖ ^ 2)
      (ProbabilityTheory.mahalanobisForm_nonneg hS τ)]
  ring
private lemma bockInvQuadIntegral_zero {K : ℕ} (hK : 2 < K) :
    bockInvQuadIntegral K 0 = ((K : ℝ) - 2)⁻¹ := by
  have h1 : Matrix.PosDef (1 : Matrix (Fin K) (Fin K) ℝ) := Matrix.PosDef.one
  have hi := integral_inv_inner_inv_eq_integral_Ioi hK h1 0
  simp_rw [ProbabilityTheory.mahalanobisForm_zero] at hi
  rw [← hi, integral_inv_inner_inv_zero hK h1]
private lemma bockRatioIntegral1_one_zero_at_zero {K : ℕ} (hK : 2 < K) :
    bockRatioIntegral1 K 1 0 0 = ((K : ℝ) * ((K : ℝ) - 2))⁻¹ := by
  have h1 : Matrix.PosDef (1 : Matrix (Fin K) (Fin K) ℝ) := Matrix.PosDef.one
  have hi := integral_norm_sq_div_inner_inv_sq_eq_integral_Ioi hK h1 0
  simp_rw [ProbabilityTheory.mahalanobisForm_zero] at hi
  rw [norm_zero, show (0 : ℝ) ^ 2 = 0 by ring, Matrix.trace_one, Fintype.card_fin,
    bockRatioIntegral1_eq_add hK (K : ℝ) 0 le_rfl, zero_mul, add_zero,
    integral_norm_sq_div_inner_inv_sq_zero hK h1, Matrix.trace_one, Fintype.card_fin] at hi
  have hKr : (2 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK2 : (K : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hK0, hK2] at hi ⊢; linarith

end RegTermAndIntegrals

/-! ### 2. Parametric Differentiation and Continuity of Bao–Kan Integrals -/

section ParametricIntegrals

/-- Derivative with respect to `κ` of `bockInvQuadIntegral K κ`. -/
def bockInvQuadIntegralDeriv (K : ℕ) (kappa : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), -(t / (1 + 2 * t)) * bockInvQuadIntegrand K kappa t
theorem bockInvQuadIntegralDeriv_def (K : ℕ) (kappa : ℝ) :
    bockInvQuadIntegralDeriv K kappa =
      ∫ t in Set.Ioi (0 : ℝ), -(t / (1 + 2 * t)) * bockInvQuadIntegrand K kappa t := by rfl

/-- Derivative with respect to `κ` of `bockRatioIntegral1 K trS normTauSq κ`. -/
def bockRatioIntegral1Deriv (K : ℕ) (trS normTauSq kappa : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), -(t / (1 + 2 * t)) * bockRatioIntegrand K trS normTauSq kappa t
theorem bockRatioIntegral1Deriv_def (K : ℕ) (trS normTauSq kappa : ℝ) :
    bockRatioIntegral1Deriv K trS normTauSq kappa =
      ∫ t in Set.Ioi (0 : ℝ),
        -(t / (1 + 2 * t)) * bockRatioIntegrand K trS normTauSq kappa t := by rfl

private lemma expWeighted_hasDerivAt_and_continuousAt {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioi (0 : ℝ))) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) :
    HasDerivAt
        (fun κ ↦ ∫ t in Set.Ioi (0 : ℝ), w t * Real.exp (-κ * (t / (1 + 2 * t))))
        (∫ t in Set.Ioi (0 : ℝ),
          -(t / (1 + 2 * t)) * (w t * Real.exp (-κ₀ * (t / (1 + 2 * t))))) κ₀ ∧
      ContinuousAt
        (fun κ ↦ ∫ t in Set.Ioi (0 : ℝ),
          -(t / (1 + 2 * t)) * (w t * Real.exp (-κ * (t / (1 + 2 * t))))) κ₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let φ : ℝ → ℝ := fun t ↦ t / (1 + 2 * t)
  let F : ℝ → ℝ → ℝ := fun κ t ↦ w t * Real.exp (-κ * φ t)
  let F' : ℝ → ℝ → ℝ := fun κ t ↦ -φ t * (w t * Real.exp (-κ * φ t))
  let bound : ℝ → ℝ := fun t ↦ (1 / 2 * Real.exp (1 / 4)) * ‖w t‖
  have hφ_meas : Measurable φ :=
    measurable_id.div (measurable_const.add (measurable_const.mul measurable_id))
  have hF_meas : ∀ κ : ℝ, AEStronglyMeasurable (F κ) μ := fun κ ↦
    hw.aestronglyMeasurable.mul ((hφ_meas.const_mul (-κ)).exp.aestronglyMeasurable)
  have hF'_meas : ∀ κ : ℝ, AEStronglyMeasurable (F' κ) μ := fun κ ↦
    (hφ_meas.neg.aestronglyMeasurable).mul (hF_meas κ)
  have hbound_int : Integrable bound μ := hw.integrable.norm.const_mul (1 / 2 * Real.exp (1 / 4))
  have hφ_bounds : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ φ t ∧ φ t ≤ 1 / 2 := fun t ht ↦ by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht; have h12 : 0 < 1 + 2 * t := by linarith
    exact ⟨div_nonneg ht0.le h12.le, (div_le_div_iff₀ h12 two_pos).mpr (by linarith)⟩
  have hF_int : Integrable (F κ₀) μ := by
    refine hw.integrable.norm.mono' (hF_meas κ₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hexp : Real.exp (-κ₀ * φ t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ₀) (hφ_bounds t ht).1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg (w t)) hexp
  have hF'_le : ∀ κ ∈ Metric.ball κ₀ (1 / 2), ∀ t ∈ Set.Ioi (0 : ℝ), ‖F' κ t‖ ≤ bound t := by
    intro κ hκ t ht
    have hκ_dist : |κ - κ₀| < 1 / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hκ
    have hnegκ : -κ ≤ 1 / 2 := by linarith [abs_lt.mp hκ_dist]
    obtain ⟨hφ0, hφhalf⟩ := hφ_bounds t ht
    have hexp : Real.exp (-κ * φ t) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by
      calc -κ * φ t ≤ (1 / 2) * φ t := mul_le_mul_of_nonneg_right hnegκ hφ0
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left hφhalf (by norm_num)
        _ = 1 / 4 := by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hφ0, abs_of_pos (Real.exp_pos _)]
    calc φ t * (|w t| * Real.exp (-κ * φ t)) ≤ (1 / 2) * (|w t| * Real.exp (1 / 4)) := by gcongr
      _ = bound t := by simp [bound, Real.norm_eq_abs]; ring
  have hs : Metric.ball κ₀ (1 / 2) ∈ 𝓝 κ₀ := Metric.ball_mem_nhds κ₀ (by norm_num)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall hF_meas) hF_int (hF'_meas κ₀)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht κ hκ; exact hF'_le κ hκ t ht)
    hbound_int (Filter.Eventually.of_forall fun t κ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -x * φ t) (-φ t) κ := by
        simpa using ((hasDerivAt_id κ).neg).mul_const (φ t)
      convert hlin.exp.const_mul (w t) using 1; dsimp [F, F']; ring)
  have hcont : ContinuousAt (fun κ ↦ ∫ t in Set.Ioi (0 : ℝ), F' κ t) κ₀ := by
    refine MeasureTheory.continuousAt_of_dominated (Filter.Eventually.of_forall hF'_meas)
      (Filter.Eventually.mono hs fun κ hκ ↦ ?_) hbound_int (Filter.Eventually.of_forall fun t ↦ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hF'_le κ hκ t ht
    · exact continuousAt_const.mul (continuousAt_const.mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_id.neg).mul continuousAt_const)))
  exact ⟨hderiv.2, hcont⟩

private lemma bockInvQuad_exp_eq (K : ℕ) :
    (bockInvQuadIntegral K = fun κ ↦
      ∫ t in Set.Ioi (0 : ℝ), bockInvQuadIntegrand K 0 t * Real.exp (-κ * (t / (1 + 2 * t)))) ∧
    (bockInvQuadIntegralDeriv K = fun κ ↦
      ∫ t in Set.Ioi (0 : ℝ), -(t / (1 + 2 * t)) *
        (bockInvQuadIntegrand K 0 t * Real.exp (-κ * (t / (1 + 2 * t))))) := by
  refine ⟨funext fun κ ↦ ?_, funext fun κ ↦ ?_⟩ <;>
  · first | rw [bockInvQuadIntegral_def] | rw [bockInvQuadIntegralDeriv_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [bockInvQuadIntegrand_def, neg_zero, zero_mul, Real.exp_zero, mul_one]

private lemma bockRatio_exp_eq (K : ℕ) (a b : ℝ) :
    (bockRatioIntegral1 K a b = fun κ ↦
      ∫ t in Set.Ioi (0 : ℝ), bockRatioIntegrand K a b 0 t * Real.exp (-κ * (t / (1 + 2 * t)))) ∧
    (bockRatioIntegral1Deriv K a b = fun κ ↦
      ∫ t in Set.Ioi (0 : ℝ), -(t / (1 + 2 * t)) *
        (bockRatioIntegrand K a b 0 t * Real.exp (-κ * (t / (1 + 2 * t))))) := by
  refine ⟨funext fun κ ↦ ?_, funext fun κ ↦ ?_⟩ <;>
  · first | rw [bockRatioIntegral1_def] | rw [bockRatioIntegral1Deriv_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [bockRatioIntegrand_def, neg_zero, zero_mul, Real.exp_zero, mul_one]; ring

/-- On `Set.Ici 0`, `bockInvQuadIntegral K` has derivative `bockInvQuadIntegralDeriv K`. -/
theorem hasDerivAt_bockInvQuadIntegral {K : ℕ} (hK : 2 < K) {κ : ℝ} (hκ : κ ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (bockInvQuadIntegral K) (bockInvQuadIntegralDeriv K κ) κ := by
  have h := (expWeighted_hasDerivAt_and_continuousAt
    (integrableOn_bockInvQuadIntegrand hK le_rfl) (Set.mem_Ici.mp hκ)).1
  rw [← (bockInvQuad_exp_eq K).1, ← congrFun (bockInvQuad_exp_eq K).2 κ] at h; exact h
/-- Continuity at every `κ ∈ Set.Ici 0` of `bockInvQuadIntegralDeriv K`. -/
theorem continuousAt_bockInvQuadIntegralDeriv {K : ℕ} (hK : 2 < K) {κ : ℝ}
    (hκ : κ ∈ Set.Ici (0 : ℝ)) : ContinuousAt (bockInvQuadIntegralDeriv K) κ := by
  have h := (expWeighted_hasDerivAt_and_continuousAt
    (integrableOn_bockInvQuadIntegrand hK le_rfl) (Set.mem_Ici.mp hκ)).2
  rwa [← (bockInvQuad_exp_eq K).2] at h
/-- Continuity on `Set.Ici 0` of `bockInvQuadIntegralDeriv K`. -/
theorem continuousOn_bockInvQuadIntegralDeriv {K : ℕ} (hK : 2 < K) :
    ContinuousOn (bockInvQuadIntegralDeriv K) (Set.Ici (0 : ℝ)) := fun _ hκ ↦
  (continuousAt_bockInvQuadIntegralDeriv hK hκ).continuousWithinAt
/-- On `Set.Ici 0`, `bockRatioIntegral1 K a b` has derivative `bockRatioIntegral1Deriv K a b`
(covering `(1, 0)` and `(0, 1)`). -/
theorem hasDerivAt_bockRatioIntegral1 {K : ℕ} (hK : 2 < K) (a b : ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (bockRatioIntegral1 K a b) (bockRatioIntegral1Deriv K a b κ) κ := by
  have h := (expWeighted_hasDerivAt_and_continuousAt
    (integrableOn_bockRatioIntegrand hK a b le_rfl) (Set.mem_Ici.mp hκ)).1
  rw [← (bockRatio_exp_eq K a b).1, ← congrFun (bockRatio_exp_eq K a b).2 κ] at h; exact h
/-- Continuity at every `κ ∈ Set.Ici 0` of `bockRatioIntegral1Deriv K a b`. -/
theorem continuousAt_bockRatioIntegral1Deriv {K : ℕ} (hK : 2 < K) (a b : ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Ici (0 : ℝ)) : ContinuousAt (bockRatioIntegral1Deriv K a b) κ := by
  have h := (expWeighted_hasDerivAt_and_continuousAt
    (integrableOn_bockRatioIntegrand hK a b le_rfl) (Set.mem_Ici.mp hκ)).2
  rwa [← (bockRatio_exp_eq K a b).2] at h
/-- Continuity on `Set.Ici 0` of `bockRatioIntegral1Deriv K a b`. -/
theorem continuousOn_bockRatioIntegral1Deriv {K : ℕ} (hK : 2 < K) (a b : ℝ) :
    ContinuousOn (bockRatioIntegral1Deriv K a b) (Set.Ici (0 : ℝ)) := fun _ hκ ↦
  (continuousAt_bockRatioIntegral1Deriv hK a b hκ).continuousWithinAt

end ParametricIntegrals

/-! ### 3. Matrix Inverse Derivative and SNR Allocation Derivatives -/

section MatrixInvAndSNRDeriv

open scoped Matrix.Norms.L2Operator in
/-- Derivative of the matrix inverse `t ↦ (S t)⁻¹` at a positive definite `S t₀`. -/
theorem hasDerivAt_matrix_inv_of_posDef {K : ℕ} {S : ℝ → Matrix (Fin K) (Fin K) ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} {t₀ : ℝ} (hS : HasDerivAt S B t₀) (hPD : (S t₀).PosDef) :
    HasDerivAt (fun t ↦ (S t)⁻¹) (-(S t₀)⁻¹ * B * (S t₀)⁻¹) t₀ := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (S t₀)).mpr
    (isUnit_iff_ne_zero.mpr hPD.det_pos.ne')
  have hinv_u : (u⁻¹ : (Matrix (Fin K) (Fin K) ℝ)ˣ).val = (S t₀)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa only [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, hinv_u, neg_mul] using
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t₀ hS hu

/-- Matrix partial derivative `∂(trialCovMatrix V n)/∂n_j`. -/
def trialCovMatrixDerivMat {K : ℕ} (V n : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Fin.cases (-(V 0 / n 0 ^ 2) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)))
    (fun k ↦ -(V k.succ / n k.succ ^ 2) • Matrix.diagonal (Pi.single k (1 : ℝ))) j
theorem trialCovMatrixDerivMat_def {K : ℕ} (V n : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    trialCovMatrixDerivMat V n j =
      Fin.cases (-(V 0 / n 0 ^ 2) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)))
        (fun k ↦ -(V k.succ / n k.succ ^ 2) • Matrix.diagonal (Pi.single k (1 : ℝ))) j := by rfl
@[simp] theorem trialCovMatrixDerivMat_zero {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    trialCovMatrixDerivMat V n 0 =
      -(V 0 / n 0 ^ 2) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) := by rfl
@[simp] theorem trialCovMatrixDerivMat_succ {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K) :
    trialCovMatrixDerivMat V n k.succ =
      -(V k.succ / n k.succ ^ 2) • Matrix.diagonal (Pi.single k (1 : ℝ)) := by rfl

open scoped Matrix.Norms.L2Operator in
private lemma hasDerivAt_trialCovMatrix_update {K : ℕ} (V n : Fin (K + 1) → ℝ)
    (j : Fin (K + 1)) (hnj : n j ≠ 0) :
    HasDerivAt (fun t ↦ trialCovMatrix V (Function.update n j t))
      (trialCovMatrixDerivMat V n j) (n j) := by
  revert hnj; refine Fin.cases ?_ (fun k ↦ ?_) j <;> intro hnj
  · let D := Matrix.diagonal (fun l : Fin K ↦ V l.succ / n l.succ)
    let J : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))
    have hf : HasDerivAt (fun t : ℝ ↦ V 0 / t) (-(V 0 / n 0 ^ 2)) (n 0) := by
      simpa only [← div_eq_mul_inv, mul_neg, neg_div] using (hasDerivAt_inv hnj).const_mul (V 0)
    have hcongr : (fun t ↦ trialCovMatrix V (Function.update n 0 t)) =
        fun t ↦ D + (V 0 / t) • J := by
      ext t i l; simp only [D, J, trialCovMatrix_apply, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _), Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      split_ifs with hil <;> [subst hil; skip] <;> ring
    rw [hcongr, trialCovMatrixDerivMat_zero]; exact (hf.smul_const J).const_add D
  · let D₀ := Matrix.diagonal (fun l : Fin K ↦ if l = k then 0 else V l.succ / n l.succ) +
      (V 0 / n 0) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))
    let Eₖ : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (Pi.single k (1 : ℝ))
    have hf : HasDerivAt (fun t : ℝ ↦ V k.succ / t) (-(V k.succ / n k.succ ^ 2)) (n k.succ) := by
      simpa only [← div_eq_mul_inv, mul_neg, neg_div] using
        (hasDerivAt_inv hnj).const_mul (V k.succ)
    have hcongr : (fun t ↦ trialCovMatrix V (Function.update n k.succ t)) =
        fun t ↦ D₀ + (V k.succ / t) • Eₖ := by
      ext t i l; simp only [D₀, Eₖ, trialCovMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
        Function.update_of_ne (Fin.succ_ne_zero k).symm]
      by_cases hil : i = l
      · subst hil; by_cases hik : i = k <;> simp [hik, add_comm]
      · simp [hil]
    rw [hcongr, trialCovMatrixDerivMat_succ]; exact (hf.smul_const Eₖ).const_add D₀

/-- Derivative of `t ↦ snr (trialCovMatrix V (Function.update n j t)) τ` at `t = n j`. -/
def snrTrialCovDeriv {K : ℕ} (V n : Fin (K + 1) → ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) (j : Fin (K + 1)) : ℝ :=
  ⟪τ, (-(trialCovMatrix V n)⁻¹ * trialCovMatrixDerivMat V n j *
    (trialCovMatrix V n)⁻¹).toEuclideanLin τ⟫
theorem snrTrialCovDeriv_def {K : ℕ} (V n : Fin (K + 1) → ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) (j : Fin (K + 1)) :
    snrTrialCovDeriv V n τ j =
      ⟪τ, (-(trialCovMatrix V n)⁻¹ * trialCovMatrixDerivMat V n j *
        (trialCovMatrix V n)⁻¹).toEuclideanLin τ⟫ := by rfl
@[simp] theorem snrTrialCovDeriv_zero {K : ℕ} (V n : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    snrTrialCovDeriv V n 0 j = 0 := by simp [snrTrialCovDeriv_def]

/-- Continuity in `τ` of `snrTrialCovDeriv V n τ j`. -/
theorem continuous_snrTrialCovDeriv {K : ℕ} (V n : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    Continuous (fun τ ↦ snrTrialCovDeriv V n τ j) := by
  let A := -(trialCovMatrix V n)⁻¹ * trialCovMatrixDerivMat V n j * (trialCovMatrix V n)⁻¹
  change Continuous fun τ : EuclideanSpace ℝ (Fin K) ↦ ⟪τ, A.toEuclideanLin τ⟫
  exact continuous_id.inner A.toEuclideanLin.toContinuousLinearMap.continuous

theorem continuousAt_snrTrialCovDeriv {K : ℕ} (V n : Fin (K + 1) → ℝ) (j : Fin (K + 1))
    (τ : EuclideanSpace ℝ (Fin K)) : ContinuousAt (fun τ' ↦ snrTrialCovDeriv V n τ' j) τ :=
  (continuous_snrTrialCovDeriv V n j).continuousAt

/-- Partial derivative of `snr (trialCovMatrix V ·) τ` with respect to arm sample size `n j`. -/
theorem hasDerivAt_snr_trialCovMatrix_update {K : ℕ} (V n : Fin (K + 1) → ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) (j : Fin (K + 1)) (hnj : n j ≠ 0)
    (hS : (trialCovMatrix V n).PosDef) :
    HasDerivAt (fun t ↦ snr (trialCovMatrix V (Function.update n j t)) τ)
      (snrTrialCovDeriv V n τ j) (n j) := by
  open scoped Matrix.Norms.L2Operator in
  have hS0 : trialCovMatrix V (Function.update n j (n j)) = trialCovMatrix V n :=
    by rw [Function.update_eq_self]
  have hinv_deriv := hasDerivAt_matrix_inv_of_posDef
    (hasDerivAt_trialCovMatrix_update V n j hnj) (by rwa [hS0])
  let φLin : Matrix (Fin K) (Fin K) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ⟪τ, M.toEuclideanLin τ⟫
      map_add' := fun M₁ M₂ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun r M ↦ by simp [map_smul, real_inner_smul_right] }
  let φ : Matrix (Fin K) (Fin K) ℝ →L[ℝ] ℝ :=
    φLin.mkContinuous (‖τ‖ ^ 2) fun M ↦ by
      have hL : ‖M.toEuclideanLin τ‖ ≤ ‖M‖ * ‖τ‖ := by
        rw [← Matrix.toEuclideanCLM_apply]
        exact (Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) M).le_opNorm τ |>.trans
          (by rw [Matrix.cstar_norm_def])
      calc ‖φLin M‖ = |⟪τ, M.toEuclideanLin τ⟫| := Real.norm_eq_abs _
        _ ≤ ‖τ‖ * ‖M.toEuclideanLin τ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖τ‖ * (‖M‖ * ‖τ‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg τ)
        _ = ‖τ‖ ^ 2 * ‖M‖ := by ring
  have hφ_apply (M : Matrix (Fin K) (Fin K) ℝ) : φ M = ⟪τ, M.toEuclideanLin τ⟫ := rfl
  have hcomp := φ.hasFDerivAt.comp_hasDerivAt (n j) hinv_deriv
  simp_rw [Function.comp_def, hφ_apply, ← ProbabilityTheory.mahalanobisForm_def] at hcomp
  rwa [hS0, ← snrTrialCovDeriv_def] at hcomp

end MatrixInvAndSNRDeriv

/-! ### 4. Allocation Derivatives of `bockRegTerm` and Ordering at `τ = 0` -/

section BockRegTermDerivAndOrdering

/-- Partial derivative of `tildeP` along coordinate `j` at `neymanAlloc V N`. -/
def tildePNeymanDeriv {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) (j : Fin (K + 1)) : ℝ :=
  deriv (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) j t)))
    (neymanAlloc V N j)
theorem tildePNeymanDeriv_def {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) (j : Fin (K + 1)) :
    tildePNeymanDeriv V N j =
      deriv (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) j t)))
        (neymanAlloc V N j) := by rfl

/-- Explicit partial derivative of `bockRegTerm V τ` along arm allocation `j` at
`neymanAlloc V N`. -/
def bockRegTermDeriv {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) (j : Fin (K + 1)) : ℝ :=
  let S := neymanCovMatrix V N; let n := neymanAlloc V N
  let p := tildeP S; let tr := S.trace; let κ := snr S τ
  let p' := tildePNeymanDeriv V N j; let tr' := traceGradTrialCov V n j
  let κ' := snrTrialCovDeriv V n τ j
  (2 * p * p') * (tr * bockRatioIntegral1 K 1 0 κ + ‖τ‖ ^ 2 * bockRatioIntegral1 K 0 1 κ) +
    (p ^ 2 - 4) * (tr' * bockRatioIntegral1 K 1 0 κ +
      tr * (bockRatioIntegral1Deriv K 1 0 κ * κ') +
      ‖τ‖ ^ 2 * (bockRatioIntegral1Deriv K 0 1 κ * κ')) -
    ((2 * p' * tr + 2 * (p - 2) * tr') * bockInvQuadIntegral K κ +
      2 * (p - 2) * tr * (bockInvQuadIntegralDeriv K κ * κ'))
theorem bockRegTermDeriv_def {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) (j : Fin (K + 1)) :
    bockRegTermDeriv V N τ j =
      let S := neymanCovMatrix V N; let n := neymanAlloc V N
      let p := tildeP S; let tr := S.trace; let κ := snr S τ
      let p' := tildePNeymanDeriv V N j; let tr' := traceGradTrialCov V n j
      let κ' := snrTrialCovDeriv V n τ j
      (2 * p * p') * (tr * bockRatioIntegral1 K 1 0 κ + ‖τ‖ ^ 2 * bockRatioIntegral1 K 0 1 κ) +
        (p ^ 2 - 4) * (tr' * bockRatioIntegral1 K 1 0 κ +
          tr * (bockRatioIntegral1Deriv K 1 0 κ * κ') +
          ‖τ‖ ^ 2 * (bockRatioIntegral1Deriv K 0 1 κ * κ')) -
        ((2 * p' * tr + 2 * (p - 2) * tr') * bockInvQuadIntegral K κ +
          2 * (p - 2) * tr * (bockInvQuadIntegralDeriv K κ * κ')) := by rfl

private lemma neymanCovMatrix_posDef {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    (neymanCovMatrix V N).PosDef := by
  have hn := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  rw [neymanCovMatrix_def]; exact posDef_trialCovMatrix (hV 0).le (fun k ↦ hV k.succ) hn

private lemma hasDerivAt_tildeP_neyman_all {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) (j : Fin (K + 1)) :
    HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) j t)))
      (tildePNeymanDeriv V N j) (neymanAlloc V N j) := by
  obtain ⟨ν, ⟨hν1, hνpos, hνeig⟩, _⟩ := neymanCovMatrix_pos_topEigenvector hK hN hV
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have hd := hasDerivAt_tildeP_neyman_zero hK hN hV hν1 hνpos hνeig
    rwa [tildePNeymanDeriv_def, hd.deriv]
  · have hd := hasDerivAt_tildeP_neyman_succ hK hN hV hν1 hνpos hνeig k
    rwa [tildePNeymanDeriv_def, hd.deriv]

private lemma hasDerivAt_trace_trialCovMatrix_update {K : ℕ} (V n : Fin (K + 1) → ℝ)
    (j : Fin (K + 1)) (hnj : n j ≠ 0) :
    HasDerivAt (fun t ↦ (trialCovMatrix V (Function.update n j t)).trace)
      (traceGradTrialCov V n j) (n j) := by
  revert hnj; refine Fin.cases ?_ (fun k ↦ ?_) j <;> intro hnj
  · simpa [traceGradTrialCov_zero] using hasDerivAt_trace_trialCovMatrix_zero V n hnj
  · simpa [traceGradTrialCov_succ] using hasDerivAt_trace_trialCovMatrix_succ V n k hnj

/-- Exact partial derivative of `bockRegTerm V τ` along arm `j` at `neymanAlloc V N`. -/
theorem hasDerivAt_bockRegTerm_neyman {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (τ : EuclideanSpace ℝ (Fin K)) (j : Fin (K + 1)) :
    HasDerivAt (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) j t))
      (bockRegTermDeriv V N τ j) (neymanAlloc V N j) := by
  have hK0 : 0 < K := by omega
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK0 hN hV)).2
  have hS_pd : (neymanCovMatrix V N).PosDef := neymanCovMatrix_posDef hK0 hN hV
  let S_u : ℝ → Matrix (Fin K) (Fin K) ℝ :=
    fun t ↦ trialCovMatrix V (Function.update (neymanAlloc V N) j t)
  have hSt0 : S_u (neymanAlloc V N j) = neymanCovMatrix V N := by
    simp [S_u, Function.update_eq_self, neymanCovMatrix_def]
  have hp_d := hasDerivAt_tildeP_neyman_all hK0 hN hV j
  have htr_d := hasDerivAt_trace_trialCovMatrix_update V (neymanAlloc V N) j (hn_pos j).ne'
  have hκ_d := hasDerivAt_snr_trialCovMatrix_update V (neymanAlloc V N) τ j (hn_pos j).ne'
    (by rwa [← neymanCovMatrix_def])
  have hκ_mem : snr (S_u (neymanAlloc V N j)) τ ∈ Set.Ici (0 : ℝ) := by
    rw [hSt0]; exact ProbabilityTheory.mahalanobisForm_nonneg hS_pd τ
  have hI₀_d := (hasDerivAt_bockInvQuadIntegral hK hκ_mem).comp (neymanAlloc V N j) hκ_d
  have hI₁_d := (hasDerivAt_bockRatioIntegral1 hK 1 0 hκ_mem).comp (neymanAlloc V N j) hκ_d
  have hI₂_d := (hasDerivAt_bockRatioIntegral1 hK 0 1 hκ_mem).comp (neymanAlloc V N j) hκ_d
  have htot := (((hp_d.fun_pow 2).sub_const 4).fun_mul
    ((htr_d.fun_mul hI₁_d).fun_add (hI₂_d.const_mul (‖τ‖ ^ 2)))).fun_sub
    ((((hp_d.sub_const 2).const_mul 2).fun_mul htr_d).fun_mul hI₀_d)
  have htot' :
      HasDerivAt (fun t ↦ (tildeP (S_u t) ^ 2 - 4) *
          ((S_u t).trace * bockRatioIntegral1 K 1 0 (snr (S_u t) τ) +
            ‖τ‖ ^ 2 * bockRatioIntegral1 K 0 1 (snr (S_u t) τ)) -
          2 * (tildeP (S_u t) - 2) * (S_u t).trace * bockInvQuadIntegral K (snr (S_u t) τ))
        (bockRegTermDeriv V N τ j) (neymanAlloc V N j) := by
    convert htot using 1
    · ext t; simp only [Function.comp_def, S_u]
    · have hSt0' : trialCovMatrix V (Function.update (neymanAlloc V N) j (neymanAlloc V N j)) =
          neymanCovMatrix V N := by rw [Function.update_eq_self, neymanCovMatrix_def]
      simp only [Function.comp_def, hSt0, hSt0', bockRegTermDeriv_def]; norm_num
  refine htot'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (hn_pos j)] with t ht
  have hnt : ∀ i : Fin (K + 1), 0 < Function.update (neymanAlloc V N) j t i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa [Function.update_self] using ht
    · simpa [Function.update_of_ne hij] using hn_pos i
  exact bockRegTerm_eq_integral_Ioi hK τ (posDef_trialCovMatrix (hV 0).le (fun l ↦ hV l.succ) hnt)

/-- Control-arm specialization of `hasDerivAt_bockRegTerm_neyman`. -/
theorem hasDerivAt_bockRegTerm_neyman_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (τ : EuclideanSpace ℝ (Fin K)) :
    HasDerivAt (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) 0 t))
      (bockRegTermDeriv V N τ 0) (neymanAlloc V N 0) :=
  hasDerivAt_bockRegTerm_neyman hK hN hV τ 0

/-- Active-arm specialization of `hasDerivAt_bockRegTerm_neyman`. -/
theorem hasDerivAt_bockRegTerm_neyman_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (τ : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    HasDerivAt (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) k.succ t))
      (bockRegTermDeriv V N τ k.succ) (neymanAlloc V N k.succ) :=
  hasDerivAt_bockRegTerm_neyman hK hN hV τ k.succ

/-- Continuity of `τ ↦ bockRegTermDeriv V N τ j` at `τ = 0`. -/
theorem continuousAt_bockRegTermDeriv_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (j : Fin (K + 1)) :
    ContinuousAt (fun τ ↦ bockRegTermDeriv V N τ j) 0 := by
  let S := neymanCovMatrix V N
  have hsnr : ContinuousAt (snr S) 0 := by
    rw [show snr S = fun x ↦ ⟪x, S⁻¹.toEuclideanLin x⟫ from
      funext (ProbabilityTheory.mahalanobisForm_def S)]
    exact (continuous_id.inner S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous).continuousAt
  have hκ0 : snr S 0 ∈ Set.Ici (0 : ℝ) := by
    simp_rw [ProbabilityTheory.mahalanobisForm_zero]; exact Set.mem_Ici.mpr le_rfl
  have hI₀ := (hasDerivAt_bockInvQuadIntegral hK hκ0).continuousAt.comp hsnr
  have hI₀' := (continuousAt_bockInvQuadIntegralDeriv hK hκ0).comp hsnr
  have hI₁ := (hasDerivAt_bockRatioIntegral1 hK 1 0 hκ0).continuousAt.comp hsnr
  have hI₁' := (continuousAt_bockRatioIntegral1Deriv hK 1 0 hκ0).comp hsnr
  have hI₂ := (hasDerivAt_bockRatioIntegral1 hK 0 1 hκ0).continuousAt.comp hsnr
  have hI₂' := (continuousAt_bockRatioIntegral1Deriv hK 0 1 hκ0).comp hsnr
  have hκ' := continuousAt_snrTrialCovDeriv V (neymanAlloc V N) j 0
  have hnorm : ContinuousAt (fun τ : EuclideanSpace ℝ (Fin K) ↦ ‖τ‖ ^ 2) 0 :=
    (continuous_norm.pow 2).continuousAt
  simp_rw [bockRegTermDeriv_def]
  exact (((continuousAt_const.mul ((continuousAt_const.mul hI₁).add (hnorm.mul hI₂))).add
    (continuousAt_const.mul (((continuousAt_const.mul hI₁).add
      (continuousAt_const.mul (hI₁'.mul hκ'))).add (hnorm.mul (hI₂'.mul hκ'))))).sub
    ((continuousAt_const.mul hI₀).add (continuousAt_const.mul (hI₀'.mul hκ'))))

/-- Exact simplification of `bockRegTermDeriv V N 0 j` at zero signal (`revision_v2.tex:1378`). -/
theorem bockRegTermDeriv_zero_eq {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (j : Fin (K + 1)) :
    bockRegTermDeriv V N 0 j =
      (bockNullRiskFactor K (tildeP (neymanCovMatrix V N)) - 1) *
          traceGradTrialCov V (neymanAlloc V N) j +
        (neymanCovMatrix V N).trace *
          (2 * (tildeP (neymanCovMatrix V N) - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 2))) *
          tildePNeymanDeriv V N j := by
  have hKr : (2 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK2 : (K : ℝ) - 2 ≠ 0 := by linarith
  dsimp only [bockRegTermDeriv]
  simp_rw [ProbabilityTheory.mahalanobisForm_zero]
  rw [norm_zero, snrTrialCovDeriv_zero, bockInvQuadIntegral_zero hK,
    bockRatioIntegral1_one_zero_at_zero hK, bockNullRiskFactor_def]
  field_simp [hK0, hK2]; ring

/-- Appendix F (`sec:proofBockRisk`, `revision_v2.tex:1403–1418`): strict ordering of the
regularization term partial derivatives at `τ = 0` under Condition `eq:riskConditionBock`. -/
theorem bockRegTerm_deriv_zero_ordering {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0)) :
    (∀ k : Fin K, bockRegTermDeriv V N 0 0 < bockRegTermDeriv V N 0 k.succ) ∧
      (∀ j k : Fin K, V k.succ < V j.succ →
        bockRegTermDeriv V N 0 j.succ < bockRegTermDeriv V N 0 k.succ) := by
  have hK0 : 0 < K := by omega
  have hKr : (2 : ℝ) < K := by exact_mod_cast hK
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK0
  have hS_pd : (neymanCovMatrix V N).PosDef := neymanCovMatrix_posDef hK0 hN hV
  have htr_pos : 0 < (neymanCovMatrix V N).trace := hS_pd.trace_pos
  have hp_lt : tildeP (neymanCovMatrix V N) < (K : ℝ) :=
    tildeP_neymanCovMatrix_lt_card (by omega : 2 ≤ K) hN hV
  let C : ℝ := (neymanCovMatrix V N).trace *
    (2 * (tildeP (neymanCovMatrix V N) - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 2)))
  have hC_neg : C < 0 := mul_neg_of_pos_of_neg htr_pos
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hbase (j : Fin (K + 1)) :
      bockRegTermDeriv V N 0 j =
        (bockNullRiskFactor K (tildeP (neymanCovMatrix V N)) - 1) * (-neymanScale V N ^ 2) +
          C * tildePNeymanDeriv V N j := by
    rw [bockRegTermDeriv_zero_eq hK j, traceGradTrialCov_neyman hK0 hN hV j]
  refine ⟨fun k ↦ ?_, fun j k hVjk ↦ ?_⟩
  · obtain ⟨d0, dk, hd0, hdk, hgt⟩ := bockMinAlloc_deriv_gt (by omega : 2 ≤ K) hN hV hcond
    have hp0 : tildePNeymanDeriv V N 0 = d0 := by rw [tildePNeymanDeriv_def, hd0.deriv]
    have hpk : tildePNeymanDeriv V N k.succ = dk k := by rw [tildePNeymanDeriv_def, (hdk k).deriv]
    rw [hbase 0, hbase k.succ, hp0, hpk]; linarith [mul_lt_mul_of_neg_left (hgt k) hC_neg]
  · obtain ⟨ν, ⟨hν1, hνpos, hνeig⟩, _⟩ := neymanCovMatrix_pos_topEigenvector hK0 hN hV
    obtain ⟨hlt, hBNS⟩ := neyman_bunchNielsenSorensen hK0 hN hV hνpos hνeig
    have hs_pos : 0 < neymanScale V N := neymanScale_pos hK0 hN hV
    have hlam_pos : 0 < (neymanCovMatrix V N).lambdaMax := lambdaMax_pos hS_pd hK0
    have hsum_pos : 0 < ∑ l : Fin K, ν l :=
      Finset.sum_pos' (fun l _ ↦ (hνpos l).le) ⟨⟨0, hK0⟩, Finset.mem_univ _, hνpos _⟩
    have hc_pos : 0 < √(V 0 / (K : ℝ)) * ∑ l : Fin K, ν l :=
      mul_pos (Real.sqrt_pos.mpr (div_pos (hV 0) (by linarith : (0 : ℝ) < K))) hsum_pos
    have hsqrt_lt : √(V k.succ) < √(V j.succ) := Real.sqrt_lt_sqrt (hV k.succ).le hVjk
    have hν_lt : ν k < ν j := by
      rw [hBNS k, hBNS j]; exact div_lt_div_of_pos_left hc_pos (sub_pos.mpr (hlt j)) (by linarith)
    have hν_sq_lt : ν k ^ 2 < ν j ^ 2 := by nlinarith [hνpos k]
    obtain ⟨_, hstk⟩ := neyman_stationarity hK0 hN hV
    have hp_formula (i : Fin K) :
        tildePNeymanDeriv V N i.succ = neymanScale V N ^ 2 *
          (((neymanCovMatrix V N).trace * ν i ^ 2 - (neymanCovMatrix V N).lambdaMax) /
            (neymanCovMatrix V N).lambdaMax ^ 2) := by
      have hd := hasDerivAt_tildeP_neyman_succ hK0 hN hV hν1 hνpos hνeig i
      rw [tildePNeymanDeriv_def, hd.deriv, hstk i]
    have hp_lt_jk : tildePNeymanDeriv V N k.succ < tildePNeymanDeriv V N j.succ := by
      rw [hp_formula k, hp_formula j]
      have hnum_lt :
          (neymanCovMatrix V N).trace * ν k ^ 2 - (neymanCovMatrix V N).lambdaMax <
            (neymanCovMatrix V N).trace * ν j ^ 2 - (neymanCovMatrix V N).lambdaMax := by
        linarith [mul_lt_mul_of_pos_left hν_sq_lt htr_pos]
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum_lt (sq_pos_of_pos hlam_pos))
        (sq_pos_of_pos hs_pos)
    rw [hbase j.succ, hbase k.succ]; linarith [mul_lt_mul_of_neg_left hp_lt_jk hC_neg]

end BockRegTermDerivAndOrdering

/-! ### 5. Zero-Signal Derivative Ordering (`lemma:bockRiskZero`) and Non-Vacuity Witness -/

section MainTheorem

private lemma norm_sq_le_lambdaMax_mul_snr {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (τ : EuclideanSpace ℝ (Fin K)) : ‖τ‖ ^ 2 ≤ S.lambdaMax * snr S τ := by
  let b := hS.isHermitian.eigenvectorBasis
  have hnorm : ‖τ‖ ^ 2 = ∑ i : Fin K, b.repr τ i ^ 2 := by
    rw [← b.repr.norm_map τ, EuclideanSpace.real_norm_sq_eq]
  have hinv_eig (i : Fin K) :
      S⁻¹.toEuclideanLin (b i) = (hS.isHermitian.eigenvalues i)⁻¹ • b i := by
    have hmv : S.toEuclideanLin (b i) = hS.isHermitian.eigenvalues i • b i := by
      ext j; simpa [b, Matrix.toLpLin_apply] using
        congrFun (hS.isHermitian.mulVec_eigenvectorBasis i) j
    have hinv_mul : S⁻¹.toEuclideanLin (S.toEuclideanLin (b i)) = b i := by
      ext j; have hmul : (S⁻¹ * S).toEuclideanLin (b i) = b i := by
        rw [Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hS.det_pos.ne')]; ext k; simp
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        congrFun (congrArg WithLp.ofLp hmul) j
    have h1 := congrArg S⁻¹.toEuclideanLin hmv; rw [map_smul, hinv_mul] at h1
    simpa [smul_smul, (hS.eigenvalues_pos i).ne'] using
      congrArg ((hS.isHermitian.eigenvalues i)⁻¹ • ·) h1.symm
  have hsnr : snr S τ = ∑ i : Fin K, (hS.isHermitian.eigenvalues i)⁻¹ * b.repr τ i ^ 2 := by
    simp_rw [ProbabilityTheory.mahalanobisForm_def]
    rw [← b.repr.inner_map_map τ (S⁻¹.toEuclideanLin τ), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
    have hrepr : b.repr (S⁻¹.toEuclideanLin τ) i =
        (hS.isHermitian.eigenvalues i)⁻¹ * b.repr τ i := by
      rw [OrthonormalBasis.repr_apply_apply, ← hs (b i) τ, hinv_eig i, real_inner_smul_left,
        OrthonormalBasis.repr_apply_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change b.repr (S⁻¹.toEuclideanLin τ) i * b.repr τ i = _; rw [hrepr]; ring
  rw [hnorm, hsnr, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoeff : 1 ≤ S.lambdaMax * (hS.isHermitian.eigenvalues i)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (hS.eigenvalues_pos i)]
    exact hS.isHermitian.le_lambdaMax_eigenvalues i
  calc b.repr τ i ^ 2 = 1 * b.repr τ i ^ 2 := (one_mul _).symm
    _ ≤ (S.lambdaMax * (hS.isHermitian.eigenvalues i)⁻¹) * b.repr τ i ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = S.lambdaMax * ((hS.isHermitian.eigenvalues i)⁻¹ * b.repr τ i ^ 2) := by ring

/-- Derivative ordering near zero signal (`lemma:bockRiskZero`, `revision_v2.tex:414–425`): for
`2 < K` and positive potential-outcome variances satisfying Condition `eq:riskConditionBock`,
there exists `ε > 0` such that whenever `snr (neymanCovMatrix V N) τ < ε`, the
regularization-term derivatives at `neymanAlloc V N` are strictly smallest for the control arm
and strictly smaller for active arms with larger variances. -/
theorem lemma_bockRiskZero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : EuclideanSpace ℝ (Fin K), snr (neymanCovMatrix V N) τ < ε →
      ∃ d0 : ℝ, ∃ dk : Fin K → ℝ,
        HasDerivAt (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) 0 t))
          d0 (neymanAlloc V N 0) ∧
        (∀ k : Fin K, HasDerivAt
          (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) k.succ t))
          (dk k) (neymanAlloc V N k.succ)) ∧
        (∀ k : Fin K, d0 < dk k) ∧
        (∀ j k : Fin K, V k.succ < V j.succ → dk j < dk k) := by
  have hK0 : 0 < K := by omega
  have hS_pd : (neymanCovMatrix V N).PosDef := neymanCovMatrix_posDef hK0 hN hV
  have hlam_pos : 0 < (neymanCovMatrix V N).lambdaMax := lambdaMax_pos hS_pd hK0
  obtain ⟨hord0, hord_act⟩ := bockRegTerm_deriv_zero_ordering hK hN hV hcond
  have hcont : ∀ j : Fin (K + 1), ContinuousAt (fun τ ↦ bockRegTermDeriv V N τ j) 0 :=
    continuousAt_bockRegTermDeriv_zero hK
  have hev0 : ∀ k : Fin K, ∀ᶠ τ in 𝓝 (0 : EuclideanSpace ℝ (Fin K)),
      bockRegTermDeriv V N τ 0 < bockRegTermDeriv V N τ k.succ := fun k ↦
    (((hcont k.succ).sub (hcont 0)).eventually
      (Ioi_mem_nhds (sub_pos.mpr (hord0 k)))).mono fun _ h ↦ sub_pos.mp h
  have hev_act : ∀ p : Fin K × Fin K, ∀ᶠ τ in 𝓝 (0 : EuclideanSpace ℝ (Fin K)),
      V p.2.succ < V p.1.succ →
        bockRegTermDeriv V N τ p.1.succ < bockRegTermDeriv V N τ p.2.succ := by
    rintro ⟨j, k⟩; by_cases hjk : V k.succ < V j.succ
    · exact (((hcont k.succ).sub (hcont j.succ)).eventually
        (Ioi_mem_nhds (sub_pos.mpr (hord_act j k hjk)))).mono fun _ h _ ↦ sub_pos.mp h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hjk
  have hev := (Filter.eventually_all.mpr hev0).and
    ((Filter.eventually_all.mpr hev_act).mono fun τ hτ j k hjk ↦ hτ (j, k) hjk)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ ^ 2 / (neymanCovMatrix V N).lambdaMax, div_pos (sq_pos_of_pos hδ_pos) hlam_pos,
    fun τ hτ ↦ ?_⟩
  have hnorm_sq : ‖τ‖ ^ 2 < δ ^ 2 := by
    have h1 := norm_sq_le_lambdaMax_mul_snr hS_pd τ
    have h2 := mul_lt_mul_of_pos_left hτ hlam_pos
    rw [mul_div_cancel₀ _ hlam_pos.ne'] at h2; exact h1.trans_lt h2
  have hnorm : dist τ 0 < δ := by rw [dist_zero_right]; nlinarith [norm_nonneg τ]
  obtain ⟨hk_lt, hjk_lt⟩ := hδ hnorm
  exact ⟨bockRegTermDeriv V N τ 0, fun k ↦ bockRegTermDeriv V N τ k.succ,
    hasDerivAt_bockRegTerm_neyman_zero hK hN hV τ,
    hasDerivAt_bockRegTerm_neyman_succ hK hN hV τ, hk_lt, hjk_lt⟩

/-- Joint non-vacuity witness for `lemma_bockRiskZero` with `K = 3`, `N = 100`, and
`V = ![100, 100, 121, 144]`. -/
theorem bockRiskZero_nonvacuity_witness :
    let V : Fin 4 → ℝ := ![100, 100, 121, 144]
    let N : ℝ := 100
    2 < (3 : ℕ) ∧ 0 < N ∧ (∀ k : Fin 4, 0 < V k) ∧ V 1 < V 2 ∧ V 2 < V 3 ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ √(V k.succ)) -
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ √(V k.succ)) ≤
        (1 / 2 : ℝ) * √((3 : ℝ) * V 0)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ τ : EuclideanSpace ℝ (Fin 3), snr (neymanCovMatrix V N) τ < ε →
        ∃ d0 : ℝ, ∃ dk : Fin 3 → ℝ,
          HasDerivAt (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) 0 t))
            d0 (neymanAlloc V N 0) ∧
          (∀ k : Fin 3, HasDerivAt
            (fun t ↦ bockRegTerm V τ (Function.update (neymanAlloc V N) k.succ t))
            (dk k) (neymanAlloc V N k.succ)) ∧
          (∀ k : Fin 3, d0 < dk k) ∧
          (∀ j k : Fin 3, V k.succ < V j.succ → dk j < dk k) := by
  intro V N
  have hK : 2 < (3 : ℕ) := by decide
  have hN : 0 < N := by norm_num [N]
  have hV : ∀ k : Fin 4, 0 < V k := fun k ↦ by fin_cases k <;> norm_num [V]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ √(V k.succ)) ≤ 12 :=
    Finset.sup'_le _ _ fun k _ ↦ by
      fin_cases k <;> [norm_num [V]; norm_num [V]; norm_num [V]] <;>
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hinf : 10 ≤ Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ √(V k.succ)) :=
    Finset.le_inf' _ _ fun k _ ↦ by
      fin_cases k <;> [norm_num [V]; norm_num [V]; norm_num [V]] <;>
        exact Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : (4 : ℝ) ≤ √((3 : ℝ) * V 0) := Real.le_sqrt_of_sq_le (by norm_num [V])
  have hcond : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ √(V k.succ)) -
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ √(V k.succ)) ≤
      (1 / 2 : ℝ) * √((3 : ℝ) * V 0) := by linarith
  exact ⟨hK, hN, hV, by norm_num [V], by norm_num [V], hcond, lemma_bockRiskZero hK hN hV hcond⟩

end MainTheorem

end Papers.arxiv_2602_07404

end
