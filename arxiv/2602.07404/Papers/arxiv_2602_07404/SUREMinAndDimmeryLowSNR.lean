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
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2602_07404.Domination
public import Papers.arxiv_2602_07404.NeymanAlloc

import PaperLib.Statistics.Estimation.JamesStein.QuadraticRatioMoments
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Low-SNR Satterthwaite Risk Proxy and Trace Derivatives for SURE-Min

Formalizes the low-SNR Satterthwaite approximation for the SURE-Min estimator (Section 4.2.3,
Appendix H `sec:riskApprox`), the regularization term `sureMinSatterthwaiteDelta`, its positive
`Tr(S ^ 2)` derivative, `∂Tr(S) / ∂n` cancellation in Approximation `eq:solApprox`, and the
`Tr(S ^ 2)` Neyman sensitivities (`eq:trSigSqDerivs`) in `arXiv:2602.07404v2` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2602.07404».integral_norm_sq_multivariateGaussian_trial`,
  `Papers.«arxiv-2602.07404».variance_norm_sq_multivariateGaussian_trial`,
  `Papers.«arxiv-2602.07404».integral_inner_self_matrix_multivariateGaussian`: exact Gaussian
  quadratic-form first and second moments.
* `Papers.«arxiv-2602.07404».satterthwaiteShape`, `Papers.«arxiv-2602.07404».satterthwaiteRate`,
  `Papers.«arxiv-2602.07404».integral_id_gammaMeasure_satterthwaite`,
  `Papers.«arxiv-2602.07404».variance_id_gammaMeasure_satterthwaite`,
  `Papers.«arxiv-2602.07404».integral_inv_gammaMeasure_satterthwaite`,
  `Papers.«arxiv-2602.07404».satterthwaite_inv_moment_eq`,
  `Papers.«arxiv-2602.07404».integral_inner_div_norm_pow_four_smul_one`: Satterthwaite Gamma
  moment matching, inverse moment formula, and exact isotropic ratio identity.
* `Papers.«arxiv-2602.07404».sureMinSatterthwaiteRisk`,
  `Papers.«arxiv-2602.07404».sureMinSatterthwaiteRisk_eq`,
  `Papers.«arxiv-2602.07404».sureMinSatterthwaiteRisk_strictMonoOn`,
  `Papers.«arxiv-2602.07404».sureMinSatterthwaiteDelta`,
  `Papers.«arxiv-2602.07404».sureMinSatterthwaiteRisk_eq_add_delta`,
  `Papers.«arxiv-2602.07404».hasDerivAt_sureMinSatterthwaiteDelta_trSSq`,
  `Papers.«arxiv-2602.07404».deriv_sureMinSatterthwaiteDelta_trSSq_pos`: low-SNR SURE-Min risk
  proxy, regularization term `Δ`, strict monotonicity in `Tr(S ^ 2)`, and `∂Δ / ∂Tr(S ^ 2) > 0`.
* `Papers.«arxiv-2602.07404».trace_trialCovMatrix_sq`,
  `Papers.«arxiv-2602.07404».hasDerivAt_trace_trialCovMatrix_sq_zero`,
  `Papers.«arxiv-2602.07404».hasDerivAt_trace_trialCovMatrix_sq_succ`,
  `Papers.«arxiv-2602.07404».hasDerivAt_trace_neymanCovMatrix_sq_zero`,
  `Papers.«arxiv-2602.07404».hasDerivAt_trace_neymanCovMatrix_sq_succ`,
  `Papers.«arxiv-2602.07404».trace_neymanCovMatrix_sq_deriv_succ_strictAnti`,
  `Papers.«arxiv-2602.07404».trace_neymanCovMatrix_sq_deriv_zero_lt_succ`,
  `Papers.«arxiv-2602.07404».solApprox_sureMin_trace_cancellation`,
  `Papers.«arxiv-2602.07404».sureMin_lowSNR_ney_approx_pos_control`,
  `Papers.«arxiv-2602.07404».sureMin_lowSNR_ney_approx_pos_control_witness`: explicit `Tr(S ^ 2)`
  expansion, Neyman allocation derivatives, `∂Tr(S) / ∂n` cancellation in `eq:solApprox`,
  control-shift comparison, and joint dominance witness.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Section 4.2.3 (`revision_v2.tex:433–460`, `eq:steinminRiskLowSNR`, `eq:trSigSqDerivs`) and
  Appendix H (`sec:riskApprox`, `revision_v2.tex:1453–1525`): Satterthwaite Gamma approximation
  for SURE-Min, regularization term `Δ`, `∂Δ / ∂Tr(S²) > 0`, `∂Tr(S) / ∂n` cancellation in
  Approximation `eq:solApprox`, and `Tr(S²)` allocation sensitivity (while Dimmery's
  risk-minimizing allocation is deferred to empirical analysis at `revision_v2.tex:435–436`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. SURE-Min Low-SNR Satterthwaite Proxy (Section 4.2.3 & Appendix H) -/

section SUREMinLowSNR

/-- First raw moment of `‖x‖ ^ 2` under `multivariateGaussian τ S`. -/
theorem integral_norm_sq_multivariateGaussian_trial {K : ℕ}
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) (τ : EuclideanSpace ℝ (Fin K)) :
    ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian τ S) = S.trace + ‖τ‖ ^ 2 :=
  PaperLib.ProbabilityTheory.integral_norm_sq_multivariateGaussian τ hS

/-- Variance of `‖x‖ ^ 2` under `multivariateGaussian τ S`. -/
theorem variance_norm_sq_multivariateGaussian_trial {K : ℕ}
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) (τ : EuclideanSpace ℝ (Fin K)) :
    Var[fun x ↦ ‖x‖ ^ 2; multivariateGaussian τ S] =
      2 * (S * S).trace + 4 * ⟪τ, S.toEuclideanLin τ⟫ :=
  PaperLib.ProbabilityTheory.variance_norm_sq_multivariateGaussian τ hS

/-- Expectation of `⟪x, S.toEuclideanLin x⟫` under `multivariateGaussian τ S`. -/
theorem integral_inner_self_matrix_multivariateGaussian {K : ℕ}
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) (τ : EuclideanSpace ℝ (Fin K)) :
    ∫ x, ⟪x, S.toEuclideanLin x⟫ ∂(multivariateGaussian τ S) =
      (S * S).trace + ⟪τ, S.toEuclideanLin τ⟫ :=
  PaperLib.ProbabilityTheory.integral_inner_toEuclideanLin_multivariateGaussian τ hS S

/-- Shape parameter `m ^ 2 / v` of the Satterthwaite moment-matched Gamma distribution. -/
def satterthwaiteShape (m v : ℝ) : ℝ := m ^ 2 / v

theorem satterthwaiteShape_def (m v : ℝ) : satterthwaiteShape m v = m ^ 2 / v := by rfl

/-- Rate parameter `m / v` (reciprocal scale `1 / (v / m)`) of the Satterthwaite Gamma law. -/
def satterthwaiteRate (m v : ℝ) : ℝ := m / v

theorem satterthwaiteRate_def (m v : ℝ) : satterthwaiteRate m v = m / v := by rfl

private lemma satterthwaiteShape_pos {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    0 < satterthwaiteShape m v := by
  rw [satterthwaiteShape_def]; positivity

private lemma satterthwaiteRate_pos {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    0 < satterthwaiteRate m v := by
  rw [satterthwaiteRate_def]; positivity

/-- The Satterthwaite Gamma distribution matches the target mean `m`. -/
theorem integral_id_gammaMeasure_satterthwaite {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    ∫ x, x ∂(gammaMeasure (satterthwaiteShape m v) (satterthwaiteRate m v)) = m := by
  rw [TauCeti.Probability.integral_id_gammaMeasure
    (satterthwaiteShape_pos hm hv) (satterthwaiteRate_pos hm hv),
    satterthwaiteShape_def, satterthwaiteRate_def]
  field_simp [hm.ne', hv.ne']

/-- The Satterthwaite Gamma distribution matches the target variance `v`. -/
theorem variance_id_gammaMeasure_satterthwaite {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Var[id; gammaMeasure (satterthwaiteShape m v) (satterthwaiteRate m v)] = v := by
  rw [TauCeti.Probability.variance_id_gammaMeasure
    (satterthwaiteShape_pos hm hv) (satterthwaiteRate_pos hm hv),
    satterthwaiteShape_def, satterthwaiteRate_def]
  field_simp [hm.ne', hv.ne']

/-- Reciprocal moment `E[X⁻¹] = m / (m ^ 2 - v)` of the Satterthwaite Gamma distribution. -/
theorem integral_inv_gammaMeasure_satterthwaite {m v : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hlt : v < m ^ 2) :
    ∫ x, x⁻¹ ∂(gammaMeasure (satterthwaiteShape m v) (satterthwaiteRate m v)) =
      m / (m ^ 2 - v) := by
  have ha1 : ((1 : ℕ) : ℝ) < satterthwaiteShape m v := by
    rw [Nat.cast_one, satterthwaiteShape_def, one_lt_div hv]; exact hlt
  have hr : 0 < satterthwaiteRate m v := satterthwaiteRate_pos hm hv
  have hinv := TauCeti.Probability.integral_inv_pow_gammaMeasure hr 1 ha1
  simp only [pow_one, Nat.cast_one] at hinv
  have ha1' : 1 < satterthwaiteShape m v := by simpa using ha1
  have ha1_pos : 0 < satterthwaiteShape m v - 1 := sub_pos.mpr ha1'
  have hgam_add : Real.Gamma (satterthwaiteShape m v) =
      (satterthwaiteShape m v - 1) * Real.Gamma (satterthwaiteShape m v - 1) := by
    have h := Real.Gamma_add_one ha1_pos.ne'
    rwa [sub_add_cancel] at h
  have hgam_ne : Real.Gamma (satterthwaiteShape m v - 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos ha1_pos).ne'
  rw [hinv, hgam_add, satterthwaiteShape_def, satterthwaiteRate_def]
  have hden : m ^ 2 - v ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp [hv.ne', hgam_ne, hden]

private lemma trace_mul_self_pos_of_posDef {K : ℕ} (hK : 0 < K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) : 0 < (S * S).trace := by
  have hsym : ∀ i j : Fin K, S j i = S i j := fun i j ↦ by
    have := congrFun (congrFun hS.isHermitian.isSymm.eq i) j
    simpa [Matrix.transpose_apply] using this
  have htr : (S * S).trace = ∑ i : Fin K, ∑ j : Fin K, S i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i, sq]
  rw [htr]
  let i₀ : Fin K := ⟨0, hK⟩
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hS.diag_pos⟩

private lemma inner_toEuclideanLin_nonneg {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosSemidef) (τ : EuclideanSpace ℝ (Fin K)) :
    0 ≤ ⟪τ, S.toEuclideanLin τ⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    star_trivial, dotProduct_comm]
  exact hS.dotProduct_mulVec_nonneg τ.ofLp

/-- Satterthwaite inverse moment instantiated with Gaussian quadratic-form mean and variance. -/
theorem satterthwaite_inv_moment_eq {K : ℕ} (hK : 0 < K) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K))
    (hlt : 2 * (S * S).trace + 4 * ⟪τ, S.toEuclideanLin τ⟫ < (S.trace + ‖τ‖ ^ 2) ^ 2) :
    ∫ x, x⁻¹ ∂(gammaMeasure
        (satterthwaiteShape (S.trace + ‖τ‖ ^ 2)
          (2 * (S * S).trace + 4 * ⟪τ, S.toEuclideanLin τ⟫))
        (satterthwaiteRate (S.trace + ‖τ‖ ^ 2)
          (2 * (S * S).trace + 4 * ⟪τ, S.toEuclideanLin τ⟫))) =
      (S.trace + ‖τ‖ ^ 2) /
        ((S.trace + ‖τ‖ ^ 2) ^ 2 - 2 * (S * S).trace - 4 * ⟪τ, S.toEuclideanLin τ⟫) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hm : 0 < S.trace + ‖τ‖ ^ 2 :=
    add_pos_of_pos_of_nonneg hS.trace_pos (sq_nonneg _)
  have hv : 0 < 2 * (S * S).trace + 4 * ⟪τ, S.toEuclideanLin τ⟫ :=
    add_pos_of_pos_of_nonneg (mul_pos two_pos (trace_mul_self_pos_of_posDef hK hS))
      (mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg hS.posSemidef τ))
  rw [integral_inv_gammaMeasure_satterthwaite hm hv hlt, sub_add_eq_sub_sub]

/-- Exact factorization of the quadratic ratio expectation for isotropic covariance
`S = c • 1`. -/
theorem integral_inner_div_norm_pow_four_smul_one {K : ℕ} (hK : 3 ≤ K) {c : ℝ} (hc : 0 < c)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S = c • (1 : Matrix (Fin K) (Fin K) ℝ))
    (τ : EuclideanSpace ℝ (Fin K)) :
    ∫ x, ⟪x, S.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂(multivariateGaussian τ S) =
      ((S * S).trace + ⟪τ, S.toEuclideanLin τ⟫) / (S.trace + ‖τ‖ ^ 2) *
        ∫ x, (‖x‖ ^ 2)⁻¹ ∂(multivariateGaussian τ S) := by
  subst hS
  have hSpos : (c • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hlin (x : EuclideanSpace ℝ (Fin K)) :
      (c • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x = c • x := by
    ext i; simp
  have hae : (fun x : EuclideanSpace ℝ (Fin K) ↦
        ⟪x, (c • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x⟫ / ‖x‖ ^ 4) =ᵐ[
      multivariateGaussian τ (c • 1)]
      fun x : EuclideanSpace ℝ (Fin K) ↦ c * (‖x‖ ^ 2)⁻¹ := by
    filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hSpos τ]
      with x hx
    have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [hlin x, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hx_ne]
  rw [integral_congr_ae hae, integral_const_mul]
  have htr1 : (c • (1 : Matrix (Fin K) (Fin K) ℝ)).trace = (K : ℝ) * c := by
    simp [Matrix.trace]
  have htr2 :
      ((c • (1 : Matrix (Fin K) (Fin K) ℝ)) * (c • (1 : Matrix (Fin K) (Fin K) ℝ))).trace =
        (K : ℝ) * c ^ 2 := by
    simp [Matrix.trace, sq]
  have htau :
      ⟪τ, (c • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin τ⟫ = c * ‖τ‖ ^ 2 := by
    rw [hlin τ, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hden : (K : ℝ) * c + ‖τ‖ ^ 2 ≠ 0 := by positivity
  rw [htr1, htr2, htau]
  congr 1
  field_simp [hden]

/-- Low-SNR Satterthwaite approximation to the SURE-Min risk as a function of `Tr(S)` and
`Tr(S ^ 2)`. -/
def sureMinSatterthwaiteRisk (trS trSSq : ℝ) : ℝ :=
  trS * (1 + (4 * trSSq - trS ^ 2) / (trS ^ 2 - 2 * trSSq))

theorem sureMinSatterthwaiteRisk_def (trS trSSq : ℝ) :
    sureMinSatterthwaiteRisk trS trSSq =
      trS * (1 + (4 * trSSq - trS ^ 2) / (trS ^ 2 - 2 * trSSq)) := by rfl

/-- Simplified rational form and equivalence to substituting the centered Satterthwaite
approximations into the SURE-Min risk expression. -/
theorem sureMinSatterthwaiteRisk_eq {trS trSSq : ℝ}
    (hden : trS ^ 2 - 2 * trSSq ≠ 0) (htr : trS ≠ 0) :
    sureMinSatterthwaiteRisk trS trSSq = trS * (2 * trSSq) / (trS ^ 2 - 2 * trSSq) ∧
      sureMinSatterthwaiteRisk trS trSSq =
        trS + 4 * trS * ((trSSq / trS) * (trS / (trS ^ 2 - 2 * trSSq))) -
          trS ^ 2 * (trS / (trS ^ 2 - 2 * trSSq)) := by
  rw [sureMinSatterthwaiteRisk_def]
  have h1 : 1 = (trS ^ 2 - 2 * trSSq) / (trS ^ 2 - 2 * trSSq) := (div_self hden).symm
  have h2 : trSSq / trS * (trS / (trS ^ 2 - 2 * trSSq)) = trSSq / (trS ^ 2 - 2 * trSSq) := by
    rw [div_mul_div_cancel₀ htr]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h1, ← add_div]
    rw [mul_div_assoc']; congr 1; ring
  · rw [h2]; conv_lhs => rw [h1, ← add_div]
    rw [mul_div_assoc', div_eq_iff hden]
    calc (trS * (trS ^ 2 - 2 * trSSq + (4 * trSSq - trS ^ 2))) =
          trS * (trS ^ 2 - 2 * trSSq) + 4 * trS * trSSq - trS ^ 2 * trS := by ring
      _ = (trS + 4 * trS * (trSSq / (trS ^ 2 - 2 * trSSq)) -
            trS ^ 2 * (trS / (trS ^ 2 - 2 * trSSq))) * (trS ^ 2 - 2 * trSSq) := by
          rw [sub_mul, add_mul, mul_assoc (4 * trS), div_mul_cancel₀ _ hden,
            mul_assoc (trS ^ 2), div_mul_cancel₀ _ hden]

/-- For fixed `0 < trS`, `sureMinSatterthwaiteRisk trS` is strictly increasing on
`(-∞, trS^2 / 2)`. -/
theorem sureMinSatterthwaiteRisk_strictMonoOn {trS : ℝ} (htr : 0 < trS) :
    StrictMonoOn (sureMinSatterthwaiteRisk trS) (Set.Iio (trS ^ 2 / 2)) := by
  intro a ha b hb hab
  have ha' : 0 < trS ^ 2 - 2 * a := by linarith [Set.mem_Iio.mp ha]
  have hb' : 0 < trS ^ 2 - 2 * b := by linarith [Set.mem_Iio.mp hb]
  rw [(sureMinSatterthwaiteRisk_eq ha'.ne' htr.ne').1,
    (sureMinSatterthwaiteRisk_eq hb'.ne' htr.ne').1]
  have hdiff :
      trS * (2 * b) / (trS ^ 2 - 2 * b) - trS * (2 * a) / (trS ^ 2 - 2 * a) =
        2 * trS ^ 3 * (b - a) / ((trS ^ 2 - 2 * b) * (trS ^ 2 - 2 * a)) := by
    field_simp [ha'.ne', hb'.ne']; ring
  have hpos : 0 < 2 * trS ^ 3 * (b - a) / ((trS ^ 2 - 2 * b) * (trS ^ 2 - 2 * a)) :=
    div_pos (mul_pos (mul_pos two_pos (pow_pos htr 3)) (sub_pos.mpr hab)) (mul_pos hb' ha')
  linarith

/-- Low-SNR Satterthwaite approximation to the SURE-Min regularization term `Δ` as a function of
`Tr(S)` and `Tr(S ^ 2)` (`eq:steinminRiskLowSNR`, `revision_v2.tex:439–442`). -/
def sureMinSatterthwaiteDelta (trS trSSq : ℝ) : ℝ :=
  trS * ((4 * trSSq - trS ^ 2) / (trS ^ 2 - 2 * trSSq))

theorem sureMinSatterthwaiteDelta_def (trS trSSq : ℝ) :
    sureMinSatterthwaiteDelta trS trSSq =
      trS * ((4 * trSSq - trS ^ 2) / (trS ^ 2 - 2 * trSSq)) := by rfl

/-- Decomposition `R_S ≈ Tr(S) + Δ` of the low-SNR Satterthwaite SURE-Min risk proxy. -/
theorem sureMinSatterthwaiteRisk_eq_add_delta (trS trSSq : ℝ) :
    sureMinSatterthwaiteRisk trS trSSq = trS + sureMinSatterthwaiteDelta trS trSSq := by
  rw [sureMinSatterthwaiteRisk_def, sureMinSatterthwaiteDelta_def]
  ring

/-- Partial derivative of `sureMinSatterthwaiteDelta` with respect to `Tr(S ^ 2)`. -/
theorem hasDerivAt_sureMinSatterthwaiteDelta_trSSq {trS trSSq : ℝ}
    (hden : trS ^ 2 - 2 * trSSq ≠ 0) :
    HasDerivAt (sureMinSatterthwaiteDelta trS)
      (2 * trS ^ 3 / (trS ^ 2 - 2 * trSSq) ^ 2) trSSq := by
  have hnum : HasDerivAt (fun y : ℝ ↦ 4 * y - trS ^ 2) 4 trSSq := by
    simpa using ((hasDerivAt_id trSSq).const_mul 4).sub_const (trS ^ 2)
  have hdv : HasDerivAt (fun y : ℝ ↦ trS ^ 2 - 2 * y) (-2) trSSq := by
    simpa using ((hasDerivAt_id trSSq).const_mul 2).const_sub (trS ^ 2)
  have hdiv := (hnum.fun_div hdv hden).const_mul trS
  have hcongr : sureMinSatterthwaiteDelta trS =
      fun y ↦ trS * ((4 * y - trS ^ 2) / (trS ^ 2 - 2 * y)) :=
    funext (sureMinSatterthwaiteDelta_def trS)
  rw [hcongr]
  convert hdiv using 1
  field_simp [hden]
  ring

/-- When `0 < Tr(S)` and `2 * Tr(S ^ 2) < Tr(S) ^ 2`, the partial derivative `∂Δ / ∂Tr(S ^ 2)` of
the low-SNR Satterthwaite regularization term is strictly positive (`revision_v2.tex:452`). -/
theorem deriv_sureMinSatterthwaiteDelta_trSSq_pos {trS trSSq : ℝ} (htr : 0 < trS)
    (hden : 2 * trSSq < trS ^ 2) :
    0 < deriv (sureMinSatterthwaiteDelta trS) trSSq := by
  have hne : trS ^ 2 - 2 * trSSq ≠ 0 := (sub_pos.mpr hden).ne'
  rw [(hasDerivAt_sureMinSatterthwaiteDelta_trSSq hne).deriv]
  positivity

/-- Explicit formula for `Tr(trialCovMatrix V n * trialCovMatrix V n)`. -/
theorem trace_trialCovMatrix_sq {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    (trialCovMatrix V n * trialCovMatrix V n).trace =
      (K : ℝ) ^ 2 * (V 0 / n 0) ^ 2 + 2 * (V 0 / n 0) * ∑ k : Fin K, V k.succ / n k.succ +
        ∑ k : Fin K, (V k.succ / n k.succ) ^ 2 := by
  let a : Fin K → ℝ := fun k ↦ V k.succ / n k.succ
  let c : ℝ := V 0 / n 0
  have hrow (i : Fin K) :
      ∑ j : Fin K, trialCovMatrix V n i j * trialCovMatrix V n j i =
        a i ^ 2 + 2 * c * a i + (K : ℝ) * c ^ 2 := by
    have hterm (j : Fin K) :
        trialCovMatrix V n i j * trialCovMatrix V n j i =
          (if i = j then a i ^ 2 + 2 * c * a i else 0) + c ^ 2 := by
      simp only [trialCovMatrix_apply, a, c]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, Ne.symm hij, ↓reduceIte, zero_add]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp only [a, c]
  ring

/-- Partial derivative of `Tr(trialCovMatrix V n ^ 2)` with respect to the control allocation
`n 0`. -/
theorem hasDerivAt_trace_trialCovMatrix_sq_zero {K : ℕ} (V n : Fin (K + 1) → ℝ)
    (hn0 : n 0 ≠ 0) :
    HasDerivAt (fun t ↦ (trialCovMatrix V (Function.update n 0 t) ^ 2).trace)
      (-(2 * V 0 / n 0 ^ 2) * ((K : ℝ) ^ 2 * (V 0 / n 0) + ∑ k : Fin K, V k.succ / n k.succ))
      (n 0) := by
  let s1 : ℝ := ∑ k : Fin K, V k.succ / n k.succ
  let s2 : ℝ := ∑ k : Fin K, (V k.succ / n k.succ) ^ 2
  have hf : HasDerivAt (fun t : ℝ ↦ V 0 / t) (-(V 0 / n 0 ^ 2)) (n 0) := by
    simpa only [← div_eq_mul_inv, mul_neg, neg_div] using
      (hasDerivAt_inv hn0).const_mul (V 0)
  have h1 : HasDerivAt (fun t : ℝ ↦ (K : ℝ) ^ 2 * (V 0 / t) ^ 2)
      ((K : ℝ) ^ 2 * (2 * (V 0 / n 0) ^ (2 - 1) * (-(V 0 / n 0 ^ 2)))) (n 0) :=
    (hf.pow 2).const_mul ((K : ℝ) ^ 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (V 0 / t) * s1)
      (2 * s1 * (-(V 0 / n 0 ^ 2))) (n 0) := by
    simpa only [mul_assoc, mul_comm s1] using (hf.const_mul (2 * s1))
  have htot := (h1.fun_add h2).add_const s2
  have hcongr :
      (fun t ↦ (trialCovMatrix V (Function.update n 0 t) ^ 2).trace) =
        fun t ↦ (K : ℝ) ^ 2 * (V 0 / t) ^ 2 + 2 * (V 0 / t) * s1 + s2 := by
    ext t
    rw [pow_two, trace_trialCovMatrix_sq, Function.update_self]
    simp_rw [Function.update_of_ne (Fin.succ_ne_zero _)]
    rfl
  rw [hcongr]
  convert htot using 1
  simp only [Nat.reduceSub, pow_one]
  dsimp only [s1]
  ring

/-- Partial derivative of `Tr(trialCovMatrix V n ^ 2)` with respect to an active-arm allocation
`n k.succ`. -/
theorem hasDerivAt_trace_trialCovMatrix_sq_succ {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K)
    (hnk : n k.succ ≠ 0) :
    HasDerivAt (fun t ↦ (trialCovMatrix V (Function.update n k.succ t) ^ 2).trace)
      (-(2 * V k.succ / n k.succ ^ 2) * (V 0 / n 0 + V k.succ / n k.succ)) (n k.succ) := by
  let c : ℝ := V 0 / n 0
  let r1 : ℝ := ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ
  let r2 : ℝ := ∑ j ∈ Finset.univ.erase k, (V j.succ / n j.succ) ^ 2
  have hg : HasDerivAt (fun t : ℝ ↦ V k.succ / t) (-(V k.succ / n k.succ ^ 2)) (n k.succ) := by
    simpa only [← div_eq_mul_inv, mul_neg, neg_div] using
      (hasDerivAt_inv hnk).const_mul (V k.succ)
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * c * (V k.succ / t + r1))
      (2 * c * (-(V k.succ / n k.succ ^ 2))) (n k.succ) := by
    simpa using (hg.add_const r1).const_mul (2 * c)
  have h2 : HasDerivAt (fun t : ℝ ↦ (V k.succ / t) ^ 2 + r2)
      (2 * (V k.succ / n k.succ) ^ (2 - 1) * (-(V k.succ / n k.succ ^ 2))) (n k.succ) := by
    simpa using (hg.pow 2).add_const r2
  have htot := (h1.fun_add h2).const_add ((K : ℝ) ^ 2 * c ^ 2)
  have hcongr :
      (fun t ↦ (trialCovMatrix V (Function.update n k.succ t) ^ 2).trace) =
        fun t ↦ (K : ℝ) ^ 2 * c ^ 2 + (2 * c * (V k.succ / t + r1) +
          ((V k.succ / t) ^ 2 + r2)) := by
    ext t
    rw [pow_two, trace_trialCovMatrix_sq,
      Function.update_of_ne (Fin.succ_ne_zero k).symm]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin K ↦ V j.succ / Function.update n k.succ t j.succ) (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ
      (fun j : Fin K ↦ (V j.succ / Function.update n k.succ t j.succ) ^ 2) (Finset.mem_univ k),
      Function.update_self]
    have hs1 : ∑ j ∈ Finset.univ.erase k, V j.succ / Function.update n k.succ t j.succ = r1 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.succ_inj.mp h)]
    have hs2 :
        ∑ j ∈ Finset.univ.erase k, (V j.succ / Function.update n k.succ t j.succ) ^ 2 = r2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.succ_inj.mp h)]
    rw [hs1, hs2]; dsimp only [c]; ring
  rw [hcongr]
  convert htot using 1
  simp only [Nat.reduceSub, pow_one]
  dsimp only [c]
  ring

private lemma div_neymanAlloc_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    {k : Fin K} (hk : 0 ≤ V k.succ) :
    V k.succ / neymanAlloc V N k.succ = neymanScale V N * √(V k.succ) := by
  by_cases h0 : V k.succ = 0
  · simp [h0]
  · have hsq : √(V k.succ) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hk (Ne.symm h0))).ne'
    have hdiv : V k.succ / √(V k.succ) = √(V k.succ) :=
      (div_eq_iff hsq).mpr (Real.mul_self_sqrt hk).symm
    rw [neymanAlloc_succ_eq_div_neymanScale, div_div_eq_mul_div, mul_comm (V k.succ),
      mul_div_assoc, hdiv]

private lemma div_neymanAlloc_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (h0 : 0 ≤ V 0) :
    V 0 / neymanAlloc V N 0 = neymanScale V N * √(V 0 / (K : ℝ)) := by
  by_cases hV0 : V 0 = 0
  · simp [hV0]
  · have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsq : √(V 0) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne h0 (Ne.symm hV0))).ne'
    rw [neymanAlloc_zero_eq_div_neymanScale, div_div_eq_mul_div, mul_comm (V 0), mul_div_assoc,
      Real.sqrt_mul hKp.le, Real.sqrt_div h0]
    field_simp [hsq, (Real.sqrt_pos.mpr hKp).ne']
    rw [Real.sq_sqrt h0]

/-- Partial derivative of `Tr(S ^ 2)` with respect to control allocation `n 0` evaluated at the
modified Neyman allocation. -/
theorem hasDerivAt_trace_neymanCovMatrix_sq_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m) :
    HasDerivAt (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t) ^ 2).trace)
      (-2 * neymanScale V N ^ 3 * (√((K : ℝ) * V 0) + (∑ l : Fin K, √(V l.succ)) / (K : ℝ)))
      (neymanAlloc V N 0) := by
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  have hbase := hasDerivAt_trace_trialCovMatrix_sq_zero V (neymanAlloc V N) (hn_pos 0).ne'
  obtain ⟨hst0, _⟩ := neyman_stationarity hK hN hV
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKsqrt : (K : ℝ) * √(V 0 / (K : ℝ)) = √((K : ℝ) * V 0) := by
    have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    rw [Real.sqrt_div (hV 0).le, Real.sqrt_mul hKp.le]
    field_simp [(Real.sqrt_pos.mpr hKp).ne']; rw [Real.sq_sqrt hKp.le]; ring
  convert hbase using 1
  have hV0_eq : 2 * V 0 / neymanAlloc V N 0 ^ 2 = 2 * neymanScale V N ^ 2 / (K : ℝ) := by
    rw [← hst0]; field_simp [hK_ne]
  rw [hV0_eq, div_neymanAlloc_zero hK (hV 0).le]
  simp_rw [div_neymanAlloc_succ (hV _).le]
  rw [← Finset.mul_sum, show (K : ℝ) ^ 2 * (neymanScale V N * √(V 0 / (K : ℝ))) =
      neymanScale V N * ((K : ℝ) * ((K : ℝ) * √(V 0 / (K : ℝ)))) by ring, hKsqrt]
  field_simp [hK_ne]

/-- `deriv` form of `hasDerivAt_trace_neymanCovMatrix_sq_zero`. -/
theorem deriv_trace_neymanCovMatrix_sq_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m) :
    deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t) ^ 2).trace)
        (neymanAlloc V N 0) =
      -2 * neymanScale V N ^ 3 * (√((K : ℝ) * V 0) + (∑ l : Fin K, √(V l.succ)) / (K : ℝ)) :=
  (hasDerivAt_trace_neymanCovMatrix_sq_zero hK hN hV).deriv

/-- Partial derivative of `Tr(S ^ 2)` with respect to active-arm allocation `n k.succ` evaluated
at the modified Neyman allocation. -/
theorem hasDerivAt_trace_neymanCovMatrix_sq_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m) (k : Fin K) :
    HasDerivAt
      (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t) ^ 2).trace)
      (-2 * neymanScale V N ^ 3 * (√(V 0 / (K : ℝ)) + √(V k.succ)))
      (neymanAlloc V N k.succ) := by
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  have hbase := hasDerivAt_trace_trialCovMatrix_sq_succ V (neymanAlloc V N) k (hn_pos k.succ).ne'
  obtain ⟨_, hstk⟩ := neyman_stationarity hK hN hV
  convert hbase using 1
  have hVk_eq : 2 * V k.succ / neymanAlloc V N k.succ ^ 2 = 2 * neymanScale V N ^ 2 := by
    rw [← hstk k]; ring
  rw [hVk_eq, div_neymanAlloc_zero hK (hV 0).le, div_neymanAlloc_succ (hV k.succ).le]
  ring

/-- `deriv` form of `hasDerivAt_trace_neymanCovMatrix_sq_succ`. -/
theorem deriv_trace_neymanCovMatrix_sq_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m) (k : Fin K) :
    deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t) ^ 2).trace)
        (neymanAlloc V N k.succ) =
      -2 * neymanScale V N ^ 3 * (√(V 0 / (K : ℝ)) + √(V k.succ)) :=
  (hasDerivAt_trace_neymanCovMatrix_sq_succ hK hN hV k).deriv

/-- Among active treatments, the `Tr(S ^ 2)` partial derivative at the modified Neyman
allocation is strictly more negative for arms with larger outcome variance `V k.succ`. -/
theorem trace_neymanCovMatrix_sq_deriv_succ_strictAnti {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m) {j k : Fin K}
    (hjk : V j.succ < V k.succ) :
    deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t) ^ 2).trace)
        (neymanAlloc V N k.succ) <
      deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) j.succ t) ^ 2).trace)
        (neymanAlloc V N j.succ) := by
  rw [deriv_trace_neymanCovMatrix_sq_succ hK hN hV k,
    deriv_trace_neymanCovMatrix_sq_succ hK hN hV j]
  have hs3 : 0 < 2 * neymanScale V N ^ 3 := by
    have hs := neymanScale_pos hK hN hV; positivity
  have hsqrt : √(V j.succ) < √(V k.succ) := Real.sqrt_lt_sqrt (hV j.succ).le hjk
  nlinarith

/-- Whenever `√(V k.succ) - (∑ l, √(V l.succ)) / K < (K - 1) * √(V 0 / K)`, the `Tr(S ^ 2)`
partial derivative with respect to control allocation `n 0` is strictly more negative than that
for active arm `k.succ`. -/
theorem trace_neymanCovMatrix_sq_deriv_zero_lt_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m) (k : Fin K)
    (hcond : √(V k.succ) - (∑ l : Fin K, √(V l.succ)) / (K : ℝ) <
      ((K : ℝ) - 1) * √(V 0 / (K : ℝ))) :
    deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t) ^ 2).trace)
        (neymanAlloc V N 0) <
      deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t) ^ 2).trace)
        (neymanAlloc V N k.succ) := by
  rw [deriv_trace_neymanCovMatrix_sq_zero hK hN hV,
    deriv_trace_neymanCovMatrix_sq_succ hK hN hV k]
  have hs3 : 0 < 2 * neymanScale V N ^ 3 := by
    have hs := neymanScale_pos hK hN hV; positivity
  have hKsqrt : (K : ℝ) * √(V 0 / (K : ℝ)) = √((K : ℝ) * V 0) := by
    have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    rw [Real.sqrt_div (hV 0).le, Real.sqrt_mul hKp.le]
    field_simp [(Real.sqrt_pos.mpr hKp).ne']; rw [Real.sq_sqrt hKp.le]; ring
  have hgap : √(V 0 / (K : ℝ)) + √(V k.succ) <
      √((K : ℝ) * V 0) + (∑ l : Fin K, √(V l.succ)) / (K : ℝ) := by
    linarith [hKsqrt]
  nlinarith

/-- In Approximation `eq:solApprox`, substituting the chain-rule gradient
`g j = a * ∂Tr(S)/∂n_j|_{n^*} + b * dTrSSq j` cancels all `a * ∂Tr(S)/∂n` terms identically
because `∂Tr(S)/∂n_j|_{n^*} = -S_NA^2` is constant across arms (`revision_v2.tex:445–450`). -/
theorem solApprox_sureMin_trace_cancellation {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (a b : ℝ) (dTrSSq : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    let g : Fin (K + 1) → ℝ :=
      fun j ↦ a * traceGradTrialCov V (neymanAlloc V N) j + b * dTrSSq j
    ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g k) / (2 * neymanScale V N ^ 2) =
      b * (((∑ j : Fin (K + 1), neymanAlloc V N j * dTrSSq j) / N - dTrSSq k) /
        (2 * neymanScale V N ^ 2)) := by
  intro g
  have hsum_n : ∑ j : Fin (K + 1), neymanAlloc V N j = N :=
    (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).1
  have hconst (j : Fin (K + 1)) :
      traceGradTrialCov V (neymanAlloc V N) j = -neymanScale V N ^ 2 :=
    traceGradTrialCov_neyman hK hN hV j
  have hg_val (j : Fin (K + 1)) : g j = a * (-neymanScale V N ^ 2) + b * dTrSSq j := by
    simp only [g, hconst]
  have hsum_g : ∑ j : Fin (K + 1), neymanAlloc V N j * g j =
      N * (a * (-neymanScale V N ^ 2)) + b * ∑ j : Fin (K + 1), neymanAlloc V N j * dTrSSq j := by
    calc ∑ j : Fin (K + 1), neymanAlloc V N j * g j
        = ∑ j : Fin (K + 1), (neymanAlloc V N j * (a * (-neymanScale V N ^ 2)) +
            b * (neymanAlloc V N j * dTrSSq j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hg_val j]; ring
      _ = (∑ j : Fin (K + 1), neymanAlloc V N j) * (a * (-neymanScale V N ^ 2)) +
            b * ∑ j : Fin (K + 1), neymanAlloc V N j * dTrSSq j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = N * (a * (-neymanScale V N ^ 2)) +
            b * ∑ j : Fin (K + 1), neymanAlloc V N j * dTrSSq j := by
          rw [hsum_n]
  rw [hsum_g, hg_val k]
  have hnum :
      (N * (a * (-neymanScale V N ^ 2)) +
          b * ∑ j : Fin (K + 1), neymanAlloc V N j * dTrSSq j) / N -
          (a * (-neymanScale V N ^ 2) + b * dTrSSq k) =
        b * ((∑ j : Fin (K + 1), neymanAlloc V N j * dTrSSq j) / N - dTrSSq k) := by
    field_simp [hN.ne']
    ring
  rw [hnum, mul_div_assoc]

/-- Combining `deriv_sureMinSatterthwaiteDelta_trSSq_pos`, `solApprox_sureMin_trace_cancellation`,
and `trace_neymanCovMatrix_sq_deriv_zero_lt_succ`: when `2 * Tr(S_NA ^ 2) < Tr(S_NA) ^ 2` and the
control-variance comparison `hcond` holds, the Approximation `eq:solApprox` fractional shift at
control arm `0` strictly exceeds that at active arm `k.succ` (`revision_v2.tex:443–459`). -/
theorem sureMin_lowSNR_ney_approx_pos_control {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ m : Fin (K + 1), 0 < V m)
    (hden : 2 * (neymanCovMatrix V N ^ 2).trace < (neymanCovMatrix V N).trace ^ 2)
    (k : Fin K)
    (hcond : √(V k.succ) - (∑ l : Fin K, √(V l.succ)) / (K : ℝ) <
      ((K : ℝ) - 1) * √(V 0 / (K : ℝ))) :
    let trS : ℝ := (neymanCovMatrix V N).trace
    let trSSq : ℝ := (neymanCovMatrix V N ^ 2).trace
    let a : ℝ := deriv (fun s ↦ sureMinSatterthwaiteDelta s trSSq) trS
    let b : ℝ := deriv (sureMinSatterthwaiteDelta trS) trSSq
    let dTrSSq : Fin (K + 1) → ℝ := fun j ↦
      deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) j t) ^ 2).trace)
        (neymanAlloc V N j)
    let g : Fin (K + 1) → ℝ := fun j ↦ a * traceGradTrialCov V (neymanAlloc V N) j + b * dTrSSq j
    ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g k.succ) / (2 * neymanScale V N ^ 2) <
      ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g 0) / (2 * neymanScale V N ^ 2) := by
  intro trS trSSq a b dTrSSq g
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have htr : 0 < trS := by
    dsimp only [trS]
    rw [trace_neymanCovMatrix fun m ↦ (hV m).le]
    positivity
  have hb : 0 < b := deriv_sureMinSatterthwaiteDelta_trSSq_pos htr hden
  have hdlt : dTrSSq 0 < dTrSSq k.succ :=
    trace_neymanCovMatrix_sq_deriv_zero_lt_succ hK hN hV k hcond
  have hcancel_k := solApprox_sureMin_trace_cancellation hK hN hV a b dTrSSq k.succ
  have hcancel_0 := solApprox_sureMin_trace_cancellation hK hN hV a b dTrSSq 0
  dsimp only [g] at hcancel_k hcancel_0
  rw [hcancel_k, hcancel_0]
  have hs2 : 0 < 2 * neymanScale V N ^ 2 := by positivity
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (sub_lt_sub_left hdlt _) hs2) hb

/-- Joint non-vacuity and SURE-Min dominance witness for `sureMin_lowSNR_ney_approx_pos_control`:
with `K = 9`, `V 0 = 1 / 9`, `V k.succ = 1`, and `N = 10`, we have `neymanScale V N = 1`,
`S_NA.PosDef`, `4 * S_NA.lambdaMax < Tr(S_NA)` (hence `sureMinEstimator S_NA` strictly dominates
`id` by `sureMinEstimator_dominates`), `2 * Tr(S_NA ^ 2) < Tr(S_NA) ^ 2` (so
`0 < ∂Δ / ∂Tr(S ^ 2)`), `hcond` holds for every active arm `k`, and the `eq:solApprox`
fractional shift at control arm `0` strictly exceeds that at every active arm `k.succ`. -/
theorem sureMin_lowSNR_ney_approx_pos_control_witness :
    let K : ℕ := 9
    let V : Fin (K + 1) → ℝ := fun j ↦ if j = 0 then (1 / 9 : ℝ) else 1
    let N : ℝ := 10
    let S := neymanCovMatrix V N
    let trS : ℝ := S.trace
    let trSSq : ℝ := (S ^ 2).trace
    let a : ℝ := deriv (fun s ↦ sureMinSatterthwaiteDelta s trSSq) trS
    let b : ℝ := deriv (sureMinSatterthwaiteDelta trS) trSSq
    let dTrSSq : Fin (K + 1) → ℝ := fun j ↦
      deriv (fun t ↦ (trialCovMatrix V (Function.update (neymanAlloc V N) j t) ^ 2).trace)
        (neymanAlloc V N j)
    let g : Fin (K + 1) → ℝ := fun j ↦ a * traceGradTrialCov V (neymanAlloc V N) j + b * dTrSSq j
    S.PosDef ∧
      4 * S.lambdaMax < S.trace ∧
      Dominates S (sureMinEstimator S) id ∧
      2 * trSSq < trS ^ 2 ∧
      0 < b ∧
      ∀ k : Fin K,
        ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g k.succ) /
            (2 * neymanScale V N ^ 2) <
          ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g 0) /
            (2 * neymanScale V N ^ 2) := by
  intro K V N S trS trSSq a b dTrSSq g
  have hK : 0 < K := by norm_num [K]
  have hN : 0 < N := by norm_num [N]
  have hV0 : 0 < V 0 := by simp [V]
  have hVk : ∀ k : Fin K, 0 < V k.succ := fun k ↦ by simp [V, Fin.succ_ne_zero k]
  have hVall : ∀ m : Fin (K + 1), 0 < V m := fun m ↦ Fin.cases hV0 hVk m
  have hney_pos : ∀ m : Fin (K + 1), 0 < neymanAlloc V N m :=
    (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hVall)).2
  have hS : S.PosDef := by
    rw [show S = trialCovMatrix V (neymanAlloc V N) from neymanCovMatrix_def V N]
    exact posDef_trialCovMatrix hV0.le hVk hney_pos
  have hKV0 : (K : ℝ) * V 0 = 1 := by simp [K, V]
  have hsum_sqrt : ∑ l : Fin K, √(V l.succ) = 9 := by
    have hterm : ∀ l : Fin K, √(V l.succ) = 1 := fun l ↦ by simp [V, Fin.succ_ne_zero l]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num [K]
  have hscale : neymanScale V N = 1 := by
    rw [neymanScale_def, hKV0, Real.sqrt_one, hsum_sqrt]
    norm_num [N]
  have halloc0 : neymanAlloc V N 0 = 1 := by
    rw [neymanAlloc_zero_eq_div_neymanScale, hKV0, Real.sqrt_one, hscale, div_one]
  have hallocs (k : Fin K) : neymanAlloc V N k.succ = 1 := by
    have hVk1 : V k.succ = 1 := by simp [V, Fin.succ_ne_zero k]
    rw [neymanAlloc_succ_eq_div_neymanScale, hVk1, Real.sqrt_one, hscale, div_one]
  have htrS : trS = 10 := by
    dsimp only [trS, S]
    rw [trace_neymanCovMatrix fun m ↦ (hVall m).le, hscale]
    norm_num [N]
  have hsup :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
        (fun k : Fin K ↦ √(V k.succ)) = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun k _ ↦ by simp [V, Fin.succ_ne_zero k]
    · have h0 : √(V (⟨0, hK⟩ : Fin K).succ) = 1 := by simp [V]
      exact h0 ▸ Finset.le_sup' (fun k : Fin K ↦ √(V k.succ)) (Finset.mem_univ ⟨0, hK⟩)
  have hlam_le : S.lambdaMax ≤ 2 := by
    have hup := (neyman_lambdaMax_bounds hK hN hVall).2
    change S.lambdaMax ≤ _ at hup
    rw [hscale, hKV0, Real.sqrt_one, hsup] at hup
    linarith
  have hdom4 : 4 * S.lambdaMax < S.trace := by
    change 4 * S.lambdaMax < trS
    linarith
  have htrSSq : trSSq = 12 := by
    dsimp only [trSSq, S]
    rw [neymanCovMatrix_def, pow_two, trace_trialCovMatrix_sq]
    have hV0_val : V 0 / neymanAlloc V N 0 = 1 / 9 := by rw [halloc0, div_one]; simp [V]
    have hVk_val (k : Fin K) : V k.succ / neymanAlloc V N k.succ = 1 := by
      rw [hallocs k, div_one]; simp [V, Fin.succ_ne_zero k]
    simp_rw [hV0_val, hVk_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num [K]
  have hden : 2 * trSSq < trS ^ 2 := by rw [htrS, htrSSq]; norm_num
  have htrS_pos : 0 < trS := by linarith
  have hb : 0 < b := deriv_sureMinSatterthwaiteDelta_trSSq_pos htrS_pos hden
  have hcond (k : Fin K) :
      √(V k.succ) - (∑ l : Fin K, √(V l.succ)) / (K : ℝ) <
        ((K : ℝ) - 1) * √(V 0 / (K : ℝ)) := by
    have hVk1 : V k.succ = 1 := by simp [V, Fin.succ_ne_zero k]
    have hV0_div : V 0 / (K : ℝ) = 1 / 81 := by norm_num [V, K]
    rw [hVk1, Real.sqrt_one, hsum_sqrt, hV0_div]
    have hsqrt81 : √((1 : ℝ) / 81) = 1 / 9 := by
      rw [show (1 : ℝ) / 81 = (1 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt81]
    norm_num [K]
  refine ⟨hS, hdom4, sureMinEstimator_dominates hS hdom4, hden, hb, fun k ↦ ?_⟩
  exact sureMin_lowSNR_ney_approx_pos_control hK hN hVall hden k (hcond k)

end SUREMinLowSNR

end Papers.arxiv_2602_07404

end
