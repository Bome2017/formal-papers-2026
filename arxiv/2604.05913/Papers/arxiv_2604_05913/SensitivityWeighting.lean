module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2604_05913.ForwardModel
public import Papers.arxiv_2604_05913.LomaxPriors

import Mathlib.Probability.Independence.Integration

/-!
# SNR-Based Sensitivity Weighting, Depth-Bias Reduction, and Hyperparameter Calibration

This module formalizes Section 3 and Table 1 of Joonas Lahtinen and
Alexandra Koulouri, *Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection,
Algorithmic Implementation, and Depth Bias Reduction* (`arXiv:2604.05913v1`), covering the
measure-theoretic Signal-to-Noise Ratio (SNR) chain, sensitivity-balanced
location variances, depth-attenuation monotonicity, and
covariance-matching weight and hyperparameter formulas across all eight prior models.

## Main declarations

* **Statistical SNR**: `secondMomentMatrix`,
  `cov_eq_secondMomentMatrix_apply_of_integral_eq_zero`,
  `integrable_mul_of_indepFun`,
  `integral_mul_eq_zero_of_indepFun` (cross-moment independence bridge),
  `integral_sum_sq_eq_trace_secondMomentMatrix`,
  `integrable_eegForward_sq`,
  `integral_sum_sq_eegForward_eq_trace_secondMomentMatrix`,
  `secondMomentMatrix_eegForward`,
  `trace_secondMomentMatrix_eegForward`,
  `eeg_snr_expectation_eq`,
  `eeg_snr_expectation_eq_of_indepFun`, `eegModelSNR`,
  `eegModelSNR_blockDiagMatrix`.
* **Location variance**:
  `pos_trace_of_posDef`, `snrLocationVariance`,
  `snrLocationVariance_pos`,
  `snrLocationVariance_mul_frobNormSq`,
  `eegModelSNR_blockDiagMatrix_snrLocationVariance`,
  `snrLocationVariance_lt_of_frobNormSq_lt`.
* **Table 1 prior weights & hyperparameters**:
  `snrWeightGaussian`, `snrWeightLaplace`,
  `snrWeightGroupLaplace`, `snrScaleGenGamma`,
  `snrScaleGenGammaPaperLine734`,
  `snrScaleGenGammaPaperLine734_discrepancy`,
  `snrScaleStudentT`, `snrScaleGroupLaplaceCG`,
  `snrScaleGroupLaplacePaperLine653`,
  `snrScaleGroupLaplacePaperLine653_variance_ne`,
  `eegModelSNR_snrScaleGroupLaplacePaperLine653_ne`,
  `snrRateCondLaplace`, `snrRateCondGroupLaplace`,
  `iasInitPenaltyCondGroupLaplace_lt_of_frobNormSq_lt`,
  `exists_threeDim_twoDipole_sensitivityWeighting_witness`.

## Source correspondence

* `imag-ms-template-instr.tex` (`arXiv:2604.05913v1`, lines
  574--758): `\label{eq:SNR}` (lines 580--588), `\label{eq:varianceWithRespectToSNR}` (lines
  588--595), `\label{eq:LapPrior}` and itemized calibrations (lines 599--702), and Table 1
  `\label{table:weights}` (lines 705--758).

## Formalization Notes

* Line 635 and Table 1 line 734 (`wCG` `GenGamma`): write `Γ(ᾱ / s) / Γ((ᾱ + 1) / s)` instead of
  `Γ(ᾱ) / Γ(ᾱ + 1 / s)`. At `ᾱ = 2, s = 2`, the literal formula yields hyperprior mean
  `(3 / 2) * θ_k ≠ θ_k` (`snrScaleGenGammaPaperLine734_discrepancy`).
* Line 653 and Table 1 line 744 (Group Laplace via `wCG`): write `(d + 2) * q` in the denominator
  whereas `θ_k = β_k * (d + 1) / 2` (line 651) and `β_k = 2 / w_k²` (line 742) require
  `(d + 1) * q`; the literal formula gives variance `((d + 1) / (d + 2)) * θ_k ≠ θ_k` and model SNR
  `1 + ((d + 1) / (d + 2)) * (snr - 1) ≠ snr` (`snrScaleGroupLaplacePaperLine653_variance_ne`,
  `eegModelSNR_snrScaleGroupLaplacePaperLine653_ne`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Matrix RealInnerProductSpace BigOperators

section StatisticalSNR

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n d : ℕ}
  {X : Ω → Fin n × Fin d → ℝ} {Ξ : Ω → Fin m → ℝ}

/-- Population second-moment matrix `𝔼[Z Zᵀ]` with `(i, j)`-entry `∫ ω, Z ω i * Z ω j ∂μ`. -/
def secondMomentMatrix (μ : Measure Ω) (Z : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Z ω i * Z ω j ∂μ

theorem secondMomentMatrix_def (μ : Measure Ω) (Z : Ω → ι → ℝ) :
    secondMomentMatrix μ Z = Matrix.of fun i j ↦ ∫ ω, Z ω i * Z ω j ∂μ := rfl

@[simp, grind =]
theorem secondMomentMatrix_apply (μ : Measure Ω) (Z : Ω → ι → ℝ) (i j : ι) :
    secondMomentMatrix μ Z i j = ∫ ω, Z ω i * Z ω j ∂μ := rfl

@[simp]
theorem secondMomentMatrix_transpose (μ : Measure Ω) (Z : Ω → ι → ℝ) :
    (secondMomentMatrix μ Z)ᵀ = secondMomentMatrix μ Z := by
  ext i j; simp only [Matrix.transpose_apply, secondMomentMatrix_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Zero-mean random vectors have covariance equal to `secondMomentMatrix` (lines 586--587). -/
theorem cov_eq_secondMomentMatrix_apply_of_integral_eq_zero (P : Measure Ω) {Z : Ω → ι → ℝ}
    (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0) (i j : ι) :
    cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = secondMomentMatrix P Z i j := by
  rw [ProbabilityTheory.covariance, hmean i, hmean j, secondMomentMatrix_apply]
  simp only [sub_zero]

/-- Coordinatewise cross-integrability from `IndepFun Y W P` and coordinatewise integrability. -/
theorem integrable_mul_of_indepFun {Y : Ω → ι → ℝ} {W : Ω → κ → ℝ} (hIndep : IndepFun Y W P)
    (hY : ∀ p, Integrable (fun ω ↦ Y ω p) P) (hW : ∀ r, Integrable (fun ω ↦ W ω r) P)
    (p : ι) (r : κ) : Integrable (fun ω ↦ Y ω p * W ω r) P :=
  (hIndep.comp (measurable_pi_apply p) (measurable_pi_apply r)).integrable_mul (hY p) (hW r)

/-- Explicit independence bridge (line 588): `IndepFun Y W P` and zero-mean `W` imply vanishing
cross-moments `∫ ω, Y ω p * W ω r ∂P = 0`. -/
theorem integral_mul_eq_zero_of_indepFun {Y : Ω → ι → ℝ} {W : Ω → κ → ℝ} (hIndep : IndepFun Y W P)
    (hY : ∀ p, AEStronglyMeasurable (fun ω ↦ Y ω p) P)
    (hW : ∀ r, AEStronglyMeasurable (fun ω ↦ W ω r) P)
    (hW_zero : ∀ r, ∫ ω, W ω r ∂P = 0) (p : ι) (r : κ) : ∫ ω, Y ω p * W ω r ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ Y ω p) (fun ω ↦ W ω r) P :=
    hIndep.comp (measurable_pi_apply p) (measurable_pi_apply r)
  rw [hind.integral_fun_mul_eq_mul_integral (hY p) (hW r), hW_zero r, mul_zero]

/-- Expected squared Euclidean norm equals trace of `secondMomentMatrix`. -/
theorem integral_sum_sq_eq_trace_secondMomentMatrix [Fintype ι] (P : Measure Ω) {Z : Ω → ι → ℝ}
    (hZ : ∀ r : ι, Integrable (fun ω ↦ (Z ω r) ^ 2) P) :
    ∫ ω, ∑ r : ι, (Z ω r) ^ 2 ∂P = (secondMomentMatrix P Z).trace := by
  rw [integral_finsetSum Finset.univ fun r _ ↦ hZ r, Matrix.trace]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diag_apply, secondMomentMatrix_apply, sq]

private lemma eegForward_coord_mul_eq (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (ξ : Fin m → ℝ) (r s : Fin m) :
    eegForward L x ξ r * eegForward L x ξ s =
      (∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d, (L r p * L s q) * (x p * x q)) +
        (∑ p : Fin n × Fin d, L r p * (x p * ξ s)) +
        (∑ q : Fin n × Fin d, L s q * (x q * ξ r)) + ξ r * ξ s := by
  rw [eegForward_apply, eegForward_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have h1 : (∑ p, L r p * x p) * (∑ q, L s q * x q) = ∑ p, ∑ q, (L r p * L s q) * (x p * x q) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ p, L r p * x p) * ξ s = ∑ p, L r p * (x p * ξ s) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ξ r * (∑ q, L s q * x q) = ∑ q, L s q * (x q * ξ r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination h1 + h2 + h3

private lemma eegForward_mul_pair (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {r s : Fin m}
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞrs : Integrable (fun ω ↦ Ξ ω r * Ξ ω s) P)
    (hXΞ : ∀ p t, Integrable (fun ω ↦ X ω p * Ξ ω t) P) :
    Integrable (fun ω ↦ eegForward L (X ω) (Ξ ω) r * eegForward L (X ω) (Ξ ω) s) P ∧
      ((∀ p t, ∫ ω, X ω p * Ξ ω t ∂P = 0) →
        ∫ ω, eegForward L (X ω) (Ξ ω) r * eegForward L (X ω) (Ξ ω) s ∂P =
          (L * secondMomentMatrix P X * Lᵀ) r s + ∫ ω, Ξ ω r * Ξ ω s ∂P) := by
  let f1 : Ω → ℝ := fun ω ↦ ∑ p, ∑ q, (L r p * L s q) * (X ω p * X ω q)
  let f2 : Ω → ℝ := fun ω ↦ ∑ p, L r p * (X ω p * Ξ ω s)
  let f3 : Ω → ℝ := fun ω ↦ ∑ q, L s q * (X ω q * Ξ ω r)
  have hI1 : Integrable f1 P :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hXX p q).const_mul _
  have hI2 : Integrable f2 P := integrable_finsetSum _ fun p _ ↦ (hXΞ p s).const_mul _
  have hI3 : Integrable f3 P := integrable_finsetSum _ fun q _ ↦ (hXΞ q r).const_mul _
  have hI12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hI1.add hI2
  have hI123 : Integrable (fun ω ↦ (f1 ω + f2 ω) + f3 ω) P := hI12.add hI3
  have hfun : (fun ω ↦ eegForward L (X ω) (Ξ ω) r * eegForward L (X ω) (Ξ ω) s) =
      fun ω ↦ ((f1 ω + f2 ω) + f3 ω) + Ξ ω r * Ξ ω s :=
    funext fun ω ↦ eegForward_coord_mul_eq L (X ω) (Ξ ω) r s
  refine ⟨hfun ▸ (hI123.add hΞrs), fun hcross ↦ ?_⟩
  rw [hfun, integral_add hI123 hΞrs, integral_add hI12 hI3, integral_add hI1 hI2]
  have hint2 : ∫ ω, f2 ω ∂P = 0 := by
    rw [integral_finsetSum _ fun p _ ↦ (hXΞ p s).const_mul _]
    simp_rw [integral_const_mul, hcross _ s, mul_zero, Finset.sum_const_zero]
  have hint3 : ∫ ω, f3 ω ∂P = 0 := by
    rw [integral_finsetSum _ fun q _ ↦ (hXΞ q r).const_mul _]
    simp_rw [integral_const_mul, hcross _ r, mul_zero, Finset.sum_const_zero]
  have hint1 : ∫ ω, f1 ω ∂P = (L * secondMomentMatrix P X * Lᵀ) r s := by
    rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hXX p q).const_mul _]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, secondMomentMatrix_apply]
    have hswap : (∑ q, (∑ p, L r p * ∫ ω, X ω p * X ω q ∂P) * L s q) =
        ∑ p, ∑ q, (L r p * L s q) * ∫ ω, X ω p * X ω q ∂P := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ (hXX p q).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  rw [hint1, hint2, hint3, add_zero, add_zero]

/-- Square-integrability of every sensor coordinate `r` of `eegForward L (X ω) (Ξ ω)`. -/
theorem integrable_eegForward_sq (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞ : ∀ r, Integrable (fun ω ↦ (Ξ ω r) ^ 2) P)
    (hXΞ : ∀ p r, Integrable (fun ω ↦ X ω p * Ξ ω r) P) (r : Fin m) :
    Integrable (fun ω ↦ (eegForward L (X ω) (Ξ ω) r) ^ 2) P :=
  (eegForward_mul_pair L hXX ((hΞ r).congr (ae_of_all _ fun ω ↦ sq (Ξ ω r))) hXΞ).1.congr
    (ae_of_all _ fun _ ↦ (sq _).symm)

/-- Numerator trace identity of `\label{eq:SNR}` (lines 581--583). -/
theorem integral_sum_sq_eegForward_eq_trace_secondMomentMatrix
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞ : ∀ r, Integrable (fun ω ↦ (Ξ ω r) ^ 2) P)
    (hXΞ : ∀ p r, Integrable (fun ω ↦ X ω p * Ξ ω r) P) :
    ∫ ω, ∑ r : Fin m, (eegForward L (X ω) (Ξ ω) r) ^ 2 ∂P =
      (secondMomentMatrix P (fun ω ↦ eegForward L (X ω) (Ξ ω))).trace :=
  integral_sum_sq_eq_trace_secondMomentMatrix P (integrable_eegForward_sq L hXX hΞ hXΞ)

/-- Full `m × m` matrix second-moment decomposition `𝔼[(L X + Ξ)(L X + Ξ)ᵀ] = L 𝔼[X Xᵀ] Lᵀ +
𝔼[Ξ Ξᵀ]` (`\label{eq:SNR}`, lines 582--584). -/
theorem secondMomentMatrix_eegForward (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞΞ : ∀ r s, Integrable (fun ω ↦ Ξ ω r * Ξ ω s) P)
    (hXΞ : ∀ p r, Integrable (fun ω ↦ X ω p * Ξ ω r) P)
    (hcross : ∀ p r, ∫ ω, X ω p * Ξ ω r ∂P = 0) :
    secondMomentMatrix P (fun ω ↦ eegForward L (X ω) (Ξ ω)) =
      L * secondMomentMatrix P X * Lᵀ + secondMomentMatrix P Ξ := by
  ext r s; simp only [secondMomentMatrix_apply, Matrix.add_apply]
  exact (eegForward_mul_pair L hXX (hΞΞ r s) hXΞ).2 hcross

/-- Trace additivity `trace(𝔼[(L X + Ξ)(L X + Ξ)ᵀ]) = trace(L 𝔼[X Xᵀ] Lᵀ) + trace(𝔼[Ξ Ξᵀ])`
(`\label{eq:SNR}`, lines 582--584). -/
theorem trace_secondMomentMatrix_eegForward (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞ : ∀ r, Integrable (fun ω ↦ (Ξ ω r) ^ 2) P)
    (hXΞ : ∀ p r, Integrable (fun ω ↦ X ω p * Ξ ω r) P)
    (hcross : ∀ p r, ∫ ω, X ω p * Ξ ω r ∂P = 0) :
    (secondMomentMatrix P (fun ω ↦ eegForward L (X ω) (Ξ ω))).trace =
      (L * secondMomentMatrix P X * Lᵀ).trace + (secondMomentMatrix P Ξ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦
    (eegForward_mul_pair L hXX ((hΞ r).congr (ae_of_all _ fun ω ↦ sq (Ξ ω r))) hXΞ).2 hcross

/-- End-to-end Bochner expectation SNR identity (`\label{eq:SNR}`, lines 581--584). -/
theorem eeg_snr_expectation_eq (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞ : ∀ r, Integrable (fun ω ↦ (Ξ ω r) ^ 2) P)
    (hXΞ : ∀ p r, Integrable (fun ω ↦ X ω p * Ξ ω r) P)
    (hcross : ∀ p r, ∫ ω, X ω p * Ξ ω r ∂P = 0) (hPΞ : (secondMomentMatrix P Ξ).trace ≠ 0) :
    (∫ ω, ∑ r : Fin m, (eegForward L (X ω) (Ξ ω) r) ^ 2 ∂P) /
        (∫ ω, ∑ r : Fin m, (Ξ ω r) ^ 2 ∂P) =
      (L * secondMomentMatrix P X * Lᵀ).trace / (secondMomentMatrix P Ξ).trace + 1 := by
  rw [integral_sum_sq_eegForward_eq_trace_secondMomentMatrix L hXX hΞ hXΞ,
    integral_sum_sq_eq_trace_secondMomentMatrix P hΞ,
    trace_secondMomentMatrix_eegForward L hXX hΞ hXΞ hcross, add_div, div_self hPΞ]

/-- Probability-space SNR identity from `IndepFun X Ξ P` and zero-mean noise. -/
theorem eeg_snr_expectation_eq_of_indepFun [IsProbabilityMeasure P]
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (hIndep : IndepFun X Ξ P)
    (hX_meas : AEMeasurable X P) (hΞ_meas : AEMeasurable Ξ P)
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hΞ : ∀ r, Integrable (fun ω ↦ (Ξ ω r) ^ 2) P)
    (hΞ_zero : ∀ r, ∫ ω, Ξ ω r ∂P = 0) (hPΞ : (secondMomentMatrix P Ξ).trace ≠ 0) :
    (∫ ω, ∑ r : Fin m, (eegForward L (X ω) (Ξ ω) r) ^ 2 ∂P) /
        (∫ ω, ∑ r : Fin m, (Ξ ω r) ^ 2 ∂P) =
      (L * secondMomentMatrix P X * Lᵀ).trace / (secondMomentMatrix P Ξ).trace + 1 := by
  have hX_aesm : ∀ p, AEStronglyMeasurable (fun ω ↦ X ω p) P :=
    fun p ↦ ((measurable_pi_apply p).comp_aemeasurable hX_meas).aestronglyMeasurable
  have hΞ_aesm : ∀ r, AEStronglyMeasurable (fun ω ↦ Ξ ω r) P :=
    fun r ↦ ((measurable_pi_apply r).comp_aemeasurable hΞ_meas).aestronglyMeasurable
  have hX_int : ∀ p, Integrable (fun ω ↦ X ω p) P := fun p ↦
    ((memLp_two_iff_integrable_sq (hX_aesm p)).mpr
      ((hXX p p).congr (ae_of_all _ fun _ ↦ (sq _).symm))).integrable one_le_two
  have hΞ_int : ∀ r, Integrable (fun ω ↦ Ξ ω r) P := fun r ↦
    ((memLp_two_iff_integrable_sq (hΞ_aesm r)).mpr (hΞ r)).integrable one_le_two
  exact eeg_snr_expectation_eq L hXX hΞ (integrable_mul_of_indepFun hIndep hX_int hΞ_int)
    (integral_mul_eq_zero_of_indepFun hIndep hX_aesm hΞ_aesm hΞ_zero) hPΞ

/-- Algebraic SNR functional (`\label{eq:SNR}`, line 584): `trace(L Γ_x Lᵀ) / trace(Γ_ξ) + 1`. -/
def eegModelSNR (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γx : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (L * Γx * Lᵀ).trace / Γξ.trace + 1

theorem eegModelSNR_def (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γx : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) :
    eegModelSNR L Γx Γξ = (L * Γx * Lᵀ).trace / Γξ.trace + 1 := rfl

/-- Block-diagonal Frobenius decomposition of `eegModelSNR` (lines 589--594). -/
theorem eegModelSNR_blockDiagMatrix (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (θ : Fin n → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) :
    eegModelSNR L (blockDiagMatrix d θ) Γξ =
      (∑ k : Fin n, θ k * frobNormSq (leadFieldBlock L k)) / Γξ.trace + 1 := by
  rw [eegModelSNR_def, trace_leadField_mul_blockDiagMatrix_mul_transpose]

end StatisticalSNR

section SensitivityCalibration

variable {m n d : ℕ} {L : Matrix (Fin m) (Fin n × Fin d) ℝ} {Γξ : Matrix (Fin m) (Fin m) ℝ}
  {snr : ℝ} {q : ℕ} {k k₁ k₂ : Fin n}

/-- Every positive-definite `m × m` real matrix with `0 < m` has strictly positive trace. -/
theorem pos_trace_of_posDef (hm : 0 < m) (hΓξ : Γξ.PosDef) : 0 < Γξ.trace := by
  rw [Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let e : Fin m → ℝ := Pi.single i (1 : ℝ)
  have he : e ≠ 0 := fun h ↦ one_ne_zero
    (by simpa only [e, Pi.single_eq_same, Pi.zero_apply] using congrFun h i)
  have hpos : 0 < star e ⬝ᵥ (Γξ *ᵥ e) := hΓξ.dotProduct_mulVec_pos he
  have heval : star e ⬝ᵥ (Γξ *ᵥ e) = Γξ.diag i := by
    simp only [e, star_trivial, Matrix.mulVec_single_one, dotProduct, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.col_apply,
      Matrix.diag_apply]
  rwa [heval] at hpos

/-- Location variance `θ_k` (`\label{eq:varianceWithRespectToSNR}`, line 592). -/
def snrLocationVariance (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  (snr - 1) * Γξ.trace / ((q : ℝ) * frobNormSq (leadFieldBlock L k))

theorem snrLocationVariance_def (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrLocationVariance L Γξ snr q k =
      (snr - 1) * Γξ.trace / ((q : ℝ) * frobNormSq (leadFieldBlock L k)) := rfl

/-- Strict positivity of `snrLocationVariance`. -/
theorem snrLocationVariance_pos (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) : 0 < snrLocationVariance L Γξ snr q k := by
  rw [snrLocationVariance_def]
  have htr := pos_trace_of_posDef hm hΓξ
  have hf : 0 < frobNormSq (leadFieldBlock L k) := (frobNormSq_pos_iff _).mpr hLk
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsnr1 : 0 < snr - 1 := sub_pos.mpr hsnr
  positivity

/-- Equalized scalp signal contribution `θ_k * ‖L_k‖_F² = (snr - 1) * trace(Γ_ξ) / q` (line 592). -/
theorem snrLocationVariance_mul_frobNormSq (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ)
    (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    snrLocationVariance L Γξ snr q k * frobNormSq (leadFieldBlock L k) =
      (snr - 1) * Γξ.trace / (q : ℝ) := by
  rw [snrLocationVariance_def]
  field_simp [(Nat.cast_pos.mpr hq).ne', ((frobNormSq_pos_iff _).mpr hLk).ne']

/-- Exact `q`-active-source SNR calibration. -/
theorem eegModelSNR_blockDiagMatrix_snrLocationVariance (snr : ℝ) {S : Finset (Fin n)}
    (hS : S.card = q) (hq : 0 < q) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hLk : ∀ k ∈ S, leadFieldBlock L k ≠ 0) :
    eegModelSNR L
      (blockDiagMatrix d (fun k ↦ if k ∈ S then snrLocationVariance L Γξ snr q k else 0))
      Γξ = snr := by
  rw [eegModelSNR_blockDiagMatrix]
  have hsum : (∑ k : Fin n, (if k ∈ S then snrLocationVariance L Γξ snr q k else 0) *
      frobNormSq (leadFieldBlock L k)) =
      ∑ k ∈ S, snrLocationVariance L Γξ snr q k * frobNormSq (leadFieldBlock L k) := by
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hconst : (∑ k ∈ S, snrLocationVariance L Γξ snr q k * frobNormSq (leadFieldBlock L k)) =
      (snr - 1) * Γξ.trace := by
    rw [Finset.sum_congr rfl fun k hk ↦ snrLocationVariance_mul_frobNormSq Γξ snr hq (hLk k hk),
      Finset.sum_const, nsmul_eq_mul, hS, mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne']
  rw [hsum, hconst, mul_div_cancel_right₀ _ (pos_trace_of_posDef hm hΓξ).ne', sub_add_cancel]

/-- Strict depth-attenuation monotonicity of `snrLocationVariance`: `θ_{k₁} < θ_{k₂}`. -/
theorem snrLocationVariance_lt_of_frobNormSq_lt (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hpos : 0 < frobNormSq (leadFieldBlock L k₂))
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrLocationVariance L Γξ snr q k₁ < snrLocationVariance L Γξ snr q k₂ := by
  rw [snrLocationVariance_def, snrLocationVariance_def]
  have hnum := mul_pos (sub_pos.mpr hsnr) (pos_trace_of_posDef hm hΓξ)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  exact div_lt_div_of_pos_left hnum (mul_pos hqR hpos) (mul_lt_mul_of_pos_left hlt hqR)

private lemma snrExcessEnergy_pos (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) :
    0 < (snr - 1) * Γξ.trace :=
  mul_pos (sub_pos.mpr hsnr) (pos_trace_of_posDef hm hΓξ)

private lemma sqrt_mul_snrRatio_pos {c : ℝ} (hc : 0 < c) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    0 < Real.sqrt (c * ((q : ℝ) * frobNormSq (leadFieldBlock L k) / ((snr - 1) * Γξ.trace))) :=
  Real.sqrt_pos.mpr (mul_pos hc (div_pos
    (mul_pos (Nat.cast_pos.mpr hq) ((frobNormSq_pos_iff _).mpr hLk))
    (snrExcessEnergy_pos hm hΓξ hsnr)))

private lemma sqrt_mul_snrRatio_lt {c : ℝ} (hc : 0 < c) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    Real.sqrt (c * ((q : ℝ) * frobNormSq (leadFieldBlock L k₂) / ((snr - 1) * Γξ.trace))) <
      Real.sqrt (c * ((q : ℝ) * frobNormSq (leadFieldBlock L k₁) / ((snr - 1) * Γξ.trace))) := by
  have hden := snrExcessEnergy_pos hm hΓξ hsnr
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine Real.sqrt_lt_sqrt
    (mul_nonneg hc.le (div_nonneg (mul_nonneg hqR.le (frobNormSq_nonneg _)) hden.le))
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hqR) hden) hc)

private lemma div_sq_sqrt_mul_snrRatio {c : ℝ} (hc : 0 < c) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    c / (Real.sqrt (c * ((q : ℝ) * frobNormSq (leadFieldBlock L k) /
      ((snr - 1) * Γξ.trace)))) ^ 2 = snrLocationVariance L Γξ snr q k := by
  have hden := snrExcessEnergy_pos hm hΓξ hsnr
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hf : 0 < frobNormSq (leadFieldBlock L k) := (frobNormSq_pos_iff _).mpr hLk
  rw [Real.sq_sqrt (mul_pos hc (div_pos (mul_pos hqR hf) hden)).le, snrLocationVariance_def]
  field_simp [hc.ne', hden.ne', hqR.ne', hf.ne']

private lemma sqrt_lomaxRatio_pos {b αbar : ℝ} (hb : 0 < b) (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    0 < Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace /
      (b * (q : ℝ) * frobNormSq (leadFieldBlock L k))) := by
  apply Real.sqrt_pos.mpr
  have hα1 : 0 < αbar - 1 := by linarith
  have hα2 : 0 < αbar - 2 := by linarith
  have htr := pos_trace_of_posDef hm hΓξ
  have hsnr1 : 0 < snr - 1 := sub_pos.mpr hsnr
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hf : 0 < frobNormSq (leadFieldBlock L k) := (frobNormSq_pos_iff _).mpr hLk
  positivity

private lemma sqrt_lomaxRatio_lt {b αbar : ℝ} (hb : 0 < b) (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace /
        (b * (q : ℝ) * frobNormSq (leadFieldBlock L k₁))) <
      Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace /
        (b * (q : ℝ) * frobNormSq (leadFieldBlock L k₂))) := by
  have hnum : 0 < (αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hsnr))
      (pos_trace_of_posDef hm hΓξ)
  have hbq : 0 < b * (q : ℝ) := mul_pos hb (Nat.cast_pos.mpr hq)
  have hf₂ : 0 < frobNormSq (leadFieldBlock L k₂) := (frobNormSq_pos_iff _).mpr hLk₂
  exact Real.sqrt_lt_sqrt (div_pos hnum (mul_pos hbq (lt_trans hf₂ hlt))).le
    (div_lt_div_of_pos_left hnum (mul_pos hbq hf₂) (mul_lt_mul_of_pos_left hlt hbq))

private lemma mul_sq_sqrt_lomaxRatio_div {b αbar : ℝ} (hb : 0 < b) (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    b * (Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace /
      (b * (q : ℝ) * frobNormSq (leadFieldBlock L k)))) ^ 2 /
      ((αbar - 1) * (αbar - 2)) = snrLocationVariance L Γξ snr q k := by
  have hrad := (Real.sqrt_pos.mp (sqrt_lomaxRatio_pos hb hα hm hΓξ hsnr hq hLk)).le
  rw [Real.sq_sqrt hrad, snrLocationVariance_def]
  field_simp [hb.ne', (by linarith : αbar - 1 ≠ 0), (by linarith : αbar - 2 ≠ 0),
    (Nat.cast_pos.mpr hq).ne', ((frobNormSq_pos_iff _).mpr hLk).ne']

private lemma integral_mul_multivariateGaussianPDFReal_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * multivariateGaussianPDFReal 0 S x = S i j := by
  have hmeas : AEMeasurable (multivariateGaussianPDFReal 0 S) volume :=
    (measurable_multivariateGaussianPDFReal 0 S).aemeasurable
  have hnn : 0 ≤ᵐ[volume] multivariateGaussianPDFReal 0 S :=
    ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 S)
  have hcov : TauCeti.covMatrix (multivariateGaussian 0 S) i j = S i j := by
    rw [covMatrix_multivariateGaussian 0 hS.posSemidef]
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance,
    integral_eval_multivariateGaussian 0 S i, integral_eval_multivariateGaussian 0 S j] at hcov
  simp only [PiLp.zero_apply, sub_zero] at hcov
  rw [multivariateGaussian_eq_withDensity hS 0, multivariateGaussianPDF_def 0 S,
    TauCeti.Probability.integral_withDensity_ofReal hmeas hnn] at hcov
  simpa only [smul_eq_mul, mul_comm (multivariateGaussianPDFReal 0 S _)] using hcov

/-- Row 1 of Table 1 (`wG`, lines 604, 718): `q * ‖L_k‖_F² / (2 * (snr - 1) * trace(Γ_ξ))`. -/
def snrWeightGaussian (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  (q : ℝ) * frobNormSq (leadFieldBlock L k) / (2 * (snr - 1) * Γξ.trace)

theorem snrWeightGaussian_def (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrWeightGaussian L Γξ snr q k =
      (q : ℝ) * frobNormSq (leadFieldBlock L k) / (2 * (snr - 1) * Γξ.trace) := rfl

/-- Strict positivity of `snrWeightGaussian`. -/
theorem snrWeightGaussian_pos (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) : 0 < snrWeightGaussian L Γξ snr q k := by
  rw [snrWeightGaussian_def]
  have htr := pos_trace_of_posDef hm hΓξ
  have hsnr1 : 0 < snr - 1 := sub_pos.mpr hsnr
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hf : 0 < frobNormSq (leadFieldBlock L k) := (frobNormSq_pos_iff _).mpr hLk
  positivity

/-- Exact variance inversion `1 / (2 * w_k) = θ_k` (line 603). -/
theorem one_div_two_mul_snrWeightGaussian (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    1 / (2 * snrWeightGaussian L Γξ snr q k) = snrLocationVariance L Γξ snr q k := by
  rw [snrWeightGaussian_def, snrLocationVariance_def,
    show 2 * (snr - 1) * Γξ.trace = 2 * ((snr - 1) * Γξ.trace) by ring,
    ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, one_div_div]

/-- Strict depth-attenuation monotonicity for `wG`: `w_{k₂} < w_{k₁}`. -/
theorem snrWeightGaussian_lt_of_frobNormSq_lt (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrWeightGaussian L Γξ snr q k₂ < snrWeightGaussian L Γξ snr q k₁ := by
  rw [snrWeightGaussian_def, snrWeightGaussian_def]
  have hden : 0 < 2 * (snr - 1) * Γξ.trace := by linarith [snrExcessEnergy_pos hm hΓξ hsnr]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hq)) hden

/-- Exact Lebesgue second-moment covariance match for Row 1 (`wG`, lines 603--604). -/
theorem integral_mul_multivariateGaussianPDFReal_snrWeightGaussian (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * multivariateGaussianPDFReal 0
        ((1 / (2 * snrWeightGaussian L Γξ snr q k)) • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  have hw : 0 < 1 / (2 * snrWeightGaussian L Γξ snr q k) :=
    div_pos one_pos (mul_pos two_pos (snrWeightGaussian_pos hm hΓξ hsnr hq hLk))
  rw [integral_mul_multivariateGaussianPDFReal_zero (Matrix.PosDef.one.smul hw) i j,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_div_two_mul_snrWeightGaussian]
  split_ifs <;> ring

/-- Row 2 of Table 1 (`wL`, lines 613, 723): `√(2 * (q * ‖L_k‖_F² / ((snr - 1) * trace(Γ_ξ))))`. -/
def snrWeightLaplace (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  Real.sqrt (2 * ((q : ℝ) * frobNormSq (leadFieldBlock L k) / ((snr - 1) * Γξ.trace)))

theorem snrWeightLaplace_def (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrWeightLaplace L Γξ snr q k =
      Real.sqrt (2 * ((q : ℝ) * frobNormSq (leadFieldBlock L k) / ((snr - 1) * Γξ.trace))) := rfl

/-- Strict positivity of `snrWeightLaplace`. -/
theorem snrWeightLaplace_pos (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) : 0 < snrWeightLaplace L Γξ snr q k :=
  sqrt_mul_snrRatio_pos two_pos hm hΓξ hsnr hq hLk

/-- Exact variance relation `2 / w_k² = θ_k` (line 612). -/
theorem two_div_snrWeightLaplace_sq (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) :
    2 / (snrWeightLaplace L Γξ snr q k) ^ 2 = snrLocationVariance L Γξ snr q k :=
  div_sq_sqrt_mul_snrRatio two_pos hm hΓξ hsnr hq hLk

/-- Strict depth-attenuation monotonicity for `wL`: `w_{k₂} < w_{k₁}`. -/
theorem snrWeightLaplace_lt_of_frobNormSq_lt (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrWeightLaplace L Γξ snr q k₂ < snrWeightLaplace L Γξ snr q k₁ :=
  sqrt_mul_snrRatio_lt two_pos hm hΓξ hsnr hq hlt

/-- Exact Lebesgue second-moment covariance match for Row 2 (`wL`, lines 612--613). -/
theorem integral_mul_blockLaplacePDF_snrWeightLaplace (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j *
        blockLaplacePDF d (snrWeightLaplace L Γξ snr q k) x =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  rw [integral_mul_blockLaplacePDF (snrWeightLaplace_pos hm hΓξ hsnr hq hLk) i j,
    two_div_snrWeightLaplace_sq hm hΓξ hsnr hq hLk]

/-- Row 3 of Table 1 (`wGL`, lines 621, 728): `√((d + 1) * q * ‖L_k‖_F² / ((snr - 1) * trace))`. -/
def snrWeightGroupLaplace (d : ℕ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  Real.sqrt (((d : ℝ) + 1) * ((q : ℝ) * frobNormSq (leadFieldBlock L k) / ((snr - 1) * Γξ.trace)))

theorem snrWeightGroupLaplace_def (d : ℕ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrWeightGroupLaplace d L Γξ snr q k = Real.sqrt (((d : ℝ) + 1) *
      ((q : ℝ) * frobNormSq (leadFieldBlock L k) / ((snr - 1) * Γξ.trace))) := rfl

/-- Strict positivity of `snrWeightGroupLaplace`. -/
theorem snrWeightGroupLaplace_pos (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) : 0 < snrWeightGroupLaplace d L Γξ snr q k :=
  sqrt_mul_snrRatio_pos (by positivity) hm hΓξ hsnr hq hLk

/-- Exact variance relation `(d + 1) / w_k² = θ_k` (line 621). -/
theorem add_one_div_snrWeightGroupLaplace_sq (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    ((d : ℝ) + 1) / (snrWeightGroupLaplace d L Γξ snr q k) ^ 2 =
      snrLocationVariance L Γξ snr q k :=
  div_sq_sqrt_mul_snrRatio (by positivity) hm hΓξ hsnr hq hLk

/-- Strict depth-attenuation monotonicity for `wGL`: `w_{k₂} < w_{k₁}`. -/
theorem snrWeightGroupLaplace_lt_of_frobNormSq_lt (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrWeightGroupLaplace d L Γξ snr q k₂ < snrWeightGroupLaplace d L Γξ snr q k₁ :=
  sqrt_mul_snrRatio_lt (by positivity) hm hΓξ hsnr hq hlt

/-- Exact Lebesgue second-moment covariance match for Row 3 (`wGL`, lines 621 and 728). -/
theorem integral_mul_groupLaplacePDF_snrWeightGroupLaplace (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j *
        groupLaplacePDF d (snrWeightGroupLaplace d L Γξ snr q k) x =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  rw [integral_mul_groupLaplacePDF (snrWeightGroupLaplace_pos hm hΓξ hsnr hq hLk) i j,
    add_one_div_snrWeightGroupLaplace_sq hm hΓξ hsnr hq hLk]

/-- Row 4 of Table 1 (`wCG`, lines 635, 734 repaired): `β_k = (Γ(ᾱ) / Γ(ᾱ + s⁻¹)) * θ_k`. -/
def snrScaleGenGamma (αbar s : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  (Real.Gamma αbar / Real.Gamma (αbar + s⁻¹)) * snrLocationVariance L Γξ snr q k

theorem snrScaleGenGamma_def (αbar s : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleGenGamma αbar s L Γξ snr q k =
      (Real.Gamma αbar / Real.Gamma (αbar + s⁻¹)) * snrLocationVariance L Γξ snr q k := rfl

/-- Strict positivity of `snrScaleGenGamma` for `0 < ᾱ` and `0 < ᾱ + s⁻¹`. -/
theorem snrScaleGenGamma_pos {αbar s : ℝ} (hα : 0 < αbar) (hsum : 0 < αbar + s⁻¹)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) : 0 < snrScaleGenGamma αbar s L Γξ snr q k :=
  mul_pos (div_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hsum))
    (snrLocationVariance_pos hm hΓξ hsnr hq hLk)

/-- Strict depth-attenuation monotonicity for `snrScaleGenGamma`: `β_{k₁} < β_{k₂}`. -/
theorem snrScaleGenGamma_lt_of_frobNormSq_lt {αbar s : ℝ} (hα : 0 < αbar) (hsum : 0 < αbar + s⁻¹)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrScaleGenGamma αbar s L Γξ snr q k₁ < snrScaleGenGamma αbar s L Γξ snr q k₂ :=
  mul_lt_mul_of_pos_left
    (snrLocationVariance_lt_of_frobNormSq_lt hm hΓξ hsnr hq ((frobNormSq_pos_iff _).mpr hLk₂) hlt)
    (div_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hsum))

/-- Exact Generalized Gamma hyperprior mean recovery (`wCG`, lines 632--636 repaired):
`∫ γ, γ * generalizedGammaPDFReal ᾱ s (snrScaleGenGamma ᾱ s L Γ_ξ snr q k) γ = θ_k`. -/
theorem integral_id_mul_generalizedGammaPDFReal_snrScaleGenGamma {αbar s : ℝ}
    (hα : 0 < αbar) (hs : s ≠ 0) (hsum : 0 < αbar + s⁻¹) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    ∫ γ : ℝ, γ * generalizedGammaPDFReal αbar s (snrScaleGenGamma αbar s L Γξ snr q k) γ =
      snrLocationVariance L Γξ snr q k := by
  have hβ := snrScaleGenGamma_pos hα hsum hm hΓξ hsnr hq hLk
  have hg1 : Real.Gamma αbar ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hg2 : Real.Gamma (αbar + s⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
  rw [integral_id_mul_generalizedGammaPDFReal hα hs hβ hsum, snrScaleGenGamma_def]
  calc (Real.Gamma αbar / Real.Gamma (αbar + s⁻¹) * snrLocationVariance L Γξ snr q k) *
        Real.Gamma (αbar + s⁻¹) / Real.Gamma αbar
      = snrLocationVariance L Γξ snr q k *
          (Real.Gamma αbar / Real.Gamma (αbar + s⁻¹) * Real.Gamma (αbar + s⁻¹)) /
          Real.Gamma αbar := by ring
    _ = snrLocationVariance L Γξ snr q k := by
        rw [div_mul_cancel₀ _ hg2, mul_div_cancel_right₀ _ hg1]

/-- Literal formula in line 635 and Table 1 line 734: `(Γ(ᾱ / s) / Γ((ᾱ + 1) / s)) * θ_k`. -/
def snrScaleGenGammaPaperLine734 (αbar s : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  (Real.Gamma (αbar / s) / Real.Gamma ((αbar + 1) / s)) * snrLocationVariance L Γξ snr q k

theorem snrScaleGenGammaPaperLine734_def (αbar s : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleGenGammaPaperLine734 αbar s L Γξ snr q k =
      (Real.Gamma (αbar / s) / Real.Gamma ((αbar + 1) / s)) *
        snrLocationVariance L Γξ snr q k := rfl

/-- Discrepancy for line 635 and Table 1 line 734: at `ᾱ = 2, s = 2`, hyperprior mean is
`(3 / 2) * θ_k ≠ θ_k`. -/
theorem snrScaleGenGammaPaperLine734_discrepancy (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    ∫ γ : ℝ, γ * generalizedGammaPDFReal 2 2 (snrScaleGenGammaPaperLine734 2 2 L Γξ snr q k) γ =
        (3 / 2) * snrLocationVariance L Γξ snr q k ∧
      (3 / 2) * snrLocationVariance L Γξ snr q k ≠ snrLocationVariance L Γξ snr q k := by
  have hθ := snrLocationVariance_pos hm hΓξ hsnr hq hLk
  have hG15 : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hG25 : Real.Gamma ((2 : ℝ) + (2 : ℝ)⁻¹) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show (2 : ℝ) + (2 : ℝ)⁻¹ = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hβ_eq : snrScaleGenGammaPaperLine734 2 2 L Γξ snr q k =
      (2 / Real.sqrt Real.pi) * snrLocationVariance L Γξ snr q k := by
    rw [snrScaleGenGammaPaperLine734_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, hG15]
    field_simp [hsqrt_pi.ne']
  have hβ_pos : 0 < snrScaleGenGammaPaperLine734 2 2 L Γξ snr q k := by rw [hβ_eq]; positivity
  refine ⟨?_, by linarith⟩
  rw [integral_id_mul_generalizedGammaPDFReal two_pos two_ne_zero hβ_pos (by norm_num),
    hβ_eq, hG25, Real.Gamma_two]
  field_simp [hsqrt_pi.ne']; ring

/-- Row 5 of Table 1 (Student-$t$, `s = -1`, `ᾱ > 1`, lines 648, 739): `β_k = (ᾱ - 1) * θ_k`. -/
def snrScaleStudentT (αbar : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  (αbar - 1) * snrLocationVariance L Γξ snr q k

theorem snrScaleStudentT_def (αbar : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleStudentT αbar L Γξ snr q k = (αbar - 1) * snrLocationVariance L Γξ snr q k := rfl

/-- Strict positivity of `snrScaleStudentT` for `1 < ᾱ`. -/
theorem snrScaleStudentT_pos {αbar : ℝ} (hα : 1 < αbar) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    0 < snrScaleStudentT αbar L Γξ snr q k :=
  mul_pos (sub_pos.mpr hα) (snrLocationVariance_pos hm hΓξ hsnr hq hLk)

/-- Exact specialization `snrScaleStudentT ᾱ = snrScaleGenGamma ᾱ (-1)` for `1 < ᾱ`. -/
theorem snrScaleStudentT_eq_snrScaleGenGamma_neg_one {αbar : ℝ} (hα : 1 < αbar)
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleStudentT αbar L Γξ snr q k = snrScaleGenGamma αbar (-1) L Γξ snr q k := by
  rw [snrScaleStudentT_def, snrScaleGenGamma_def, show αbar + (-1 : ℝ)⁻¹ = αbar - 1 by ring]
  have hα1 : 0 < αbar - 1 := sub_pos.mpr hα
  have hG : Real.Gamma αbar = (αbar - 1) * Real.Gamma (αbar - 1) := by
    simpa using Real.Gamma_add_one hα1.ne'
  rw [hG, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hα1).ne']

/-- Strict depth-attenuation monotonicity for `snrScaleStudentT`: `β_{k₁} < β_{k₂}`. -/
theorem snrScaleStudentT_lt_of_frobNormSq_lt {αbar : ℝ} (hα : 1 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrScaleStudentT αbar L Γξ snr q k₁ < snrScaleStudentT αbar L Γξ snr q k₂ := by
  rw [snrScaleStudentT_eq_snrScaleGenGamma_neg_one hα,
    snrScaleStudentT_eq_snrScaleGenGamma_neg_one hα]
  exact snrScaleGenGamma_lt_of_frobNormSq_lt (lt_trans zero_lt_one hα) (by linarith)
    hm hΓξ hsnr hq hLk₂ hlt

/-- Exact Lebesgue second-moment covariance match for Row 5 (Student-$t$, lines 641--648). -/
theorem integral_mul_multivariateTPDFReal_snrScaleStudentT {αbar : ℝ} (hα : 1 < αbar)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * multivariateTPDFReal 0
        ((snrScaleStudentT αbar L Γξ snr q k / αbar) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (2 * αbar) x =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  rw [integral_mul_multivariateTPDFReal_smul_one hα
      (snrScaleStudentT_pos hα hm hΓξ hsnr hq hLk) i j,
    snrScaleStudentT_def, mul_div_cancel_left₀ _ (sub_pos.mpr hα).ne']

/-- Row 6 of Table 1 repaired (Group Laplace via `wCG`, lines 651, 742; `d + 1` vs `d + 2`). -/
def snrScaleGroupLaplaceCG (d : ℕ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  2 / (((d : ℝ) + 1) * (q : ℝ)) * ((snr - 1) * Γξ.trace / frobNormSq (leadFieldBlock L k))

theorem snrScaleGroupLaplaceCG_def (d : ℕ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleGroupLaplaceCG d L Γξ snr q k = 2 / (((d : ℝ) + 1) * (q : ℝ)) *
      ((snr - 1) * Γξ.trace / frobNormSq (leadFieldBlock L k)) := rfl

/-- Exact specialization `snrScaleGroupLaplaceCG d = snrScaleGenGamma ((d + 1) / 2) 1`. -/
theorem snrScaleGroupLaplaceCG_eq_snrScaleGenGamma (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleGroupLaplaceCG d L Γξ snr q k =
      snrScaleGenGamma (((d : ℝ) + 1) / 2) 1 L Γξ snr q k := by
  have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hG := Real.Gamma_add_one hα.ne'
  have hGne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [snrScaleGroupLaplaceCG_def, snrScaleGenGamma_def, snrLocationVariance_def, inv_one, hG]
  have hratio : Real.Gamma (((d : ℝ) + 1) / 2) /
      ((((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) = 2 / ((d : ℝ) + 1) := by
    field_simp [hGne]
  rw [hratio, div_mul_div_comm, div_mul_div_comm, mul_assoc]

/-- Strict positivity of `snrScaleGroupLaplaceCG`. -/
theorem snrScaleGroupLaplaceCG_pos (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) : 0 < snrScaleGroupLaplaceCG d L Γξ snr q k := by
  rw [snrScaleGroupLaplaceCG_eq_snrScaleGenGamma]
  exact snrScaleGenGamma_pos (by positivity) (by positivity) hm hΓξ hsnr hq hLk

/-- Exact link to Table 1 Row 3 (`β_k = 2 / w_k²`, lines 651 and 742). -/
theorem snrScaleGroupLaplaceCG_eq_two_div_sq (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    snrScaleGroupLaplaceCG d L Γξ snr q k = 2 / (snrWeightGroupLaplace d L Γξ snr q k) ^ 2 := by
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hw2 := pow_ne_zero 2 (snrWeightGroupLaplace_pos hm hΓξ hsnr hq hLk).ne'
  have hθ := add_one_div_snrWeightGroupLaplace_sq (d := d) hm hΓξ hsnr hq hLk
  rw [snrScaleGroupLaplaceCG_def,
    show 2 / (((d : ℝ) + 1) * (q : ℝ)) * ((snr - 1) * Γξ.trace / frobNormSq (leadFieldBlock L k)) =
      (2 / ((d : ℝ) + 1)) * snrLocationVariance L Γξ snr q k by
      rw [snrLocationVariance_def, div_mul_div_comm, div_mul_div_comm, mul_assoc], ← hθ]
  field_simp [hd1, hw2]

/-- Strict depth-attenuation monotonicity for `snrScaleGroupLaplaceCG`: `β_{k₁} < β_{k₂}`. -/
theorem snrScaleGroupLaplaceCG_lt_of_frobNormSq_lt (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrScaleGroupLaplaceCG d L Γξ snr q k₁ < snrScaleGroupLaplaceCG d L Γξ snr q k₂ := by
  rw [snrScaleGroupLaplaceCG_eq_snrScaleGenGamma, snrScaleGroupLaplaceCG_eq_snrScaleGenGamma]
  exact snrScaleGenGamma_lt_of_frobNormSq_lt (by positivity) (by positivity) hm hΓξ hsnr hq hLk₂ hlt

/-- Exact marginal Group Laplace covariance match for Row 6 via the `s = 1`, `α = (d + 1) / 2`
Conditionally Gaussian scale mixture with `snrScaleGroupLaplaceCG`. -/
theorem integral_mul_groupLaplacePDF_via_snrScaleGroupLaplaceCG (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j *
        (∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
          generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1
            (snrScaleGroupLaplaceCG d L Γξ snr q k) γ) =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
          generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1
            (snrScaleGroupLaplaceCG d L Γξ snr q k) γ =
        groupLaplacePDF d (snrWeightGroupLaplace d L Γξ snr q k) x := fun x ↦ by
    rw [snrScaleGroupLaplaceCG_eq_two_div_sq hm hΓξ hsnr hq hLk]
    exact integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_groupLaplace d
      (snrWeightGroupLaplace_pos hm hΓξ hsnr hq hLk) x
  simp_rw [hmarg]
  exact integral_mul_groupLaplacePDF_snrWeightGroupLaplace hm hΓξ hsnr hq hLk i j

/-- Literal formula printed in line 653 and Table 1 line 744 with `(d + 2) * q` denominator. -/
def snrScaleGroupLaplacePaperLine653 (d : ℕ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  2 / (((d : ℝ) + 2) * (q : ℝ)) * ((snr - 1) * Γξ.trace / frobNormSq (leadFieldBlock L k))

theorem snrScaleGroupLaplacePaperLine653_def (d : ℕ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrScaleGroupLaplacePaperLine653 d L Γξ snr q k = 2 / (((d : ℝ) + 2) * (q : ℝ)) *
      ((snr - 1) * Γξ.trace / frobNormSq (leadFieldBlock L k)) := rfl

/-- Discrepancy for line 653 / Table 1 line 744: induces variance `((d + 1) / (d + 2)) * θ_k`. -/
theorem snrScaleGroupLaplacePaperLine653_variance_ne (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    let βpaper := snrScaleGroupLaplacePaperLine653 d L Γξ snr q k
    (∫ γ : ℝ, γ * generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 βpaper γ =
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) * snrLocationVariance L Γξ snr q k) ∧
      (βpaper * (((d : ℝ) + 1) / 2) =
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) * snrLocationVariance L Γξ snr q k) ∧
      (((d : ℝ) + 1) / ((d : ℝ) + 2)) * snrLocationVariance L Γξ snr q k ≠
        snrLocationVariance L Γξ snr q k := by
  intro βpaper
  have hθ := snrLocationVariance_pos hm hΓξ hsnr hq hLk
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have halg : βpaper * (((d : ℝ) + 1) / 2) =
      (((d : ℝ) + 1) / ((d : ℝ) + 2)) * snrLocationVariance L Γξ snr q k := by
    dsimp only [βpaper]
    rw [snrScaleGroupLaplacePaperLine653_def, snrLocationVariance_def, div_mul_div_comm]
    field_simp [hd2.ne']
  have hβ_pos : 0 < βpaper := by
    have := mul_pos (div_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1) hd2) hθ
    nlinarith
  have hmean : ∫ γ : ℝ, γ * generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 βpaper γ =
      βpaper * (((d : ℝ) + 1) / 2) := by
    rw [integral_id_mul_generalizedGammaPDFReal hα one_ne_zero hβ_pos (by positivity), inv_one,
      Real.Gamma_add_one hα.ne']
    field_simp [(Real.Gamma_pos_of_pos hα).ne']
  have hlt_r : ((d : ℝ) + 1) / ((d : ℝ) + 2) < 1 := (div_lt_one hd2).mpr (by linarith)
  exact ⟨hmean.trans halg, halg, (mul_lt_of_lt_one_left hθ hlt_r).ne⟩

/-- Induced SNR mismatch of line 653 / Table 1 line 744: on any `q`-element active dipole set `S`,
the literal `d + 2` hyperparameter yields model SNR `1 + ((d + 1) / (d + 2)) * (snr - 1) ≠ snr`. -/
theorem eegModelSNR_snrScaleGroupLaplacePaperLine653_ne {S : Finset (Fin n)} (hS : S.card = q)
    (hq : 0 < q) (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr)
    (hLk : ∀ k ∈ S, leadFieldBlock L k ≠ 0) :
    let θpaper : Fin n → ℝ := fun k ↦
      if k ∈ S then snrScaleGroupLaplacePaperLine653 d L Γξ snr q k * (((d : ℝ) + 1) / 2) else 0
    eegModelSNR L (blockDiagMatrix d θpaper) Γξ =
        1 + (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (snr - 1) ∧
      eegModelSNR L (blockDiagMatrix d θpaper) Γξ ≠ snr := by
  intro θpaper
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hcal := eegModelSNR_blockDiagMatrix_snrLocationVariance (d := d) snr hS hq hm hΓξ hLk
  rw [eegModelSNR_blockDiagMatrix] at hcal ⊢
  have hsum_true : (∑ k : Fin n, (if k ∈ S then snrLocationVariance L Γξ snr q k else 0) *
      frobNormSq (leadFieldBlock L k)) / Γξ.trace = snr - 1 := by linarith
  have hpt : ∀ k : Fin n, θpaper k * frobNormSq (leadFieldBlock L k) =
      (((d : ℝ) + 1) / ((d : ℝ) + 2)) * ((if k ∈ S then snrLocationVariance L Γξ snr q k else 0) *
        frobNormSq (leadFieldBlock L k)) := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [θpaper, hk, ↓reduceIte]
      rw [(snrScaleGroupLaplacePaperLine653_variance_ne hm hΓξ hsnr hq (hLk k hk)).2.1, mul_assoc]
    · simp only [θpaper, hk, ↓reduceIte, zero_mul, mul_zero]
  simp_rw [hpt, ← Finset.mul_sum, mul_div_assoc, hsum_true]
  have hval : (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (snr - 1) + 1 =
      1 + (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (snr - 1) := add_comm _ _
  have hlt_r : ((d : ℝ) + 1) / ((d : ℝ) + 2) < 1 := (div_lt_one hd2).mpr (by linarith)
  exact ⟨hval, hval.trans_ne (by linarith [mul_lt_of_lt_one_left (sub_pos.mpr hsnr) hlt_r])⟩

/-- Row 7 of Table 1 (`wCL` Lomax, `ᾱ > 2`, lines 686, 749): Gamma rate parameter `β_k`. -/
def snrRateCondLaplace (αbar : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace /
    (2 * (q : ℝ) * frobNormSq (leadFieldBlock L k)))

theorem snrRateCondLaplace_def (αbar : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrRateCondLaplace αbar L Γξ snr q k = Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) *
      Γξ.trace / (2 * (q : ℝ) * frobNormSq (leadFieldBlock L k))) := rfl

/-- Strict positivity of `snrRateCondLaplace` for `2 < ᾱ`. -/
theorem snrRateCondLaplace_pos {αbar : ℝ} (hα : 2 < αbar) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    0 < snrRateCondLaplace αbar L Γξ snr q k :=
  sqrt_lomaxRatio_pos two_pos hα hm hΓξ hsnr hq hLk

/-- Exact variance relation `2 * β_k² / ((ᾱ - 1) * (ᾱ - 2)) = θ_k` (line 681). -/
theorem two_mul_snrRateCondLaplace_sq_div {αbar : ℝ} (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    2 * (snrRateCondLaplace αbar L Γξ snr q k) ^ 2 / ((αbar - 1) * (αbar - 2)) =
      snrLocationVariance L Γξ snr q k :=
  mul_sq_sqrt_lomaxRatio_div two_pos hα hm hΓξ hsnr hq hLk

/-- Strict depth-attenuation monotonicity for the `wCL` Gamma rate: `β_{k₁} < β_{k₂}`. -/
theorem snrRateCondLaplace_lt_of_frobNormSq_lt {αbar : ℝ} (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrRateCondLaplace αbar L Γξ snr q k₁ < snrRateCondLaplace αbar L Γξ snr q k₂ :=
  sqrt_lomaxRatio_lt two_pos hα hm hΓξ hsnr hq hLk₂ hlt

/-- Initial penalty depth monotonicity for `wCL` (line 797): `c / β_{k₂} < c / β_{k₁}`. -/
theorem div_snrRateCondLaplace_lt_of_frobNormSq_lt {c αbar : ℝ} (hc : 0 < c) (hα : 2 < αbar)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    c / snrRateCondLaplace αbar L Γξ snr q k₂ < c / snrRateCondLaplace αbar L Γξ snr q k₁ := by
  have hLk₁ : leadFieldBlock L k₁ ≠ 0 :=
    (frobNormSq_pos_iff _).mp (lt_trans ((frobNormSq_pos_iff _).mpr hLk₂) hlt)
  exact div_lt_div_of_pos_left hc (snrRateCondLaplace_pos hα hm hΓξ hsnr hq hLk₁)
    (snrRateCondLaplace_lt_of_frobNormSq_lt hα hm hΓξ hsnr hq hLk₂ hlt)

/-- Exact Lebesgue second-moment covariance match for Row 7 (`wCL` / Multivariate Lomax). -/
theorem integral_mul_multivariateLomaxPDF_snrRateCondLaplace {αbar : ℝ} (hα : 2 < αbar)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j *
        multivariateLomaxPDF d αbar (snrRateCondLaplace αbar L Γξ snr q k) x =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  rw [integral_mul_multivariateLomaxPDF hα (snrRateCondLaplace_pos hα hm hΓξ hsnr hq hLk) i j,
    two_mul_snrRateCondLaplace_sq_div hα hm hΓξ hsnr hq hLk]

/-- Row 8 of Table 1 (`wCGL` Group Lomax, `ᾱ > 2`, lines 698, 753): Gamma rate parameter `β_k`. -/
def snrRateCondGroupLaplace (d : ℕ) (αbar : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) : ℝ :=
  Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) * Γξ.trace /
    (((d : ℝ) + 1) * (q : ℝ) * frobNormSq (leadFieldBlock L k)))

theorem snrRateCondGroupLaplace_def (d : ℕ) (αbar : ℝ) (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (snr : ℝ) (q : ℕ) (k : Fin n) :
    snrRateCondGroupLaplace d αbar L Γξ snr q k = Real.sqrt ((αbar - 1) * (αbar - 2) * (snr - 1) *
      Γξ.trace / (((d : ℝ) + 1) * (q : ℝ) * frobNormSq (leadFieldBlock L k))) := rfl

/-- Strict positivity of `snrRateCondGroupLaplace` for `2 < ᾱ`. -/
theorem snrRateCondGroupLaplace_pos {αbar : ℝ} (hα : 2 < αbar) (hm : 0 < m) (hΓξ : Γξ.PosDef)
    (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    0 < snrRateCondGroupLaplace d αbar L Γξ snr q k :=
  sqrt_lomaxRatio_pos (by positivity) hα hm hΓξ hsnr hq hLk

/-- Exact variance relation `(d + 1) * β_k² / ((ᾱ - 1) * (ᾱ - 2)) = θ_k` (line 694). -/
theorem add_one_mul_snrRateCondGroupLaplace_sq_div {αbar : ℝ} (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk : leadFieldBlock L k ≠ 0) :
    ((d : ℝ) + 1) * (snrRateCondGroupLaplace d αbar L Γξ snr q k) ^ 2 /
        ((αbar - 1) * (αbar - 2)) = snrLocationVariance L Γξ snr q k :=
  mul_sq_sqrt_lomaxRatio_div (by positivity) hα hm hΓξ hsnr hq hLk

/-- Strict depth-attenuation monotonicity for the `wCGL` Gamma rate: `β_{k₁} < β_{k₂}`. -/
theorem snrRateCondGroupLaplace_lt_of_frobNormSq_lt {αbar : ℝ} (hα : 2 < αbar) (hm : 0 < m)
    (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    snrRateCondGroupLaplace d αbar L Γξ snr q k₁ <
      snrRateCondGroupLaplace d αbar L Γξ snr q k₂ :=
  sqrt_lomaxRatio_lt (by positivity) hα hm hΓξ hsnr hq hLk₂ hlt

/-- Initial IAS penalty depth-attenuation monotonicity for `wCGL` (line 845):
`(ᾱ + d - 1) / β_{k₂} < (ᾱ + d - 1) / β_{k₁}`. -/
theorem iasInitPenaltyCondGroupLaplace_lt_of_frobNormSq_lt {αbar : ℝ} (hα : 2 < αbar)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q) (hLk₂ : leadFieldBlock L k₂ ≠ 0)
    (hlt : frobNormSq (leadFieldBlock L k₂) < frobNormSq (leadFieldBlock L k₁)) :
    (αbar + (d : ℝ) - 1) / snrRateCondGroupLaplace d αbar L Γξ snr q k₂ <
      (αbar + (d : ℝ) - 1) / snrRateCondGroupLaplace d αbar L Γξ snr q k₁ := by
  have hnum : 0 < αbar + (d : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hLk₁ : leadFieldBlock L k₁ ≠ 0 :=
    (frobNormSq_pos_iff _).mp (lt_trans ((frobNormSq_pos_iff _).mpr hLk₂) hlt)
  exact div_lt_div_of_pos_left hnum (snrRateCondGroupLaplace_pos hα hm hΓξ hsnr hq hLk₁)
    (snrRateCondGroupLaplace_lt_of_frobNormSq_lt hα hm hΓξ hsnr hq hLk₂ hlt)

/-- Exact Lebesgue second-moment covariance match for Row 8 (`wCGL` / Group Lomax). -/
theorem integral_mul_groupLomaxPDF_snrRateCondGroupLaplace {αbar : ℝ} (hα : 2 < αbar)
    (hm : 0 < m) (hΓξ : Γξ.PosDef) (hsnr : 1 < snr) (hq : 0 < q)
    (hLk : leadFieldBlock L k ≠ 0) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j *
        groupLomaxPDF d αbar (snrRateCondGroupLaplace d αbar L Γξ snr q k) x =
      if i = j then snrLocationVariance L Γξ snr q k else 0 := by
  rw [integral_mul_groupLomaxPDF hα (snrRateCondGroupLaplace_pos hα hm hΓξ hsnr hq hLk) i j,
    add_one_mul_snrRateCondGroupLaplace_sq_div hα hm hΓξ hsnr hq hLk]

end SensitivityCalibration

section BenchmarkWitness

/-- 3D (`d = 3`) two-dipole (`n = 2`) two-sensor (`m = 2`) EEG sensitivity weighting benchmark
exhibiting exact single-source SNR calibration with `θ_0 < θ_1`, `w_1 < w_0`, and `β_0 < β_1`. -/
theorem exists_threeDim_twoDipole_sensitivityWeighting_witness :
    ∃ (L : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ) (Γξ : Matrix (Fin 2) (Fin 2) ℝ),
      Γξ.PosDef ∧ 0 < frobNormSq (leadFieldBlock L 1) ∧
        frobNormSq (leadFieldBlock L 1) < frobNormSq (leadFieldBlock L 0) ∧
        eegModelSNR L (blockDiagMatrix 3
          (fun k ↦ if k ∈ ({1} : Finset (Fin 2)) then snrLocationVariance L Γξ 5 1 k else 0))
          Γξ = 5 ∧
        snrLocationVariance L Γξ 5 1 0 < snrLocationVariance L Γξ 5 1 1 ∧
        snrWeightGroupLaplace 3 L Γξ 5 1 1 < snrWeightGroupLaplace 3 L Γξ 5 1 0 ∧
        snrRateCondGroupLaplace 3 3 L Γξ 5 1 0 < snrRateCondGroupLaplace 3 3 L Γξ 5 1 1 := by
  let L : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ := Matrix.of fun _ p ↦ if p.1 = 0 then 2 else 1
  have hf1 : frobNormSq (leadFieldBlock L 1) = 6 := by
    rw [frobNormSq_def]
    simp only [L, leadFieldBlock_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num
  have hf0 : frobNormSq (leadFieldBlock L 0) = 24 := by
    rw [frobNormSq_def]
    simp only [L, leadFieldBlock_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte]; norm_num
  have hpos1 : 0 < frobNormSq (leadFieldBlock L 1) := by rw [hf1]; norm_num
  have hlt : frobNormSq (leadFieldBlock L 1) < frobNormSq (leadFieldBlock L 0) := by
    rw [hf1, hf0]; norm_num
  have hL1 : leadFieldBlock L 1 ≠ 0 := (frobNormSq_pos_iff _).mp hpos1
  exact ⟨L, 1, Matrix.PosDef.one, hpos1, hlt,
    eegModelSNR_blockDiagMatrix_snrLocationVariance 5 (Finset.card_singleton 1) Nat.one_pos
      two_pos Matrix.PosDef.one (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hL1),
    snrLocationVariance_lt_of_frobNormSq_lt two_pos Matrix.PosDef.one (by norm_num)
      Nat.one_pos hpos1 hlt,
    snrWeightGroupLaplace_lt_of_frobNormSq_lt two_pos Matrix.PosDef.one (by norm_num)
      Nat.one_pos hlt,
    snrRateCondGroupLaplace_lt_of_frobNormSq_lt (by norm_num) two_pos Matrix.PosDef.one
      (by norm_num) Nat.one_pos hL1 hlt⟩

end BenchmarkWitness

end Papers.arxiv_2604_05913
