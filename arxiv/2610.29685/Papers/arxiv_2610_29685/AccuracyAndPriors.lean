module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2610_29685.BasisAndKernel
public import Papers.arxiv_2610_29685.EmulatorAndTuning

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Prior-Averaged Accuracy Metric, Expectation Bridges, and Product Factorization

Formalization of Sections 3.1–3.2 and Section 3.5 (`smooth_optimize.tex`) of Pratt, Savchuk,
Erdogan, Kataria, Martin, Jahan, and Viens, *Optimally Emulating Smooth Functions for Bayesian
Analyses* (`arXiv:2610.29685`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `priorExpectedWInv`, `priorWLambdaLambda`, `priorWLambdaLambda_pos_of_injective`,
  `hyperparamVarLambda_priorExpectedWInv`, `trace_sq_le_card_mul_trace_mul_sq` — unconstrained
  expected hyperparameter Hessian, closed-form `(1, 1)` inverse `W_{ΛΛ}`, and positivity for
  `M ≥ 2` distinct training points.
* `integral_quadForm_multivariateGaussian`, `integral_negHessianLogZ_eq_priorExpectedWInv`,
  `integral_sq_dEmulatorMeanDLambda_eq_expectedPriorVarQuad`,
  `integral_totalEmulatorVar_div_eq_accuracyMetricIntegrand` — exact unconstrained Gaussian
  expectation bridges (`y ~ N(0, σ_A^2 B)`) connecting Section 2 emulator quantities to
  Section 3 optimization expressions.
* `priorMatrixI`, `priorMatrixJa`, `priorMatrixJb`, `priorMatrixJ`, `priorMatrixK`,
  `accuracyMetric`, `accuracyMetricTrace`, `accuracyMetric_eq_accuracyMetricTrace`,
  `accuracyMetric_eq_accuracyMetricTrace_of_prod` — prior overlap matrices, prior-averaged accuracy
  metric, and trace identities.
* `prior1DI`, `prior1DJa`, `prior1DJb`, `prior1DK`, `priorMatrixI_eq_prod`,
  `priorMatrixI_pos_of_prod`, `priorMatrixJ_eq_mul_sum`, `priorMatrixK_eq_add_sum` — product-prior
  factorizations reducing multi-dimensional integrals to 1D prior integrals.
* `anisotropicGaussianKernel`, `scaled_gaussianKernel_eq_anisotropic`, `uniformPriorPDF_div_eq`,
  `gaussianPriorPDF_div_eq` — equivalence between prior parameter scaling and anisotropic
  convergence parameters.

## Source correspondence

* `smooth_optimize.tex`:
  - , , , ,
     — `integral_quadForm_multivariateGaussian`,
    `integral_negHessianLogZ_eq_priorExpectedWInv`, `priorExpectedWInv`, `priorWLambdaLambda`,
    `integral_sq_dEmulatorMeanDLambda_eq_expectedPriorVarQuad`, `expectedPriorVarQuad`,
    `integral_totalEmulatorVar_div_eq_accuracyMetricIntegrand`, `accuracyMetric`,
    `accuracyMetricTrace`, `accuracyMetric_eq_accuracyMetricTrace`,
    `accuracyMetric_eq_accuracyMetricTrace_of_prod`.
  -  — `prior1DI`, `prior1DJa`, `prior1DJb`, `prior1DK`,
    `priorMatrixI_eq_prod`, `priorMatrixI_pos_of_prod`, `priorMatrixJ_eq_mul_sum`,
    `priorMatrixK_eq_add_sum`.
  -  (`smooth_optimize.tex:320`, `smooth_theory.tex:36`) —
    `anisotropicGaussianKernel`, `scaled_gaussianKernel_eq_anisotropic`,
    `uniformPriorPDF_div_eq`, `gaussianPriorPDF_div_eq`.

## Formalization Notes

* `smooth_optimize.tex`: `W⁻¹_{σ_A Λ}` (line 37) carries a `-` sign instead of `+`;
  `eq:sigma2prior` writes `Tr(1 - I B⁻¹)` instead of `1 - Tr(I B⁻¹)` and `+ J B⁻¹ B' B⁻¹`
  instead of `- J B⁻¹ B' B⁻¹`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Matrix Nat Topology

namespace Papers.arxiv_2610_29685

/-! ### 1. Accuracy Metric, Expected Hessian, Prior Matrices, and Product Factorization -/

section AccuracyAndPriorMatrices

/-- Pre-constrained expected Hessian $W^{-1}$ in $(\sigma_A, \Lambda)$, with the repaired `+`
sign on $W^{-1}_{\sigma_A \Lambda}$. -/
def priorExpectedWInv (M : ℕ) (σ_A Λ t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 2 * (M : ℝ) / σ_A ^ 2
    | 0, 1 => t / (Λ ^ 3 * σ_A)
    | 1, 0 => t / (Λ ^ 3 * σ_A)
    | 1, 1 => s / (2 * Λ ^ 6)

/-- Definitional unfolding of `priorExpectedWInv`. -/
theorem priorExpectedWInv_def (M : ℕ) (σ_A Λ t s : ℝ) : priorExpectedWInv M σ_A Λ t s =
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 * (M : ℝ) / σ_A ^ 2
      | 0, 1 => t / (Λ ^ 3 * σ_A)
      | 1, 0 => t / (Λ ^ 3 * σ_A)
      | 1, 1 => s / (2 * Λ ^ 6) := rfl

@[simp, grind =] lemma priorExpectedWInv_zero_zero (M : ℕ) (σ_A Λ t s : ℝ) :
    priorExpectedWInv M σ_A Λ t s 0 0 = 2 * (M : ℝ) / σ_A ^ 2 := rfl

@[simp, grind =] lemma priorExpectedWInv_zero_one (M : ℕ) (σ_A Λ t s : ℝ) :
    priorExpectedWInv M σ_A Λ t s 0 1 = t / (Λ ^ 3 * σ_A) := rfl

@[simp, grind =] lemma priorExpectedWInv_one_zero (M : ℕ) (σ_A Λ t s : ℝ) :
    priorExpectedWInv M σ_A Λ t s 1 0 = t / (Λ ^ 3 * σ_A) := rfl

@[simp, grind =] lemma priorExpectedWInv_one_one (M : ℕ) (σ_A Λ t s : ℝ) :
    priorExpectedWInv M σ_A Λ t s 1 1 = s / (2 * Λ ^ 6) := rfl

/-- Symmetry of `priorExpectedWInv`. -/
theorem isSymm_priorExpectedWInv (M : ℕ) (σ_A Λ t s : ℝ) :
    (priorExpectedWInv M σ_A Λ t s).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Closed-form $(1, 1)$ entry $W_{\Lambda\Lambda}$ of `(priorExpectedWInv)⁻¹`. -/
def priorWLambdaLambda (M : ℕ) (Λ t s : ℝ) : ℝ :=
  2 * (M : ℝ) * Λ ^ 6 / ((M : ℝ) * s - t ^ 2)

/-- Definitional unfolding of `priorWLambdaLambda`. -/
theorem priorWLambdaLambda_def (M : ℕ) (Λ t s : ℝ) :
    priorWLambdaLambda M Λ t s = 2 * (M : ℝ) * Λ ^ 6 / ((M : ℝ) * s - t ^ 2) := rfl

/-- Determinant of the `2 × 2` expected Hessian `priorExpectedWInv`. -/
theorem priorExpectedWInv_det (M : ℕ) {σ_A Λ : ℝ} (hσ : σ_A ≠ 0) (hΛ : Λ ≠ 0) (t s : ℝ) :
    (priorExpectedWInv M σ_A Λ t s).det = ((M : ℝ) * s - t ^ 2) / (Λ ^ 6 * σ_A ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [priorExpectedWInv_zero_zero, priorExpectedWInv_zero_one, priorExpectedWInv_one_zero,
    priorExpectedWInv_one_one]
  field_simp [hσ, hΛ]

/-- Closed-form `(1, 1)` entry `(priorExpectedWInv)⁻¹ 1 1` equals `priorWLambdaLambda`. -/
theorem priorExpectedWInv_inv_one_one (M : ℕ) {σ_A Λ : ℝ} (hσ : σ_A ≠ 0) (hΛ : Λ ≠ 0)
    {t s : ℝ} (hden : (M : ℝ) * s - t ^ 2 ≠ 0) :
    (priorExpectedWInv M σ_A Λ t s)⁻¹ 1 1 = priorWLambdaLambda M Λ t s := by
  rw [Matrix.inv_def, priorExpectedWInv_det M hσ hΛ t s, Matrix.adjugate_fin_two,
    priorWLambdaLambda_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul, Ring.inverse_eq_inv, priorExpectedWInv_zero_zero]
  field_simp [hσ, hΛ, hden]

/-- Identification `hyperparamVarLambda (priorExpectedWInv M σ_A Λ t s) = priorWLambdaLambda`. -/
theorem hyperparamVarLambda_priorExpectedWInv (M : ℕ) {σ_A Λ : ℝ} (hσ : σ_A ≠ 0) (hΛ : Λ ≠ 0)
    {t s : ℝ} (hden : (M : ℝ) * s - t ^ 2 ≠ 0) :
    hyperparamVarLambda (priorExpectedWInv M σ_A Λ t s) = priorWLambdaLambda M Λ t s := by
  rw [hyperparamVarLambda_def, priorExpectedWInv_inv_one_one M hσ hΛ hden]

private lemma trace_symm_mul_inv_sq_nonneg_and_eq_zero_iff {M : ℕ}
    {B S : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) (hS : S.IsSymm) :
    0 ≤ (B⁻¹ * S * B⁻¹ * S).trace ∧ ((B⁻¹ * S * B⁻¹ * S).trace = 0 ↔ S = 0) := by
  have hBinv := hB.inv; have hH := hBinv.isHermitian
  let U : Matrix (Fin M) (Fin M) ℝ := (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  let ev := hH.eigenvalues; let R := Uᵀ * S * U
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hRsym : ∀ i j, R j i = R i j := fun i j ↦ (congrFun (congrFun (by
    simp [R, Matrix.transpose_mul, Matrix.mul_assoc, hS.eq] : Rᵀ = R) j) i).symm
  have htr : (B⁻¹ * S * B⁻¹ * S).trace = ∑ i, ∑ j, ev i * ev j * (R i j) ^ 2 := by
    rw [show (B⁻¹ * S * B⁻¹ * S).trace = (Matrix.diagonal ev * R * Matrix.diagonal ev * R).trace by
      rw [show B⁻¹ = U * Matrix.diagonal ev * Uᵀ by
        simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem]
      calc ((U * Matrix.diagonal ev * Uᵀ) * S * (U * Matrix.diagonal ev * Uᵀ) * S).trace
          = (U * (Matrix.diagonal ev * R * Matrix.diagonal ev * Uᵀ * S)).trace := by
              simp only [R, Matrix.mul_assoc]
        _ = ((Matrix.diagonal ev * R * Matrix.diagonal ev * Uᵀ * S) * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = _ := by simp only [R, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hRsym i j]; ring
  have hev := hBinv.eigenvalues_pos
  have hnn : ∀ i j, 0 ≤ ev i * ev j * (R i j) ^ 2 :=
    fun i j ↦ mul_nonneg (mul_nonneg (hev i).le (hev j).le) (sq_nonneg _)
  refine ⟨htr ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j,
    fun h0 ↦ ?_, fun hS0 ↦ by simp [hS0]⟩
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)] at h0
  have hR0 : R = 0 := Matrix.ext fun i j ↦ by
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i k).mp
      (h0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hpos : 0 < ev i * ev j := mul_pos (hev i) (hev j); exact sq_eq_zero_iff.mp (by nlinarith)
  calc S = (U * Uᵀ) * S * (U * Uᵀ) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    _ = U * R * Uᵀ := by simp only [R, Matrix.mul_assoc]
    _ = 0 := by simp [hR0]

private lemma trace_inv_sub_smul_sq {M : ℕ} {B A : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosDef) (c : ℝ) : (B⁻¹ * (A - c • B) * B⁻¹ * (A - c • B)).trace =
      (A * B⁻¹ * A * B⁻¹).trace - 2 * c * (A * B⁻¹).trace + (M : ℝ) * c ^ 2 := by
  rw [show B⁻¹ * (A - c • B) * B⁻¹ * (A - c • B) = (B⁻¹ * (A - c • B)) * (B⁻¹ * (A - c • B)) by
      simp [Matrix.mul_assoc],
    show B⁻¹ * (A - c • B) = B⁻¹ * A - c • (1 : Matrix (Fin M) (Fin M) ℝ) by
      simp [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hB.det_pos.ne'.isUnit]]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Matrix.trace_mul_comm B⁻¹ A]
  rw [show (B⁻¹ * A * (B⁻¹ * A)).trace = (A * B⁻¹ * A * B⁻¹).trace by
    calc _ = (B⁻¹ * (A * B⁻¹ * A)).trace := by simp [Matrix.mul_assoc]
      _ = ((A * B⁻¹ * A) * B⁻¹).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp [Matrix.mul_assoc]]; ring

/-- Trace Cauchy–Schwarz inequality for `B.PosDef` and symmetric `A`. -/
theorem trace_sq_le_card_mul_trace_mul_sq {M : ℕ} {B A : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosDef) (hA : A.IsSymm) :
    (A * B⁻¹).trace ^ 2 ≤ (M : ℝ) * (A * B⁻¹ * A * B⁻¹).trace := by
  by_cases hM : M = 0
  · subst hM; simp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hBt : B.IsSymm := hB.isHermitian
  have hS : (A - ((A * B⁻¹).trace / M) • B).IsSymm := by ext i j; simp [hA.apply i j, hBt.apply j i]
  have hnn := (trace_symm_mul_inv_sq_nonneg_and_eq_zero_iff hB hS).1
  rw [trace_inv_sub_smul_sq hB] at hnn
  have heq : (M : ℝ) * ((A * B⁻¹ * A * B⁻¹).trace - 2 * ((A * B⁻¹).trace / M) * (A * B⁻¹).trace +
      (M : ℝ) * ((A * B⁻¹).trace / M) ^ 2) =
      (M : ℝ) * (A * B⁻¹ * A * B⁻¹).trace - (A * B⁻¹).trace ^ 2 := by field_simp [hMpos.ne']; ring
  linarith [mul_nonneg hMpos.le hnn]

/-- For $M \ge 2$ distinct points, $\Lambda \ne 0$, $\sigma_A \ne 0$, and PSD $\Delta$,
$M \mathrm{Tr}(B' B^{-1} B' B^{-1}) - \mathrm{Tr}(B' B^{-1})^2 > 0$, so `priorWLambdaLambda > 0`
and `priorExpectedWInv` is positive definite. -/
theorem priorWLambdaLambda_pos_of_injective {N M : ℕ} (hM : 2 ≤ M)
    {θ_pts : Fin M → EuclideanSpace ℝ (Fin N)} (hθ : Function.Injective θ_pts)
    {Λ σ_A : ℝ} (hΛ : Λ ≠ 0) (hσ : σ_A ≠ 0) {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hΔ : Δ.PosSemidef) :
    let B := covMatrixB θ_pts Λ Δ; let B' := covMatrixBDeriv θ_pts Λ
    let t := (B' * B⁻¹).trace; let s := (B' * B⁻¹ * B' * B⁻¹).trace
    0 < (M : ℝ) * s - t ^ 2 ∧ 0 < priorWLambdaLambda M Λ t s ∧
      (priorExpectedWInv M σ_A Λ t s).PosDef := by
  intro B B' t s
  have hB : B.PosDef := posDef_covMatrixB hθ hΛ hΔ
  have hB' : B'.IsSymm := isSymm_covMatrixBDeriv θ_pts Λ
  have hBt : B.IsSymm := hB.isHermitian; have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let c : ℝ := t / M; let S : Matrix (Fin M) (Fin M) ℝ := B' - c • B
  have hS : S.IsSymm := by ext i j; simp [S, hB'.apply i j, hBt.apply j i]
  have hSne : S ≠ 0 := fun hS0 ↦ by
    have hc0 : c = 0 := by
      have h00 := congrFun (congrFun hS0 ⟨0, by omega⟩) ⟨0, by omega⟩
      have hΔ00 : 0 ≤ Δ ⟨0, by omega⟩ ⟨0, by omega⟩ := by simpa [dotProduct, Matrix.mulVec,
        Pi.single_apply] using hΔ.dotProduct_mulVec_nonneg (Pi.single ⟨0, by omega⟩ 1)
      have hB00 : 0 < B ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        simp only [B, covMatrixB_apply, covMatrixC0_apply]
        linarith [gaussianKernel_pos Λ (θ_pts ⟨0, by omega⟩) (θ_pts ⟨0, by omega⟩)]
      simp only [S, B', covMatrixBDeriv_apply, Matrix.sub_apply, Matrix.smul_apply,
        sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        smul_eq_mul, Matrix.zero_apply, zero_sub, neg_eq_zero, mul_eq_zero] at h00
      exact h00.resolve_right hB00.ne'
    have h01 := congrFun (congrFun hS0 ⟨0, by omega⟩) ⟨1, by omega⟩
    have hne : θ_pts ⟨0, by omega⟩ ≠ θ_pts ⟨1, by omega⟩ :=
      fun heq ↦ by have := hθ heq; simp only [Fin.mk.injEq] at this; omega
    have hB'01 : 0 < B' ⟨0, by omega⟩ ⟨1, by omega⟩ := mul_pos
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) (gaussianKernel_pos _ _ _)
    simp only [S, hc0, zero_smul, sub_zero, Matrix.zero_apply] at h01; linarith
  obtain ⟨hnn, heq⟩ := trace_symm_mul_inv_sq_nonneg_and_eq_zero_iff hB hS
  have htr_pos : 0 < (B⁻¹ * S * B⁻¹ * S).trace := lt_of_le_of_ne hnn fun h ↦ hSne (heq.mp h.symm)
  rw [trace_inv_sub_smul_sq hB c] at htr_pos
  have hden_pos : 0 < (M : ℝ) * s - t ^ 2 := by
    have heq2 : (M : ℝ) * (s - 2 * c * t + (M : ℝ) * c ^ 2) = (M : ℝ) * s - t ^ 2 := by
      dsimp only [c]; field_simp [hMpos.ne']; ring
    linarith [mul_pos hMpos htr_pos]
  have hΛ6 : 0 < Λ ^ 6 := by rw [show Λ ^ 6 = (Λ ^ 2) ^ 3 by ring]; positivity
  refine ⟨hden_pos, div_pos (mul_pos (mul_pos two_pos hMpos) hΛ6) hden_pos,
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    priorExpectedWInv_zero_zero, priorExpectedWInv_zero_one, priorExpectedWInv_one_zero,
    priorExpectedWInv_one_one]
  have ha : 0 < 2 * (M : ℝ) / σ_A ^ 2 := by positivity
  have hquad : 2 * (M : ℝ) / σ_A ^ 2 * (x 0 * (2 * (M : ℝ) / σ_A ^ 2 * x 0 +
      t / (Λ ^ 3 * σ_A) * x 1) + x 1 * (t / (Λ ^ 3 * σ_A) * x 0 + s / (2 * Λ ^ 6) * x 1)) =
      (2 * (M : ℝ) / σ_A ^ 2 * x 0 + t / (Λ ^ 3 * σ_A) * x 1) ^ 2 +
        ((M : ℝ) * s - t ^ 2) / (Λ ^ 6 * σ_A ^ 2) * x 1 ^ 2 := by field_simp [hσ, hΛ]; ring
  have hrhs : 0 < (2 * (M : ℝ) / σ_A ^ 2 * x 0 + t / (Λ ^ 3 * σ_A) * x 1) ^ 2 +
      ((M : ℝ) * s - t ^ 2) / (Λ ^ 6 * σ_A ^ 2) * x 1 ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      simp only [hx1, mul_zero, add_zero, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
    · exact lt_of_lt_of_le (mul_pos (div_pos hden_pos (mul_pos hΛ6 (sq_pos_iff.mpr hσ)))
        (sq_pos_of_ne_zero hx1)) (le_add_of_nonneg_left (sq_nonneg _))
  nlinarith

/-- Prior overlap matrix $I_{ab} = \int P(\theta) C_0(\theta_a, \theta) C_0(\theta, \theta_b)\,
d\theta$. -/
def priorMatrixI {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ∫ θ, P θ * (gaussianKernel Λ (θ_pts a) θ * gaussianKernel Λ θ (θ_pts b))

/-- Definitional unfolding of `priorMatrixI`. -/
theorem priorMatrixI_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : priorMatrixI P θ_pts Λ =
      Matrix.of fun a b ↦
        ∫ θ, P θ * (gaussianKernel Λ (θ_pts a) θ * gaussianKernel Λ θ (θ_pts b)) := rfl

/-- Left distance-weighted prior matrix $J_{ab;a}$. -/
def priorMatrixJa {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ∫ θ, P θ *
    (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))

/-- Definitional unfolding of `priorMatrixJa`. -/
theorem priorMatrixJa_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : priorMatrixJa P θ_pts Λ =
      Matrix.of fun a b ↦ ∫ θ, P θ *
        (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 * gaussianKernel Λ θ (θ_pts b)) := rfl

/-- Right distance-weighted prior matrix $J_{ab;b}$. -/
def priorMatrixJb {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ∫ θ, P θ *
    (gaussianKernel Λ (θ_pts a) θ * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))

/-- Definitional unfolding of `priorMatrixJb`. -/
theorem priorMatrixJb_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : priorMatrixJb P θ_pts Λ =
      Matrix.of fun a b ↦ ∫ θ, P θ *
        (gaussianKernel Λ (θ_pts a) θ * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b)) := rfl

/-- Symmetrized first-moment prior matrix $J_{ab} = J_{ab;a} + J_{ab;b}$. -/
def priorMatrixJ {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  priorMatrixJa P θ_pts Λ + priorMatrixJb P θ_pts Λ

/-- Definitional unfolding of `priorMatrixJ`. -/
theorem priorMatrixJ_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    priorMatrixJ P θ_pts Λ = priorMatrixJa P θ_pts Λ + priorMatrixJb P θ_pts Λ := rfl

/-- Second-moment prior matrix $K_{ab}$. -/
def priorMatrixK {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ∫ θ, P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 *
    ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))

/-- Definitional unfolding of `priorMatrixK`. -/
theorem priorMatrixK_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : priorMatrixK P θ_pts Λ =
      Matrix.of fun a b ↦ ∫ θ, P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 *
        ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b)) := rfl

/-- Transpose identity $J_{\cdot; b} = J_{\cdot; a}^\top$. -/
theorem priorMatrixJb_eq_transpose_Ja {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    priorMatrixJb P θ_pts Λ = (priorMatrixJa P θ_pts Λ)ᵀ := by
  ext a b; simp only [priorMatrixJb_def, priorMatrixJa_def, Matrix.transpose_apply, Matrix.of_apply]
  congr 1 with θ; rw [gaussianKernel_symm Λ (θ_pts a) θ, gaussianKernel_symm Λ θ (θ_pts b),
    norm_sub_rev θ (θ_pts b)]; ring

/-- Symmetry of the prior overlap matrices `I`, `J`, and `K`. -/
theorem priorMatrix_isSymm {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    (priorMatrixI P θ_pts Λ).IsSymm ∧ (priorMatrixJ P θ_pts Λ).IsSymm ∧
      (priorMatrixK P θ_pts Λ).IsSymm := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b; simp only [priorMatrixI_def, Matrix.transpose_apply, Matrix.of_apply]
    congr 1 with θ; rw [gaussianKernel_symm Λ (θ_pts b) θ, gaussianKernel_symm Λ θ (θ_pts a)]
    ring
  · rw [priorMatrixJ_def, priorMatrixJb_eq_transpose_Ja]; ext a b; simp [add_comm]
  · ext a b; simp only [priorMatrixK_def, Matrix.transpose_apply, Matrix.of_apply]
    congr 1 with θ; rw [gaussianKernel_symm Λ (θ_pts b) θ, gaussianKernel_symm Λ θ (θ_pts a),
      norm_sub_rev (θ_pts b) θ, norm_sub_rev θ (θ_pts a)]; ring

/-- Rescaled $\Lambda$-uncertainty quadratic form (`eq:d2EdL2`). -/
def expectedPriorVarQuad {N M : ℕ} (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ a, ∑ b, (gaussianKernel Λ (θ_pts b) θ * ‖θ_pts b - θ‖ ^ 2 * ‖θ - θ_pts a‖ ^ 2 *
        gaussianKernel Λ θ (θ_pts a) * B⁻¹ a b -
      gaussianKernel Λ (θ_pts b) θ * ‖θ - θ_pts a‖ ^ 2 * gaussianKernel Λ θ (θ_pts a) *
        (B⁻¹ * B' * B⁻¹) a b -
      gaussianKernel Λ (θ_pts b) θ * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts a) *
        (B⁻¹ * B' * B⁻¹) a b +
      gaussianKernel Λ (θ_pts b) θ * gaussianKernel Λ θ (θ_pts a) *
        (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b)

/-- Definitional unfolding of `expectedPriorVarQuad`. -/
theorem expectedPriorVarQuad_def {N M : ℕ} (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    expectedPriorVarQuad θ_pts Λ B B' θ =
      ∑ a, ∑ b, (gaussianKernel Λ (θ_pts b) θ * ‖θ_pts b - θ‖ ^ 2 * ‖θ - θ_pts a‖ ^ 2 *
            gaussianKernel Λ θ (θ_pts a) * B⁻¹ a b -
          gaussianKernel Λ (θ_pts b) θ * ‖θ - θ_pts a‖ ^ 2 * gaussianKernel Λ θ (θ_pts a) *
            (B⁻¹ * B' * B⁻¹) a b -
          gaussianKernel Λ (θ_pts b) θ * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts a) *
            (B⁻¹ * B' * B⁻¹) a b +
          gaussianKernel Λ (θ_pts b) θ * gaussianKernel Λ θ (θ_pts a) *
            (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b) := rfl

/-- Pointwise accuracy integrand $\sigma_Y^2(\theta) / \sigma_A^2$ (`eq:sigmabar`). -/
def accuracyMetricIntegrand {N M : ℕ} (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - ∑ a, ∑ b, gaussianKernel Λ θ (θ_pts a) * B⁻¹ a b * gaussianKernel Λ (θ_pts b) θ) +
    (W_ΛΛ / Λ ^ 6) * expectedPriorVarQuad θ_pts Λ B B' θ

/-- Definitional unfolding of `accuracyMetricIntegrand`. -/
theorem accuracyMetricIntegrand_def {N M : ℕ} (θ_pts : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ W_ΛΛ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    accuracyMetricIntegrand θ_pts Λ W_ΛΛ B B' θ =
      (1 - ∑ a, ∑ b, gaussianKernel Λ θ (θ_pts a) * B⁻¹ a b * gaussianKernel Λ (θ_pts b) θ) +
        (W_ΛΛ / Λ ^ 6) * expectedPriorVarQuad θ_pts Λ B B' θ := rfl

/-- Prior-averaged accuracy metric $\mathbf{E}_P(\sigma_Y^2) / \sigma_A^2$
(`eq:accuracymetric`). -/
def accuracyMetric {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∫ θ, P θ * accuracyMetricIntegrand θ_pts Λ W_ΛΛ B B' θ

/-- Definitional unfolding of `accuracyMetric`. -/
theorem accuracyMetric_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ) :
    accuracyMetric P θ_pts Λ W_ΛΛ B B' =
      ∫ θ, P θ * accuracyMetricIntegrand θ_pts Λ W_ΛΛ B B' θ := rfl

/-- Closed-form trace representation of `accuracyMetric` (`eq:sigma2prior` with `1 - Tr(I B⁻¹)`
and `- Tr(J B⁻¹ B' B⁻¹)`). -/
def accuracyMetricTrace {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (1 - (priorMatrixI P θ_pts Λ * B⁻¹).trace) + (W_ΛΛ / Λ ^ 6) *
    ((priorMatrixK P θ_pts Λ * B⁻¹).trace - (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace +
      (priorMatrixI P θ_pts Λ * B⁻¹ * B' * B⁻¹ * B' * B⁻¹).trace)

/-- Definitional unfolding of `accuracyMetricTrace`. -/
theorem accuracyMetricTrace_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ) :
    accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' = (1 - (priorMatrixI P θ_pts Λ * B⁻¹).trace) +
      (W_ΛΛ / Λ ^ 6) * ((priorMatrixK P θ_pts Λ * B⁻¹).trace -
        (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace +
        (priorMatrixI P θ_pts Λ * B⁻¹ * B' * B⁻¹ * B' * B⁻¹).trace) := rfl

private lemma trace_mul_of_symm {M : ℕ} (A C : Matrix (Fin M) (Fin M) ℝ) (hC : C.IsSymm) :
    (A * C).trace = ∑ a, ∑ b, A a b * C a b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hC.apply b a]

/-- Exact integral-to-trace decomposition of `accuracyMetric` (`eq:sigma2prior` with repaired
leading scalar `1` and repaired `- J B⁻¹ B' B⁻¹` sign). -/
theorem accuracyMetric_eq_accuracyMetricTrace {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    {B B' : Matrix (Fin M) (Fin M) ℝ} (hB : B.IsSymm) (hB' : B'.IsSymm)
    (hP_one : ∫ θ, P θ = 1) (hP_int : Integrable P)
    (hI_int : ∀ a b, Integrable fun θ ↦
      P θ * (gaussianKernel Λ (θ_pts a) θ * gaussianKernel Λ θ (θ_pts b)))
    (hJa_int : ∀ a b, Integrable fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ *
      ‖θ_pts a - θ‖ ^ 2 * gaussianKernel Λ θ (θ_pts b)))
    (hJb_int : ∀ a b, Integrable fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ *
      ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b)))
    (hK_int : ∀ a b, Integrable fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ *
      ‖θ_pts a - θ‖ ^ 2 * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))) :
    accuracyMetric P θ_pts Λ W_ΛΛ B B' = accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' := by
  have hBinv : B⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hB.eq]
  have hM1 : (B⁻¹ * B' * B⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hBinv.eq, hB'.eq,
      Matrix.mul_assoc]
  have hM2 : (B⁻¹ * B' * B⁻¹ * B' * B⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hBinv.eq, hB'.eq]; simp only [Matrix.mul_assoc]
  let fI (a b : Fin M) (θ : EuclideanSpace ℝ (Fin N)) :=
    P θ * (gaussianKernel Λ (θ_pts a) θ * gaussianKernel Λ θ (θ_pts b))
  let fJa (a b : Fin M) (θ : EuclideanSpace ℝ (Fin N)) :=
    P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))
  let fJb (a b : Fin M) (θ : EuclideanSpace ℝ (Fin N)) :=
    P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))
  let fK (a b : Fin M) (θ : EuclideanSpace ℝ (Fin N)) := P θ * (gaussianKernel Λ (θ_pts a) θ *
    ‖θ_pts a - θ‖ ^ 2 * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))
  let qTerm (a b : Fin M) (θ : EuclideanSpace ℝ (Fin N)) := B⁻¹ a b * fK a b θ -
    (B⁻¹ * B' * B⁻¹) a b * fJa a b θ - (B⁻¹ * B' * B⁻¹) a b * fJb a b θ +
    (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b * fI a b θ
  have hpoint : (fun θ ↦ P θ * accuracyMetricIntegrand θ_pts Λ W_ΛΛ B B' θ) =
      fun θ ↦ (P θ - ∑ a, ∑ b, B⁻¹ a b * fI a b θ) + (W_ΛΛ / Λ ^ 6) * ∑ a, ∑ b, qTerm a b θ :=
    funext fun θ ↦ by
      simp only [accuracyMetricIntegrand_def, expectedPriorVarQuad_def, qTerm, fI, fJa, fJb, fK]
      rw [mul_add, mul_sub, mul_one, Finset.mul_sum]; congr 1
      · congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [gaussianKernel_symm Λ θ (θ_pts a), gaussianKernel_symm Λ (θ_pts b) θ]; ring
      · rw [← mul_assoc, mul_comm (P θ), mul_assoc, Finset.mul_sum]
        refine congrArg ((W_ΛΛ / Λ ^ 6) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
          rw [gaussianKernel_symm Λ (θ_pts b) θ, gaussianKernel_symm Λ θ (θ_pts a),
            gaussianKernel_symm Λ (θ_pts a) θ, norm_sub_rev (θ_pts b) θ,
            norm_sub_rev θ (θ_pts a)]; ring
  have hsumI_int : Integrable (fun θ ↦ ∑ a, ∑ b, B⁻¹ a b * fI a b θ) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hI_int a b).const_mul _
  have hq_int' : ∀ a b, Integrable (qTerm a b) := fun a b ↦
    ((((hK_int a b).const_mul _).sub ((hJa_int a b).const_mul _)).sub
      ((hJb_int a b).const_mul _)).add ((hI_int a b).const_mul _)
  have hq_int : ∀ a, Integrable (fun θ ↦ ∑ b, qTerm a b θ) :=
    fun a ↦ integrable_finsetSum _ fun b _ ↦ hq_int' a b
  have hleft : Integrable (fun θ ↦ P θ - ∑ a, ∑ b, B⁻¹ a b * fI a b θ) := hP_int.sub hsumI_int
  have hright : Integrable (fun θ ↦ (W_ΛΛ / Λ ^ 6) * ∑ a, ∑ b, qTerm a b θ) :=
    (integrable_finsetSum _ fun a _ ↦ hq_int a).const_mul _
  rw [accuracyMetric_def, hpoint, integral_add hleft hright, integral_sub hP_int hsumI_int,
    hP_one, integral_const_mul]
  have hiI : (∫ θ, ∑ a, ∑ b, B⁻¹ a b * fI a b θ) = (priorMatrixI P θ_pts Λ * B⁻¹).trace := by
    have hi1 : ∀ a b, Integrable (fun θ ↦ B⁻¹ a b * fI a b θ) := fun a b ↦ (hI_int a b).const_mul _
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi1 a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hi1 _ b, integral_const_mul]
    rw [trace_mul_of_symm _ _ hBinv]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by simp [fI, priorMatrixI_def, mul_comm]
  have hiQ : (∫ θ, ∑ a, ∑ b, qTerm a b θ) = (priorMatrixK P θ_pts Λ * B⁻¹).trace -
      (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace +
      (priorMatrixI P θ_pts Λ * B⁻¹ * B' * B⁻¹ * B' * B⁻¹).trace := by
    rw [integral_finsetSum _ fun a _ ↦ hq_int a]
    have hinner : ∀ a, (∫ θ, ∑ b, qTerm a b θ) = ∑ b, (priorMatrixK P θ_pts Λ a b * B⁻¹ a b -
        priorMatrixJ P θ_pts Λ a b * (B⁻¹ * B' * B⁻¹) a b +
        priorMatrixI P θ_pts Λ a b * (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b) := fun a ↦ by
      rw [integral_finsetSum _ fun b _ ↦ hq_int' a b]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hs1 : Integrable (fun θ ↦ B⁻¹ a b * fK a b θ - (B⁻¹ * B' * B⁻¹) a b * fJa a b θ) :=
        ((hK_int a b).const_mul _).sub ((hJa_int a b).const_mul _)
      have hs2 : Integrable (fun θ ↦ (B⁻¹ a b * fK a b θ - (B⁻¹ * B' * B⁻¹) a b * fJa a b θ) -
          (B⁻¹ * B' * B⁻¹) a b * fJb a b θ) := hs1.sub ((hJb_int a b).const_mul _)
      change ∫ θ, (B⁻¹ a b * fK a b θ - (B⁻¹ * B' * B⁻¹) a b * fJa a b θ -
          (B⁻¹ * B' * B⁻¹) a b * fJb a b θ) + (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b * fI a b θ = _
      rw [integral_add hs2 ((hI_int a b).const_mul _),
        integral_sub hs1 ((hJb_int a b).const_mul _),
        integral_sub ((hK_int a b).const_mul _) ((hJa_int a b).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [priorMatrixK_def, priorMatrixJ_def, priorMatrixJa_def,
        priorMatrixJb_def, priorMatrixI_def, Matrix.add_apply, Matrix.of_apply]; ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [trace_mul_of_symm _ _ hBinv, show priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹ =
        priorMatrixJ P θ_pts Λ * (B⁻¹ * B' * B⁻¹) by simp only [Matrix.mul_assoc],
      trace_mul_of_symm _ _ hM1, show priorMatrixI P θ_pts Λ * B⁻¹ * B' * B⁻¹ * B' * B⁻¹ =
        priorMatrixI P θ_pts Λ * (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) by simp only [Matrix.mul_assoc],
      trace_mul_of_symm _ _ hM2]
  rw [hiI, hiQ, accuracyMetricTrace_def]

/-- 1D prior overlap integral $I_{ab;i}$ (`eq:IJKi`). -/
def prior1DI (P₁ : ℝ → ℝ) (a b Λ : ℝ) : ℝ :=
  ∫ t : ℝ, P₁ t * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2))

/-- Definitional unfolding of `prior1DI`. -/
theorem prior1DI_def (P₁ : ℝ → ℝ) (a b Λ : ℝ) :
    prior1DI P₁ a b Λ =
      ∫ t : ℝ, P₁ t * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2)) := rfl

/-- 1D left distance-weighted prior integral $J_{ab;ai}$ (`eq:IJKi`). -/
def prior1DJa (P₁ : ℝ → ℝ) (a b Λ : ℝ) : ℝ :=
  ∫ t : ℝ, P₁ t * (t - a) ^ 2 * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2))

/-- Definitional unfolding of `prior1DJa`. -/
theorem prior1DJa_def (P₁ : ℝ → ℝ) (a b Λ : ℝ) :
    prior1DJa P₁ a b Λ =
      ∫ t : ℝ, P₁ t * (t - a) ^ 2 * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2)) := rfl

/-- 1D right distance-weighted prior integral $J_{ab;bi}$ (`eq:IJKi`). -/
def prior1DJb (P₁ : ℝ → ℝ) (a b Λ : ℝ) : ℝ :=
  ∫ t : ℝ, P₁ t * (t - b) ^ 2 * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2))

/-- Definitional unfolding of `prior1DJb`. -/
theorem prior1DJb_def (P₁ : ℝ → ℝ) (a b Λ : ℝ) :
    prior1DJb P₁ a b Λ =
      ∫ t : ℝ, P₁ t * (t - b) ^ 2 * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2)) := rfl

/-- 1D second-moment prior integral $K_{ab;i}$ (`eq:IJKi`). -/
def prior1DK (P₁ : ℝ → ℝ) (a b Λ : ℝ) : ℝ :=
  ∫ t : ℝ, P₁ t * (t - a) ^ 2 * (t - b) ^ 2 * Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2))

/-- Definitional unfolding of `prior1DK`. -/
theorem prior1DK_def (P₁ : ℝ → ℝ) (a b Λ : ℝ) :
    prior1DK P₁ a b Λ = ∫ t : ℝ, P₁ t * (t - a) ^ 2 * (t - b) ^ 2 *
      Real.exp (-((t - a) ^ 2 + (t - b) ^ 2) / (2 * Λ ^ 2)) := rfl

private lemma norm_sq_sub_eq_sum {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin N, (y i - x i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Real.norm_eq_abs, sq_abs]; ring

private lemma euclidean_integral_eq_pi {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    (∫ θ : EuclideanSpace ℝ (Fin N), f θ) = ∫ x : Fin N → ℝ, f (WithLp.toLp 2 x) :=
  ((PiLp.volume_preserving_toLp (Fin N)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding f).symm
private lemma double_weight_integrable_and_integral {N : ℕ} (f ga gb hk wa wb : Fin N → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) (hga : ∀ i, Integrable (ga i)) (hgb : ∀ i, Integrable (gb i))
    (hhk : ∀ i, Integrable (hk i)) (hra : ∀ i t, ga i t = wa i t * f i t)
    (hrb : ∀ i t, gb i t = wb i t * f i t) (hrk : ∀ i t, hk i t = wa i t * wb i t * f i t) :
    Integrable (fun x : Fin N → ℝ ↦ (∑ i, wa i (x i)) * (∑ j, wb j (x j)) * ∏ k, f k (x k)) ∧
    (∫ x : Fin N → ℝ, (∑ i, wa i (x i)) * (∑ j, wb j (x j)) * ∏ k, f k (x k)) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i = j then (∫ t, hk i t) * ∏ k ∈ Finset.univ.erase i, ∫ t, f k t
        else (∫ t, ga i t) * (∫ t, gb j t) * ∏ k ∈ (Finset.univ.erase i).erase j, ∫ t, f k t := by
  classical
  let term (i j : Fin N) (x : Fin N → ℝ) : ℝ := ∏ k : Fin N, (if i = j then
    Function.update f i (hk i) else Function.update (Function.update f i (ga i)) j (gb j)) k (x k)
  have hfn : (fun x : Fin N → ℝ ↦ (∑ i, wa i (x i)) * (∑ j, wb j (x j)) * ∏ k, f k (x k)) =
      fun x ↦ ∑ i, ∑ j, term i j x := funext fun x ↦ by
    rw [Finset.sum_mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [term]
    split_ifs with hij
    · subst hij; rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ Function.update f i (hk i) k (x k)) (Finset.mem_univ i),
        Function.update_self, hrk, ← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (x k))
          (Finset.mem_univ i),
        show (∏ k ∈ Finset.univ.erase i, Function.update f i (hk i) k (x k)) =
          ∏ k ∈ Finset.univ.erase i, f k (x k) from Finset.prod_congr rfl fun k hm ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]]; ring
    · let u := Function.update (Function.update f i (ga i)) j (gb j)
      change _ = ∏ k : Fin N, u k (x k)
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ u k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ u k (x k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        show u i (x i) = ga i (x i) by
          dsimp [u]; rw [Function.update_of_ne hij, Function.update_self],
        show u j (x j) = gb j (x j) by dsimp [u]; rw [Function.update_self],
        show (∏ k ∈ (Finset.univ.erase i).erase j, u k (x k)) =
          ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) from Finset.prod_congr rfl fun k hm ↦ by
            dsimp [u]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hm),
              Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm))],
        hra, hrb, ← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f k (x k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]; ring
  have hterm_int : ∀ i j, Integrable (term i j) := fun i j ↦ Integrable.fintype_prod fun k ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hki : k = i <;> simp [Function.update_of_ne, hki, hhk, hf]
    · simp only [hij, ↓reduceIte]; by_cases hkj : k = j
      · subst hkj; simpa using hgb k
      · by_cases hki : k = i
        · subst hki; simpa [Function.update_of_ne hkj] using hga k
        · simp [Function.update_of_ne, hkj, hki, hf]
  refine ⟨hfn ▸ integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    hterm_int i j), ?_⟩
  rw [hfn, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [term]; rw [integral_fintype_prod_volume_eq_prod]; split_ifs with hij
  · subst hij; simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congrArg ((∫ t, hk i t) * ·) (Finset.prod_congr rfl fun k hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)])
  · simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Function.update_of_ne hij, Function.update_self, ← mul_assoc]
    exact congrArg (((∫ t, ga i t) * ∫ t, gb j t) * ·) (Finset.prod_congr rfl fun k hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm),
        Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm))])
private lemma single_weight_integrable_and_integral {N : ℕ} (f g w : Fin N → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i))
    (hrel : ∀ i t, g i t = w i t * f i t) :
    Integrable (fun x : Fin N → ℝ ↦ (∑ i, w i (x i)) * ∏ j, f j (x j)) ∧
      (∫ x : Fin N → ℝ, (∑ i, w i (x i)) * ∏ j, f j (x j)) =
        ∑ i, (∫ t, g i t) * ∏ j ∈ Finset.univ.erase i, ∫ t, f j t := by
  classical
  let term (i : Fin N) (x : Fin N → ℝ) : ℝ := ∏ j : Fin N, Function.update f i (g i) j (x j)
  have hfn : (fun x : Fin N → ℝ ↦ (∑ i, w i (x i)) * ∏ j, f j (x j)) = fun x ↦ ∑ i, term i x :=
    funext fun x ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [term]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i (g i) j (x j))
          (Finset.mem_univ i), Function.update_self, hrel,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i),
        show (∏ j ∈ Finset.univ.erase i, Function.update f i (g i) j (x j)) =
          ∏ j ∈ Finset.univ.erase i, f j (x j) from Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]; ring
  have hterm_int : ∀ i, Integrable (term i) := fun i ↦ Integrable.fintype_prod fun j ↦ by
    by_cases hji : j = i <;> simp [Function.update_of_ne, hji, hg, hf]
  refine ⟨hfn ▸ integrable_finsetSum _ (fun i _ ↦ hterm_int i), ?_⟩
  rw [hfn, integral_finsetSum _ fun i _ ↦ hterm_int i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_fintype_prod_volume_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg ((∫ t, g i t) * ·) (Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
private lemma prod_integrand_I {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) (x : Fin N → ℝ) :
    P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
      gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b)) = ∏ i : Fin N, P₁ i (x i) *
        Real.exp (-((x i - θ_pts a i) ^ 2 + (x i - θ_pts b i) ^ 2) / (2 * Λ ^ 2)) := by
  have hk : gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
      gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b) =
      ∏ i : Fin N, Real.exp (-((x i - θ_pts a i) ^ 2 + (x i - θ_pts b i) ^ 2) / (2 * Λ ^ 2)) := by
    simp only [gaussianKernel_def, ← Real.exp_add, ← Real.exp_sum, norm_sq_sub_eq_sum]
    congr 1; simp_rw [← Finset.sum_div]
    rw [← add_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact congrArg (· / (2 * Λ ^ 2)) (Finset.sum_congr rfl fun i _ ↦ by simp; ring)
  rw [hP _, hk, Finset.prod_mul_distrib]

private lemma prod_integrand_Ja {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) (x : Fin N → ℝ) :
    P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
      ‖θ_pts a - WithLp.toLp 2 x‖ ^ 2 * gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b)) =
      (∑ i, (x i - θ_pts a i) ^ 2) * ∏ j, P₁ j (x j) *
        Real.exp (-((x j - θ_pts a j) ^ 2 + (x j - θ_pts b j) ^ 2) / (2 * Λ ^ 2)) := by
  rw [show P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
        ‖θ_pts a - WithLp.toLp 2 x‖ ^ 2 * gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b)) =
      ‖θ_pts a - WithLp.toLp 2 x‖ ^ 2 * (P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a)
        (WithLp.toLp 2 x) * gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b))) by ring,
    prod_integrand_I hP θ_pts Λ a b x, norm_sq_sub_eq_sum]

private lemma prod_integrand_K {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) (x : Fin N → ℝ) :
    P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
      ‖θ_pts a - WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 x - θ_pts b‖ ^ 2 *
      gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b)) =
      (∑ i, (x i - θ_pts a i) ^ 2) * (∑ j, (x j - θ_pts b j) ^ 2) * ∏ k, P₁ k (x k) *
        Real.exp (-((x k - θ_pts a k) ^ 2 + (x k - θ_pts b k) ^ 2) / (2 * Λ ^ 2)) := by
  have hns2 : ‖WithLp.toLp 2 x - θ_pts b‖ ^ 2 = ∑ j, (x j - θ_pts b j) ^ 2 := by
    rw [norm_sq_sub_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
        ‖θ_pts a - WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 x - θ_pts b‖ ^ 2 *
        gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b)) =
      ‖θ_pts a - WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 x - θ_pts b‖ ^ 2 *
        (P (WithLp.toLp 2 x) * (gaussianKernel Λ (θ_pts a) (WithLp.toLp 2 x) *
          gaussianKernel Λ (WithLp.toLp 2 x) (θ_pts b))) by ring,
    prod_integrand_I hP θ_pts Λ a b x, norm_sq_sub_eq_sum, hns2]

/-- Coordinatewise integrability hypothesis for the 1D overlap integrals `prior1DI`. -/
abbrev prior1DIIntegrable {N M : ℕ} (P₁ : Fin N → ℝ → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) : Prop := ∀ i, Integrable
  fun t ↦ P₁ i t * Real.exp (-((t - θ_pts a i) ^ 2 + (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))

/-- Coordinatewise integrability hypothesis for the 1D left weighted integrals `prior1DJa`. -/
abbrev prior1DJaIntegrable {N M : ℕ} (P₁ : Fin N → ℝ → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) : Prop := ∀ i, Integrable
  fun t ↦ P₁ i t * (t - θ_pts a i) ^ 2 *
    Real.exp (-((t - θ_pts a i) ^ 2 + (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))

/-- Coordinatewise integrability hypothesis for the 1D right weighted integrals `prior1DJb`. -/
abbrev prior1DJbIntegrable {N M : ℕ} (P₁ : Fin N → ℝ → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) : Prop := ∀ i, Integrable
  fun t ↦ P₁ i t * (t - θ_pts b i) ^ 2 *
    Real.exp (-((t - θ_pts a i) ^ 2 + (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))

/-- Coordinatewise integrability hypothesis for the 1D second-moment integrals `prior1DK`. -/
abbrev prior1DKIntegrable {N M : ℕ} (P₁ : Fin N → ℝ → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) : Prop := ∀ i, Integrable
  fun t ↦ P₁ i t * (t - θ_pts a i) ^ 2 * (t - θ_pts b i) ^ 2 *
    Real.exp (-((t - θ_pts a i) ^ 2 + (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))

/-- Product-prior factorization of $I_{ab} = \prod_i I_{ab;i}$ (`smooth_optimize.tex:98`). -/
theorem priorMatrixI_eq_prod {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) :
    priorMatrixI P θ_pts Λ a b = ∏ i, prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ := by
  rw [priorMatrixI_def, Matrix.of_apply, euclidean_integral_eq_pi]
  simp_rw [prod_integrand_I hP θ_pts Λ a b]
  exact integral_fintype_prod_volume_eq_prod fun i t ↦
    P₁ i t * Real.exp (-((t - θ_pts a i) ^ 2 + (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))

private lemma prod_prior_Ja_helper {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJa_int : prior1DJaIntegrable P₁ θ_pts Λ a b) :
    Integrable (fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 *
      gaussianKernel Λ θ (θ_pts b))) ∧
    priorMatrixJa P θ_pts Λ a b = ∑ i, prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
      ∏ j ∈ Finset.univ.erase i, prior1DI (P₁ j) (θ_pts a j) (θ_pts b j) Λ := by
  let f (i : Fin N) (t : ℝ) :=
    P₁ i t * Real.exp (-((t - θ_pts a i) ^ 2 + (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))
  let w (i : Fin N) (t : ℝ) := (t - θ_pts a i) ^ 2; let g (i : Fin N) (t : ℝ) := w i t * f i t
  have hsw := single_weight_integrable_and_integral f g w hI_int
    (fun i ↦ (hJa_int i).congr (ae_of_all _ fun _ ↦ by dsimp [g, w, f]; ring)) fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
    exact hsw.1.congr (ae_of_all _ fun x ↦ (prod_integrand_Ja hP θ_pts Λ a b x).symm)
  · rw [priorMatrixJa_def, Matrix.of_apply, euclidean_integral_eq_pi]
    simp_rw [prod_integrand_Ja hP θ_pts Λ a b]; rw [hsw.2]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * _)
      (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [g, w, f]; ring))

/-- Product-prior factorization of $J_{ab;a}$ without division. -/
theorem priorMatrixJa_eq_sum_erase {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJa_int : prior1DJaIntegrable P₁ θ_pts Λ a b) :
    priorMatrixJa P θ_pts Λ a b = ∑ i, prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
      ∏ j ∈ Finset.univ.erase i, prior1DI (P₁ j) (θ_pts a j) (θ_pts b j) Λ :=
  (prod_prior_Ja_helper hP θ_pts Λ a b hI_int hJa_int).2

/-- Product-prior factorization of $J_{ab;b}$ without division. -/
theorem priorMatrixJb_eq_sum_erase {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJb_int : prior1DJbIntegrable P₁ θ_pts Λ a b) :
    priorMatrixJb P θ_pts Λ a b = ∑ i, prior1DJb (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
      ∏ j ∈ Finset.univ.erase i, prior1DI (P₁ j) (θ_pts a j) (θ_pts b j) Λ := by
  rw [priorMatrixJb_eq_transpose_Ja, Matrix.transpose_apply,
    priorMatrixJa_eq_sum_erase hP θ_pts Λ b a (fun i ↦ by simpa [add_comm] using hI_int i)
      (fun i ↦ by simpa [add_comm] using hJb_int i)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [prior1DJa, prior1DJb, prior1DI, add_comm]

/-- Ratio form of product-prior factorization for $J_{ab;a}$. -/
theorem priorMatrixJa_eq_mul_sum {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJa_int : prior1DJaIntegrable P₁ θ_pts Λ a b)
    (hI_ne : ∀ i, prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ ≠ 0) :
    priorMatrixJa P θ_pts Λ a b = priorMatrixI P θ_pts Λ a b *
      ∑ i, prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
        prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ := by
  rw [priorMatrixJa_eq_sum_erase hP θ_pts Λ a b hI_int hJa_int,
    priorMatrixI_eq_prod hP θ_pts Λ a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ prior1DI (P₁ j) (θ_pts a j) (θ_pts b j) Λ)
    (Finset.mem_univ i)]
  have hi := hI_ne i; field_simp [hi]

/-- Ratio form of product-prior factorization for $J_{ab;b}$. -/
theorem priorMatrixJb_eq_mul_sum {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJb_int : prior1DJbIntegrable P₁ θ_pts Λ a b)
    (hI_ne : ∀ i, prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ ≠ 0) :
    priorMatrixJb P θ_pts Λ a b = priorMatrixI P θ_pts Λ a b *
      ∑ i, prior1DJb (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
        prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ := by
  rw [priorMatrixJb_eq_transpose_Ja, Matrix.transpose_apply, priorMatrixJa_eq_mul_sum hP θ_pts Λ b a
    (fun i ↦ by simpa [add_comm] using hI_int i) (fun i ↦ by simpa [add_comm] using hJb_int i)
    (fun i ↦ by simpa [prior1DI, add_comm] using hI_ne i),
    (priorMatrix_isSymm P θ_pts Λ).1.apply b a]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    simp only [prior1DJa, prior1DJb, prior1DI, add_comm])

/-- Product-prior factorization $J_{ab} = I_{ab} \sum_i (J_{ab;ai} + J_{ab;bi}) / I_{ab;i}$
(`smooth_optimize.tex:100`). -/
theorem priorMatrixJ_eq_mul_sum {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJa_int : prior1DJaIntegrable P₁ θ_pts Λ a b)
    (hJb_int : prior1DJbIntegrable P₁ θ_pts Λ a b)
    (hI_ne : ∀ i, prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ ≠ 0) :
    priorMatrixJ P θ_pts Λ a b = priorMatrixI P θ_pts Λ a b *
      ∑ i, (prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ +
        prior1DJb (P₁ i) (θ_pts a i) (θ_pts b i) Λ) /
        prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ := by
  rw [priorMatrixJ_def, Matrix.add_apply,
    priorMatrixJa_eq_mul_sum hP θ_pts Λ a b hI_int hJa_int hI_ne,
    priorMatrixJb_eq_mul_sum hP θ_pts Λ a b hI_int hJb_int hI_ne, ← mul_add,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (add_div _ _ _).symm)

private lemma prod_prior_K_helper {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJa_int : prior1DJaIntegrable P₁ θ_pts Λ a b)
    (hJb_int : prior1DJbIntegrable P₁ θ_pts Λ a b) (hK_int : prior1DKIntegrable P₁ θ_pts Λ a b) :
    Integrable (fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ_pts a - θ‖ ^ 2 *
      ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts b))) ∧
    priorMatrixK P θ_pts Λ a b = ∑ i : Fin N, ∑ j : Fin N,
      if i = j then prior1DK (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
        ∏ k ∈ Finset.univ.erase i, prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ
      else prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
        prior1DJb (P₁ j) (θ_pts a j) (θ_pts b j) Λ *
        ∏ k ∈ (Finset.univ.erase i).erase j, prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ := by
  classical
  let f (i : Fin N) (t : ℝ) := P₁ i t * Real.exp (-((t - θ_pts a i) ^ 2 +
    (t - θ_pts b i) ^ 2) / (2 * Λ ^ 2))
  let wa (i : Fin N) (t : ℝ) := (t - θ_pts a i) ^ 2
  let wb (i : Fin N) (t : ℝ) := (t - θ_pts b i) ^ 2
  let ga (i : Fin N) (t : ℝ) := wa i t * f i t; let gb (i : Fin N) (t : ℝ) := wb i t * f i t
  let hk (i : Fin N) (t : ℝ) := wa i t * wb i t * f i t
  have hdw := double_weight_integrable_and_integral f ga gb hk wa wb hI_int
    (fun i ↦ (hJa_int i).congr (ae_of_all _ fun _ ↦ by dsimp [ga, wa, f]; ring))
    (fun i ↦ (hJb_int i).congr (ae_of_all _ fun _ ↦ by dsimp [gb, wb, f]; ring))
    (fun i ↦ (hK_int i).congr (ae_of_all _ fun _ ↦ by dsimp [hk, wa, wb, f]; ring))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨?_, ?_⟩
  · rw [← (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
    exact hdw.1.congr (ae_of_all _ fun x ↦ (prod_integrand_K hP θ_pts Λ a b x).symm)
  · rw [priorMatrixK_def, Matrix.of_apply, euclidean_integral_eq_pi]
    simp_rw [prod_integrand_K hP θ_pts Λ a b]; rw [hdw.2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [f, hk, wa, wb, prior1DI, prior1DK]; congr 1
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    · simp only [f, ga, gb, wa, wb, prior1DI, prior1DJa, prior1DJb]; congr 1; congr 1
      · exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      · exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Product-prior factorization
$K_{ab} = \frac{J_{ab;a} J_{ab;b}}{I_{ab}} + I_{ab} \sum_i \left(\frac{K_{ab;i}}{I_{ab;i}} -
\frac{J_{ab;ai} J_{ab;bi}}{I_{ab;i}^2}\right)$ (`smooth_optimize.tex:102-104`). -/
theorem priorMatrixK_eq_add_sum {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M)
    (hI_int : prior1DIIntegrable P₁ θ_pts Λ a b) (hJa_int : prior1DJaIntegrable P₁ θ_pts Λ a b)
    (hJb_int : prior1DJbIntegrable P₁ θ_pts Λ a b) (hK_int : prior1DKIntegrable P₁ θ_pts Λ a b)
    (hI_ne : ∀ i, prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ ≠ 0) :
    priorMatrixK P θ_pts Λ a b = priorMatrixJa P θ_pts Λ a b * priorMatrixJb P θ_pts Λ a b /
        priorMatrixI P θ_pts Λ a b + priorMatrixI P θ_pts Λ a b *
          ∑ i, (prior1DK (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
              prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ -
            prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
              prior1DJb (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
              (prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ) ^ 2) := by
  classical
  have hIab_prod := priorMatrixI_eq_prod hP θ_pts Λ a b
  have hIab_ne : priorMatrixI P θ_pts Λ a b ≠ 0 :=
    hIab_prod ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hI_ne i
  let α (i : Fin N) := prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
    prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ
  let β (i : Fin N) := prior1DJb (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
    prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ
  let κ (i : Fin N) := prior1DK (P₁ i) (θ_pts a i) (θ_pts b i) Λ /
    prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ
  rw [(prod_prior_K_helper hP θ_pts Λ a b hI_int hJa_int hJb_int hK_int).2]
  have hrew : ∀ i j : Fin N,
      (if i = j then prior1DK (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
        ∏ k ∈ Finset.univ.erase i, prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ
      else prior1DJa (P₁ i) (θ_pts a i) (θ_pts b i) Λ *
        prior1DJb (P₁ j) (θ_pts a j) (θ_pts b j) Λ *
        ∏ k ∈ (Finset.univ.erase i).erase j, prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ) =
      priorMatrixI P θ_pts Λ a b * (α i * β j) +
        (if i = j then priorMatrixI P θ_pts Λ a b * (κ i - α i * β i) else 0) := by
    intro i j; split_ifs with hij
    · subst hij; rw [hIab_prod, ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ) (Finset.mem_univ i)]
      have hi := hI_ne i; dsimp only [α, β, κ]; field_simp [hi]; ring
    · rw [hIab_prod, ← Finset.mul_prod_erase Finset.univ
          (fun k ↦ prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun k ↦ prior1DI (P₁ k) (θ_pts a k) (θ_pts b k) Λ)
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hi := hI_ne i; have hj := hI_ne j; dsimp only [α, β]; field_simp [hi, hj]; ring
  simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [show (∑ x : Fin N, ∑ y : Fin N, priorMatrixI P θ_pts Λ a b * (α x * β y)) =
      priorMatrixI P θ_pts Λ a b * ((∑ i, α i) * (∑ j, β j)) by
        calc _ = priorMatrixI P θ_pts Λ a b * ∑ x : Fin N, ∑ y : Fin N, α x * β y := by
                simp_rw [← Finset.mul_sum]
          _ = _ := by rw [Finset.sum_mul_sum],
    ← Finset.mul_sum, ← mul_add, priorMatrixJa_eq_mul_sum hP θ_pts Λ a b hI_int hJa_int hI_ne,
    priorMatrixJb_eq_mul_sum hP θ_pts Λ a b hI_int hJb_int hI_ne]
  dsimp only [α, β, κ]; field_simp [hIab_ne]

/-- Strict positivity of `priorMatrixI` entries for a positive-marginal product prior. -/
theorem priorMatrixI_pos_of_prod {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (hI_pos : ∀ a b i, 0 < prior1DI (P₁ i) (θ_pts a i) (θ_pts b i) Λ) (a b : Fin M) :
    0 < priorMatrixI P θ_pts Λ a b := by
  rw [priorMatrixI_eq_prod hP θ_pts Λ a b]; exact Finset.prod_pos fun i _ ↦ hI_pos a b i

/-- Specialization of `accuracyMetric_eq_accuracyMetricTrace` to coordinate product priors. -/
theorem accuracyMetric_eq_accuracyMetricTrace_of_prod {N M : ℕ} {P₁ : Fin N → ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → ℝ} (hP : ∀ θ, P θ = ∏ i, P₁ i (θ i))
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    {B B' : Matrix (Fin M) (Fin M) ℝ} (hB : B.IsSymm) (hB' : B'.IsSymm)
    (hP1_one : ∀ i, ∫ t, P₁ i t = 1) (hP1_int : ∀ i, Integrable (P₁ i))
    (hI_int : ∀ a b, prior1DIIntegrable P₁ θ_pts Λ a b)
    (hJa_int : ∀ a b, prior1DJaIntegrable P₁ θ_pts Λ a b)
    (hJb_int : ∀ a b, prior1DJbIntegrable P₁ θ_pts Λ a b)
    (hK_int : ∀ a b, prior1DKIntegrable P₁ θ_pts Λ a b) :
    accuracyMetric P θ_pts Λ W_ΛΛ B B' = accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' := by
  have hP_eq : P = prodPriorPDF P₁ := funext hP
  have hJa_prod : ∀ a b, Integrable fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ *
      ‖θ_pts a - θ‖ ^ 2 * gaussianKernel Λ θ (θ_pts b)) := fun a b ↦
    (prod_prior_Ja_helper hP θ_pts Λ a b (hI_int a b) (hJa_int a b)).1
  refine accuracyMetric_eq_accuracyMetricTrace P θ_pts Λ W_ΛΛ hB hB'
    (by rw [hP_eq]; exact integral_prodPriorPDF_eq_one hP1_one)
    (by rw [hP_eq]; exact integrable_prodPriorPDF hP1_int)
    (fun a b ↦ by
      rw [← (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
      exact (Integrable.fintype_prod (hI_int a b)).congr (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_def]; exact (prod_integrand_I hP θ_pts Λ a b x).symm))
    hJa_prod
    (fun a b ↦ (show (fun θ ↦ P θ * (gaussianKernel Λ (θ_pts a) θ * ‖θ - θ_pts b‖ ^ 2 *
          gaussianKernel Λ θ (θ_pts b))) = fun θ ↦ P θ * (gaussianKernel Λ (θ_pts b) θ *
            ‖θ_pts b - θ‖ ^ 2 * gaussianKernel Λ θ (θ_pts a)) by
      funext θ; rw [gaussianKernel_symm Λ (θ_pts b) θ, gaussianKernel_symm Λ θ (θ_pts a),
        norm_sub_rev (θ_pts b) θ]; ring) ▸ hJa_prod b a)
    fun a b ↦ (prod_prior_K_helper hP θ_pts Λ a b (hI_int a b) (hJa_int a b) (hJb_int a b)
      (hK_int a b)).1

end AccuracyAndPriorMatrices

/-! ### 2. Unconstrained Gaussian Expectation Bridges (Section 2 to Section 3) -/

section GaussianExpectationBridges

private lemma integrable_coord_mul_multivariateGaussian {M : ℕ}
    (S : Matrix (Fin M) (Fin M) ℝ) (i j : Fin M) :
    Integrable (fun x : EuclideanSpace ℝ (Fin M) ↦ x i * x j) (multivariateGaussian 0 S) := by
  refine (integrable_prod_pow_sub_multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) 0 S
    (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0))).congr
      (ae_of_all _ fun x ↦ ?_)
  simp only [PiLp.zero_apply, sub_zero]
  by_cases hij : i = j
  · subst hij; rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [pow_two]
  · rw [Finset.prod_eq_mul i j hij (fun k _ ⟨hki, hkj⟩ ↦ by simp [hki, hkj])
      (fun h ↦ absurd (Finset.mem_univ i) h) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [hij, Ne.symm hij]

private lemma integrable_quadForm_multivariateGaussian {M : ℕ}
    (A : Matrix (Fin M) (Fin M) ℝ) (S : Matrix (Fin M) (Fin M) ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin M) ↦ y.ofLp ⬝ᵥ (A *ᵥ y.ofLp))
      (multivariateGaussian 0 S) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin M) ↦ y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) =
      fun y ↦ ∑ i : Fin M, ∑ j : Fin M, A i j * (y i * y j) := funext fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change y i * (A i j * y j) = _; ring
  rw [heq]; exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul_multivariateGaussian S i j).const_mul _

/-- Exact Gaussian quadratic-form expectation `E[yᵀ A y] = σ_A^2 Tr(A B)` for
`y ~ N(0, σ_A^2 B)` with positive-semidefinite `B` (`eq:yaybbar`). -/
theorem integral_quadForm_multivariateGaussian {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosSemidef) (σ_A : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin M), y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)
        ∂multivariateGaussian 0 (σ_A ^ 2 • B)) = σ_A ^ 2 * (A * B).trace := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) (σ_A ^ 2 • B)
  have hS : (σ_A ^ 2 • B).PosSemidef := hB.smul (sq_nonneg σ_A)
  have hcoord (i j : Fin M) : (∫ y : EuclideanSpace ℝ (Fin M), y i * y j ∂μ) = σ_A ^ 2 * B i j := by
    have hcov := covariance_eval_multivariateGaussian (μ := 0) hS i j
    rw [covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
    simpa [μ, Matrix.smul_apply, smul_eq_mul] using hcov
  have heq : (fun y : EuclideanSpace ℝ (Fin M) ↦ y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) =
      fun y ↦ ∑ i : Fin M, ∑ j : Fin M, A i j * (y i * y j) := funext fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change y i * (A i j * y j) = _; ring
  have hint1 (i : Fin M) : Integrable (fun y : EuclideanSpace ℝ (Fin M) ↦
      ∑ j : Fin M, A i j * (y i * y j)) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_mul_multivariateGaussian (σ_A ^ 2 • B) i j).const_mul _
  have hinner (i : Fin M) : (∫ y : EuclideanSpace ℝ (Fin M),
      ∑ j : Fin M, A i j * (y i * y j) ∂μ) = ∑ j : Fin M, A i j * (σ_A ^ 2 * B i j) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_mul_multivariateGaussian (σ_A ^ 2 • B) i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hcoord]
  change (∫ y : EuclideanSpace ℝ (Fin M), y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) ∂μ) = _
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint1 i]
  simp_rw [hinner]
  have hBsym : ∀ i j : Fin M, B j i = B i j := fun i j ↦ by
    simpa using hB.isHermitian.apply i j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hBsym i j]; ring

/-- Unconstrained Gaussian expectation bridge `E[negHessianLogZ] = priorExpectedWInv` for
`y ~ N(0, σ_A^2 B)` (`smooth_optimize.tex:35-40`). -/
theorem integral_negHessianLogZ_eq_priorExpectedWInv {M : ℕ}
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) (B' B'' : Matrix (Fin M) (Fin M) ℝ)
    {σ_A Λ : ℝ} (hσ : σ_A ≠ 0) (hΛ : Λ ≠ 0) (i j : Fin 2) :
    (∫ y : EuclideanSpace ℝ (Fin M),
        negHessianLogZ B B' B'' y.ofLp σ_A Λ i j ∂multivariateGaussian 0 (σ_A ^ 2 • B)) =
      priorExpectedWInv M σ_A Λ (B' * B⁻¹).trace (B' * B⁻¹ * B' * B⁻¹).trace i j := by
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hB.det_pos.ne'.isUnit
  have hq (A : Matrix (Fin M) (Fin M) ℝ) :=
    integral_quadForm_multivariateGaussian A hB.posSemidef σ_A
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [negHessianLogZ_zero_zero, negHessianSigmaSigma_def, priorExpectedWInv_zero_zero,
      div_eq_mul_inv]
    rw [integral_add (integrable_const _)
        (((integrable_quadForm_multivariateGaussian B⁻¹ _).const_mul 3).mul_const _),
      integral_const, integral_mul_const, integral_const_mul, hq B⁻¹, hBB, Matrix.trace_one,
      Fintype.card_fin, MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
    field_simp [hσ]; ring
  · simp only [negHessianLogZ_zero_one, negHessianSigmaLambda_def, priorExpectedWInv_zero_one]
    rw [integral_const_mul, hq (B⁻¹ * B' * B⁻¹), show B⁻¹ * B' * B⁻¹ * B = B⁻¹ * (B' * (B⁻¹ * B))
        by simp only [Matrix.mul_assoc], hBB, Matrix.mul_one, Matrix.trace_mul_comm B⁻¹ B']
    field_simp [hσ, hΛ]
  · simp only [negHessianLogZ_one_zero, negHessianSigmaLambda_def, priorExpectedWInv_one_zero]
    rw [integral_const_mul, hq (B⁻¹ * B' * B⁻¹), show B⁻¹ * B' * B⁻¹ * B = B⁻¹ * (B' * (B⁻¹ * B))
        by simp only [Matrix.mul_assoc], hBB, Matrix.mul_one, Matrix.trace_mul_comm B⁻¹ B']
    field_simp [hσ, hΛ]
  · simp only [negHessianLogZ_one_one, negHessianLambdaLambda_def, priorExpectedWInv_one_one]
    let c₀ := (1 / 2 : ℝ) * (-(3 / Λ ^ 4) * (B⁻¹ * B').trace +
      (Λ ^ 6)⁻¹ * ((B⁻¹ * B'').trace - (B⁻¹ * B' * B⁻¹ * B').trace))
    let Q₁ := 2 • (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) - B⁻¹ * B'' * B⁻¹
    let Q₂ := B⁻¹ * B' * B⁻¹
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) (σ_A ^ 2 • B)
    have hq1 : Integrable (fun y : EuclideanSpace ℝ (Fin M) ↦
        1 / (2 * σ_A ^ 2 * Λ ^ 6) * (y.ofLp ⬝ᵥ Q₁ *ᵥ y.ofLp)) μ :=
      (integrable_quadForm_multivariateGaussian Q₁ _).const_mul _
    have hq2 : Integrable (fun y : EuclideanSpace ℝ (Fin M) ↦
        3 / (2 * σ_A ^ 2 * Λ ^ 4) * (y.ofLp ⬝ᵥ Q₂ *ᵥ y.ofLp)) μ :=
      (integrable_quadForm_multivariateGaussian Q₂ _).const_mul _
    have h12 : Integrable (fun y : EuclideanSpace ℝ (Fin M) ↦
        c₀ + 1 / (2 * σ_A ^ 2 * Λ ^ 6) * (y.ofLp ⬝ᵥ Q₁ *ᵥ y.ofLp)) μ :=
      (integrable_const c₀).add hq1
    change (∫ y : EuclideanSpace ℝ (Fin M),
        (c₀ + 1 / (2 * σ_A ^ 2 * Λ ^ 6) * (y.ofLp ⬝ᵥ Q₁ *ᵥ y.ofLp)) +
          3 / (2 * σ_A ^ 2 * Λ ^ 4) * (y.ofLp ⬝ᵥ Q₂ *ᵥ y.ofLp) ∂μ) = _
    rw [integral_add h12 hq2, integral_add (integrable_const c₀) hq1,
      integral_const, integral_const_mul, integral_const_mul, hq Q₁, hq Q₂,
      MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have htr1 : (Q₁ * B).trace = 2 * (B' * B⁻¹ * B' * B⁻¹).trace - (B⁻¹ * B'').trace := by
      simp only [Q₁, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul]
      rw [show B⁻¹ * B' * B⁻¹ * B' * B⁻¹ * B = B⁻¹ * (B' * B⁻¹ * B') * (B⁻¹ * B) by
          simp only [Matrix.mul_assoc], hBB, Matrix.mul_one,
        Matrix.trace_mul_comm B⁻¹ (B' * B⁻¹ * B'),
        show B' * B⁻¹ * B' * B⁻¹ = (B' * B⁻¹ * B') * B⁻¹ by simp only [Matrix.mul_assoc],
        show B⁻¹ * B'' * B⁻¹ * B = B⁻¹ * B'' * (B⁻¹ * B) by simp only [Matrix.mul_assoc],
        hBB, Matrix.mul_one, two_smul, two_mul]
    have htr2 : (Q₂ * B).trace = (B⁻¹ * B').trace := by
      rw [show Q₂ * B = B⁻¹ * B' * (B⁻¹ * B) by simp only [Q₂, Matrix.mul_assoc],
        hBB, Matrix.mul_one]
    have htr3 : (B⁻¹ * B' * B⁻¹ * B').trace = (B' * B⁻¹ * B' * B⁻¹).trace := by
      rw [Matrix.trace_mul_comm (B⁻¹ * B' * B⁻¹) B',
        show B' * (B⁻¹ * B' * B⁻¹) = B' * B⁻¹ * B' * B⁻¹ by simp only [Matrix.mul_assoc]]
    rw [htr1, htr2]; dsimp only [c₀]; rw [htr3]; field_simp [hσ, hΛ]; ring

/-- Unconstrained Gaussian expectation bridge
`E[(∂_Λ Y(θ))^2] = (σ_A^2 / Λ^6) * expectedPriorVarQuad` for `y ~ N(0, σ_A^2 B)`
(`eq:d2EdL2`). -/
theorem integral_sq_dEmulatorMeanDLambda_eq_expectedPriorVarQuad {N M : ℕ}
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {B B' : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) (hB' : B'.IsSymm)
    (σ_A : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    (∫ y : EuclideanSpace ℝ (Fin M),
        (dEmulatorMeanDLambda θ_pts Λ B B' y.ofLp θ) ^ 2 ∂multivariateGaussian 0 (σ_A ^ 2 • B)) =
      (σ_A ^ 2 / Λ ^ 6) * expectedPriorVarQuad θ_pts Λ B B' θ := by
  let u : Fin M → ℝ := fun a ↦ ‖θ - θ_pts a‖ ^ 2 * gaussianKernel Λ θ (θ_pts a)
  let k : Fin M → ℝ := fun a ↦ gaussianKernel Λ θ (θ_pts a)
  let v : Fin M → ℝ := B⁻¹ *ᵥ u - (B⁻¹ * B' * B⁻¹) *ᵥ k
  have hBinv : B⁻¹.IsSymm := hB.inv.isHermitian
  have hM1 : (B⁻¹ * B' * B⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hBinv.eq, hB'.eq,
      Matrix.mul_assoc]
  have hlin (y : Fin M → ℝ) : dEmulatorMeanDLambda θ_pts Λ B B' y θ = (Λ ^ 3)⁻¹ * (v ⬝ᵥ y) := by
    rw [dEmulatorMeanDLambda_def]
    have h1 : u ⬝ᵥ (B⁻¹ *ᵥ y) = (B⁻¹ *ᵥ u) ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBinv.eq]
    have h2 : k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y) = ((B⁻¹ * B' * B⁻¹) *ᵥ k) ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM1.eq]
    change (Λ ^ 3)⁻¹ * (u ⬝ᵥ (B⁻¹ *ᵥ y) - k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y)) = _
    rw [h1, h2, ← sub_dotProduct]
  have hsq (y : Fin M → ℝ) : (dEmulatorMeanDLambda θ_pts Λ B B' y θ) ^ 2 =
      ((Λ ^ 3)⁻¹) ^ 2 * (y ⬝ᵥ (Matrix.vecMulVec v v *ᵥ y)) := by
    rw [hlin, mul_pow]; congr 1
    simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsq]
  rw [integral_const_mul,
    integral_quadForm_multivariateGaussian (Matrix.vecMulVec v v) hB.posSemidef σ_A]
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB.det_pos.ne'.isUnit
  have htr : (Matrix.vecMulVec v v * B).trace = expectedPriorVarQuad θ_pts Λ B B' θ := by
    have h1 : (Matrix.vecMulVec v v * B).trace = v ⬝ᵥ (B *ᵥ v) := by
      have hBsym : ∀ i j : Fin M, B j i = B i j := fun i j ↦ by
        simpa using hB.isHermitian.apply i j
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec,
        Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hBsym i j]; ring
    have hBv : B *ᵥ v = u - (B' * B⁻¹) *ᵥ k := by
      dsimp only [v]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBBinv, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, show B * (B⁻¹ * B' * B⁻¹) = B' * B⁻¹ by
          calc B * (B⁻¹ * B' * B⁻¹) = (B * B⁻¹) * B' * B⁻¹ := by simp only [Matrix.mul_assoc]
            _ = B' * B⁻¹ := by rw [hBBinv, Matrix.one_mul]]
    have h13 : (B⁻¹ *ᵥ u) ⬝ᵥ ((B' * B⁻¹) *ᵥ k) = u ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ k) := by
      calc (B⁻¹ *ᵥ u) ⬝ᵥ ((B' * B⁻¹) *ᵥ k)
          = (B⁻¹ᵀ *ᵥ u) ⬝ᵥ ((B' * B⁻¹) *ᵥ k) := by rw [hBinv.eq]
        _ = u ⬝ᵥ (B⁻¹ *ᵥ ((B' * B⁻¹) *ᵥ k)) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ k) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h14 : ((B⁻¹ * B' * B⁻¹) *ᵥ k) ⬝ᵥ ((B' * B⁻¹) *ᵥ k) =
        k ⬝ᵥ ((B⁻¹ * B' * B⁻¹ * B' * B⁻¹) *ᵥ k) := by
      calc ((B⁻¹ * B' * B⁻¹) *ᵥ k) ⬝ᵥ ((B' * B⁻¹) *ᵥ k)
          = ((B⁻¹ * B' * B⁻¹)ᵀ *ᵥ k) ⬝ᵥ ((B' * B⁻¹) *ᵥ k) := by rw [hM1.eq]
        _ = k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ ((B' * B⁻¹) *ᵥ k)) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ = k ⬝ᵥ ((B⁻¹ * B' * B⁻¹ * B' * B⁻¹) *ᵥ k) := by
            rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    have h15 : u ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ k) = k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM1.eq, dotProduct_comm]
    have hvv : v ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ (B⁻¹ *ᵥ u) - u ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ k) -
        k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ u) + k ⬝ᵥ ((B⁻¹ * B' * B⁻¹ * B' * B⁻¹) *ᵥ k) := by
      rw [hBv, show v = B⁻¹ *ᵥ u - (B⁻¹ * B' * B⁻¹) *ᵥ k from rfl,
        dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_comm (B⁻¹ *ᵥ u) u, dotProduct_comm ((B⁻¹ * B' * B⁻¹) *ᵥ k) u, h13, h14, h15]
      ring
    rw [h1, hvv, expectedPriorVarQuad_def]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hT1 : ∑ a, ∑ b, u a * (B⁻¹ a b * u b) = ∑ a, ∑ b,
        gaussianKernel Λ (θ_pts b) θ * ‖θ_pts b - θ‖ ^ 2 * ‖θ - θ_pts a‖ ^ 2 *
          gaussianKernel Λ θ (θ_pts a) * B⁻¹ a b :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp only [u, gaussianKernel_symm Λ (θ_pts b) θ, norm_sub_rev (θ_pts b) θ]; ring
    have hT2 : ∑ a, ∑ b, u a * ((B⁻¹ * B' * B⁻¹) a b * k b) = ∑ a, ∑ b,
        gaussianKernel Λ (θ_pts b) θ * ‖θ - θ_pts a‖ ^ 2 * gaussianKernel Λ θ (θ_pts a) *
          (B⁻¹ * B' * B⁻¹) a b :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp only [u, k, gaussianKernel_symm Λ (θ_pts b) θ]; ring
    have hT3 : ∑ a, ∑ b, k a * ((B⁻¹ * B' * B⁻¹) a b * u b) = ∑ a, ∑ b,
        gaussianKernel Λ (θ_pts b) θ * ‖θ - θ_pts b‖ ^ 2 * gaussianKernel Λ θ (θ_pts a) *
          (B⁻¹ * B' * B⁻¹) a b :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp only [u, k, gaussianKernel_symm Λ (θ_pts b) θ]; ring
    have hT4 : ∑ a, ∑ b, k a * ((B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b * k b) = ∑ a, ∑ b,
        gaussianKernel Λ (θ_pts b) θ * gaussianKernel Λ θ (θ_pts a) *
          (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) a b :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp only [k, gaussianKernel_symm Λ (θ_pts b) θ]; ring
    rw [hT1, hT2, hT3, hT4]
  rw [htr, inv_pow, ← pow_mul]; ring

/-- Unconstrained Gaussian expectation bridge
`E[totalEmulatorVar / σ_A^2] = accuracyMetricIntegrand` for `y ~ N(0, σ_A^2 B)` (`eq:sigmabar`).
-/
theorem integral_totalEmulatorVar_div_eq_accuracyMetricIntegrand {N M : ℕ}
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {B B' : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) (hB' : B'.IsSymm)
    {σ_A : ℝ} (hσ : σ_A ≠ 0) (W_ΛΛ : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    (∫ y : EuclideanSpace ℝ (Fin M),
        totalEmulatorVar θ_pts Λ B B' y.ofLp (σ_A ^ 2) W_ΛΛ θ / σ_A ^ 2
        ∂multivariateGaussian 0 (σ_A ^ 2 • B)) =
      accuracyMetricIntegrand θ_pts Λ W_ΛΛ B B' θ := by
  let c₀ : ℝ :=
    1 - ∑ a, ∑ b, gaussianKernel Λ θ (θ_pts a) * B⁻¹ a b * gaussianKernel Λ (θ_pts b) θ
  have hc₀ : emulatorCoeffVar θ_pts Λ B (σ_A ^ 2) θ / σ_A ^ 2 = c₀ := by
    rw [emulatorCoeffVar_def, mul_div_cancel_left₀ _ (pow_ne_zero 2 hσ)]
    congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [gaussianKernel_symm Λ (θ_pts b) θ]; ring
  have hrew : (fun y : EuclideanSpace ℝ (Fin M) ↦
      totalEmulatorVar θ_pts Λ B B' y.ofLp (σ_A ^ 2) W_ΛΛ θ / σ_A ^ 2) =
      fun y ↦ c₀ + (W_ΛΛ / σ_A ^ 2) * (dEmulatorMeanDLambda θ_pts Λ B B' y.ofLp θ) ^ 2 := by
    ext y; rw [totalEmulatorVar_def, add_div, hc₀]; ring
  let u : Fin M → ℝ := fun a ↦ ‖θ - θ_pts a‖ ^ 2 * gaussianKernel Λ θ (θ_pts a)
  let k : Fin M → ℝ := fun a ↦ gaussianKernel Λ θ (θ_pts a)
  let v : Fin M → ℝ := B⁻¹ *ᵥ u - (B⁻¹ * B' * B⁻¹) *ᵥ k
  have hBinv : B⁻¹.IsSymm := hB.inv.isHermitian
  have hM1 : (B⁻¹ * B' * B⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hBinv.eq, hB'.eq,
      Matrix.mul_assoc]
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin M) ↦
      (dEmulatorMeanDLambda θ_pts Λ B B' y.ofLp θ) ^ 2) (multivariateGaussian 0 (σ_A ^ 2 • B)) := by
    have hq : (fun y : EuclideanSpace ℝ (Fin M) ↦
        (dEmulatorMeanDLambda θ_pts Λ B B' y.ofLp θ) ^ 2) =
        fun y ↦ ((Λ ^ 3)⁻¹) ^ 2 * (y.ofLp ⬝ᵥ (Matrix.vecMulVec v v *ᵥ y.ofLp)) := funext fun y ↦ by
      rw [dEmulatorMeanDLambda_def]
      have h1 : u ⬝ᵥ (B⁻¹ *ᵥ y.ofLp) = (B⁻¹ *ᵥ u) ⬝ᵥ y.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBinv.eq]
      have h2 : k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y.ofLp) = ((B⁻¹ * B' * B⁻¹) *ᵥ k) ⬝ᵥ y.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM1.eq]
      change ((Λ ^ 3)⁻¹ * (u ⬝ᵥ (B⁻¹ *ᵥ y.ofLp) - k ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y.ofLp))) ^ 2 = _
      rw [h1, h2, ← sub_dotProduct, mul_pow]; congr 1
      simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hq ▸ (integrable_quadForm_multivariateGaussian (Matrix.vecMulVec v v) _).const_mul _
  rw [hrew, integral_add (integrable_const c₀) (hint_sq.const_mul _), integral_const,
    integral_const_mul,
    integral_sq_dEmulatorMeanDLambda_eq_expectedPriorVarQuad θ_pts Λ hB hB' σ_A θ,
    MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    accuracyMetricIntegrand_def]
  dsimp only [c₀]; congr 1; field_simp [hσ]

end GaussianExpectationBridges

/-! ### 3. Parameter Scaling and Anisotropic Convergence Parameters -/

section AnisotropicScaling

/-- Anisotropic Gaussian correlation kernel with coordinatewise convergence scales $\Lambda_i$
(`smooth_optimize.tex:320`, `smooth_theory.tex:36`). -/
def anisotropicGaussianKernel {N : ℕ} (Λs : Fin N → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, Real.exp (-(θ₁ i - θ₂ i) ^ 2 / (2 * (Λs i) ^ 2))

/-- Definitional unfolding of `anisotropicGaussianKernel`. -/
theorem anisotropicGaussianKernel_def {N : ℕ} (Λs : Fin N → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) :
    anisotropicGaussianKernel Λs θ₁ θ₂ =
      ∏ i : Fin N, Real.exp (-(θ₁ i - θ₂ i) ^ 2 / (2 * (Λs i) ^ 2)) := rfl

/-- Scaling the parameters by $s_i \ne 0$ under an isotropic correlation length $\Lambda$ is
equivalent to assigning anisotropic convergence lengths $\Lambda_i = \Lambda / s_i$
(`smooth_optimize.tex:320`, `smooth_theory.tex:36`). -/
theorem scaled_gaussianKernel_eq_anisotropic {N : ℕ} (Λ : ℝ) {s : Fin N → ℝ}
    (hs : ∀ i, s i ≠ 0) (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel Λ (WithLp.toLp 2 fun i ↦ s i * θ₁ i)
        (WithLp.toLp 2 fun i ↦ s i * θ₂ i) =
      anisotropicGaussianKernel (fun i ↦ Λ / s i) θ₁ θ₂ := by
  rw [gaussianKernel_def, anisotropicGaussianKernel_def, PiLp.norm_sq_eq_of_L2,
    ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsi := hs i
  by_cases hΛ : Λ = 0
  · subst hΛ; simp
  · change -((s i * θ₁ i - s i * θ₂ i) ^ 2) / (2 * Λ ^ 2) =
      -(θ₁ i - θ₂ i) ^ 2 / (2 * (Λ / s i) ^ 2)
    rw [show (s i * θ₁ i - s i * θ₂ i) ^ 2 = s i ^ 2 * (θ₁ i - θ₂ i) ^ 2 by ring]
    field_simp [hsi, hΛ]

/-- Rescaling the uniform prior density on `(-1, 1)` by `s > 0` yields `uniformPriorPDF s`. -/
theorem uniformPriorPDF_div_eq {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    s⁻¹ * uniformPriorPDF 1 (θ / s) = uniformPriorPDF s θ := by
  simp only [uniformPriorPDF_def, abs_div, abs_of_pos hs, div_lt_one hs, mul_one]
  split_ifs
  · field_simp [hs.ne']
  · ring

/-- Rescaling a Gaussian prior density with precision `β > 0` by `s > 0` scales the precision to
`β / s ^ 2` (so `β = 3` yields precision `3 / s ^ 2` and r.m.s. `s / √3`,
`smooth_optimize.tex:320`). -/
theorem gaussianPriorPDF_div_eq {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (θ : ℝ) :
    s⁻¹ * gaussianPriorPDF β (θ / s) = gaussianPriorPDF (β / s ^ 2) θ := by
  rw [gaussianPriorPDF_def, gaussianPriorPDF_def,
    show 2 * Real.pi / (β / s ^ 2) = s ^ 2 * (2 * Real.pi / β) by field_simp [hβ.ne', hs.ne'],
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, mul_inv, mul_assoc]
  congr 2; field_simp [hs.ne']

end AnisotropicScaling

end Papers.arxiv_2610_29685

