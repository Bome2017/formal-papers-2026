module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Data-informed posterior
   approximation for Bayesian linear inverse problems", arXiv:2605.20770,
   https://arxiv.org/abs/2605.20770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2605_20770.EmpiricalBayes

import PaperLib.Analysis.Matrix.ContinuumStrain
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SpectralStepsize
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Posterior Approximation Accuracy via Förstner Distance and Kullback--Leibler Divergence

Formalizes Section 4.2 and Appendix A of `arXiv:2605.20770v1`, bounding the discrepancy between
the exact Gaussian posterior `π = N(x_λ, C_λ)` and the `k`-step Q-GKB approximation
`\hat{π}_k = N(\hat{x}_λ^{(k)}, \hat{C}_λ^{(k)})`. At `k = 0`, `\hat{A}_0 = 0` and
`T_1 = [α_1² + β_2²]` has no off-diagonal coupling term, so Lemma 4.1 is formalized via
`lanczosFrobError_sq_succ`, `lanczosFrobError_sq_succ_of_pos`, and
`not_lanczosFrobError_recurrence_at_zero` (see `README.md#formalization-notes`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_20770`:
* `exactPosterior`, `approxPosterior`, `whitenedHessian`, `whitenedApproxHessian`,
  `lanczosBasisMat`: Gaussian posteriors, whitened Hessians `A, \hat{A}_k`, and basis `Q_k`.
* `lanczosBasisMat_transpose_mul_self`, `whitenedApproxHessian_eq`,
  `whitenedHessian_mul_lanczosBasisMat_eq`, `lanczosBasisMat_transpose_mul_whitenedHessian_mul`,
  `whitenedApproxHessian_eq_proj`: `Q_kᵀ Q_k = 1`, three-term Lanczos relation, Galerkin identity
  `Q_kᵀ A Q_k = T_k`, and `\hat{A}_k = P_k A P_k`.
* `lanczosTraceError`, `lanczosFrobError`, `lanczosTraceError_succ`, `lanczosFrobError_sq_eq`,
  `lanczosFrobError_sq_succ`, `lanczosFrobError_sq_succ_of_pos`,
  `not_lanczosFrobError_recurrence_at_zero`: trace/Frobenius errors, recurrences, and `k = 0`
  counterexample.
* `l2_opNorm_inv_one_add_sub_inv_one_add_le`: PSD resolvent stability bound.
* `forstnerDist_posteriorCov_approxPosteriorCov_le`, `klDiv_approxPosterior_exactPosterior_le`,
  `klDiv_approxPosterior_exactPosterior_le_ennreal`, `thm_bnd_post`: Förstner and KL bounds.
* `exists_intended_domain_joint_witness_fin_three_four`: concrete `3 × 4` non-diagonal witness.

## Source correspondence

Corresponds to `arXiv:2605.20770v1`, Section 4.2 and Appendix A:
* Section 4.2 posteriors: `exactPosterior`, `approxPosterior`.
* Appendix A whitened Lanczos relations: `whitenedHessian_mul_lanczosBasisMat_eq`,
  `lanczosBasisMat_transpose_mul_whitenedHessian_mul`, `whitenedApproxHessian_eq_proj`.
* Lemma 4.1: `lanczosTraceError`, `lanczosFrobError`, `lanczosTraceError_nonneg`,
  `lanczosTraceError_succ`, `lanczosFrobError_sq_eq`, `lanczosFrobError_sq_succ`,
  `lanczosFrobError_sq_succ_of_pos`.
* Lemma 4.2: `l2_opNorm_inv_one_add_sub_inv_one_add_le`.
* Theorem 4.1: `forstnerDist_posteriorCov_approxPosteriorCov_le`,
  `klDiv_approxPosterior_exactPosterior_le`, `klDiv_approxPosterior_exactPosterior_le_ennreal`,
  `thm_bnd_post`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_20770

section PosteriorAndWhitened

variable {m n : ℕ}

/-- Exact Gaussian posterior distribution `π = N(x_λ, C_λ)` (Section 4.2). -/
noncomputable def exactPosterior (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian (posteriorMean G S Γ l y) (posteriorCov G S Γ l)

/-- Definitional equation for `Papers.arxiv_2605_20770.exactPosterior`. -/
theorem exactPosterior_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    exactPosterior G S Γ l y =
      ProbabilityTheory.multivariateGaussian (posteriorMean G S Γ l y) (posteriorCov G S Γ l) := rfl

/-- Approximate `k`-step Q-GKB Gaussian posterior distribution
`\hat{π}_k = N(\hat{x}_λ^{(k)}, \hat{C}_λ^{(k)})` (Section 4.2). -/
noncomputable def approxPosterior (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian (approxPosteriorMean G S Γ l y k)
    (approxPosteriorCov G S Γ y.ofLp k l)

/-- Definitional equation for `Papers.arxiv_2605_20770.approxPosterior`. -/
theorem approxPosterior_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    approxPosterior G S Γ l y k =
      ProbabilityTheory.multivariateGaussian (approxPosteriorMean G S Γ l y k)
        (approxPosteriorCov G S Γ y.ofLp k l) := rfl

/-- Prior-whitened Gauss--Newton Hessian `A = S^{1/2} H S^{1/2}`. -/
noncomputable def whitenedHessian (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt S * hessianMatrix G Γ * CFC.sqrt S

/-- Definitional equation for `Papers.arxiv_2605_20770.whitenedHessian`. -/
theorem whitenedHessian_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) :
    whitenedHessian G S Γ = CFC.sqrt S * hessianMatrix G Γ * CFC.sqrt S := rfl

private lemma cfcSqrt_isHermitian (S : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt S).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian

private lemma cfcSqrt_transpose (S : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (cfcSqrt_isHermitian S).eq]

/-- For positive-definite `Γ`, the whitened Hessian `A = S^{1/2} H S^{1/2}` is positive
semidefinite. -/
theorem posSemidef_whitenedHessian (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) :
    (whitenedHessian G S Γ).PosSemidef := by
  rw [whitenedHessian_def]
  simpa only [(cfcSqrt_isHermitian S).eq] using
    (posSemidef_hessianMatrix G hΓ).conjTranspose_mul_mul_same (CFC.sqrt S)

/-- Prior-whitened `k`-step Q-GKB approximate Hessian `\hat{A}_k = S^{1/2} \hat{H}_k S^{1/2}`. -/
noncomputable def whitenedApproxHessian (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt S * approxHessian G S Γ y k * CFC.sqrt S

/-- Definitional equation for `Papers.arxiv_2605_20770.whitenedApproxHessian`. -/
theorem whitenedApproxHessian_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    whitenedApproxHessian G S Γ y k = CFC.sqrt S * approxHessian G S Γ y k * CFC.sqrt S := rfl

/-- At `k = 0`, `whitenedApproxHessian G S Γ y 0 = 0`. -/
@[simp]
theorem whitenedApproxHessian_zero (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    whitenedApproxHessian G S Γ y 0 = 0 := by
  rw [whitenedApproxHessian_def, approxHessian_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The whitened approximate Hessian `\hat{A}_k` is positive semidefinite for all `k : ℕ`. -/
theorem posSemidef_whitenedApproxHessian (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    (whitenedApproxHessian G S Γ y k).PosSemidef := by
  rw [whitenedApproxHessian_def]
  simpa only [(cfcSqrt_isHermitian S).eq] using
    (posSemidef_approxHessian G S Γ y k).conjTranspose_mul_mul_same (CFC.sqrt S)

/-- Whitened Lanczos orthonormal basis matrix `Q_k = S^{1/2} Gᵀ V_k`. -/
noncomputable def lanczosBasisMat (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  CFC.sqrt S * Gᵀ * qgkbMatV (dataGram G S) Γ y k

/-- Definitional equation for `Papers.arxiv_2605_20770.lanczosBasisMat`. -/
theorem lanczosBasisMat_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    lanczosBasisMat G S Γ y k = CFC.sqrt S * Gᵀ * qgkbMatV (dataGram G S) Γ y k := rfl

/-- Column orthonormality `Q_kᵀ Q_k = 1` for every `k ≤ k_b`. -/
theorem lanczosBasisMat_transpose_mul_self (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    (lanczosBasisMat G S Γ y k)ᵀ * lanczosBasisMat G S Γ y k = 1 := by
  rw [lanczosBasisMat_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    cfcSqrt_transpose]
  calc (qgkbMatV (dataGram G S) Γ y k)ᵀ * (G * CFC.sqrt S) *
          (CFC.sqrt S * Gᵀ * qgkbMatV (dataGram G S) Γ y k)
      = (qgkbMatV (dataGram G S) Γ y k)ᵀ * (G * (CFC.sqrt S * CFC.sqrt S) * Gᵀ) *
          qgkbMatV (dataGram G S) Γ y k := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [CFC.sqrt_mul_sqrt_self S hS.nonneg, ← dataGram_def]
          exact qgkbMatV_transpose_mul_mul_qgkbMatV (posSemidef_dataGram G hS) hΓ y hk

/-- Factorization `\hat{A}_k = Q_k (B_kᵀ B_k) Q_kᵀ` for all `k : ℕ`. -/
theorem whitenedApproxHessian_eq (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    whitenedApproxHessian G S Γ y k =
      lanczosBasisMat G S Γ y k *
        ((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k) *
        (lanczosBasisMat G S Γ y k)ᵀ := by
  rw [whitenedApproxHessian_def, approxHessian_def, lanczosBasisMat_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, cfcSqrt_transpose]
  simp only [Matrix.mul_assoc]

/-- Three-term Lanczos matrix relation (Appendix A): for `1 ≤ k ≤ k_b`,
`A Q_k = Q_k (B_kᵀ B_k) + α_k β_k q_k e_{k-1}ᵀ` (0-based indexing). -/
theorem whitenedHessian_mul_lanczosBasisMat_eq (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    whitenedHessian G S Γ * lanczosBasisMat G S Γ y k =
      lanczosBasisMat G S Γ y k *
          ((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k) +
        (qgkbAlpha (dataGram G S) Γ y k * qgkbBeta (dataGram G S) Γ y k) •
          Matrix.vecMulVec ((CFC.sqrt S * Gᵀ) *ᵥ qgkbV (dataGram G S) Γ y k)
            (Pi.single ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ 1) := by
  let M := dataGram G S
  let Vk := qgkbMatV M Γ y k
  let Uk1 := qgkbMatU M Γ y k
  let Bk := qgkbBidiag M Γ y k
  let eLast : Fin k := ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩
  have hAQ : whitenedHessian G S Γ * lanczosBasisMat G S Γ y k =
      CFC.sqrt S * (Gᵀ * (Γ⁻¹ * Uk1)) * Bk := by
    rw [whitenedHessian_def, hessianMatrix_def, lanczosBasisMat_def]
    calc (CFC.sqrt S * (Gᵀ * Γ⁻¹ * G) * CFC.sqrt S) * (CFC.sqrt S * Gᵀ * Vk)
        = CFC.sqrt S * Gᵀ * Γ⁻¹ * ((G * (CFC.sqrt S * CFC.sqrt S) * Gᵀ) * Vk) := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt S * (Gᵀ * (Γ⁻¹ * Uk1)) * Bk := by
            rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, ← dataGram_def]
            dsimp only [Vk, Uk1, Bk]
            rw [mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y k]; simp only [Matrix.mul_assoc]
  have hB_row :
      Matrix.vecMulVec (qgkbV M Γ y k) (Pi.single (Fin.last k) 1) * Bk =
        qgkbBeta M Γ y k • Matrix.vecMulVec (qgkbV M Γ y k) (Pi.single eLast 1) := by
    ext r j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    simp only [Matrix.vecMulVec_apply]
    have hsum : (∑ i : Fin (k + 1), qgkbV M Γ y k r *
        (Pi.single (Fin.last k) (1 : ℝ) : Fin (k + 1) → ℝ) i * Bk i j) =
        qgkbV M Γ y k r * Bk (Fin.last k) j := by
      simp_rw [show ∀ i : Fin (k + 1), qgkbV M Γ y k r *
          (Pi.single (Fin.last k) (1 : ℝ) : Fin (k + 1) → ℝ) i * Bk i j =
          if i = Fin.last k then qgkbV M Γ y k r * Bk (Fin.last k) j else 0 from fun i ↦ by
        by_cases hi : i = Fin.last k <;> simp [hi],
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hBlast : Bk (Fin.last k) j =
        qgkbBeta M Γ y k * (Pi.single eLast (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Bk, qgkbBidiag_apply, Fin.val_last, ite_eq_right (by omega : k ≠ j.1)]
      by_cases hj : j = eLast
      · subst hj
        have h1 : k = eLast.1 + 1 := by simp [eLast]; omega
        rw [Pi.single_eq_same, mul_one, ite_eq_left h1, congrArg (qgkbBeta M Γ y) h1.symm]
      · have hj' : j.1 ≠ k - 1 := fun h ↦ hj (Fin.ext h)
        rw [ite_eq_right (by omega : k ≠ j.1 + 1), Pi.single_eq_of_ne hj, mul_zero]
    rw [hsum, hBlast]; ring
  have hrem_mul : (CFC.sqrt S * Gᵀ) * Matrix.vecMulVec (qgkbV M Γ y k) (Pi.single eLast 1) =
      Matrix.vecMulVec ((CFC.sqrt S * Gᵀ) *ᵥ qgkbV M Γ y k) (Pi.single eLast 1) := by
    ext r j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hAQ, transpose_mul_inv_mul_qgkbMatU_eq G hS hΓ y hk]
  calc CFC.sqrt S * (Gᵀ * (Vk * Bkᵀ + qgkbAlpha M Γ y k •
          Matrix.vecMulVec (qgkbV M Γ y k) (Pi.single (Fin.last k) 1))) * Bk
      = (CFC.sqrt S * Gᵀ * Vk) * (Bkᵀ * Bk) + qgkbAlpha M Γ y k •
          ((CFC.sqrt S * Gᵀ) * (Matrix.vecMulVec (qgkbV M Γ y k)
            (Pi.single (Fin.last k) 1) * Bk)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
    _ = lanczosBasisMat G S Γ y k * (Bkᵀ * Bk) +
          (qgkbAlpha M Γ y k * qgkbBeta M Γ y k) •
            Matrix.vecMulVec ((CFC.sqrt S * Gᵀ) *ᵥ qgkbV M Γ y k) (Pi.single eLast 1) := by
          rw [hB_row, Matrix.mul_smul, hrem_mul, smul_smul, ← lanczosBasisMat_def]

/-- Galerkin projection identity `Q_kᵀ A Q_k = B_kᵀ B_k` for all `k ≤ k_b`. -/
theorem lanczosBasisMat_transpose_mul_whitenedHessian_mul (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    (lanczosBasisMat G S Γ y k)ᵀ * whitenedHessian G S Γ * lanczosBasisMat G S Γ y k =
      (qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k := by
  let M := dataGram G S; let Vk := qgkbMatV M Γ y k
  let Uk1 := qgkbMatU M Γ y k; let Bk := qgkbBidiag M Γ y k
  have hM := posSemidef_dataGram G hS
  have hMsym : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMV : Vkᵀ * M = Bkᵀ * Uk1ᵀ := by
    have ht := congrArg Matrix.transpose (mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y k)
    rwa [Matrix.transpose_mul, hMsym, Matrix.transpose_mul] at ht
  rw [lanczosBasisMat_def, whitenedHessian_def, hessianMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, cfcSqrt_transpose]
  calc (Vkᵀ * (G * CFC.sqrt S)) * (CFC.sqrt S * (Gᵀ * Γ⁻¹ * G) * CFC.sqrt S) *
          (CFC.sqrt S * Gᵀ * Vk)
      = (Vkᵀ * (G * (CFC.sqrt S * CFC.sqrt S) * Gᵀ)) * Γ⁻¹ *
          ((G * (CFC.sqrt S * CFC.sqrt S) * Gᵀ) * Vk) := by simp only [Matrix.mul_assoc]
    _ = Bkᵀ * (Uk1ᵀ * Γ⁻¹ * Uk1 * Bk) := by
          rw [CFC.sqrt_mul_sqrt_self S hS.nonneg, ← dataGram_def, hMV]
          dsimp only [Uk1, Bk]; rw [mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y k]
          simp only [Matrix.mul_assoc]
    _ = Bkᵀ * Bk := by rw [qgkbMatU_transpose_mul_inv_mul_qgkbBidiag hM hΓ y hk]

/-- Orthogonal projector form (Appendix A): for `k ≤ k_b`, `\hat{A}_k = P_k A P_k` where
`P_k = Q_k Q_kᵀ`. -/
theorem whitenedApproxHessian_eq_proj (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    whitenedApproxHessian G S Γ y k =
      (lanczosBasisMat G S Γ y k * (lanczosBasisMat G S Γ y k)ᵀ) * whitenedHessian G S Γ *
        (lanczosBasisMat G S Γ y k * (lanczosBasisMat G S Γ y k)ᵀ) := by
  rw [whitenedApproxHessian_eq,
    ← lanczosBasisMat_transpose_mul_whitenedHessian_mul G hS hΓ y hk]
  simp only [Matrix.mul_assoc]

end PosteriorAndWhitened

section TraceAndFrobeniusErrors

variable {m n : ℕ}

/-- Lanczos trace approximation error `ζ_k = Tr(A - \hat{A}_k)`. -/
noncomputable def lanczosTraceError (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    ℝ :=
  (whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k).trace

/-- Definitional equation for `Papers.arxiv_2605_20770.lanczosTraceError`. -/
theorem lanczosTraceError_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    lanczosTraceError G S Γ y k =
      (whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k).trace := rfl

/-- Initial Lanczos trace error `ζ_0 = Tr(H S)`. -/
theorem lanczosTraceError_zero (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    lanczosTraceError G S Γ y 0 = (hessianMatrix G Γ * S).trace := by
  rw [lanczosTraceError_def, whitenedApproxHessian_zero, sub_zero, whitenedHessian_def]
  exact hS.trace_sqrt_mul_mul_sqrt (hessianMatrix G Γ)

/-- Nonnegativity of `lanczosTraceError` (`0 ≤ ζ_k`) for `k ≤ k_b`. -/
theorem lanczosTraceError_nonneg (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ)
    {k : ℕ} (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    0 ≤ lanczosTraceError G S Γ y k := by
  let A := whitenedHessian G S Γ
  let Q := lanczosBasisMat G S Γ y k
  let P := Q * Qᵀ
  have hQQ : Qᵀ * Q = 1 := lanczosBasisMat_transpose_mul_self G hS hΓ y hk
  have hP_idem : P * P = P := by
    dsimp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q Qᵀ, hQQ, Matrix.one_mul]
  have hI_P_idem : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]; abel
  have hI_P_sym : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [← show ((1 - P) * A * (1 - P)).trace = lanczosTraceError G S Γ y k by
    rw [lanczosTraceError_def, whitenedApproxHessian_eq_proj G hS hΓ y hk,
      Matrix.trace_mul_comm _ (1 - P), ← Matrix.mul_assoc, Matrix.trace_mul_comm _ A, hI_P_idem,
      Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, show A * P = A * (P * P) by rw [hP_idem],
      ← Matrix.mul_assoc, Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc, ← Matrix.trace_sub]]
  exact (show ((1 - P) * A * (1 - P)).PosSemidef by
    rw [show (1 - P) * A * (1 - P) = (1 - P)ᴴ * A * (1 - P) by rw [hI_P_sym]]
    exact (posSemidef_whitenedHessian G S hΓ).conjTranspose_mul_mul_same (1 - P)).trace_nonneg

open scoped Matrix.Norms.Frobenius in
/-- Lanczos Frobenius approximation error `γ_k = ‖A - \hat{A}_k‖_F`. -/
noncomputable def lanczosFrobError (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    ℝ :=
  ‖whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional equation for `Papers.arxiv_2605_20770.lanczosFrobError`. -/
theorem lanczosFrobError_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    lanczosFrobError G S Γ y k =
      ‖whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k‖ := rfl

/-- Nonnegativity of `lanczosFrobError` (`0 ≤ γ_k`). -/
theorem lanczosFrobError_nonneg (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    0 ≤ lanczosFrobError G S Γ y k := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg _

private lemma lanczosFrobError_sq_eq_trace (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (y : Fin m → ℝ) (k : ℕ) :
    lanczosFrobError G S Γ y k ^ 2 =
      ((whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k) *
        (whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k)).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [lanczosFrobError_def, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    ((posSemidef_whitenedHessian G S hΓ).isHermitian.sub
      (posSemidef_whitenedApproxHessian G S Γ y k).isHermitian).eq]

/-- Initial squared Frobenius error `γ_0² = Tr(H S H S)`. -/
theorem lanczosFrobError_zero_sq (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    lanczosFrobError G S Γ y 0 ^ 2 = (hessianMatrix G Γ * S * hessianMatrix G Γ * S).trace := by
  rw [lanczosFrobError_sq_eq_trace G S hΓ y 0, whitenedApproxHessian_zero, sub_zero,
    whitenedHessian_def]; exact hS.trace_sqrt_mul_mul_sqrt_mul_self (hessianMatrix G Γ)

private lemma qgkbBidiag_transpose_mul_self_castSucc_castSucc (M Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) (a b : Fin k) :
    ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) a.castSucc b.castSucc =
      ((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k) a b := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.transpose_apply,
    show qgkbBidiag M Γ y (k + 1) (Fin.last (k + 1)) b.castSucc = 0 by
      rw [qgkbBidiag_apply, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)],
    mul_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [qgkbBidiag_apply]

private lemma qgkbBidiag_transpose_mul_self_last_last (M Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) :
    ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) (Fin.last k) (Fin.last k) =
      qgkbAlpha M Γ y k ^ 2 + qgkbBeta M Γ y (k + 1) ^ 2 := by
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
  let i0 : Fin (k + 2) := ⟨k, by omega⟩; let i1 : Fin (k + 2) := Fin.last (k + 1)
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
    Finset.sum_eq_zero fun i hi ↦ by
      have h1 : i.1 ≠ k := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h2 : i.1 ≠ k + 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [qgkbBidiag_apply, Fin.val_last, ite_eq_right h1, ite_eq_right h2, mul_zero],
    add_zero, show qgkbBidiag M Γ y (k + 1) i0 (Fin.last k) = qgkbAlpha M Γ y k by
      simp [qgkbBidiag_apply, i0],
    show qgkbBidiag M Γ y (k + 1) i1 (Fin.last k) = qgkbBeta M Γ y (k + 1) by
      simp [qgkbBidiag_apply, i1], sq, sq]

private lemma qgkbBidiag_transpose_mul_self_castSucc_last (M Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) (a : Fin k) :
    ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) a.castSucc (Fin.last k) =
      if a.1 + 1 = k then qgkbAlpha M Γ y k * qgkbBeta M Γ y k else 0 := by
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
  let i0 : Fin (k + 2) := ⟨k, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    Finset.sum_eq_zero fun i hi ↦ by
      have h1 : i.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [qgkbBidiag_apply, Fin.val_last, Fin.val_castSucc, ite_eq_right h1]
      by_cases h2 : i.1 = k + 1
      · rw [ite_eq_right (by omega : i.1 ≠ a.1), ite_eq_right (by omega : i.1 ≠ a.1 + 1), zero_mul]
      · rw [ite_eq_right h2, mul_zero],
    add_zero, show qgkbBidiag M Γ y (k + 1) i0 (Fin.last k) = qgkbAlpha M Γ y k by
      simp [qgkbBidiag_apply, i0]]
  simp only [qgkbBidiag_apply, i0, Fin.val_castSucc, ite_eq_right (by omega : k ≠ a.1)]
  by_cases ha : a.1 + 1 = k
  · rw [ite_eq_left ha.symm, ite_eq_left ha, ← ha.symm]; ring
  · rw [ite_eq_right (fun h ↦ ha h.symm), ite_eq_right ha, zero_mul]

private lemma trace_sq_qgkbBidiag_transpose_mul_self_succ (M Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) :
    (((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) *
        ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1))).trace =
      (((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k) *
          ((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k)).trace +
        (if k = 0 then 0 else 2 * qgkbAlpha M Γ y k ^ 2 * qgkbBeta M Γ y k ^ 2) +
        (qgkbAlpha M Γ y k ^ 2 + qgkbBeta M Γ y (k + 1) ^ 2) ^ 2 := by
  have hsq : ∀ j, (((qgkbBidiag M Γ y j)ᵀ * qgkbBidiag M Γ y j) *
        ((qgkbBidiag M Γ y j)ᵀ * qgkbBidiag M Γ y j)).trace =
      ∑ a : Fin j, ∑ b : Fin j, ((qgkbBidiag M Γ y j)ᵀ * qgkbBidiag M Γ y j) a b ^ 2 := fun j ↦ by
    have hsym : ((qgkbBidiag M Γ y j)ᵀ * qgkbBidiag M Γ y j)ᵀ =
        (qgkbBidiag M Γ y j)ᵀ * qgkbBidiag M Γ y j := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [(congr_fun₂ hsym b a).symm.trans (Matrix.transpose_apply _ b a), sq]
  have hsym_last : ∀ b : Fin k,
      ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) (Fin.last k) b.castSucc =
        ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) b.castSucc (Fin.last k) :=
    fun b ↦ by
      have hsym : ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1))ᵀ =
          (qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact (congr_fun₂ hsym (Fin.last k) b.castSucc).symm.trans
        (Matrix.transpose_apply _ (Fin.last k) b.castSucc)
  have hcol : ∑ x : Fin k,
      ((qgkbBidiag M Γ y (k + 1))ᵀ * qgkbBidiag M Γ y (k + 1)) x.castSucc (Fin.last k) ^ 2 =
        if k = 0 then 0 else qgkbAlpha M Γ y k ^ 2 * qgkbBeta M Γ y k ^ 2 := by
    simp_rw [qgkbBidiag_transpose_mul_self_castSucc_last]
    cases k with
    | zero => simp
    | succ p =>
      rw [ite_eq_right (Nat.succ_ne_zero p)]
      simp_rw [show ∀ x : Fin (p + 1),
          (if x.1 + 1 = p + 1 then qgkbAlpha M Γ y (p + 1) * qgkbBeta M Γ y (p + 1) else 0) ^ 2 =
            if x = Fin.last p then qgkbAlpha M Γ y (p + 1) ^ 2 * qgkbBeta M Γ y (p + 1) ^ 2
            else 0 from fun x ↦ by
        by_cases hx : x = Fin.last p
        · subst hx; simp [Fin.val_last]; ring
        · have hx' : x.1 + 1 ≠ p + 1 := fun h ↦ hx (Fin.ext (by rw [Fin.val_last]; omega))
          rw [ite_eq_right hx', zero_pow two_ne_zero, ite_eq_right hx],
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsq (k + 1), hsq k, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, qgkbBidiag_transpose_mul_self_castSucc_castSucc, hsym_last,
    qgkbBidiag_transpose_mul_self_last_last, Finset.sum_add_distrib, hcol]
  split_ifs <;> ring

/-- Exact trace-error recurrence (Lemma 4.1): for `k + 1 ≤ k_b`,
`ζ_{k+1} = ζ_k - (α_k² + β_{k+1}²)` (0-based indexing). -/
theorem lanczosTraceError_succ (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k + 1 ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    lanczosTraceError G S Γ y (k + 1) =
      lanczosTraceError G S Γ y k -
        (qgkbAlpha (dataGram G S) Γ y k ^ 2 + qgkbBeta (dataGram G S) Γ y (k + 1) ^ 2) := by
  have htr : ∀ j ≤ qgkbBreakdownStep (dataGram G S) Γ y,
      lanczosTraceError G S Γ y j = (whitenedHessian G S Γ).trace -
        ((qgkbBidiag (dataGram G S) Γ y j)ᵀ * qgkbBidiag (dataGram G S) Γ y j).trace :=
    fun j hj ↦ by
      rw [lanczosTraceError_def, Matrix.trace_sub, whitenedApproxHessian_eq,
        Matrix.trace_mul_cycle, lanczosBasisMat_transpose_mul_self G hS.posSemidef hΓ y hj,
        Matrix.one_mul]
  rw [htr (k + 1) hk, htr k (Nat.le_of_succ_le hk), show
      ((qgkbBidiag (dataGram G S) Γ y (k + 1))ᵀ * qgkbBidiag (dataGram G S) Γ y (k + 1)).trace =
        ((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k).trace +
          (qgkbAlpha (dataGram G S) Γ y k ^ 2 + qgkbBeta (dataGram G S) Γ y (k + 1) ^ 2) by
    rw [Matrix.trace, Matrix.trace, Fin.sum_univ_castSucc]
    simp only [Matrix.diag_apply, qgkbBidiag_transpose_mul_self_castSucc_castSucc,
      qgkbBidiag_transpose_mul_self_last_last]]; ring

/-- Orthogonality `(A - \hat{A}_k) \hat{A}_k` has zero trace for `k ≤ k_b`, yielding
`γ_k² = Tr(A²) - Tr((B_kᵀ B_k)²)`. -/
theorem lanczosFrobError_sq_eq (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    ((whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k) *
        whitenedApproxHessian G S Γ y k).trace = 0 ∧
      lanczosFrobError G S Γ y k ^ 2 =
        (whitenedHessian G S Γ * whitenedHessian G S Γ).trace -
          (((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k) *
            ((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k)).trace := by
  let A := whitenedHessian G S Γ
  let Ahat := whitenedApproxHessian G S Γ y k
  let Q := lanczosBasisMat G S Γ y k
  let T := (qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k
  have hQQ : Qᵀ * Q = 1 := lanczosBasisMat_transpose_mul_self G hS.posSemidef hΓ y hk
  have hQ_A : Qᵀ * A * Q = T :=
    lanczosBasisMat_transpose_mul_whitenedHessian_mul G hS.posSemidef hΓ y hk
  have hAhat : Ahat = Q * T * Qᵀ := whitenedApproxHessian_eq G S Γ y k
  have hAhat_sq : (Ahat * Ahat).trace = (T * T).trace := by
    calc (Ahat * Ahat).trace = (Q * (T * (Qᵀ * Q) * T) * Qᵀ).trace := by
            rw [hAhat]; simp only [Matrix.mul_assoc]
      _ = (T * T).trace := by
            rw [hQQ, Matrix.mul_one, Matrix.trace_mul_comm _ Qᵀ]
            simp only [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hA_Ahat : (A * Ahat).trace = (T * T).trace := by
    calc (A * Ahat).trace = ((A * (Q * T)) * Qᵀ).trace := by
            rw [hAhat]; simp only [Matrix.mul_assoc]
      _ = (T * T).trace := by
            rw [Matrix.trace_mul_comm _ Qᵀ]; simp only [← Matrix.mul_assoc, hQ_A]
  have horth : ((A - Ahat) * Ahat).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, hA_Ahat, hAhat_sq, sub_self]
  exact ⟨horth, by
    rw [lanczosFrobError_sq_eq_trace G S hΓ y k, Matrix.mul_sub, Matrix.trace_sub, horth,
      sub_zero, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm Ahat A, hA_Ahat]⟩

/-- Sharp squared Frobenius-error recurrence (Lemma 4.1, sharp all-`k` form) valid
for all `k + 1 ≤ k_b`:
`γ_{k+1}² = γ_k² - (if k = 0 then 0 else 2 α_k² β_k²) - (α_k² + β_{k+1}²)²`. -/
theorem lanczosFrobError_sq_succ (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k + 1 ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    lanczosFrobError G S Γ y (k + 1) ^ 2 =
      lanczosFrobError G S Γ y k ^ 2 -
        (if k = 0 then 0 else 2 * qgkbAlpha (dataGram G S) Γ y k ^ 2 *
          qgkbBeta (dataGram G S) Γ y k ^ 2) -
        (qgkbAlpha (dataGram G S) Γ y k ^ 2 + qgkbBeta (dataGram G S) Γ y (k + 1) ^ 2) ^ 2 := by
  rw [(lanczosFrobError_sq_eq G hS hΓ y hk).2,
    (lanczosFrobError_sq_eq G hS hΓ y (Nat.le_of_succ_le hk)).2,
    trace_sq_qgkbBidiag_transpose_mul_self_succ]
  ring

/-- Literal squared Frobenius-error recurrence (Lemma 4.1) for `1 ≤ k` and
`k + 1 ≤ k_b`. -/
theorem lanczosFrobError_sq_succ_of_pos (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k + 1 ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    lanczosFrobError G S Γ y (k + 1) ^ 2 =
      lanczosFrobError G S Γ y k ^ 2 -
        2 * qgkbAlpha (dataGram G S) Γ y k ^ 2 * qgkbBeta (dataGram G S) Γ y k ^ 2 -
        (qgkbAlpha (dataGram G S) Γ y k ^ 2 + qgkbBeta (dataGram G S) Γ y (k + 1) ^ 2) ^ 2 := by
  rw [lanczosFrobError_sq_succ G hS hΓ y hk, ite_eq_right (Nat.pos_iff_ne_zero.mp hk1)]

/-- Boundary counterexample at `k = 0` for the literal squared Frobenius-error recurrence of
Lemma 4.1: on `1 × 1` (`G = 1`, `S = 1`, `Γ = 1`, `y = 1`), `S ≻ 0`, `Γ ≻ 0`, `y ≠ 0`, and
`0 + 1 ≤ k_b = 1`, yet the literal recurrence at `k = 0` fails (`0 ≠ -2`). -/
theorem not_lanczosFrobError_recurrence_at_zero :
    ∃ (G S Γ : Matrix (Fin 1) (Fin 1) ℝ) (y : Fin 1 → ℝ),
      S.PosDef ∧ Γ.PosDef ∧ y ≠ 0 ∧ 0 + 1 ≤ qgkbBreakdownStep (dataGram G S) Γ y ∧
        lanczosFrobError G S Γ y 1 ^ 2 ≠
          lanczosFrobError G S Γ y 0 ^ 2 -
            2 * qgkbAlpha (dataGram G S) Γ y 0 ^ 2 * qgkbBeta (dataGram G S) Γ y 0 ^ 2 -
            (qgkbAlpha (dataGram G S) Γ y 0 ^ 2 + qgkbBeta (dataGram G S) Γ y 1 ^ 2) ^ 2 := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1; let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1; let y : Fin 1 → ℝ := fun _ ↦ 1
  let M : Matrix (Fin 1) (Fin 1) ℝ := dataGram G S
  have hM : M = 1 := by simp [M, dataGram_def, G, S]
  have hb0 : qgkbBeta M Γ y 0 = 1 := by
    change Real.sqrt (y ⬝ᵥ Γ⁻¹ *ᵥ y) = 1; simp [Γ, y, dotProduct]
  have hu0 : qgkbU M Γ y 0 = fun _ ↦ 1 := by
    rw [qgkbU_eq_ite, ite_eq_right (by rw [hb0]; exact one_ne_zero), qgkbRawR_zero, hb0]
    ext i; simp [y]
  have hs0 : qgkbRawS M Γ y 0 = fun _ ↦ 1 := by rw [qgkbRawS_zero, hu0]; simp [Γ]
  have ha0 : qgkbAlpha M Γ y 0 = 1 := by
    change Real.sqrt (qgkbRawS M Γ y 0 ⬝ᵥ M *ᵥ qgkbRawS M Γ y 0) = 1
    rw [hs0, hM]; simp [dotProduct]
  have hv0 : qgkbV M Γ y 0 = fun _ ↦ 1 := by
    rw [qgkbV_eq_ite, ite_eq_right (by rw [ha0]; exact one_ne_zero), hs0, ha0]; ext i; simp
  have hb1 : qgkbBeta M Γ y 1 = 0 := by
    change Real.sqrt (qgkbRawR M Γ y 1 ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y 1) = 0
    rw [show qgkbRawR M Γ y 1 = 0 by rw [qgkbRawR_succ, hv0, ha0, hu0, hM]; ext i; simp]; simp
  have hkb1 : 0 + 1 ≤ qgkbBreakdownStep (dataGram G S) Γ y := by
    have hkb : qgkbBreakdownStep M Γ y = 1 :=
      le_antisymm (qgkbBreakdownStep_le_of_mul_eq_zero M Γ y le_rfl (by rw [hb1, mul_zero]))
        (qgkbBreakdownStep_spec (posSemidef_dataGram G Matrix.PosDef.one.posSemidef)
          Matrix.PosDef.one y (by rw [ha0]; exact one_ne_zero)).1
    change 1 ≤ qgkbBreakdownStep M Γ y; omega
  have hγ0 : lanczosFrobError G S Γ y 0 ^ 2 = 1 := by
    rw [lanczosFrobError_zero_sq G Matrix.PosDef.one.posSemidef Matrix.PosDef.one y]
    simp [hessianMatrix_def, G]
  have hγ1 : lanczosFrobError G S Γ y 1 ^ 2 = 0 := by
    rw [lanczosFrobError_sq_succ G Matrix.PosDef.one Matrix.PosDef.one y hkb1, ite_eq_left rfl,
      hγ0, ha0, hb1]; norm_num
  refine ⟨G, S, Γ, y, Matrix.PosDef.one, Matrix.PosDef.one,
    fun h ↦ by have := congrFun h 0; simp [y] at this, hkb1, ?_⟩
  rw [hγ1, hγ0, ha0, hb0, hb1]; norm_num

end TraceAndFrobeniusErrors

section ResolventBound

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_le_l2_opNorm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : -(‖M‖ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ M ∧
      M ≤ ‖M‖ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hbound : ∀ x : Fin n → ℝ, |x ⬝ᵥ M *ᵥ x| ≤ ‖M‖ * (x ⬝ᵥ x) := fun x ↦ by
    let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    rw [show x ⬝ᵥ M *ᵥ x = ⟪xe, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) xe⟫_ℝ from
        (Matrix.inner_toEuclideanCLM M xe xe).symm,
      ← show ‖xe‖ ^ 2 = x ⬝ᵥ x by
        rw [EuclideanSpace.norm_sq_eq]; simp [xe, dotProduct, Real.norm_eq_abs, sq]]
    calc |⟪xe, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) xe⟫_ℝ|
        ≤ ‖xe‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) xe‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖xe‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖xe‖) :=
            mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm xe)
              (norm_nonneg _)
      _ = ‖M‖ * ‖xe‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
  have hsmul : (‖M‖ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (Matrix.PosSemidef.one.smul (norm_nonneg M)).isHermitian
  refine ⟨Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [sub_neg_eq_add]; exact hM.add hsmul) fun x ↦ by
      rw [sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul, star_trivial]; linarith [(abs_le.mp (hbound x)).1]),
    Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hsmul.sub hM) fun x ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul, star_trivial]; linarith [(abs_le.mp (hbound x)).2])⟩

private lemma l2_opNorm_le_of_isHermitian_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hlo : -(c • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ M)
    (hhi : M ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) : ‖M‖ ≤ c := by
  rw [hM.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hc).2 fun i ↦ ?_
  let v := hM.eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq, hM.eigenvectorBasis.norm_eq_one i, one_pow]
  have heig : v.ofLp ⬝ᵥ M *ᵥ v.ofLp = hM.eigenvalues i := by
    have hmv : M *ᵥ v.ofLp = hM.eigenvalues i • v.ofLp := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.mulVec_eigenvectorBasis i
    rw [hmv, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have h1 : 0 ≤ v.ofLp ⬝ᵥ (c • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ v.ofLp := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v.ofLp
  have h2 : 0 ≤ v.ofLp ⬝ᵥ (M - -(c • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ v.ofLp := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    hv_dot, smul_eq_mul, mul_one, heig] at h1
  rw [sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, hv_dot, smul_eq_mul, mul_one, heig] at h2
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma inv_smul_mat {n : ℕ} {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]

private lemma l2_opNorm_inv_add_smul_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {l : ℝ} (hl : 0 < l) :
    ‖(M + l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹‖ ≤ l⁻¹ := by
  have hP : (M + l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [add_comm]; exact (Matrix.PosDef.one.smul hl).add_posSemidef hM
  have hinv_le : (M + l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ≤ l⁻¹ • 1 := by
    have h1 := ((Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).smul hl).inv_le_inv
      (by rw [Matrix.le_iff, add_sub_cancel_right]; exact hM)
    rwa [inv_smul_mat hl.ne' (isUnit_one : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ)), inv_one] at h1
  refine l2_opNorm_le_of_isHermitian_le hP.inv.isHermitian (inv_nonneg.mpr hl.le) ?_ hinv_le
  exact (show -(l⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ 0 by
    rw [Matrix.le_iff, zero_sub, neg_neg]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hl.le)
    ).trans hP.inv.posSemidef.nonneg

private lemma posSemidef_inv_one_add_sub_inv_one_add_smul_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 + A)⁻¹ - (1 + A + δ • 1)⁻¹ ≤ (δ / (1 + δ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h1A : (1 + A).PosDef := Matrix.PosDef.one.add_posSemidef hA
  have h1Aδ : (1 + A + δ • 1).PosDef := h1A.add_posSemidef (Matrix.PosSemidef.one.smul hδ)
  have hnorm1 : ‖(1 + A)⁻¹‖ ≤ 1 := by
    simpa only [add_comm, one_smul, inv_one] using l2_opNorm_inv_add_smul_le hA zero_lt_one
  have hnorm2 : ‖(1 + A + δ • 1)⁻¹‖ ≤ (1 + δ)⁻¹ := by
    rw [show 1 + A + δ • (1 : Matrix (Fin n) (Fin n) ℝ) = A + (1 + δ) • 1 by
      rw [add_smul, one_smul]; abel]
    exact l2_opNorm_inv_add_smul_le hA (by linarith)
  have hres : (1 + A)⁻¹ - (1 + A + δ • 1)⁻¹ = δ • ((1 + A)⁻¹ * (1 + A + δ • 1)⁻¹) := by
    have heq := Matrix.inv_sub_inv_eq h1Aδ.isUnit h1A.isUnit
    rwa [show 1 + A + δ • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + A) = δ • 1 by abel,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at heq
  have hnorm_res : ‖(1 + A)⁻¹ - (1 + A + δ • 1)⁻¹‖ ≤ δ / (1 + δ) := by
    rw [hres, norm_smul, Real.norm_of_nonneg hδ, div_eq_mul_inv]
    calc δ * ‖(1 + A)⁻¹ * (1 + A + δ • 1)⁻¹‖
        ≤ δ * (‖(1 + A)⁻¹‖ * ‖(1 + A + δ • 1)⁻¹‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) hδ
      _ ≤ δ * (1 * (1 + δ)⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm1 hnorm2 (norm_nonneg _) zero_le_one) hδ
      _ = δ * (1 + δ)⁻¹ := by rw [one_mul]
  exact (isHermitian_le_l2_opNorm (h1A.inv.isHermitian.sub h1Aδ.inv.isHermitian)).2.trans
    (by rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hnorm_res))

/-- Resolvent stability bound (Lemma 4.2): for positive-semidefinite matrices
`A₁, A₂ : Matrix (Fin n) (Fin n) ℝ`,
`‖(1 + A₁)⁻¹ - (1 + A₂)⁻¹‖ ≤ ‖A₁ - A₂‖ / (1 + ‖A₁ - A₂‖)`. -/
theorem l2_opNorm_inv_one_add_sub_inv_one_add_le {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) :
    ‖(1 + A₁)⁻¹ - (1 + A₂)⁻¹‖ ≤ ‖A₁ - A₂‖ / (1 + ‖A₁ - A₂‖) := by
  let δ := ‖A₁ - A₂‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have h1A₁ : (1 + A₁).PosDef := Matrix.PosDef.one.add_posSemidef hA₁
  have h1A₂ : (1 + A₂).PosDef := Matrix.PosDef.one.add_posSemidef hA₂
  have hdiff := isHermitian_le_l2_opNorm (hA₁.isHermitian.sub hA₂.isHermitian)
  have hle12 : 1 + A₂ ≤ 1 + A₁ + δ • 1 := by
    rw [Matrix.le_iff, show 1 + A₁ + δ • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + A₂) =
      A₁ - A₂ + δ • 1 by abel]
    have h1 := Matrix.le_iff.mp hdiff.1
    rwa [sub_neg_eq_add] at h1
  have hle21 : 1 + A₁ ≤ 1 + A₂ + δ • 1 := by
    rw [Matrix.le_iff, show 1 + A₂ + δ • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + A₁) =
      δ • 1 - (A₁ - A₂) by abel]
    exact Matrix.le_iff.mp hdiff.2
  have hupper : (1 + A₁)⁻¹ - (1 + A₂)⁻¹ ≤ (δ / (1 + δ)) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (sub_le_sub_left (h1A₂.inv_le_inv hle12) _).trans
      (posSemidef_inv_one_add_sub_inv_one_add_smul_le hA₁ hδ)
  have hlower : -((δ / (1 + δ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      (1 + A₁)⁻¹ - (1 + A₂)⁻¹ := by
    have hsym := (sub_le_sub_left (h1A₁.inv_le_inv hle21) _).trans
      (posSemidef_inv_one_add_sub_inv_one_add_smul_le hA₂ hδ)
    rw [Matrix.le_iff] at hsym ⊢; convert hsym using 1; abel
  exact l2_opNorm_le_of_isHermitian_le (h1A₁.inv.isHermitian.sub h1A₂.inv.isHermitian)
    (by positivity) hlower hupper

end ResolventBound

section PosteriorAccuracyBounds

variable {m n : ℕ}

private lemma sqrt_mul_inv_mul_sqrt {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  rw [show S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.mul_inv_rev]]
  simp only [← Matrix.mul_assoc (CFC.sqrt S), Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]

private lemma cov_eq_sqrt_mul_inv_mul_sqrt {S H : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {l : ℝ} :
    (H + l • S⁻¹)⁻¹ = CFC.sqrt S * (CFC.sqrt S * H * CFC.sqrt S + l • 1)⁻¹ * CFC.sqrt S ∧
      CFC.sqrt S * (H + l • S⁻¹) * (CFC.sqrt S)ᴴ = CFC.sqrt S * H * CFC.sqrt S + l • 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  have hconj : CFC.sqrt S * (H + l • S⁻¹) * (CFC.sqrt S)ᴴ =
      CFC.sqrt S * H * CFC.sqrt S + l • 1 := by
    rw [(cfcSqrt_isHermitian S).eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, sqrt_mul_inv_mul_sqrt hS]
  have hinv := congrArg (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) hconj
  rw [(cfcSqrt_isHermitian S).eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev] at hinv
  refine ⟨?_, hconj⟩
  rw [← hinv]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S), Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

private lemma l2_opNorm_toEuclideanCLM_le_lanczosFrobError (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k)‖ ≤
      lanczosFrobError G S Γ y k := by
  open scoped Matrix.Norms.Frobenius in
  rw [lanczosFrobError_def]; exact Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm _

private lemma frobenius_norm_mul_inv_add_smul_le (E : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {l : ℝ} (hl : 0 < l) :
    open scoped Matrix.Norms.Frobenius in
    ‖E * (M + l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹‖ ≤ l⁻¹ * ‖E‖ := by
  have hop : ‖((M + l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      l⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (Matrix.l2_opNorm_toEuclideanCLM
      (M + l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).symm ▸ l2_opNorm_inv_add_smul_le hM hl
  open scoped Matrix.Norms.Frobenius in
  exact (Matrix.frobenius_norm_mul_le_mul_opNorm E _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- **Förstner covariance approximation bound (Theorem 4.1)**: for `S ≻ 0`, `Γ ≻ 0`,
and `l > 0`, `d_F(C_λ, \hat{C}_λ^{(k)}) ≤ γ_k / λ` unconditionally for every `k : ℕ`. -/
theorem forstnerDist_posteriorCov_approxPosteriorCov_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) (k : ℕ) :
    Matrix.forstnerDist (posteriorCov G S Γ l) (approxPosteriorCov G S Γ y k l) ≤
      lanczosFrobError G S Γ y k / l := by
  have hC := posDef_posteriorCov G hS hΓ hl
  have hChat := posDef_approxPosteriorCov G hS Γ y k hl
  have hA := posSemidef_whitenedHessian G S hΓ
  have hAhat := posSemidef_whitenedApproxHessian G S Γ y k
  have hP : (whitenedHessian G S Γ + l • 1).PosDef := by
    rw [add_comm]; exact (Matrix.PosDef.one.smul hl).add_posSemidef hA
  have hPhat : (whitenedApproxHessian G S Γ y k + l • 1).PosDef := by
    rw [add_comm]; exact (Matrix.PosDef.one.smul hl).add_posSemidef hAhat
  have hPdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPrecision G hS hΓ hl).isUnit
  have hPhatdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (show (approxHessian G S Γ y k + l • S⁻¹).PosDef by
      rw [add_comm]
      exact (hS.inv.smul hl).add_posSemidef (posSemidef_approxHessian G S Γ y k)).isUnit
  rw [show Matrix.forstnerDist (posteriorCov G S Γ l) (approxPosteriorCov G S Γ y k l) =
      Matrix.forstnerDist (whitenedHessian G S Γ + l • 1)
        (whitenedApproxHessian G S Γ y k + l • 1) by
    rw [← Matrix.forstnerDist_inv hC hChat,
      ← Matrix.forstnerDist_conj_of_isUnit hC.inv hChat.inv
        (hS.isStrictlyPositive.isUnit_cfcSqrt S),
      posteriorCov_def, Matrix.nonsing_inv_nonsing_inv _ hPdet, approxPosteriorCov_def,
      Matrix.nonsing_inv_nonsing_inv _ hPhatdet, (cov_eq_sqrt_mul_inv_mul_sqrt hS).2,
      (cov_eq_sqrt_mul_inv_mul_sqrt hS).2, whitenedHessian_def, whitenedApproxHessian_def]]
  refine (sq_le_sq₀ (Matrix.forstnerDist_nonneg _ _)
    (div_nonneg (lanczosFrobError_nonneg G S Γ y k) hl.le)).mp ?_
  rw [Matrix.forstnerDist_sq]
  let E := whitenedHessian G S Γ - whitenedApproxHessian G S Γ y k
  have htr_bound := Matrix.forstnerDistSq_le_re_trace_sub_mul_inv_sub_comm hP hPhat
  rw [RCLike.re_to_real, show (whitenedHessian G S Γ + l • 1) -
    (whitenedApproxHessian G S Γ y k + l • 1) = E by simp only [E]; abel] at htr_bound
  open scoped Matrix.Norms.Frobenius in
  refine htr_bound.trans ?_
  rw [show (E * (whitenedApproxHessian G S Γ y k + l • 1)⁻¹ * E *
      (whitenedHessian G S Γ + l • 1)⁻¹).trace =
      ⟪(E * (whitenedApproxHessian G S Γ y k + l • 1)⁻¹)ᵀ,
        E * (whitenedHessian G S Γ + l • 1)⁻¹⟫_ℝ by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]]
  calc ⟪(E * (whitenedApproxHessian G S Γ y k + l • 1)⁻¹)ᵀ,
          E * (whitenedHessian G S Γ + l • 1)⁻¹⟫_ℝ
      ≤ ‖(E * (whitenedApproxHessian G S Γ y k + l • 1)⁻¹)ᵀ‖ *
          ‖E * (whitenedHessian G S Γ + l • 1)⁻¹‖ := real_inner_le_norm _ _
    _ = ‖E * (whitenedApproxHessian G S Γ y k + l • 1)⁻¹‖ *
          ‖E * (whitenedHessian G S Γ + l • 1)⁻¹‖ := by rw [Matrix.frobenius_norm_transpose]
    _ ≤ (l⁻¹ * ‖E‖) * (l⁻¹ * ‖E‖) := mul_le_mul
          (frobenius_norm_mul_inv_add_smul_le E hAhat hl)
          (frobenius_norm_mul_inv_add_smul_le E hA hl) (norm_nonneg _) (by positivity)
    _ = (lanczosFrobError G S Γ y k / l) ^ 2 := by rw [lanczosFrobError_def]; ring

private lemma cov_conj_setup (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) (k : ℕ) :
    let P := whitenedHessian G S Γ + l • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Phat := whitenedApproxHessian G S Γ y k + l • (1 : Matrix (Fin n) (Fin n) ℝ)
    P.PosDef ∧ Phat.PosDef ∧
      posteriorCov G S Γ l = CFC.sqrt S * P⁻¹ * CFC.sqrt S ∧
      approxPosteriorCov G S Γ y k l = CFC.sqrt S * Phat⁻¹ * CFC.sqrt S ∧
      (posteriorCov G S Γ l)⁻¹ = (CFC.sqrt S)⁻¹ * P * (CFC.sqrt S)⁻¹ ∧
      ((posteriorCov G S Γ l)⁻¹ * approxPosteriorCov G S Γ y k l).trace = (P * Phat⁻¹).trace ∧
      (posteriorCov G S Γ l).det / (approxPosteriorCov G S Γ y k l).det = Phat.det / P.det := by
  intro P Phat
  have hP : P.PosDef := by
    dsimp only [P]; rw [add_comm]
    exact (Matrix.PosDef.one.smul hl).add_posSemidef (posSemidef_whitenedHessian G S hΓ)
  have hPhat : Phat.PosDef := by
    dsimp only [Phat]; rw [add_comm]
    exact (Matrix.PosDef.one.smul hl).add_posSemidef (posSemidef_whitenedApproxHessian G S Γ y k)
  have hNdet := (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  have hC_eq : posteriorCov G S Γ l = CFC.sqrt S * P⁻¹ * CFC.sqrt S := by
    rw [posteriorCov_def]; exact (cov_eq_sqrt_mul_inv_mul_sqrt hS).1
  have hChat_eq : approxPosteriorCov G S Γ y k l = CFC.sqrt S * Phat⁻¹ * CFC.sqrt S := by
    rw [approxPosteriorCov_def]; exact (cov_eq_sqrt_mul_inv_mul_sqrt hS).1
  have hCinv_eq : (posteriorCov G S Γ l)⁻¹ = (CFC.sqrt S)⁻¹ * P * (CFC.sqrt S)⁻¹ := by
    rw [hC_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
      Matrix.mul_assoc]
  refine ⟨hP, hPhat, hC_eq, hChat_eq, hCinv_eq, ?_, ?_⟩
  · rw [hCinv_eq, hChat_eq]
    calc ((CFC.sqrt S)⁻¹ * P * (CFC.sqrt S)⁻¹ * (CFC.sqrt S * Phat⁻¹ * CFC.sqrt S)).trace
        = ((P * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * Phat⁻¹) * (CFC.sqrt S * (CFC.sqrt S)⁻¹)).trace := by
            simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (CFC.sqrt S)⁻¹ _]
            simp only [Matrix.mul_assoc]
      _ = (P * Phat⁻¹).trace := by
            rw [Matrix.nonsing_inv_mul _ hNdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hNdet,
              Matrix.mul_one]
  · rw [hC_eq, hChat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
    field_simp [isUnit_iff_ne_zero.mp hNdet, hP.det_pos.ne', hPhat.det_pos.ne']

private lemma det_prod_eigenvaluesInc {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) :
    M.det = ∏ i : Fin p, hM.eigenvaluesInc (Fin.cast (Fintype.card_fin p).symm i) := by
  rw [hM.det_eq_prod_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e1 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  calc ∏ i : Fin p, hM.eigenvalues i
      = ∏ i : Fin (Fintype.card (Fin p)), hM.eigenvalues₀ i :=
          (Equiv.prod_comp e1 hM.eigenvalues).symm.trans
            (Finset.prod_congr rfl fun i _ ↦ hM.eigenvalues_apply_equivOfCardEq i)
    _ = ∏ i : Fin (Fintype.card (Fin p)), hM.eigenvaluesInc i :=
          (Finset.prod_congr rfl fun i _ ↦
            (hM.eigenvaluesInc_rev_eq_eigenvalues₀ i).symm).trans
            (Equiv.prod_comp Fin.revPerm hM.eigenvaluesInc)
    _ = ∏ i : Fin p, hM.eigenvaluesInc (Fin.cast (Fintype.card_fin p).symm i) :=
          (Equiv.prod_comp (finCongr (Fintype.card_fin p)).symm hM.eigenvaluesInc).symm

private lemma det_whitenedApproxHessian_add_smul_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    (whitenedApproxHessian G S Γ y k + l • 1).det ≤ (whitenedHessian G S Γ + l • 1).det := by
  let A := whitenedHessian G S Γ
  let P := A + l • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Q := lanczosBasisMat G S Γ y k
  let T := (qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k
  let Mk := T + l • (1 : Matrix (Fin k) (Fin k) ℝ)
  have hA := posSemidef_whitenedHessian G S hΓ
  have hP : P.PosDef := by
    dsimp only [P]; rw [add_comm]; exact (Matrix.PosDef.one.smul hl).add_posSemidef hA
  have hT_psd : T.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (qgkbBidiag (dataGram G S) Γ y k)
  have hMk : Mk.PosDef := by
    dsimp only [Mk]; rw [add_comm]; exact (Matrix.PosDef.one.smul hl).add_posSemidef hT_psd
  have hQQ : Qᵀ * Q = 1 := lanczosBasisMat_transpose_mul_self G hS.posSemidef hΓ y hk
  have hMk_eq : Qᴴ * P * Q = Mk := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ,
      lanczosBasisMat_transpose_mul_whitenedHessian_mul G hS.posSemidef hΓ y hk]
  have hinter : Matrix.Interlaces hMk.isHermitian hP.isHermitian := by
    simpa only [hMk_eq] using Matrix.Interlaces.conjTranspose_mul_mul hP.isHermitian
      (U := Q) (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQQ)
  have hcard : k ≤ n := by simpa only [Fintype.card_fin] using hinter.card_le
  have hdet_hat : (whitenedApproxHessian G S Γ y k + l • 1).det = l ^ (n - k) * Mk.det := by
    rw [whitenedApproxHessian_eq, show Q * T * Qᵀ + l • (1 : Matrix (Fin n) (Fin n) ℝ) =
        l • (1 + l⁻¹ • (Q * T * Qᵀ)) by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_comm],
      Matrix.det_smul, Fintype.card_fin, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm,
      Matrix.mul_smul, ← Matrix.mul_assoc, hQQ, Matrix.one_mul,
      show Mk = l • (1 + l⁻¹ • T) by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_comm],
      Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]
  have heig_ge : ∀ j : Fin (Fintype.card (Fin n)), l ≤ hP.isHermitian.eigenvaluesInc j := fun j ↦ by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    let v := hP.isHermitian.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) j.rev)
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      rw [← hsq, hP.isHermitian.eigenvectorBasis.norm_eq_one _, one_pow]
    have hdot : v.ofLp ⬝ᵥ P *ᵥ v.ofLp = hP.isHermitian.eigenvalues₀ j.rev := by
      rw [hP.isHermitian.mulVec_eigenvectorBasis _, dotProduct_smul, smul_eq_mul, hv_dot,
        mul_one, ← hP.isHermitian.eigenvalues_apply_equivOfCardEq j.rev]
    have hA_nn : 0 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp
    rw [← hdot]; simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]; linarith
  have hMk_nn : ∀ i : Fin k,
      0 ≤ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i) :=
    fun i ↦ hMk.posSemidef.eigenvaluesInc_nonneg _
  rw [hdet_hat, det_prod_eigenvaluesInc hMk.isHermitian, det_prod_eigenvaluesInc hP.isHermitian]
  let e_add : Fin (n - k) ⊕ Fin k ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hcard))
  rw [← Equiv.prod_comp e_add, Fintype.prod_sum_type]
  refine mul_le_mul (by
      calc l ^ (n - k) = ∏ _j : Fin (n - k), l := by simp
        _ ≤ ∏ j : Fin (n - k), hP.isHermitian.eigenvaluesInc
              (Fin.cast (Fintype.card_fin n).symm (e_add (Sum.inl j))) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hl.le) fun _ _ ↦ heig_ge _)
    (Finset.prod_le_prod₀ (fun i _ ↦ hMk_nn i) fun i _ ↦ by
      have hup := hinter.eigenvaluesInc_le (Fin.cast (Fintype.card_fin k).symm i)
      rwa [show Fin.cast (Fintype.card_fin n).symm (e_add (Sum.inr i)) =
          ⟨(Fin.cast (Fintype.card_fin k).symm i).1 + (Fintype.card (Fin n) - Fintype.card (Fin k)),
            by simp only [Fin.val_cast, Fintype.card_fin]; have := i.2; omega⟩ by
        ext; simp only [Fin.val_cast, e_add, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_natAdd, Fintype.card_fin]; omega])
    (Finset.prod_nonneg fun i _ ↦ hMk_nn i) (Finset.prod_nonneg fun j _ ↦ hl.le.trans (heig_ge _))

private lemma trace_sub_whitenedHessian_mul_inv_add_smul (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    ((whitenedHessian G S Γ + l • 1) * (whitenedApproxHessian G S Γ y k + l • 1)⁻¹).trace -
        (n : ℝ) =
      lanczosTraceError G S Γ y k / l := by
  let A := whitenedHessian G S Γ
  let Ahat := whitenedApproxHessian G S Γ y k
  let Q := lanczosBasisMat G S Γ y k
  let T := (qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k
  have hQQ : Qᵀ * Q = 1 := lanczosBasisMat_transpose_mul_self G hS.posSemidef hΓ y hk
  have hAhat : Ahat = Q * T * Qᵀ := whitenedApproxHessian_eq G S Γ y k
  have hT_psd : T.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (qgkbBidiag (dataGram G S) Γ y k)
  have hTl : (T + l • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
    rw [add_comm]; exact (Matrix.PosDef.one.smul hl).add_posSemidef hT_psd
  have hTl_det := (Matrix.isUnit_iff_isUnit_det _).mp hTl.isUnit
  have hWood : (Ahat + l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      l⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - l⁻¹ • (Q * (T * (T + l • 1)⁻¹) * Qᵀ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hprod : (Q * T * Qᵀ) * (Q * (T * (T + l • 1)⁻¹) * Qᵀ) =
        Q * (T * T * (T + l • 1)⁻¹) * Qᵀ := by
      calc (Q * T * Qᵀ) * (Q * (T * (T + l • 1)⁻¹) * Qᵀ)
          = Q * (T * (Qᵀ * Q) * (T * (T + l • 1)⁻¹)) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (T * T * (T + l • 1)⁻¹) * Qᵀ := by
              rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hT_id : l⁻¹ • T - l⁻¹ • (T * T * (T + l • 1)⁻¹) - T * (T + l • 1)⁻¹ = 0 := by
      have h1 : T = T * (T + l • 1) * (T + l • 1)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTl_det, Matrix.mul_one]
      rw [show l⁻¹ • T - l⁻¹ • (T * T * (T + l • 1)⁻¹) - T * (T + l • 1)⁻¹ =
          l⁻¹ • ((T * (T + l • 1) - T * T - l • T) * (T + l • 1)⁻¹) by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, ← h1, smul_sub, smul_sub,
          smul_smul, inv_mul_cancel₀ hl.ne', one_smul],
        show T * (T + l • 1) - T * T - l • T = 0 by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]; abel, Matrix.zero_mul, smul_zero]
    rw [hAhat, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      smul_smul, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, one_smul, hprod,
      show l⁻¹ • (Q * T * Qᵀ) - l⁻¹ • (Q * (T * T * (T + l • 1)⁻¹) * Qᵀ) +
            (1 - Q * (T * (T + l • 1)⁻¹) * Qᵀ) =
          1 + Q * (l⁻¹ • T - l⁻¹ • (T * T * (T + l • 1)⁻¹) - T * (T + l • 1)⁻¹) * Qᵀ by
        rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]; abel,
      hT_id, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hPhat : (Ahat + l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [add_comm]
    exact (Matrix.PosDef.one.smul hl).add_posSemidef (posSemidef_whitenedApproxHessian G S Γ y k)
  let E := A - Ahat
  have hQEQ : Qᵀ * E * Q = 0 := by
    calc Qᵀ * (A - Ahat) * Q = Qᵀ * A * Q - (Qᵀ * Q) * T * (Qᵀ * Q) := by
            rw [hAhat, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [lanczosBasisMat_transpose_mul_whitenedHessian_mul G hS.posSemidef hΓ y hk,
              hQQ, Matrix.one_mul, Matrix.mul_one, sub_self]
  have htr_cancel : (E * (Q * (T * (T + l • 1)⁻¹) * Qᵀ)).trace = 0 := by
    calc (E * (Q * (T * (T + l • 1)⁻¹) * Qᵀ)).trace
        = ((Qᵀ * E * Q) * (T * (T + l • 1)⁻¹)).trace := by
            simp only [← Matrix.mul_assoc]; rw [Matrix.trace_mul_comm _ Qᵀ]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQEQ, Matrix.zero_mul, Matrix.trace_zero]
  rw [show ((A + l • 1) * (Ahat + l • 1)⁻¹).trace - (n : ℝ) = (E * (Ahat + l • 1)⁻¹).trace by
      rw [show A + l • (1 : Matrix (Fin n) (Fin n) ℝ) = (Ahat + l • 1) + E by simp only [E]; abel,
        Matrix.add_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPhat.isUnit),
        Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]; ring,
    hWood, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, htr_cancel, smul_zero, sub_zero,
    smul_eq_mul, div_eq_inv_mul, lanczosTraceError_def]

private lemma mean_diff_weighted_sq_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ⟪posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k,
        (posteriorCov G S Γ l)⁻¹.toEuclideanLin
          (posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k)⟫_ℝ ≤
      (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
          lanczosFrobError G S Γ y.ofLp k ^ 2) /
        (l ^ 2 * (l + lanczosFrobError G S Γ y.ofLp k)) := by
  let A := whitenedHessian G S Γ
  let Ahat := whitenedApproxHessian G S Γ y.ofLp k
  let P := A + l • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Phat := Ahat + l • (1 : Matrix (Fin n) (Fin n) ℝ)
  let F := P⁻¹ - Phat⁻¹
  let yHat : EuclideanSpace ℝ (Fin n) := (CFC.sqrt S * Gᵀ * Γ⁻¹).toEuclideanLin y
  have hA := posSemidef_whitenedHessian G S hΓ
  have hAhat := posSemidef_whitenedApproxHessian G S Γ y.ofLp k
  obtain ⟨hP, hPhat, hC_eq, hChat_eq, hCinv_eq, _, _⟩ := cov_conj_setup G hS hΓ hl y.ofLp k
  have hNdet := (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  have hNinv : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := Matrix.nonsing_inv_mul _ hNdet
  have hNinvR : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hNdet
  have hquad_eq :
      ⟪posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k,
          (posteriorCov G S Γ l)⁻¹.toEuclideanLin
            (posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k)⟫_ℝ =
        ⟪F.toEuclideanLin yHat, (P * F).toEuclideanLin yHat⟫_ℝ := by
    have hdiff : posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k =
        (CFC.sqrt S * F).toEuclideanLin yHat := by
      rw [posteriorMean_def, approxPosteriorMean_def, hC_eq, hChat_eq, ← LinearMap.sub_apply,
        ← map_sub Matrix.toEuclideanLin, show CFC.sqrt S * P⁻¹ * CFC.sqrt S * Gᵀ * Γ⁻¹ -
          CFC.sqrt S * Phat⁻¹ * CFC.sqrt S * Gᵀ * Γ⁻¹ =
          CFC.sqrt S * F * (CFC.sqrt S * Gᵀ * Γ⁻¹) by
          simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
        Matrix.mul_toEuclideanLin_apply]
    have h1 : ((CFC.sqrt S)⁻¹ * P * (CFC.sqrt S)⁻¹).toEuclideanLin
        ((CFC.sqrt S * F).toEuclideanLin yHat) = ((CFC.sqrt S)⁻¹ * P * F).toEuclideanLin yHat := by
      rw [← Matrix.mul_toEuclideanLin_apply]; congr 2
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ((CFC.sqrt S)⁻¹) (CFC.sqrt S) F, hNinv,
        Matrix.one_mul]
    have hadj := (Matrix.inner_toEuclideanLin_eq_inner_transpose (CFC.sqrt S)ᵀ
      (F.toEuclideanLin yHat) (((CFC.sqrt S)⁻¹ * P * F).toEuclideanLin yHat)).symm
    rw [Matrix.transpose_transpose, cfcSqrt_transpose] at hadj
    rw [hdiff, hCinv_eq, h1, Matrix.mul_toEuclideanLin_apply (CFC.sqrt S) F, hadj]
    nth_rw 2 [← Matrix.mul_toEuclideanLin_apply]
    rw [show CFC.sqrt S * ((CFC.sqrt S)⁻¹ * P * F) = P * F by
      simp only [← Matrix.mul_assoc, hNinvR, Matrix.one_mul]]
  have hyHat_sq : ‖yHat‖ ^ 2 =
      qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 := by
    let M := dataGram G S
    have hM := posSemidef_dataGram G hS.posSemidef
    have hΓisym : Γ⁻¹ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
    have hy0 : Γ⁻¹ *ᵥ y.ofLp = qgkbBeta M Γ y.ofLp 0 • qgkbRawS M Γ y.ofLp 0 := by
      conv_lhs => rw [← qgkbBeta_smul_qgkbU_zero M hΓ y.ofLp]
      rw [Matrix.mulVec_smul, qgkbRawS_zero]
    have hmat : (CFC.sqrt S * Gᵀ * Γ⁻¹)ᵀ * (CFC.sqrt S * Gᵀ * Γ⁻¹) = Γ⁻¹ * M * Γ⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, cfcSqrt_transpose, Matrix.transpose_transpose,
        hΓisym]
      calc Γ⁻¹ * (G * CFC.sqrt S) * (CFC.sqrt S * Gᵀ * Γ⁻¹)
          = Γ⁻¹ * (G * (CFC.sqrt S * CFC.sqrt S) * Gᵀ) * Γ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Γ⁻¹ * M * Γ⁻¹ := by rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, ← dataGram_def]
    have hdot : ⟪y, (Γ⁻¹ * M * Γ⁻¹).toEuclideanLin y⟫_ℝ =
        (Γ⁻¹ *ᵥ y.ofLp) ⬝ᵥ M *ᵥ (Γ⁻¹ *ᵥ y.ofLp) := by
      have hid := Matrix.inner_toEuclideanCLM (Γ⁻¹ * M * Γ⁻¹) y y
      simp only [Matrix.toEuclideanCLM_apply] at hid
      rw [hid, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      nth_rw 1 [← hΓisym]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hinner1 := (Matrix.inner_toEuclideanLin_eq_inner_transpose (CFC.sqrt S * Gᵀ * Γ⁻¹)ᵀ y
      ((CFC.sqrt S * Gᵀ * Γ⁻¹).toEuclideanLin y)).symm
    rw [Matrix.transpose_transpose] at hinner1
    rw [← real_inner_self_eq_norm_sq]; dsimp only [yHat]
    rw [hinner1, ← Matrix.mul_toEuclideanLin_apply, hmat, hdot, hy0, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← qgkbAlpha_sq hM Γ y.ofLp 0]
    ring
  have hγ_nn : 0 ≤ lanczosFrobError G S Γ y.ofLp k := lanczosFrobError_nonneg _ _ _ _ _
  have hden_pos : 0 < l + lanczosFrobError G S Γ y.ofLp k := add_pos_of_pos_of_nonneg hl hγ_nn
  have hE_le : ∀ c : ℝ, 0 ≤ c → open scoped Matrix.Norms.L2Operator in
      ‖c • (A - Ahat)‖ ≤ c * lanczosFrobError G S Γ y.ofLp k := fun c hc ↦ by
    open scoped Matrix.Norms.L2Operator in
    rw [norm_smul, Real.norm_of_nonneg hc, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_toEuclideanCLM_le_lanczosFrobError G S Γ y.ofLp k) hc
  open scoped Matrix.Norms.L2Operator in
  have hPF : ‖P * F‖ ≤ lanczosFrobError G S Γ y.ofLp k / l := by
    rw [show P * F = -(A - Ahat) * Phat⁻¹ by
        dsimp only [F]
        rw [Matrix.mul_sub,
          Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
          show 1 - P * Phat⁻¹ = (Phat - P) * Phat⁻¹ by
            rw [Matrix.sub_mul, Matrix.mul_nonsing_inv Phat
              ((Matrix.isUnit_iff_isUnit_det Phat).mp hPhat.isUnit)]]
        congr 1; simp only [P, Phat]; abel, Matrix.neg_mul, norm_neg, div_eq_mul_inv]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (by simpa using hE_le 1 zero_le_one)
      (l2_opNorm_inv_add_smul_le hAhat hl) (norm_nonneg _) hγ_nn)
  open scoped Matrix.Norms.L2Operator in
  have hF : ‖F‖ ≤ lanczosFrobError G S Γ y.ofLp k /
      (l * (l + lanczosFrobError G S Γ y.ofLp k)) := by
    have hF_scale : F = l⁻¹ • ((1 + l⁻¹ • A)⁻¹ - (1 + l⁻¹ • Ahat)⁻¹) := by
      dsimp only [F]
      rw [show P = l • (1 + l⁻¹ • A) by
            simp only [P, smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_comm],
          show Phat = l • (1 + l⁻¹ • Ahat) by
            simp only [Phat, smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_comm],
          inv_smul_mat hl.ne'
            (Matrix.PosDef.one.add_posSemidef (hA.smul (inv_nonneg.mpr hl.le))).isUnit,
          inv_smul_mat hl.ne'
            (Matrix.PosDef.one.add_posSemidef (hAhat.smul (inv_nonneg.mpr hl.le))).isUnit,
          ← smul_sub]
    rw [hF_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
    calc l⁻¹ * ‖(1 + l⁻¹ • A)⁻¹ - (1 + l⁻¹ • Ahat)⁻¹‖
        ≤ l⁻¹ * (‖l⁻¹ • A - l⁻¹ • Ahat‖ / (1 + ‖l⁻¹ • A - l⁻¹ • Ahat‖)) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_inv_one_add_sub_inv_one_add_le
              (hA.smul (inv_nonneg.mpr hl.le)) (hAhat.smul (inv_nonneg.mpr hl.le)))
              (inv_nonneg.mpr hl.le)
      _ ≤ l⁻¹ * ((l⁻¹ * lanczosFrobError G S Γ y.ofLp k) /
            (1 + l⁻¹ * lanczosFrobError G S Γ y.ofLp k)) := mul_le_mul_of_nonneg_left
            (by have h := by simpa only [smul_sub] using hE_le l⁻¹ (inv_nonneg.mpr hl.le)
                have hd1 : 0 < 1 + ‖l⁻¹ • A - l⁻¹ • Ahat‖ :=
                  add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
                have hd2 : 0 < 1 + l⁻¹ * lanczosFrobError G S Γ y.ofLp k :=
                  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (inv_nonneg.mpr hl.le) hγ_nn)
                rw [div_le_div_iff₀ hd1 hd2]; nlinarith) (inv_nonneg.mpr hl.le)
      _ = lanczosFrobError G S Γ y.ofLp k / (l * (l + lanczosFrobError G S Γ y.ofLp k)) := by
            have hden2 : 1 + l⁻¹ * lanczosFrobError G S Γ y.ofLp k ≠ 0 :=
              (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (inv_nonneg.mpr hl.le) hγ_nn)).ne'
            field_simp [hl.ne', hden_pos.ne', hden2]
  have hRHS1 : 0 ≤ lanczosFrobError G S Γ y.ofLp k / (l * (l + lanczosFrobError G S Γ y.ofLp k)) :=
    div_nonneg hγ_nn (mul_pos hl hden_pos).le
  open scoped Matrix.Norms.L2Operator in
  calc ⟪posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k,
          (posteriorCov G S Γ l)⁻¹.toEuclideanLin
            (posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k)⟫_ℝ
      = ⟪F.toEuclideanLin yHat, (P * F).toEuclideanLin yHat⟫_ℝ := hquad_eq
    _ ≤ ‖F.toEuclideanLin yHat‖ * ‖(P * F).toEuclideanLin yHat‖ := real_inner_le_norm _ _
    _ ≤ (‖F‖ * ‖yHat‖) * (‖P * F‖ * ‖yHat‖) := mul_le_mul
          (by rw [← Matrix.l2_opNorm_toEuclideanCLM]
              exact (Matrix.toEuclideanCLM (𝕜 := ℝ) F).le_opNorm _)
          (by rw [← Matrix.l2_opNorm_toEuclideanCLM]
              exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (P * F)).le_opNorm _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖F‖ * ‖P * F‖ * ‖yHat‖ ^ 2 := by ring
    _ ≤ (lanczosFrobError G S Γ y.ofLp k / (l * (l + lanczosFrobError G S Γ y.ofLp k))) *
          (lanczosFrobError G S Γ y.ofLp k / l) *
          (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2) :=
          mul_le_mul (mul_le_mul hF hPF (norm_nonneg _) hRHS1) hyHat_sq.le (sq_nonneg _)
            (mul_nonneg hRHS1 (div_nonneg hγ_nn hl.le))
    _ = (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
            lanczosFrobError G S Γ y.ofLp k ^ 2) /
          (l ^ 2 * (l + lanczosFrobError G S Γ y.ofLp k)) := by field_simp [hl.ne', hden_pos.ne']

/-- **Kullback--Leibler posterior approximation bound (Theorem 4.1)**: for `S ≻ 0`,
`Γ ≻ 0`, `l > 0`, and `k ≤ k_b`,
`(klDiv \hat{π}_k π).toReal ≤ (2 λ)⁻¹ (ζ_k + α_0² β_0² γ_k² / (λ (λ + γ_k)))`
(0-based Q-GKB indexing). -/
theorem klDiv_approxPosterior_exactPosterior_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp) :
    (InformationTheory.klDiv (approxPosterior G S Γ l y k)
        (exactPosterior G S Γ l y)).toReal ≤
      (2 * l)⁻¹ * (lanczosTraceError G S Γ y.ofLp k +
        (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
            lanczosFrobError G S Γ y.ofLp k ^ 2) /
          (l * (l + lanczosFrobError G S Γ y.ofLp k))) := by
  obtain ⟨hP, hPhat, _, _, _, htr_eq, hdet_eq⟩ := cov_conj_setup G hS hΓ hl y.ofLp k
  have hlog_le : Real.log ((posteriorCov G S Γ l).det /
      (approxPosteriorCov G S Γ y.ofLp k l).det) ≤ 0 := by
    rw [hdet_eq]
    exact Real.log_nonpos (div_nonneg hPhat.det_pos.le hP.det_pos.le)
      ((div_le_one hP.det_pos).mpr (det_whitenedApproxHessian_add_smul_le G hS hΓ hl y.ofLp hk))
  have htr_le : ((posteriorCov G S Γ l)⁻¹ * approxPosteriorCov G S Γ y.ofLp k l).trace -
      (Fintype.card (Fin n) : ℝ) = lanczosTraceError G S Γ y.ofLp k / l := by
    rw [htr_eq, Fintype.card_fin]
    exact trace_sub_whitenedHessian_mul_inv_add_smul G hS hΓ hl y.ofLp hk
  have hmean_le := mean_diff_weighted_sq_le G hS hΓ hl y k
  have hden_pos : 0 < l + lanczosFrobError G S Γ y.ofLp k :=
    add_pos_of_pos_of_nonneg hl (lanczosFrobError_nonneg _ _ _ _ _)
  rw [approxPosterior_def, exactPosterior_def, InformationTheory.toReal_klDiv_multivariateGaussian
    _ _ (posDef_approxPosteriorCov G hS Γ y.ofLp k hl) (posDef_posteriorCov G hS hΓ hl)]
  calc 2⁻¹ * (Real.log ((posteriorCov G S Γ l).det /
          (approxPosteriorCov G S Γ y.ofLp k l).det) - (Fintype.card (Fin n) : ℝ) +
          ((posteriorCov G S Γ l)⁻¹ * approxPosteriorCov G S Γ y.ofLp k l).trace +
          ⟪posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k,
            (posteriorCov G S Γ l)⁻¹.toEuclideanLin
              (posteriorMean G S Γ l y - approxPosteriorMean G S Γ l y k)⟫_ℝ)
      ≤ 2⁻¹ * (lanczosTraceError G S Γ y.ofLp k / l +
          (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
              lanczosFrobError G S Γ y.ofLp k ^ 2) /
            (l ^ 2 * (l + lanczosFrobError G S Γ y.ofLp k))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 * l)⁻¹ * (lanczosTraceError G S Γ y.ofLp k +
          (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
              lanczosFrobError G S Γ y.ofLp k ^ 2) /
            (l * (l + lanczosFrobError G S Γ y.ofLp k))) := by field_simp [hl.ne', hden_pos.ne']

/-- Extended-nonnegative Kullback--Leibler posterior approximation bound (Theorem 4.1). -/
theorem klDiv_approxPosterior_exactPosterior_le_ennreal (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp) :
    InformationTheory.klDiv (approxPosterior G S Γ l y k) (exactPosterior G S Γ l y) ≤
      ENNReal.ofReal ((2 * l)⁻¹ * (lanczosTraceError G S Γ y.ofLp k +
        (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
            lanczosFrobError G S Γ y.ofLp k ^ 2) /
          (l * (l + lanczosFrobError G S Γ y.ofLp k)))) := by
  have hne : InformationTheory.klDiv (approxPosterior G S Γ l y k) (exactPosterior G S Γ l y) ≠ ⊤ :=
    by rw [approxPosterior_def, exactPosterior_def]
       exact InformationTheory.klDiv_multivariateGaussian_ne_top
         (posDef_approxPosteriorCov G hS Γ y.ofLp k hl) (posDef_posteriorCov G hS hΓ hl)
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (klDiv_approxPosterior_exactPosterior_le G hS hΓ hl y hk)

/-- **Theorem 4.1**: joint Förstner covariance bound and Kullback--Leibler posterior
bound for `k ≤ k_b`. -/
theorem thm_bnd_post (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp) :
    Matrix.forstnerDist (posteriorCov G S Γ l) (approxPosteriorCov G S Γ y.ofLp k l) ≤
        lanczosFrobError G S Γ y.ofLp k / l ∧
      (InformationTheory.klDiv (approxPosterior G S Γ l y k)
          (exactPosterior G S Γ l y)).toReal ≤
        (2 * l)⁻¹ * (lanczosTraceError G S Γ y.ofLp k +
          (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 * qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
              lanczosFrobError G S Γ y.ofLp k ^ 2) /
            (l * (l + lanczosFrobError G S Γ y.ofLp k))) :=
  ⟨forstnerDist_posteriorCov_approxPosteriorCov_le G hS hΓ hl y.ofLp k,
    klDiv_approxPosterior_exactPosterior_le G hS hΓ hl y hk⟩

end PosteriorAccuracyBounds

section IntendedDomainWitness

/-- **Concrete `3 × 4` (`m < n`) non-diagonal SPD joint intended-domain witness**: exhibits
non-diagonal SPD prior covariance `S` (`S 0 1 = 2 ≠ 0`), non-diagonal SPD noise covariance `Γ`
(`Γ 0 1 = 1 ≠ 0`), rank-deficient `M = G S Gᵀ` (`rank M = 2 < 3`), `l = 1`, `k = 1`, and
`k_b = 2`, simultaneously instantiating `approxNegLogMarginalLik_eq_compactSVD`,
`approxPosteriorMean_eq_hybridPosteriorMean`, `lanczosFrobError_sq_succ`, and both Theorem 4.1
bounds. -/
theorem exists_intended_domain_joint_witness_fin_three_four :
    let G : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦
        if i = j then 4
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
        else 0
    let Γ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = j then 2 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    let y : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i ↦ if i = 1 then (1 : ℝ) else 2
    let l : ℝ := 1
    let k : ℕ := 1
    S.PosDef ∧ Γ.PosDef ∧ S 0 1 ≠ 0 ∧ Γ 0 1 ≠ 0 ∧
      (dataGram G S).rank < 3 ∧ (3 : ℕ) < 4 ∧ 0 < l ∧
      qgkbBreakdownStep (dataGram G S) Γ y.ofLp = 2 ∧
      (1 ≤ k ∧ k < qgkbBreakdownStep (dataGram G S) Γ y.ofLp) ∧
      (∃ D : Matrix.CompactSVD (k + 1) k k,
        D.IsCompactSVD (qgkbBidiag (dataGram G S) Γ y.ofLp k) ∧
        approxNegLogMarginalLik G S Γ y.ofLp k l =
          Real.log Γ.det + ∑ i : Fin k, Real.log (1 + D.s i ^ 2 / l) +
            qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
              (1 - ∑ i : Fin k, (D.s i ^ 2 / (D.s i ^ 2 + l)) * D.U 0 i ^ 2)) ∧
      approxPosteriorMean G S Γ l y k = hybridPosteriorMean G S Γ l y k ∧
      lanczosFrobError G S Γ y.ofLp (k + 1) ^ 2 =
        lanczosFrobError G S Γ y.ofLp k ^ 2 -
          2 * qgkbAlpha (dataGram G S) Γ y.ofLp k ^ 2 *
            qgkbBeta (dataGram G S) Γ y.ofLp k ^ 2 -
          (qgkbAlpha (dataGram G S) Γ y.ofLp k ^ 2 +
            qgkbBeta (dataGram G S) Γ y.ofLp (k + 1) ^ 2) ^ 2 ∧
      Matrix.forstnerDist (posteriorCov G S Γ l) (approxPosteriorCov G S Γ y.ofLp k l) ≤
        lanczosFrobError G S Γ y.ofLp k / l ∧
      (InformationTheory.klDiv (approxPosterior G S Γ l y k)
          (exactPosterior G S Γ l y)).toReal ≤
        (2 * l)⁻¹ * (lanczosTraceError G S Γ y.ofLp k +
          (qgkbAlpha (dataGram G S) Γ y.ofLp 0 ^ 2 *
              qgkbBeta (dataGram G S) Γ y.ofLp 0 ^ 2 *
              lanczosFrobError G S Γ y.ofLp k ^ 2) /
            (l * (l + lanczosFrobError G S Γ y.ofLp k))) := by
  intro G S Γ y l k
  have hS : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [S]) fun x hx ↦ ?_
    rw [show star x ⬝ᵥ S *ᵥ x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * (x 0 + x 1) ^ 2 +
        2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * (x 2 + x 3) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, S]; ring]
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, x i ≠ 0 := by by_contra h0; push Not at h0; exact hx (funext h0)
    fin_cases i <;>
      · dsimp at hi
        nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
          sq_nonneg (x 3), sq_nonneg (x 0 + x 1), sq_nonneg (x 2 + x 3)]
  have hΓ : Γ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]) fun x hx ↦ ?_
    rw [show star x ⬝ᵥ Γ *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Γ]; ring]
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i ≠ 0 := by by_contra h0; push Not at h0; exact hx (funext h0)
    fin_cases i <;>
      · dsimp at hi
        nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
          sq_nonneg (x 0 + x 1)]
  let M : Matrix (Fin 3) (Fin 3) ℝ := dataGram G S
  have hM : M = Matrix.diagonal (fun i ↦ if i = 2 then (0 : ℝ) else 4) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, dataGram_def, G, S, Matrix.mul_apply, Fin.sum_univ_four]
  have hMrank : (dataGram G S).rank < 3 := by
    change M.rank < 3; rw [hM, Matrix.rank_diagonal, Fintype.card_subtype,
      show Finset.univ.filter (fun i : Fin 3 ↦ (if i = 2 then (0 : ℝ) else 4) ≠ 0) = {0, 1} by
        ext i; fin_cases i <;> simp]; decide
  let Γinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 2 ∧ j = 2 then (1 / 2 : ℝ) else if i = 2 ∨ j = 2 then 0
    else if i = j then (2 / 3 : ℝ) else -(1 / 3)
  have hΓinv : Γ⁻¹ = Γinv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Γ, Γinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  let u0v : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 / 2 else 1
  let v0v : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 1 / 2
  let r1v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -(1 / 2) else -1
  let s1v : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then -(2 / 3) else -(4 / 3)
  let v1v : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then -(1 / 2) else -1
  let r2v : Fin 3 → ℝ := fun i ↦ if i = 0 then -(4 / 5) else if i = 1 then -(8 / 5) else 4 / 5
  let s2v : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 0
  have hb0 : qgkbBeta M Γ y.ofLp 0 = 2 := by
    change Real.sqrt (y.ofLp ⬝ᵥ Γ⁻¹ *ᵥ y.ofLp) = 2
    rw [hΓinv, show y.ofLp ⬝ᵥ Γinv *ᵥ y.ofLp = 4 by
      simp [y, Γinv, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu0 : qgkbU M Γ y.ofLp 0 = u0v := by
    rw [qgkbU_eq_ite, ite_eq_right (by rw [hb0]; norm_num), qgkbRawR_zero, hb0]
    ext i; fin_cases i <;> simp [y, u0v]
  have hs0 : qgkbRawS M Γ y.ofLp 0 = v0v := by
    rw [qgkbRawS_zero, hu0, hΓinv]; ext i; fin_cases i <;>
      simp [u0v, v0v, Γinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have ha0 : qgkbAlpha M Γ y.ofLp 0 = 1 := by
    change Real.sqrt (qgkbRawS M Γ y.ofLp 0 ⬝ᵥ M *ᵥ qgkbRawS M Γ y.ofLp 0) = 1
    rw [hs0, hM, show v0v ⬝ᵥ Matrix.diagonal (fun i ↦ if i = 2 then (0 : ℝ) else 4) *ᵥ v0v = 1 by
      simp [v0v, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; norm_num, Real.sqrt_one]
  have hv0 : qgkbV M Γ y.ofLp 0 = v0v := by
    rw [qgkbV_eq_ite, ite_eq_right (by rw [ha0]; norm_num), hs0, ha0]; ext i; simp
  have hr1 : qgkbRawR M Γ y.ofLp 1 = r1v := by
    rw [qgkbRawR_succ, hv0, ha0, hu0, hM]
    ext i; fin_cases i <;> simp [v0v, u0v, r1v, Matrix.mulVec_diagonal]; norm_num
  have hb1_sq : qgkbBeta M Γ y.ofLp 1 ^ 2 = 5 / 3 := by
    rw [qgkbBeta_sq M hΓ y.ofLp 1, hr1, hΓinv]
    simp [r1v, Γinv, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
  have hb1_ne : qgkbBeta M Γ y.ofLp 1 ≠ 0 := fun h ↦ by rw [h] at hb1_sq; norm_num at hb1_sq
  have hu1 : qgkbU M Γ y.ofLp 1 = (qgkbBeta M Γ y.ofLp 1)⁻¹ • r1v := by
    rw [qgkbU_eq_ite, ite_eq_right hb1_ne, hr1]
  have hs1 : qgkbRawS M Γ y.ofLp 1 = (qgkbBeta M Γ y.ofLp 1)⁻¹ • s1v := by
    rw [qgkbRawS_succ, hu1, Matrix.mulVec_smul, hv0, hΓinv]
    change (qgkbBeta M Γ y.ofLp 1)⁻¹ • Γinv *ᵥ r1v - qgkbBeta M Γ y.ofLp 1 • v0v = _
    rw [show (qgkbBeta M Γ y.ofLp 1)⁻¹ • Γinv *ᵥ r1v - qgkbBeta M Γ y.ofLp 1 • v0v =
        (qgkbBeta M Γ y.ofLp 1)⁻¹ • (Γinv *ᵥ r1v - (qgkbBeta M Γ y.ofLp 1 ^ 2) • v0v) by
      rw [smul_sub, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hb1_ne, one_mul], hb1_sq,
      show Γinv *ᵥ r1v - (5 / 3 : ℝ) • v0v = s1v by
        ext i; fin_cases i <;>
          simp [Γinv, r1v, v0v, s1v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num]
  have ha1_sq : qgkbAlpha M Γ y.ofLp 1 ^ 2 = 16 / 15 := by
    rw [qgkbAlpha_sq (posSemidef_dataGram G hS.posSemidef) Γ y.ofLp 1, hs1, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show s1v ⬝ᵥ M *ᵥ s1v = 16 / 9 by
        rw [hM]; simp [s1v, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; norm_num,
      ← mul_assoc, show (qgkbBeta M Γ y.ofLp 1)⁻¹ * (qgkbBeta M Γ y.ofLp 1)⁻¹ = 3 / 5 by
        rw [← mul_inv, ← sq, hb1_sq]; norm_num]; norm_num
  have ha1_ne : qgkbAlpha M Γ y.ofLp 1 ≠ 0 := fun h ↦ by rw [h] at ha1_sq; norm_num at ha1_sq
  have hv1 : qgkbV M Γ y.ofLp 1 = v1v := by
    have hab1 : qgkbAlpha M Γ y.ofLp 1 * qgkbBeta M Γ y.ofLp 1 = 4 / 3 :=
      (sq_eq_sq₀ (mul_nonneg (qgkbAlpha_nonneg _ _ _ _) (qgkbBeta_nonneg _ _ _ _))
        (by norm_num)).mp (by rw [mul_pow, ha1_sq, hb1_sq]; norm_num)
    rw [qgkbV_eq_ite, ite_eq_right ha1_ne, hs1, smul_smul, ← mul_inv, hab1]
    ext i; fin_cases i <;> simp [s1v, v1v]; norm_num
  have hr2 : qgkbRawR M Γ y.ofLp 2 = r2v := by
    have hdiv : qgkbAlpha M Γ y.ofLp 1 * (qgkbBeta M Γ y.ofLp 1)⁻¹ = 4 / 5 :=
      (sq_eq_sq₀ (mul_nonneg (qgkbAlpha_nonneg _ _ _ _)
        (inv_nonneg.mpr (qgkbBeta_nonneg _ _ _ _))) (by norm_num)).mp
        (by rw [mul_pow, inv_pow, ha1_sq, hb1_sq]; norm_num)
    rw [qgkbRawR_succ, hv1, hu1, smul_smul, hdiv, hM]
    ext i; fin_cases i <;> simp [v1v, r1v, r2v, Matrix.mulVec_diagonal]; norm_num
  have hb2_sq : qgkbBeta M Γ y.ofLp 2 ^ 2 = 8 / 5 := by
    rw [qgkbBeta_sq M hΓ y.ofLp 2, hr2, hΓinv]
    simp [r2v, Γinv, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
  have hb2_ne : qgkbBeta M Γ y.ofLp 2 ≠ 0 := fun h ↦ by rw [h] at hb2_sq; norm_num at hb2_sq
  have hs2 : qgkbRawS M Γ y.ofLp 2 = (qgkbBeta M Γ y.ofLp 2)⁻¹ • s2v := by
    rw [qgkbRawS_succ, show (1 + 1 : ℕ) = 2 from rfl, qgkbU_eq_ite, ite_eq_right hb2_ne, hr2,
      Matrix.mulVec_smul, hv1, hΓinv,
      show (qgkbBeta M Γ y.ofLp 2)⁻¹ • Γinv *ᵥ r2v - qgkbBeta M Γ y.ofLp 2 • v1v =
        (qgkbBeta M Γ y.ofLp 2)⁻¹ • (Γinv *ᵥ r2v - (qgkbBeta M Γ y.ofLp 2 ^ 2) • v1v) by
        rw [smul_sub, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hb2_ne, one_mul], hb2_sq,
      show Γinv *ᵥ r2v - (8 / 5 : ℝ) • v1v = s2v by
        ext i; fin_cases i <;>
          simp [Γinv, r2v, v1v, s2v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num]
  have ha2 : qgkbAlpha M Γ y.ofLp 2 = 0 := by
    change Real.sqrt (qgkbRawS M Γ y.ofLp 2 ⬝ᵥ M *ᵥ qgkbRawS M Γ y.ofLp 2) = 0
    rw [hs2, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      show s2v ⬝ᵥ M *ᵥ s2v = 0 by rw [hM]; simp [s2v, dotProduct, Matrix.mulVec_diagonal],
      smul_zero, smul_zero, Real.sqrt_zero]
  have hkb : qgkbBreakdownStep (dataGram G S) Γ y.ofLp = 2 := by
    refine le_antisymm
      (qgkbBreakdownStep_le_of_mul_eq_zero M Γ y.ofLp (by norm_num) (by rw [ha2, zero_mul])) ?_
    by_contra! hlt
    have ha_kb := qgkbAlpha_breakdown_eq_zero (posSemidef_dataGram G hS.posSemidef) hΓ y.ofLp
    rcases (by change qgkbBreakdownStep M Γ y.ofLp < 2 at hlt; omega :
        qgkbBreakdownStep M Γ y.ofLp = 0 ∨ qgkbBreakdownStep M Γ y.ofLp = 1) with h0 | h1
    · rw [h0, ha0] at ha_kb; norm_num at ha_kb
    · rw [h1] at ha_kb; exact ha1_ne ha_kb
  have hk_range : 1 ≤ k ∧ k < qgkbBreakdownStep (dataGram G S) Γ y.ofLp := by
    rw [hkb]; exact ⟨le_rfl, by norm_num⟩
  have hk_le : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp := hk_range.2.le
  obtain ⟨D, hD⟩ := exists_compactSVD_qgkbBidiag (dataGram G S) Γ y.ofLp k
  have hfrob := lanczosFrobError_sq_succ G hS hΓ y.ofLp (by rw [hkb] : k + 1 ≤ _)
  rw [ite_eq_right (by norm_num : (k : ℕ) ≠ 0)] at hfrob
  obtain ⟨hforst, hkl⟩ := thm_bnd_post G hS hΓ one_pos y hk_le
  exact ⟨hS, hΓ, by simp [S], by simp [Γ], hMrank, by norm_num, one_pos, hkb, hk_range,
    ⟨D, hD, approxNegLogMarginalLik_eq_compactSVD G hS.posSemidef hΓ one_pos y.ofLp hk_le hD⟩,
    approxPosteriorMean_eq_hybridPosteriorMean G hS hΓ one_pos y hk_range.1 hk_le,
    hfrob, hforst, hkl⟩

end IntendedDomainWitness

end Papers.arxiv_2605_20770
